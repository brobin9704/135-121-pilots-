"""
BtwnFlghts - deployable version.

© 2026 BtwnFlghts. All rights reserved.

Check-in-only location model:
  Location is ONLY the airport code and city a pilot types when checking in.
  The optional "Find me" button takes one tap-initiated GPS fix to suggest the
  nearest airport; nothing is stored or tracked.

Stack: Flask. SQLite locally, Postgres in production (via DATABASE_URL).
Run:  python app.py   (or: flask --app app run)
Production: gunicorn app:app  (see Dockerfile / render.yaml)
"""
import math
import base64
import concurrent.futures
import gzip
import io
import json
import os
import re
import sqlite3
import sys
import threading
import time
import urllib.parse
import urllib.request
from datetime import date, datetime, timedelta, timezone
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

try:
    from PIL import Image, ImageOps
    _PIL_OK = True
except ImportError:
    _PIL_OK = False

from flask import Flask, Response, abort, flash as flask_flash, g, get_flashed_messages, jsonify, redirect, render_template_string, request, send_file, session, url_for
from werkzeug.security import check_password_hash, generate_password_hash

app = Flask(__name__)
app.secret_key = os.environ.get("SECRET_KEY", "dev-only-change-me-in-production")
app.permanent_session_lifetime = timedelta(days=30)  # stay logged in across app closes (Bobby, 2026-12-14)

# The login background photo ships as base64 (snapshot pushes are text-only);
# decode it to the real JPEG on startup.
try:
    _b64 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "static", "login-bg.jpg.b64")
    _jpg = os.path.join(os.path.dirname(os.path.abspath(__file__)), "static", "login-bg.jpg")
    if os.path.exists(_b64):
        with open(_b64, "rb") as _f:
            _raw = base64.b64decode(_f.read())
        with open(_jpg, "wb") as _f:
            _f.write(_raw)
except Exception:
    pass
# Yelp's official star-ribbon PNGs ship the same way; decode them too.
try:
    _stars_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "static", "yelp-stars")
    if os.path.isdir(_stars_dir):
        for _fn in os.listdir(_stars_dir):
            if _fn.endswith(".png.b64"):
                with open(os.path.join(_stars_dir, _fn), "rb") as _f:
                    _raw = base64.b64decode(_f.read())
                with open(os.path.join(_stars_dir, _fn[:-4]), "wb") as _f:
                    _f.write(_raw)
except Exception:
    pass
# The landing page's app-video loop and its poster frame ship the
# same way; decode them too.
try:
    _static_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "static")
    for _name in ("app-loop.mp4", "app-poster.jpg"):
        _b64 = os.path.join(_static_dir, _name + ".b64")
        if os.path.exists(_b64):
            with open(_b64, "rb") as _f:
                _raw = base64.b64decode(_f.read())
            with open(os.path.join(_static_dir, _name), "wb") as _f:
                _f.write(_raw)
except Exception:
    pass
# The landing hub cards' place photos ship the same way; decode them too.
try:
    _photos_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "static", "place-photos")
    if os.path.isdir(_photos_dir):
        for _fn in os.listdir(_photos_dir):
            if _fn.endswith(".jpg.b64"):
                with open(os.path.join(_photos_dir, _fn), "rb") as _f:
                    _raw = base64.b64decode(_f.read())
                with open(os.path.join(_photos_dir, _fn[:-4]), "wb") as _f:
                    _f.write(_raw)
except Exception:
    pass
# Database: Postgres when DATABASE_URL is set (production, e.g. Render),
# otherwise a local SQLite file (development).
DATABASE_URL = os.environ.get("DATABASE_URL", "").strip()
DATABASE = os.environ.get("DATABASE_PATH", os.path.join(os.path.dirname(os.path.abspath(__file__)), "pilots.db"))
USE_POSTGRES = bool(DATABASE_URL)

if USE_POSTGRES:
    import psycopg2
    import psycopg2.extras
    from psycopg2 import IntegrityError as _PGIntegrityError
    _INTEGRITY_ERRORS = (sqlite3.IntegrityError, _PGIntegrityError)
else:
    _INTEGRITY_ERRORS = (sqlite3.IntegrityError,)

USER_AGENT = "135-121-pilots-deployable/1.0"
NOMINATIM_URL = "https://nominatim.openstreetmap.org/search"
OVERPASS_URLS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
]

# Shared pool for racing Overpass against the Nominatim fallback. Module-level
# so request threads are reused instead of spawned (and joined) per search.
_SEARCH_POOL = concurrent.futures.ThreadPoolExecutor(max_workers=6, thread_name_prefix="osm")
# Yelp's page fetches get their own pool: the split search submits many
# pages at once, and on the shared pool they queue behind the slow
# Overpass/Nominatim work and miss the 8s wait (live 2026-11-21: the
# Yelp card count flickered 328 -> 149 between identical runs).
_YELP_POOL = concurrent.futures.ThreadPoolExecutor(max_workers=5, thread_name_prefix="yelp")
# Yelp 429s bursts: live 2026-11-21 a 21-call burst got 17x 429 (plus 2x
# 400 on the highest wide-query offsets). _yelp_page spaces request
# starts >=0.4s apart via this lock so a search stays under Yelp's limit.
_YELP_LOCK = threading.Lock()
_YELP_LAST_CALL = [0.0]

HOTEL_TAGS = [
    "quiet rooms", "blackout curtains", "crew shuttle", "crew rate",
    "good wifi", "free breakfast", "gym", "close to airport",
]

RESTAURANT_TAGS = [
    "open late", "late kitchen", "crew discount", "walking distance",
    "fast service", "healthy options", "good breakfast", "crew friendly",
]

FBO_TAGS = [
    "crew car", "fuel discount", "gpu available", "hangar space",
    "crew lounge", "catering", "quick turn", "free wifi",
]

ATTRACTION_TAGS = [
    "worth the trip", "family friendly", "good views", "close to airport",
    "free entry", "guided tours", "food nearby", "good for layovers",
]

def _tags_for_kind(kind):
    if kind == "restaurant":
        return RESTAURANT_TAGS
    if kind == "fbo":
        return FBO_TAGS
    if kind == "attraction":
        return ATTRACTION_TAGS
    return HOTEL_TAGS

def _after_review_url(kind):
    """Where to land after saving a review: FBO reviews live on Home."""
    if kind == "hotel":
        return url_for("hotels")
    if kind == "restaurant":
        return url_for("restaurants")
    return url_for("index")

def _kind_label(kind):
    return {"fbo": "FBO", "attraction": "Attraction"}.get(kind, kind)

def _author_name(r):
    return "Anonymous" if r["is_anonymous"] else (r["author"] or "")

# Airport coordinates for the "Find me" button (server-side only; OurAirports,
# public domain). Maps CODE -> [lat, lon, city, name].
AIRPORT_COORDS = {}

# US states for the check-in state dropdown.
US_STATES = [("AL", "Alabama"), ("AK", "Alaska"), ("AZ", "Arizona"), ("AR", "Arkansas"),
    ("CA", "California"), ("CO", "Colorado"), ("CT", "Connecticut"), ("DE", "Delaware"),
    ("DC", "District of Columbia"), ("FL", "Florida"), ("GA", "Georgia"), ("HI", "Hawaii"),
    ("ID", "Idaho"), ("IL", "Illinois"), ("IN", "Indiana"), ("IA", "Iowa"), ("KS", "Kansas"),
    ("KY", "Kentucky"), ("LA", "Louisiana"), ("ME", "Maine"), ("MD", "Maryland"),
    ("MA", "Massachusetts"), ("MI", "Michigan"), ("MN", "Minnesota"), ("MS", "Mississippi"),
    ("MO", "Missouri"), ("MT", "Montana"), ("NE", "Nebraska"), ("NV", "Nevada"),
    ("NH", "New Hampshire"), ("NJ", "New Jersey"), ("NM", "New Mexico"), ("NY", "New York"),
    ("NC", "North Carolina"), ("ND", "North Dakota"), ("OH", "Ohio"), ("OK", "Oklahoma"),
    ("OR", "Oregon"), ("PA", "Pennsylvania"), ("RI", "Rhode Island"), ("SC", "South Carolina"),
    ("SD", "South Dakota"), ("TN", "Tennessee"), ("TX", "Texas"), ("UT", "Utah"),
    ("VT", "Vermont"), ("VA", "Virginia"), ("WA", "Washington"), ("WV", "West Virginia"),
    ("WI", "Wisconsin"), ("WY", "Wyoming")]
try:
    _coords_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "airports_coords.json")
    with open(_coords_path, encoding="utf-8") as _f:
        AIRPORT_COORDS = json.load(_f)
except (OSError, ValueError):
    pass
# City corrections: the bundled OurAirports data lists some airports under the
# wrong city (e.g. KYIP / Willow Run is in Ypsilanti, not Detroit). Fixes here
# override the dataset at load time, for both the server lookup and the
# client-side autofill file (regenerated below).
try:
    _fixes_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "airport_city_fixes.json")
    with open(_fixes_path, encoding="utf-8") as _f:
        for _code, _city in json.load(_f).items():
            if _code in AIRPORT_COORDS:
                AIRPORT_COORDS[_code][2] = _city
except (OSError, ValueError):
    pass

# ---------------------------------------------------------------- database
SQLITE_SCHEMA = """
    CREATE TABLE IF NOT EXISTS users (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        name TEXT NOT NULL, airline TEXT, base TEXT, aircraft TEXT,
        email TEXT NOT NULL UNIQUE, password_hash TEXT NOT NULL,
        role TEXT NOT NULL DEFAULT 'pilot',
        layout TEXT NOT NULL DEFAULT 'tabs',
        profile_photo TEXT,
        username TEXT,
        email_verified INTEGER NOT NULL DEFAULT 1,
        position TEXT,
        premium_friend_alert_push INTEGER NOT NULL DEFAULT 0,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS checkins (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        airport_code TEXT NOT NULL, city TEXT NOT NULL, state TEXT, place_name TEXT, kind TEXT,
        hotel_place TEXT, restaurant_place TEXT, attraction_place TEXT,
        start_date TEXT, end_date TEXT, checked_out INTEGER NOT NULL DEFAULT 0, stale_notified_at TEXT,
        stale_emailed_at TEXT, stale_confirmed_at TEXT,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS friends (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        friend_id INTEGER NOT NULL REFERENCES users(id),
        UNIQUE(user_id, friend_id)
    );
    CREATE TABLE IF NOT EXISTS friend_requests (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        from_user_id INTEGER NOT NULL REFERENCES users(id),
        to_user_id INTEGER NOT NULL REFERENCES users(id),
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(from_user_id, to_user_id)
    );
    CREATE TABLE IF NOT EXISTS search_cache (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        kind TEXT NOT NULL,
        airport_code TEXT NOT NULL, city TEXT NOT NULL,
        radius INTEGER NOT NULL,
        centre TEXT, results TEXT,
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(user_id, kind)
    );
    CREATE TABLE IF NOT EXISTS photos (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        review_id INTEGER NOT NULL REFERENCES reviews(id),
        data TEXT NOT NULL,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS reviews (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        kind TEXT NOT NULL CHECK(kind IN ('hotel','restaurant','fbo','attraction')),
        place_name TEXT NOT NULL, airport_code TEXT, city TEXT,
        phone TEXT, address TEXT, lat REAL, lon REAL,
        rating INTEGER NOT NULL CHECK(rating BETWEEN 1 AND 5),
        safety INTEGER CHECK(safety BETWEEN 1 AND 5),
        tags TEXT, notes TEXT, is_anonymous INTEGER NOT NULL DEFAULT 0,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS reports (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        review_id INTEGER NOT NULL REFERENCES reviews(id),
        reporter_id INTEGER NOT NULL REFERENCES users(id),
        reason TEXT,
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(review_id, reporter_id)
    );
    CREATE TABLE IF NOT EXISTS blocks (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        blocker_id INTEGER NOT NULL REFERENCES users(id),
        blocked_id INTEGER NOT NULL REFERENCES users(id),
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(blocker_id, blocked_id)
    );
    CREATE TABLE IF NOT EXISTS password_resets (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        token_hash TEXT NOT NULL UNIQUE,
        expires_at INTEGER NOT NULL,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS email_verifications (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        token_hash TEXT NOT NULL UNIQUE,
        expires_at INTEGER NOT NULL,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS messages (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        sender_id INTEGER NOT NULL REFERENCES users(id),
        recipient_id INTEGER NOT NULL REFERENCES users(id),
        body TEXT NOT NULL,
        is_read INTEGER NOT NULL DEFAULT 0,
        is_voice INTEGER NOT NULL DEFAULT 0,
        duration REAL,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE INDEX IF NOT EXISTS idx_messages_conversation ON messages(sender_id, recipient_id);
    CREATE TABLE IF NOT EXISTS group_conversations (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        name TEXT,
        creator_id INTEGER NOT NULL REFERENCES users(id),
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS group_members (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        group_id INTEGER NOT NULL REFERENCES group_conversations(id),
        user_id INTEGER NOT NULL REFERENCES users(id),
        UNIQUE(group_id, user_id)
    );
    CREATE TABLE IF NOT EXISTS group_messages (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        group_id INTEGER NOT NULL REFERENCES group_conversations(id),
        sender_id INTEGER NOT NULL REFERENCES users(id),
        body TEXT NOT NULL,
        is_voice INTEGER NOT NULL DEFAULT 0,
        duration REAL,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE INDEX IF NOT EXISTS idx_group_messages_group ON group_messages(group_id, id);
    CREATE INDEX IF NOT EXISTS idx_group_members_user ON group_members(user_id);
    CREATE TABLE IF NOT EXISTS group_reads (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        group_id INTEGER NOT NULL REFERENCES group_conversations(id),
        user_id INTEGER NOT NULL REFERENCES users(id),
        last_read_id INTEGER NOT NULL DEFAULT 0,
        UNIQUE(group_id, user_id)
    );
    CREATE TABLE IF NOT EXISTS message_audio (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        thread TEXT NOT NULL,
        message_id INTEGER NOT NULL,
        data TEXT NOT NULL,
        mime TEXT NOT NULL,
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(thread, message_id)
    );
    CREATE TABLE IF NOT EXISTS hidden_chats (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        other_id INTEGER NOT NULL REFERENCES users(id),
        hidden_up_to_id INTEGER NOT NULL DEFAULT 0,
        UNIQUE(user_id, other_id)
    );
    CREATE UNIQUE INDEX IF NOT EXISTS idx_users_username_lower ON users (lower(username));
    CREATE TABLE IF NOT EXISTS login_events (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        logged_in_at INTEGER NOT NULL
    );
    CREATE INDEX IF NOT EXISTS idx_login_events_user ON login_events(user_id, logged_in_at);
    CREATE TABLE IF NOT EXISTS web_sessions (
        token TEXT PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        last_seen INTEGER NOT NULL
    );
    CREATE TABLE IF NOT EXISTS settings (
        key TEXT PRIMARY KEY,
        value TEXT NOT NULL
    );
    CREATE TABLE IF NOT EXISTS push_subscriptions (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        endpoint TEXT NOT NULL UNIQUE,
        p256dh TEXT NOT NULL,
        auth TEXT NOT NULL,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE INDEX IF NOT EXISTS idx_push_subs_user ON push_subscriptions(user_id);
    CREATE TABLE IF NOT EXISTS native_push_tokens (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        platform TEXT NOT NULL,
        token TEXT NOT NULL UNIQUE,
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        updated_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE INDEX IF NOT EXISTS idx_native_push_user ON native_push_tokens(user_id);
    CREATE TABLE IF NOT EXISTS landing_visits (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        duration_ms INTEGER NOT NULL DEFAULT 0,
        cta TEXT,
        ua TEXT
    );
    DROP TABLE IF EXISTS lounge_poll_votes;
    DROP TABLE IF EXISTS lounge_poll_options;
    DROP TABLE IF EXISTS lounge_polls;
    DROP TABLE IF EXISTS lounge_meetup_rsvps;
    DROP TABLE IF EXISTS lounge_topic_follows;
    DROP TABLE IF EXISTS lounge_post_reports;
    DROP TABLE IF EXISTS lounge_posts;
    CREATE TABLE IF NOT EXISTS lounges (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        kind TEXT NOT NULL DEFAULT 'topic',
        name TEXT NOT NULL,
        description TEXT,
        icon TEXT NOT NULL DEFAULT '',
        airport_code TEXT,
        airport_name TEXT,
        airport_city TEXT,
        airport_state TEXT,
        created_by INTEGER REFERENCES users(id),
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS lounge_discussions (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        lounge_id INTEGER NOT NULL REFERENCES lounges(id),
        user_id INTEGER NOT NULL REFERENCES users(id),
        title TEXT NOT NULL,
        body TEXT NOT NULL,
        category TEXT NOT NULL,
        airport_code TEXT,
        hidden INTEGER NOT NULL DEFAULT 0,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE INDEX IF NOT EXISTS idx_lounge_discussions_lounge ON lounge_discussions(lounge_id, created_at DESC, id DESC);
    CREATE INDEX IF NOT EXISTS idx_lounge_discussions_airport ON lounge_discussions(airport_code);
    CREATE TABLE IF NOT EXISTS lounge_comments (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        discussion_id INTEGER NOT NULL REFERENCES lounge_discussions(id),
        user_id INTEGER NOT NULL REFERENCES users(id),
        body TEXT NOT NULL,
        hidden INTEGER NOT NULL DEFAULT 0,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE INDEX IF NOT EXISTS idx_lounge_comments_discussion ON lounge_comments(discussion_id, id);
    CREATE TABLE IF NOT EXISTS lounge_photos (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        discussion_id INTEGER NOT NULL REFERENCES lounge_discussions(id),
        comment_id INTEGER,
        data TEXT NOT NULL,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS lounge_likes (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        target_type TEXT NOT NULL,
        target_id INTEGER NOT NULL,
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(user_id, target_type, target_id)
    );
    CREATE TABLE IF NOT EXISTS lounge_bookmarks (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        discussion_id INTEGER NOT NULL REFERENCES lounge_discussions(id),
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(user_id, discussion_id)
    );
    CREATE TABLE IF NOT EXISTS place_favorites (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        kind TEXT NOT NULL,
        place_name TEXT NOT NULL,
        norm_name TEXT NOT NULL,
        lat REAL, lon REAL,
        created_at TEXT NOT NULL DEFAULT (datetime('now'))
    );
    CREATE TABLE IF NOT EXISTS lounge_follows (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        lounge_id INTEGER NOT NULL REFERENCES lounges(id),
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(user_id, lounge_id)
    );
    CREATE TABLE IF NOT EXISTS lounge_discussion_follows (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER NOT NULL REFERENCES users(id),
        discussion_id INTEGER NOT NULL REFERENCES lounge_discussions(id),
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(user_id, discussion_id)
    );
    CREATE TABLE IF NOT EXISTS lounge_reports (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        target_type TEXT NOT NULL,
        target_id INTEGER NOT NULL,
        reporter_id INTEGER NOT NULL REFERENCES users(id),
        reason TEXT,
        created_at TEXT NOT NULL DEFAULT (datetime('now')),
        UNIQUE(target_type, target_id, reporter_id)
    );
    CREATE TABLE IF NOT EXISTS lounge_notif_prefs (
        user_id INTEGER NOT NULL REFERENCES users(id),
        pref_key TEXT NOT NULL,
        enabled INTEGER NOT NULL DEFAULT 1,
        UNIQUE(user_id, pref_key)
    );
"""

POSTGRES_SCHEMA = """
    CREATE TABLE IF NOT EXISTS users (
        id SERIAL PRIMARY KEY,
        name TEXT NOT NULL, airline TEXT, base TEXT, aircraft TEXT,
        email TEXT NOT NULL UNIQUE, password_hash TEXT NOT NULL,
        role TEXT NOT NULL DEFAULT 'pilot',
        layout TEXT NOT NULL DEFAULT 'tabs',
        profile_photo TEXT,
        username TEXT,
        email_verified INTEGER NOT NULL DEFAULT 1,
        position TEXT,
        premium_friend_alert_push INTEGER NOT NULL DEFAULT 0,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS checkins (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        airport_code TEXT NOT NULL, city TEXT NOT NULL, state TEXT, place_name TEXT, kind TEXT,
        hotel_place TEXT, restaurant_place TEXT, attraction_place TEXT,
        start_date TEXT, end_date TEXT, checked_out INTEGER NOT NULL DEFAULT 0, stale_notified_at TIMESTAMPTZ,
        stale_emailed_at TIMESTAMPTZ, stale_confirmed_at TIMESTAMPTZ,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS friends (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        friend_id INTEGER NOT NULL REFERENCES users(id),
        UNIQUE(user_id, friend_id)
    );
    CREATE TABLE IF NOT EXISTS friend_requests (
        id SERIAL PRIMARY KEY,
        from_user_id INTEGER NOT NULL REFERENCES users(id),
        to_user_id INTEGER NOT NULL REFERENCES users(id),
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(from_user_id, to_user_id)
    );
    CREATE TABLE IF NOT EXISTS search_cache (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        kind TEXT NOT NULL,
        airport_code TEXT NOT NULL, city TEXT NOT NULL,
        radius INTEGER NOT NULL,
        centre TEXT, results TEXT,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(user_id, kind)
    );
    CREATE TABLE IF NOT EXISTS photos (
        id SERIAL PRIMARY KEY,
        review_id INTEGER NOT NULL REFERENCES reviews(id),
        data TEXT NOT NULL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS reviews (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        kind TEXT NOT NULL CHECK(kind IN ('hotel','restaurant','fbo','attraction')),
        place_name TEXT NOT NULL, airport_code TEXT, city TEXT,
        phone TEXT, address TEXT, lat REAL, lon REAL,
        rating INTEGER NOT NULL CHECK(rating BETWEEN 1 AND 5),
        safety INTEGER CHECK(safety BETWEEN 1 AND 5),
        tags TEXT, notes TEXT, is_anonymous INTEGER NOT NULL DEFAULT 0,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS reports (
        id SERIAL PRIMARY KEY,
        review_id INTEGER NOT NULL REFERENCES reviews(id),
        reporter_id INTEGER NOT NULL REFERENCES users(id),
        reason TEXT,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(review_id, reporter_id)
    );
    CREATE TABLE IF NOT EXISTS blocks (
        id SERIAL PRIMARY KEY,
        blocker_id INTEGER NOT NULL REFERENCES users(id),
        blocked_id INTEGER NOT NULL REFERENCES users(id),
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(blocker_id, blocked_id)
    );
    CREATE TABLE IF NOT EXISTS password_resets (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        token_hash TEXT NOT NULL UNIQUE,
        expires_at INTEGER NOT NULL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS email_verifications (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        token_hash TEXT NOT NULL UNIQUE,
        expires_at INTEGER NOT NULL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS messages (
        id SERIAL PRIMARY KEY,
        sender_id INTEGER NOT NULL REFERENCES users(id),
        recipient_id INTEGER NOT NULL REFERENCES users(id),
        body TEXT NOT NULL,
        is_read INTEGER NOT NULL DEFAULT 0,
        is_voice INTEGER NOT NULL DEFAULT 0,
        duration REAL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE INDEX IF NOT EXISTS idx_messages_conversation ON messages(sender_id, recipient_id);
    CREATE TABLE IF NOT EXISTS group_conversations (
        id SERIAL PRIMARY KEY,
        name TEXT,
        creator_id INTEGER NOT NULL REFERENCES users(id),
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS group_members (
        id SERIAL PRIMARY KEY,
        group_id INTEGER NOT NULL REFERENCES group_conversations(id),
        user_id INTEGER NOT NULL REFERENCES users(id),
        UNIQUE(group_id, user_id)
    );
    CREATE TABLE IF NOT EXISTS group_messages (
        id SERIAL PRIMARY KEY,
        group_id INTEGER NOT NULL REFERENCES group_conversations(id),
        sender_id INTEGER NOT NULL REFERENCES users(id),
        body TEXT NOT NULL,
        is_voice INTEGER NOT NULL DEFAULT 0,
        duration REAL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE INDEX IF NOT EXISTS idx_group_messages_group ON group_messages(group_id, id);
    CREATE INDEX IF NOT EXISTS idx_group_members_user ON group_members(user_id);
    CREATE TABLE IF NOT EXISTS group_reads (
        id SERIAL PRIMARY KEY,
        group_id INTEGER NOT NULL REFERENCES group_conversations(id),
        user_id INTEGER NOT NULL REFERENCES users(id),
        last_read_id INTEGER NOT NULL DEFAULT 0,
        UNIQUE(group_id, user_id)
    );
    CREATE TABLE IF NOT EXISTS message_audio (
        id SERIAL PRIMARY KEY,
        thread TEXT NOT NULL,
        message_id INTEGER NOT NULL,
        data TEXT NOT NULL,
        mime TEXT NOT NULL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(thread, message_id)
    );
    CREATE TABLE IF NOT EXISTS hidden_chats (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        other_id INTEGER NOT NULL REFERENCES users(id),
        hidden_up_to_id INTEGER NOT NULL DEFAULT 0,
        UNIQUE(user_id, other_id)
    );
    CREATE UNIQUE INDEX IF NOT EXISTS idx_users_username_lower ON users (lower(username));
    CREATE TABLE IF NOT EXISTS login_events (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        logged_in_at INTEGER NOT NULL
    );
    CREATE INDEX IF NOT EXISTS idx_login_events_user ON login_events(user_id, logged_in_at);
    CREATE TABLE IF NOT EXISTS web_sessions (
        token TEXT PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        last_seen INTEGER NOT NULL
    );
    CREATE TABLE IF NOT EXISTS settings (
        key TEXT PRIMARY KEY,
        value TEXT NOT NULL
    );
    CREATE TABLE IF NOT EXISTS push_subscriptions (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        endpoint TEXT NOT NULL UNIQUE,
        p256dh TEXT NOT NULL,
        auth TEXT NOT NULL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE INDEX IF NOT EXISTS idx_push_subs_user ON push_subscriptions(user_id);
    CREATE TABLE IF NOT EXISTS native_push_tokens (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        platform TEXT NOT NULL,
        token TEXT NOT NULL UNIQUE,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        updated_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE INDEX IF NOT EXISTS idx_native_push_user ON native_push_tokens(user_id);
    CREATE TABLE IF NOT EXISTS landing_visits (
        id SERIAL PRIMARY KEY,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        duration_ms INTEGER NOT NULL DEFAULT 0,
        cta TEXT,
        ua TEXT
    );
    DROP TABLE IF EXISTS lounge_poll_votes;
    DROP TABLE IF EXISTS lounge_poll_options;
    DROP TABLE IF EXISTS lounge_polls;
    DROP TABLE IF EXISTS lounge_meetup_rsvps;
    DROP TABLE IF EXISTS lounge_topic_follows;
    DROP TABLE IF EXISTS lounge_post_reports;
    DROP TABLE IF EXISTS lounge_posts;
    CREATE TABLE IF NOT EXISTS lounges (
        id SERIAL PRIMARY KEY,
        kind TEXT NOT NULL DEFAULT 'topic',
        name TEXT NOT NULL,
        description TEXT,
        icon TEXT NOT NULL DEFAULT '',
        airport_code TEXT,
        airport_name TEXT,
        airport_city TEXT,
        airport_state TEXT,
        created_by INTEGER REFERENCES users(id),
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS lounge_discussions (
        id SERIAL PRIMARY KEY,
        lounge_id INTEGER NOT NULL REFERENCES lounges(id),
        user_id INTEGER NOT NULL REFERENCES users(id),
        title TEXT NOT NULL,
        body TEXT NOT NULL,
        category TEXT NOT NULL,
        airport_code TEXT,
        hidden INTEGER NOT NULL DEFAULT 0,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE INDEX IF NOT EXISTS idx_lounge_discussions_lounge ON lounge_discussions(lounge_id, created_at DESC, id DESC);
    CREATE INDEX IF NOT EXISTS idx_lounge_discussions_airport ON lounge_discussions(airport_code);
    CREATE TABLE IF NOT EXISTS lounge_comments (
        id SERIAL PRIMARY KEY,
        discussion_id INTEGER NOT NULL REFERENCES lounge_discussions(id),
        user_id INTEGER NOT NULL REFERENCES users(id),
        body TEXT NOT NULL,
        hidden INTEGER NOT NULL DEFAULT 0,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE INDEX IF NOT EXISTS idx_lounge_comments_discussion ON lounge_comments(discussion_id, id);
    CREATE TABLE IF NOT EXISTS lounge_photos (
        id SERIAL PRIMARY KEY,
        discussion_id INTEGER NOT NULL REFERENCES lounge_discussions(id),
        comment_id INTEGER,
        data TEXT NOT NULL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS lounge_likes (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        target_type TEXT NOT NULL,
        target_id INTEGER NOT NULL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(user_id, target_type, target_id)
    );
    CREATE TABLE IF NOT EXISTS lounge_bookmarks (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        discussion_id INTEGER NOT NULL REFERENCES lounge_discussions(id),
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(user_id, discussion_id)
    );
    CREATE TABLE IF NOT EXISTS place_favorites (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        kind TEXT NOT NULL,
        place_name TEXT NOT NULL,
        norm_name TEXT NOT NULL,
        lat REAL, lon REAL,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS lounge_follows (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        lounge_id INTEGER NOT NULL REFERENCES lounges(id),
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(user_id, lounge_id)
    );
    CREATE TABLE IF NOT EXISTS lounge_discussion_follows (
        id SERIAL PRIMARY KEY,
        user_id INTEGER NOT NULL REFERENCES users(id),
        discussion_id INTEGER NOT NULL REFERENCES lounge_discussions(id),
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(user_id, discussion_id)
    );
    CREATE TABLE IF NOT EXISTS lounge_reports (
        id SERIAL PRIMARY KEY,
        target_type TEXT NOT NULL,
        target_id INTEGER NOT NULL,
        reporter_id INTEGER NOT NULL REFERENCES users(id),
        reason TEXT,
        created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
        UNIQUE(target_type, target_id, reporter_id)
    );
    CREATE TABLE IF NOT EXISTS lounge_notif_prefs (
        user_id INTEGER NOT NULL REFERENCES users(id),
        pref_key TEXT NOT NULL,
        enabled INTEGER NOT NULL DEFAULT 1,
        UNIQUE(user_id, pref_key)
    );
"""

def _translate(sql):
    # Every query in this file is written with SQLite "?" placeholders.
    # Postgres wants "%s". (No literal "?" appears inside any query string.)
    return sql.replace("?", "%s") if USE_POSTGRES else sql

class _PGConn:
    """Makes a Postgres connection quack like the sqlite3 connections used below
    (db.execute / db.commit / db.rollback / db.close)."""
    def __init__(self, conn):
        self._conn = conn
    def execute(self, sql, params=()):
        cur = self._conn.cursor()
        cur.execute(_translate(sql), params)
        return cur
    def commit(self):
        self._conn.commit()
    def rollback(self):
        self._conn.rollback()
    def close(self):
        self._conn.close()

def get_db():
    if "db" not in g:
        if USE_POSTGRES:
            g.db = _PGConn(psycopg2.connect(
                DATABASE_URL, cursor_factory=psycopg2.extras.RealDictCursor))
        else:
            g.db = sqlite3.connect(DATABASE)
            g.db.row_factory = sqlite3.Row
    return g.db

@app.teardown_appcontext
def close_db(_exc=None):
    db = g.pop("db", None)
    if db is not None:
        db.close()

def init_db():
    if USE_POSTGRES:
        conn = psycopg2.connect(DATABASE_URL)
        try:
            cur = conn.cursor()
            # Gunicorn boots 2 workers, each running init_db() concurrently.
            # Serialize the DDL so two workers can't race creating a new
            # table's SERIAL sequence (UniqueViolation on pg_class).
            # xact lock releases automatically on commit.
            cur.execute("SELECT pg_advisory_xact_lock(987654321)")
            cur.execute(POSTGRES_SCHEMA)
            # Login events no longer store IP addresses.
            cur.execute("ALTER TABLE login_events DROP COLUMN IF EXISTS ip")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS place_name TEXT")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS stale_notified_at TIMESTAMPTZ")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS stale_emailed_at TIMESTAMPTZ")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS stale_confirmed_at TIMESTAMPTZ")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS kind TEXT")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS hotel_place TEXT")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS restaurant_place TEXT")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS attraction_place TEXT")
            cur.execute("ALTER TABLE checkins ADD COLUMN IF NOT EXISTS state TEXT")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS role TEXT NOT NULL DEFAULT 'pilot'")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS layout TEXT NOT NULL DEFAULT 'tabs'")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS profile_photo TEXT")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS photo_ver INTEGER NOT NULL DEFAULT 0")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS username TEXT")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS email_verified INTEGER NOT NULL DEFAULT 1")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS position TEXT")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS terms_accepted_at INTEGER")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS is_premium INTEGER NOT NULL DEFAULT 0")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS premium_group_create INTEGER NOT NULL DEFAULT 0")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS premium_friend_alert_push INTEGER NOT NULL DEFAULT 0")
            cur.execute("SELECT 1 FROM information_schema.columns WHERE "
                        "table_name='users' AND column_name='premium_lounge_moderator'")
            _lg_mod_new = cur.fetchone() is None
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS premium_lounge_moderator INTEGER NOT NULL DEFAULT 0")
            if _lg_mod_new:
                # One-time default, applied only when the column is
                # first added: the owner (user 1) starts with the Crew
                # Lounge moderator option on; everyone else is off.
                cur.execute("UPDATE users SET premium_lounge_moderator = 1 WHERE id = 1")
            cur.execute("ALTER TABLE users ADD COLUMN IF NOT EXISTS premium_crew_lounge INTEGER NOT NULL DEFAULT 0")
            cur.execute("ALTER TABLE messages ADD COLUMN IF NOT EXISTS is_voice INTEGER NOT NULL DEFAULT 0")
            cur.execute("ALTER TABLE messages ADD COLUMN IF NOT EXISTS duration REAL")
            cur.execute("ALTER TABLE group_messages ADD COLUMN IF NOT EXISTS is_voice INTEGER NOT NULL DEFAULT 0")
            cur.execute("ALTER TABLE group_messages ADD COLUMN IF NOT EXISTS duration REAL")
            # Premium used to be the single is_premium flag; carry its
            # values into the per-option column (idempotent).
            cur.execute("UPDATE users SET premium_group_create = 1 WHERE COALESCE(is_premium, 0) = 1 AND COALESCE(premium_group_create, 0) = 0")
            cur.execute("ALTER TABLE reviews ADD COLUMN IF NOT EXISTS phone TEXT")
            cur.execute("ALTER TABLE reviews ADD COLUMN IF NOT EXISTS address TEXT")
            cur.execute("ALTER TABLE reviews ADD COLUMN IF NOT EXISTS lat REAL")
            cur.execute("ALTER TABLE reviews ADD COLUMN IF NOT EXISTS lon REAL")
            cur.execute("ALTER TABLE reviews ADD COLUMN IF NOT EXISTS is_anonymous INTEGER NOT NULL DEFAULT 0")
            cur.execute("ALTER TABLE reviews ADD COLUMN IF NOT EXISTS safety INTEGER CHECK(safety BETWEEN 1 AND 5)")
            cur.execute("ALTER TABLE lounge_photos ADD COLUMN IF NOT EXISTS comment_id INTEGER")
            # Widen the kind CHECK to include 'fbo' and 'attraction' (auto-named reviews_kind_check).
            cur.execute("ALTER TABLE reviews DROP CONSTRAINT IF EXISTS reviews_kind_check")
            cur.execute("ALTER TABLE reviews ADD CONSTRAINT reviews_kind_check CHECK (kind IN ('hotel','restaurant','fbo','attraction'))")
            cur.execute("UPDATE checkins SET hotel_place = place_name WHERE kind='hotel' AND place_name IS NOT NULL AND hotel_place IS NULL")
            cur.execute("UPDATE checkins SET restaurant_place = place_name WHERE kind='restaurant' AND place_name IS NOT NULL AND restaurant_place IS NULL")
            conn.commit()
        finally:
            conn.close()
    else:
        db = sqlite3.connect(DATABASE)
        db.executescript(SQLITE_SCHEMA)
        try:
            db.execute("ALTER TABLE checkins ADD COLUMN place_name TEXT")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE checkins ADD COLUMN kind TEXT")
        except sqlite3.OperationalError:
            pass  # column already exists
        for _col in ("hotel_place", "restaurant_place", "attraction_place", "state"):
            try:
                db.execute(f"ALTER TABLE checkins ADD COLUMN {_col} TEXT")
            except sqlite3.OperationalError:
                pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN role TEXT NOT NULL DEFAULT 'pilot'")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN layout TEXT NOT NULL DEFAULT 'tabs'")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN profile_photo TEXT")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN photo_ver INTEGER NOT NULL DEFAULT 0")
        except sqlite3.OperationalError:
            pass  # column already exists
        for _stmt in ("ALTER TABLE users ADD COLUMN username TEXT",
                      "ALTER TABLE users ADD COLUMN email_verified INTEGER NOT NULL DEFAULT 1",
                      "ALTER TABLE users ADD COLUMN position TEXT"):
            try:
                db.execute(_stmt)
            except sqlite3.OperationalError:
                pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN terms_accepted_at INTEGER")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN is_premium INTEGER NOT NULL DEFAULT 0")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN premium_group_create INTEGER NOT NULL DEFAULT 0")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN premium_friend_alert_push INTEGER NOT NULL DEFAULT 0")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN premium_crew_lounge INTEGER NOT NULL DEFAULT 0")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE users ADD COLUMN premium_lounge_moderator INTEGER NOT NULL DEFAULT 0")
            # One-time default, applied only when the column is first
            # added: the owner (user 1) starts with the Crew Lounge
            # moderator option on; everyone else is off.
            db.execute("UPDATE users SET premium_lounge_moderator = 1 WHERE id = 1")
        except sqlite3.OperationalError:
            pass  # column already exists
        for _tbl in ("messages", "group_messages"):
            for _col, _typ in (("is_voice", "INTEGER NOT NULL DEFAULT 0"), ("duration", "REAL")):
                try:
                    db.execute(f"ALTER TABLE {_tbl} ADD COLUMN {_col} {_typ}")
                except sqlite3.OperationalError:
                    pass  # column already exists
        # Carry the old single Premium flag into the per-option column.
        db.execute("UPDATE users SET premium_group_create = 1 WHERE COALESCE(is_premium, 0) = 1 AND COALESCE(premium_group_create, 0) = 0")
        for _col in ("phone", "address", "lat", "lon"):
            try:
                db.execute(f"ALTER TABLE reviews ADD COLUMN {_col} {'REAL' if _col in ('lat','lon') else 'TEXT'}")
            except sqlite3.OperationalError:
                pass  # column already exists
        try:
            db.execute("ALTER TABLE reviews ADD COLUMN is_anonymous INTEGER NOT NULL DEFAULT 0")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE reviews ADD COLUMN safety INTEGER")
        except sqlite3.OperationalError:
            pass  # column already exists
        try:
            db.execute("ALTER TABLE lounge_photos ADD COLUMN comment_id INTEGER")
        except sqlite3.OperationalError:
            pass  # column already exists
        db.execute("UPDATE checkins SET hotel_place = place_name WHERE kind='hotel' AND place_name IS NOT NULL AND hotel_place IS NULL")
        db.execute("UPDATE checkins SET restaurant_place = place_name WHERE kind='restaurant' AND place_name IS NOT NULL AND restaurant_place IS NULL")
        # Login events no longer store IP addresses.
        _le_cols = [r[1] for r in db.execute("PRAGMA table_info(login_events)").fetchall()]
        if "ip" in _le_cols:
            db.execute("ALTER TABLE login_events DROP COLUMN ip")
        db.commit()
        db.close()

# ---------------------------------------------------------------- helpers
SESSION_IDLE_LIMIT = 30 * 24 * 3600  # 30 days of no activity before a login expires (was 300s until 2026-12-14)

def current_user():
    uid = session.get("user_id")
    sid = session.get("sid")
    if not uid or not sid:
        return None
    import time
    now = int(time.time())
    db = get_db()
    srow = db.execute("SELECT last_seen FROM web_sessions WHERE token = ?", (sid,)).fetchone()
    if not srow:
        return None
    if srow["last_seen"] < now - SESSION_IDLE_LIMIT:
        # The app was closed (no requests at all, not even the background
        # update check) for longer than the limit: the login is over.
        db.execute("DELETE FROM web_sessions WHERE token = ?", (sid,))
        db.commit()
        return None
    if srow["last_seen"] < now - 30:
        db.execute("UPDATE web_sessions SET last_seen = ? WHERE token = ?", (now, sid))
        db.commit()
    row = db.execute("SELECT * FROM users WHERE id = ?", (uid,)).fetchone()
    return row

def _safe_next():
    nxt = request.args.get("next") or request.form.get("next") or ""
    if nxt.startswith("/") and not nxt.startswith("//"):
        return nxt
    return None


# Routes a signed-in member may always reach, even before accepting the
# current Terms of Use: the acceptance page itself, signing out, and the
# background feeds the open app polls (they return JSON, not pages).
_TERMS_EXEMPT = {"accept_terms", "logout", "api_updates", "conversation_updates",
                 "group_conversation_updates",
                 "push_vapid_key", "push_subscribe", "push_unsubscribe",
                 "photo", "profile_photo", "terms", "privacy", "how_it_works"}


# Premium options: each is a per-member switch on /admin/premium backed
# by its own users column, so options can be granted independently. To
# offer a new Premium feature, add an entry here, add its column in
# init_db, and check it at the feature with _premium_on.
PREMIUM_OPTIONS = [
    {"key": "group_create", "label": "Create group messages",
     "subtext": "Start group conversations \u2014 anyone can join",
     "column": "premium_group_create"},
    {"key": "friend_alert_push", "label": "Friend arrival push",
     "subtext": "Friend check-in alerts as a push \u2014 email only if no push route",
     "column": "premium_friend_alert_push"},
    {"key": "lounge_moderator", "label": "Crew Lounge moderator",
     "subtext": "Review reported lounge content \u2014 remove it or dismiss the reports",
     "column": "premium_lounge_moderator"},
]
PREMIUM_OPTION_KEYS = {o["key"]: o for o in PREMIUM_OPTIONS}


def _premium_on(user, option):
    """True when this member has the given Premium option switched on."""
    try:
        return bool(user[option["column"]])
    except (KeyError, IndexError):
        return False  # column missing (pre-migration row shape): off


def _can_create_groups(user):
    """The Premium 'Create group messages' option gates creating group
    messages only. Membership in a group is never gated: anyone added
    can read and post."""
    return _premium_on(user, PREMIUM_OPTION_KEYS["group_create"])


def _can_moderate_lounge(user):
    """Crew Lounge moderation (the queue, Remove, Dismiss): the site
    owner always can; any other member only while their 'Crew Lounge
    moderator' Premium option is switched on. Reporting content stays
    open to every member and is not gated by this."""
    if not user:
        return False
    return _is_admin(user) or _premium_on(
        user, PREMIUM_OPTION_KEYS["lounge_moderator"])



def _terms_accepted(user):
    try:
        return bool(user["terms_accepted_at"])
    except (KeyError, IndexError):
        return True  # column missing (pre-migration row shape): never lock out


def login_required(view):
    from functools import wraps
    @wraps(view)
    def wrapped(*a, **kw):
        user = current_user()
        if not user:
            return redirect(url_for("login", next=request.path))
        # Apple Guideline 1.2: members agree to the Terms of Use (with its
        # zero-tolerance policy) before using the app. Registration records
        # the agreement; existing accounts accept once, here.
        if request.endpoint not in _TERMS_EXEMPT and not _terms_accepted(user):
            return redirect(url_for("accept_terms", next=request.path))
        return view(*a, **kw)
    return wrapped

@app.after_request
def _no_private_page_cache(resp):
    # Never let the browser keep app pages in its back-button cache:
    # after logout, Back re-requests the page and login_required sends
    # the user to /login instead of showing the stale logged-in page.
    # Static assets are excluded (the service worker manages those), and
    # so are versioned profile photos: their URL changes with the photo,
    # so the photo route's own long-lived cache header stands.
    if request.path.startswith("/static/"):
        return resp
    if request.path.startswith("/profile-photo/") and request.args.get("v") is not None:
        return resp
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    resp.headers["Pragma"] = "no-cache"
    resp.headers["Expires"] = "0"
    return resp

@app.after_request
def _gzip_and_static_cache(resp):
    # Speed (2026-12-14): pages carry the full CSS/JS inline and were served
    # uncompressed, which made loads crawl on iPads. Compress text responses
    # for browsers that accept gzip, and let static assets (airport data,
    # logos, login background) sit in the browser cache for a day instead
    # of being re-fetched on every visit.
    if request.path.startswith("/static/"):
        resp.headers["Cache-Control"] = "public, max-age=86400"
    if resp.status_code != 200:
        return resp
    if resp.headers.get("Content-Encoding"):
        return resp
    if "gzip" not in (request.headers.get("Accept-Encoding") or "").lower():
        return resp
    ctype = resp.headers.get("Content-Type") or ""
    if not (ctype.startswith("text/") or "json" in ctype or "javascript" in ctype):
        return resp
    # Static files arrive as file streams in direct-passthrough mode;
    # switch that off so the body can be read and replaced.
    resp.direct_passthrough = False
    body = resp.get_data()
    if len(body) < 1024:
        return resp
    packed = gzip.compress(body, compresslevel=6)
    resp.set_data(packed)
    resp.headers["Content-Encoding"] = "gzip"
    resp.headers["Content-Length"] = str(len(packed))
    vary = resp.headers.get("Vary")
    if vary:
        if "Accept-Encoding" not in vary:
            resp.headers["Vary"] = vary + ", Accept-Encoding"
    else:
        resp.headers["Vary"] = "Accept-Encoding"
    return resp

def is_current(checkin):
    if not checkin:
        return False
    if checkin["checked_out"]:
        return False
    # "Today" is the device's date (tz cookie), not the server's.
    today = _device_today().isoformat()
    start = checkin["start_date"]
    if start and start > today:
        return False
    end = checkin["end_date"]
    if end and end < today:
        return False
    return True

def is_upcoming(checkin):
    """A check-in whose start date is in the future (not checked out)."""
    if not checkin or checkin["checked_out"]:
        return False
    start = checkin["start_date"]
    return bool(start) and start > _device_today().isoformat()

def upcoming_checkins(user_id):
    rows = get_db().execute(
        "SELECT * FROM checkins WHERE user_id = ? ORDER BY start_date, id", (user_id,)).fetchall()
    return [r for r in rows if is_upcoming(r)]

def current_checkin(user_id):
    rows = get_db().execute(
        "SELECT * FROM checkins WHERE user_id = ? ORDER BY created_at DESC, id DESC", (user_id,)
    ).fetchall()
    for row in rows:
        if is_current(row):
            return row
    return None

def area_matches(checkin, airport_code, city):
    if not checkin:
        return False
    if airport_code and checkin["airport_code"].upper() == airport_code.upper():
        return True
    if city and checkin["city"].strip().lower() == city.strip().lower():
        return True
    return False

REVIEW_AREA_RADIUS_MILES = 50

def review_in_area(checkin, row):
    """Is this review 'in the area' of the user's check-in? Yes when it
    matches the check-in airport/city (the original rule), or when the
    review's place is within 50 miles of the check-in airport — even if
    the airport/city differ. Place coordinates come from the review's
    own stored lat/lon when present, else the bundled dataset
    coordinates of the airport the review was filed under; the check-in
    side uses the bundled dataset coordinates of its airport. When
    either side's coordinates can't be resolved, the original
    airport/city match decides (same fallback as friends-nearby)."""
    if not checkin:
        return False
    if area_matches(checkin, row["airport_code"], row["city"]):
        return True
    my_coords = AIRPORT_COORDS.get((checkin["airport_code"] or "").strip().upper())
    if not my_coords:
        return False
    if row["lat"] is not None and row["lon"] is not None:
        rlat, rlon = row["lat"], row["lon"]
    else:
        rc = AIRPORT_COORDS.get((row["airport_code"] or "").strip().upper())
        if not rc:
            return False
        rlat, rlon = rc[0], rc[1]
    return haversine_miles(my_coords[0], my_coords[1], rlat, rlon) <= REVIEW_AREA_RADIUS_MILES

def checkin_label(c):
    """Display label for a check-in: hotel/restaurant/attraction places first, then airport · city."""
    parts = [p for p in [c["hotel_place"], c["restaurant_place"], c["attraction_place"]] if p]
    if not parts and c["place_name"]:
        parts = [c["place_name"]]
    parts += [c["airport_code"], c["city"]]
    return " · ".join(esc(p) for p in parts if p)

def search_saved_reviews(kind, query, scope, user, mode="contains"):
    """Every word in the query must match somewhere in the haystack.

    With mode="exact", a review matches only when its place name starts
    with exactly the typed text (the results filter's Exact name rule);
    matches in other fields do not count."""
    rows = get_db().execute(
        """SELECT r.*, u.name AS author FROM reviews r JOIN users u ON u.id = r.user_id
           WHERE r.kind = ? ORDER BY r.created_at DESC, r.id DESC""", (kind,)
    ).fetchall()
    words = [w.lower() for w in (query or "").split() if w.strip()]
    exact_q = " ".join((query or "").lower().split())
    def matches(row):
        if mode == "exact":
            if not exact_q:
                return True
            name = " ".join((row["place_name"] or "").lower().split())
            return name.startswith(exact_q)
        if not words:
            return True
        hay = " ".join([
            row["place_name"] or "", row["airport_code"] or "", row["city"] or "",
            row["phone"] or "", row["address"] or "",
            row["notes"] or "", row["tags"] or "", row["author"] or "",
        ]).lower()
        return all(w in hay for w in words)
    all_results = [r for r in rows if matches(r)]
    all_results = visible_reviews(all_results, user)
    checkin = current_checkin(user["id"]) if user else None
    if scope == "in" and checkin:
        in_results = [r for r in all_results
                      if review_in_area(checkin, r)]
        return in_results, all_results, checkin
    # No check-in, or scope == "all": in-area view is the full list.
    return all_results, all_results, checkin

def haversine_miles(lat1, lon1, lat2, lon2):
    r = 3958.8
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dphi = math.radians(lat2 - lat1)
    dlmb = math.radians(lon2 - lon1)
    a = math.sin(dphi / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dlmb / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def _state_code(state):
    """Full state name (or ISO code) -> 2-letter code. Returns the input unchanged when unknown."""
    s = (state or "").strip()
    if not s:
        return ""
    if len(s) == 2:
        return s.upper()
    iso = s.upper().replace("US-", "")
    if len(iso) == 2:
        return iso
    return {v.upper(): k for k, v in US_STATES}.get(s.upper(), s)


def _short_address(street, city, state):
    """Street, city, state — only the parts that exist, comma-separated."""
    parts = [p.strip() for p in [street, city, state] if p and p.strip()]
    return ", ".join(parts)

def http_get_json(url):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        import json
        return json.loads(resp.read().decode("utf-8"))

def geocode_place(query):
    """Resolve a typed place (airport code + city, or city) to lat/lon via OpenStreetMap."""
    params = urllib.parse.urlencode({"q": query, "format": "json", "limit": 1})
    try:
        results = http_get_json(f"{NOMINATIM_URL}?{params}")
    except Exception:
        return None
    if not results:
        return None
    first = results[0]
    return float(first["lat"]), float(first["lon"]), first.get("display_name", query)

def _overpass_one(base, data):
    import json
    req = urllib.request.Request(base, data=data, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8")).get("elements", [])

def overpass_query(lat, lon, radius_miles, amenity_filter):
    """Race all mirrors in parallel; first successful response wins."""
    import concurrent.futures
    radius_m = int(radius_miles * 1609.34)
    ql = (
        f'[out:json][timeout:9];'
        f'(node[{amenity_filter}](around:{radius_m},{lat},{lon});'
        f'way[{amenity_filter}](around:{radius_m},{lat},{lon}););'
        f'out center tags;'
    )
    data = urllib.parse.urlencode({"data": ql}).encode("utf-8")
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(OVERPASS_URLS)) as pool:
        futures = {pool.submit(_overpass_one, base, data): base for base in OVERPASS_URLS}
        for fut in concurrent.futures.as_completed(futures):
            try:
                return fut.result()
            except Exception:
                continue
    raise RuntimeError("listing service unavailable on all mirrors")

# Words sources append or drop inconsistently when naming the same place
# ("Chipotle" vs "Chipotle Mexican Grill", "Elmer's" vs "Elmer's Restaurant").
_GENERIC_NAME_WORDS = {
    "mexican", "grill", "grille", "restaurant", "cafe", "coffee", "bar",
    "kitchen", "bakery", "pizza", "subs", "sushi", "taqueria", "tacos",
    "pub", "eatery", "diner", "bistro", "lounge", "house", "food", "foods",
    "market", "deli", "express", "cuisine", "the", "and", "of", "tap",
    "taphouse", "authentic", "gourmet", "burgers", "brews",
    # Lodging type word: "Eagle Crest Resort" vs "Ann Arbor Marriott
    # Ypsilanti at Eagle Crest" is one property listed two ways; the
    # word "resort" must not be what keeps the two cards apart.
    "resort",
}

def _normalize_place_name(name):
    """Collapse spelling variants of one place for deduping.

    Two sources spell the same place differently ('Carl's Jr.' vs
    'Carl's Jr', 'Chipotle' vs 'Chipotle Mexican Grill', 'Stanfords' vs
    "Stanford's"). The dedup keys below use this, so both copies become
    one card. Coordinates still have to match, so distinct branches and
    food-court neighbours stay separate.
    """
    s = (name or "").lower()
    s = s.replace("’", "'").replace("‘", "'").replace("´", "'")
    s = re.sub(r"[^a-z0-9 ]", " ", s)
    words = [w for w in s.split() if w not in _GENERIC_NAME_WORDS]
    if not words:  # the whole name is generic words ("The Bistro") — keep it
        words = s.split()
    return "".join(words)

def nominatim_fallback(lat, lon, radius_miles, kind, city):
    """Fallback when Overpass is busy: search by place type near the city, then filter by distance.

    The search is geographically bounded to a box around the coordinates, so an
    ambiguous city name (e.g. Bridgeport WV vs Bridgeport CT) can't pull in
    results from the wrong place.
    """
    import math
    # Restaurants: Nominatim's generic "restaurants" search is capped at 50
    # importance-ranked results and routinely misses fast-food chains (a Taco
    # Bell next door didn't make the cut), so also query "fast food" and merge.
    terms = {"hotel": ["hotels"], "restaurant": ["restaurants", "fast food"],
             "fbo": ["FBO"]}.get(kind, ["attractions"])
    # Bounding box around the search point (a touch wider than the radius; the
    # haversine filter below does the precise cut).
    lat_d = radius_miles * 1.2 / 69.0
    lon_d = radius_miles * 1.2 / (69.0 * max(0.2, math.cos(math.radians(lat))))
    viewbox = f"{lon - lon_d},{lat + lat_d},{lon + lon_d},{lat - lat_d}"
    all_results = []
    for term in terms:
        params = urllib.parse.urlencode({
            "q": term, "format": "json", "limit": 50, "extratags": 1, "addressdetails": 1,
            "viewbox": viewbox, "bounded": 1,
        })
        try:
            all_results += http_get_json(f"{NOMINATIM_URL}?{params}")
        except Exception:
            continue
    out, seen = [], set()
    for r in all_results:
        try:
            rlat, rlon = float(r["lat"]), float(r["lon"])
        except (KeyError, TypeError, ValueError):
            continue
        dist = haversine_miles(lat, lon, rlat, rlon)
        if dist > radius_miles + 0.05:
            continue
        key = (_normalize_place_name(r.get("name")), round(rlat, 4), round(rlon, 4))
        if key in seen:
            continue
        seen.add(key)
        extra = r.get("extratags") or {}
        addr = r.get("address") or {}
        street = " ".join(x for x in [addr.get("house_number"), addr.get("road")] if x)
        city = (addr.get("city") or addr.get("town") or addr.get("village")
                or addr.get("municipality") or "")
        state = _state_code(addr.get("ISO3166-2-lvl4") or addr.get("state_code") or addr.get("state"))
        address = _short_address(street, city, state)
        out.append({
            "name": r.get("name") or address.split(",")[0], "brand": "",
            "lat": rlat, "lon": rlon,
            "address": address,
            "phone": extra.get("phone") or extra.get("contact:phone") or "",
            "website": extra.get("website") or extra.get("contact:website") or "",
            "cuisine": extra.get("cuisine", ""), "hours": extra.get("opening_hours", ""),
            "atype": r.get("type", ""),
            "distance": round(dist, 1),
        })
    out.sort(key=lambda x: x["distance"])
    return out

def _parse_overpass_elements(elements, clat, clon, radius_miles):
    """Turn raw Overpass elements into the standard result dicts, nearest first."""
    seen, results = set(), []
    for el in elements:
        tags = el.get("tags", {}) or {}
        name = tags.get("name")
        if not name:
            continue
        elat = el.get("lat") or (el.get("center") or {}).get("lat")
        elon = el.get("lon") or (el.get("center") or {}).get("lon")
        if elat is None or elon is None:
            continue
        key = (_normalize_place_name(name), round(float(elat), 4), round(float(elon), 4))
        if key in seen:
            continue
        seen.add(key)
        dist = haversine_miles(clat, clon, float(elat), float(elon))
        if dist > radius_miles + 0.05:
            continue
        street = " ".join(x for x in [tags.get("addr:housenumber"), tags.get("addr:street")] if x)
        address = _short_address(street, tags.get("addr:city"),
                                 _state_code(tags.get("addr:state")))
        results.append({
            "name": name, "brand": tags.get("brand", ""),
            "lat": float(elat), "lon": float(elon),
            "address": address,
            "phone": tags.get("phone") or tags.get("contact:phone") or "",
            "website": tags.get("website") or tags.get("contact:website") or "",
            "cuisine": tags.get("cuisine", ""),
            "hours": tags.get("opening_hours", ""),
            "atype": tags.get("tourism", ""),
            "distance": round(dist, 1),
        })
    results.sort(key=lambda r: r["distance"])
    return results


def _normalize_address(addr):
    """Canonical address for grouping: lowercase, directionals and street
    suffixes abbreviated, punctuation stripped, so '3050 Northwest Stucki
    Place' and '3050 NW Stucki Pl' group together. Returns '' when the
    address has no street number (city-only), so those never group."""
    s = (addr or "").strip().lower()
    if not re.match(r"^\d", s):
        return ""
    for full, abbr in (("northwest", "nw"), ("northeast", "ne"), ("southwest", "sw"),
                       ("southeast", "se"), ("avenue", "ave"), ("street", "st"),
                       ("road", "rd"), ("drive", "dr"), ("boulevard", "blvd"),
                       ("parkway", "pkwy"), ("court", "ct"), ("lane", "ln"),
                       ("place", "pl")):
        s = re.sub(r"\b" + full + r"\b", abbr, s)
    return re.sub(r"[^a-z0-9]", "", s)

def _info_score(r):
    """How much info a result card carries. The fuller card wins when one
    address holds the same place twice (name, address, phone, website,
    cuisine, hours, rating)."""
    score = 0
    for key in ("name", "address", "phone", "website", "cuisine", "hours"):
        if (r.get(key) or "").strip():
            score += 1
    if r.get("image") or r.get("logo"):
        score += 1
    if r.get("rating") is not None:
        score += 1
    if r.get("review_count"):
        score += 1
    return score

def _same_place(a, b):
    """Two results at one address are the same place when they share a
    normalized name, or share a phone and one name sits inside the other
    ('McMenamins' in 'McMenamins Cornelius Pass Roadhouse'). Distinct
    businesses that merely share an address (food carts, strip malls)
    have different names and different phones, so they stay separate."""
    if _normalize_place_name(a.get("name")) == _normalize_place_name(b.get("name")):
        return True
    pa = _phone_digits(a.get("phone"))
    pb = _phone_digits(b.get("phone"))
    if pa and pa == pb:
        na, nb = (a.get("name") or "").lower(), (b.get("name") or "").lower()
        return (len(na) >= 4 and na in nb) or (len(nb) >= 4 and nb in na)
    return False

def _phone_digits(phone):
    """Digits of a phone number, with a leading US country code dropped,
    so '+1-503-615-2300' and '(503) 615-2300' compare equal."""
    d = re.sub(r"\D", "", phone or "")
    if len(d) == 11 and d.startswith("1"):
        d = d[1:]
    return d

def _collapse_same_address(results):
    """One address, one card — but only for the same place. Groups results
    by normalized street address; within a group, entries that are the
    same place collapse to the most complete card. Distinct businesses
    sharing an address (food carts, strip malls) keep their own cards."""
    by_addr = {}
    out = []
    for r in results:
        addr = _normalize_address(r.get("address"))
        if not addr:
            out.append(r)
        else:
            by_addr.setdefault(addr, []).append(r)
    for group in by_addr.values():
        if len(group) == 1:
            out.append(group[0])
            continue
        clusters = []
        for r in group:
            placed = False
            for cl in clusters:
                if any(_same_place(r, other) for other in cl):
                    cl.append(r)
                    placed = True
                    break
            if not placed:
                clusters.append([r])
        for cl in clusters:
            # max keeps the first (highest-priority source) on a tie; the
            # winner still backfills what it lacks from the whole cluster.
            out.append(_fill_missing(max(cl, key=_info_score), cl))
    return out

def _name_tokens(name):
    """Core word list of a place name: the same spelling cleanup and
    generic-word stripping _normalize_place_name applies, but kept as
    separate words so the proximity pass can test overlap."""
    s = (name or "").lower()
    s = s.replace("’", "'").replace("‘", "'").replace("´", "'")
    s = re.sub(r"[^a-z0-9 ]", " ", s)
    words = [w for w in s.split() if w not in _GENERIC_NAME_WORDS]
    if not words:  # the whole name is generic words ("The Bistro") — keep it
        words = s.split()
    return words

def _core_names_match(name_a, name_b):
    """Same place under two name spellings, for the proximity pass: the
    normalized names are equal or one contains the other
    ('extendedstayamerica' inside 'extendedstayamericaportlandhillsboro'),
    one name's core words all sit inside the other's ('Courtyard
    Hillsboro' inside 'Courtyard by Marriott Portland Hillsboro').
    Partial overlap is NOT enough: 'Embassy Suites by Hilton' and
    'Homewood Suites by Hilton' share three words but are different
    hotels, so they never match."""
    na, nb = _normalize_place_name(name_a), _normalize_place_name(name_b)
    if not na or not nb:
        return False
    if na == nb:
        return True
    if len(na) >= 5 and len(nb) >= 5 and (na in nb or nb in na):
        return True
    ta, tb = set(_name_tokens(name_a)), set(_name_tokens(name_b))
    if not ta or not tb:
        return False
    small, big = (ta, tb) if len(ta) <= len(tb) else (tb, ta)
    return len(small) >= 2 and small <= big

def _street_number(addr):
    """Leading house number of an address string ('3050 NE Stucki Pl' ->
    '3050'), or '' when the address doesn't start with one."""
    m = re.match(r"\s*(\d+)", addr or "")
    return m.group(1) if m else ""

def _same_place_nearby(a, b):
    """Proximity-pass test: two cards are the same place when their pins
    are <= 0.15 mi apart AND their core names match. A shared phone
    number is NOT enough on its own: distinct businesses routinely share
    one number (a hotel switchboard feeding its in-house restaurants, a
    food hall), so the phone only ever corroborates a name match — the
    same standard _same_place uses. And when both addresses carry a
    street number and the numbers differ, the pair is vetoed outright:
    a bad pin can put two branches of one chain a few hundred feet
    apart on paper while their addresses prove them separate."""
    try:
        dist = haversine_miles(float(a["lat"]), float(a["lon"]),
                               float(b["lat"]), float(b["lon"]))
    except (KeyError, TypeError, ValueError):
        return False
    if dist > 0.15:
        return False
    na, nb = _street_number(a.get("address")), _street_number(b.get("address"))
    if na and nb and na != nb:
        return False
    return _core_names_match(a.get("name"), b.get("name"))

def _collapse_nearby_duplicates(results):
    """Second dedupe pass, run after _collapse_same_address: the same
    place listed by two sources whose records disagree on the address
    string (suffix spelled 'Avenue' by one and shortened to 'Pl' by the
    other, a directional flipped) with pins a few hundred feet apart, so
    neither the name+pin key nor the address grouping caught it — the
    two Courtyard Portland Hillsboro cards. Clusters such near matches
    and keeps the most complete card, exactly as the address collapse
    does."""
    clusters = []
    for r in results:
        for cl in clusters:
            if any(_same_place_nearby(r, other) for other in cl):
                cl.append(r)
                break
        else:
            clusters.append([r])
    # max keeps the first (highest-priority source) on a tie; the winner
    # still backfills what it lacks from the whole cluster.
    return [_fill_missing(max(cl, key=_info_score), cl) for cl in clusters]

def _fill_missing(winner, others):
    """Copy fields the winner lacks from duplicate records of the same
    place — a Yelp twin carries the photo and rating the Overpass winner
    lacks, and picking one card must not throw the others' data away."""
    for other in others:
        if other is winner:
            continue
        for k in ("image", "logo", "phone", "website", "hours", "cuisine", "address", "yelp_url", "price"):
            if not (winner.get(k) or "") and (other.get(k) or ""):
                winner[k] = other[k]
        if winner.get("rating") is None and other.get("rating") is not None:
            winner["rating"] = other["rating"]
        if not winner.get("review_count") and other.get("review_count"):
            winner["review_count"] = other["review_count"]
    return winner


def _merge_place_results(*sources):
    """Crosscheck merge: union of sources, deduped by name + location.

    Earlier sources win on a duplicate; later ones only add places the
    earlier ones missed — but a duplicate still backfills the fields the
    winner lacks (photo, rating, phone) via _fill_missing. Sorted nearest
    first. Priority is Overpass, then Nominatim, then Yelp, then Google
    Places.
    """
    merged = {}
    for src in sources:
        for r in (src or []):
            try:
                key = (_normalize_place_name(r.get("name")), round(float(r["lat"]), 4), round(float(r["lon"]), 4))
            except (KeyError, TypeError, ValueError):
                continue
            if key in merged:
                _fill_missing(merged[key], [r])
            else:
                merged[key] = r
    results = _collapse_same_address(list(merged.values()))
    results = _collapse_nearby_duplicates(results)
    return sorted(results, key=lambda x: x.get("distance", 999))


_YELP_MAX_PAGES = 20  # 20 x 50 = 1000 businesses, Yelp's own max; bounds API calls


def _yelp_page(key, params):
    """One Yelp Fusion business-search page; None on any failure.
    Request starts are spaced >=0.25s apart (see _YELP_LOCK): Yelp 429s
    bursts, so the split search's parallel pages must not all fire at
    once."""
    with _YELP_LOCK:
        wait = 0.25 - (time.time() - _YELP_LAST_CALL[0])
        if wait > 0:
            time.sleep(wait)
        _YELP_LAST_CALL[0] = time.time()
    try:
        req = urllib.request.Request(
            f"https://api.yelp.com/v3/businesses/search?{params}",
            headers={"Authorization": f"Bearer {key}", "User-Agent": USER_AGENT})
        with urllib.request.urlopen(req, timeout=10) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except Exception:
        return None


def _yelp_parse(data, lat, lon, radius_miles, kind):
    """Map one Yelp search page to standard result dicts, nearest first."""
    out = []
    for b in (data or {}).get("businesses", []) or []:
        try:
            coords = b.get("coordinates") or {}
            blat, blon = float(coords["latitude"]), float(coords["longitude"])
        except (KeyError, TypeError, ValueError):
            continue
        dist = haversine_miles(lat, lon, blat, blon)
        if dist > radius_miles + 0.05:
            continue
        if kind == "hotel":
            # Yelp pads thin hotel results with non-lodging businesses
            # (a golf club, a highway rest area). A real hotel's FIRST
            # Yelp category is "hotels"; anything else is not a hotel —
            # unless "hotels" appears later in its categories AND the
            # name itself carries a lodging/brand word (Hotel Chaco is
            # filed by Yelp as venues first, hotels second, and the
            # first-category rule alone dropped a real hotel).
            cats = b.get("categories") or []
            aliases = [c.get("alias") for c in cats]
            if not aliases or aliases[0] != "hotels":
                if "hotels" not in aliases or \
                        not _HOTEL_NAME_RE.search(b.get("name") or ""):
                    continue
        loc = b.get("location") or {}
        address = _short_address(loc.get("address1"), loc.get("city"),
                                 _state_code(loc.get("state")))
        out.append({
            "name": b.get("name") or address.split(",")[0], "brand": "",
            "lat": blat, "lon": blon,
            "address": address,
            "phone": b.get("display_phone") or b.get("phone") or "",
            # The API has no business-website field; the Yelp page is the link.
            "website": b.get("url") or "",
            # The business's Yelp page, kept in its own field: `website`
            # is not provenance-safe (other sources fill it with real
            # websites), and the Yelp attribution link must always point
            # at Yelp.
            "yelp_url": b.get("url") or "",
            "cuisine": ", ".join(c.get("title", "") for c in (b.get("categories") or []) if c.get("title")),
            "hours": "",
            "atype": kind,
            "distance": round(dist, 1),
            "rating": b.get("rating"), "review_count": b.get("review_count"),
            "image": b.get("image_url") or "",
            # Yelp's price tier ("$", "$$", ...). Only Yelp carries a
            # price; the other sources leave the key absent.
            "price": b.get("price") or "",
        })
    out.sort(key=lambda x: x["distance"])
    return out


def _yelp_subcentres(lat, lon, radius_miles):
    """Centres for the sub-area Yelp queries. Yelp drops places — even the
    nearest ones — when the search radius is wide (The Bistro, 0.03 mi
    away, comes back for a 2-mile radius but not for 3+), so a wide search
    is split into 2-mile circles: the centre plus rings of points around
    it, each queried at 2 miles. Returns [(lat, lon), ...]; just the
    centre when the radius is already 2 miles or less. Capped at 13
    centres so the number of Yelp calls stays bounded."""
    if radius_miles <= 2:
        return [(lat, lon)]
    centres = [(lat, lon)]
    lat_deg = 1.0 / 69.0
    lon_deg = 1.0 / (69.0 * max(0.2, math.cos(math.radians(lat))))
    d = 3.0
    ring = 0
    while d <= radius_miles - 2 and len(centres) < 13:
        off = 30.0 if (ring % 2) else 0.0
        for k in range(6):
            if len(centres) >= 13:
                break
            ang = math.radians(off + 60.0 * k)
            centres.append((lat + d * math.sin(ang) * lat_deg,
                            lon + d * math.cos(ang) * lon_deg))
        ring += 1
        d += 3.0
    return centres


def yelp_search(lat, lon, radius_miles, kind):
    """Independent third source: Yelp Fusion business search.

    Yelp keeps its own business database, so it can catch places missing
    from OpenStreetMap entirely. Returns standard result dicts, nearest
    first, or [] when the key is unset, the request fails, or the kind has
    no Yelp category (FBOs). Never raises — a dead Yelp must never break
    the OSM search. Yelp only lists businesses with reviews, so it can't
    catch a brand-new place with none; that's what Overpass is for.
    Key comes from the YELP_API_KEY env var (Render dashboard).
    A wide radius also drops places outright (even the nearest ones), so
    the search is split into 2-mile sub-area queries around the centre
    and rings around it; their results are merged and deduped below.
    The wide query is NOT paged and the centre sub-query takes only its
    nearest page: Yelp 429s bursts (live 2026-11-21, 17 of 21 parallel
    pages got 429 and the highest wide-query offsets got 400), so a
    search makes at most 15 Yelp calls (wide distance page 0 + wide
    best_match page 0 + centre page 0 + 6 ring sub-queries x 2 pages)
    and _yelp_page spaces them >=0.25s apart. The ring sub-queries take two pages because a far place can
    sit past the nearest 50 of its ring centre (live: MOD Tanasbourne
    is past 50 in its ring's page 0, Chick-fil-A past 60).
    """
    key = os.environ.get("YELP_API_KEY")
    # Restaurants on Yelp means the "restaurants" parent only — coffee
    # shops file under "coffee" (Coffee & Tea) and "cafes", so without
    # them a Starbucks never comes back from Yelp. Overpass covers cafes
    # when it answers, but Yelp must too for when it doesn't.
    cats = {"restaurant": "restaurants,coffee,cafes", "hotel": "hotels",
            "attraction": "arts,active,tours"}.get(kind)
    if not key or not cats:
        return []
    base = {"latitude": lat, "longitude": lon,
            "radius": min(int(radius_miles * 1609.34), 40000),
            "categories": cats, "limit": 50, "sort_by": "distance"}
    first = _yelp_page(key, urllib.parse.urlencode(dict(base, offset=0)))
    # Yelp's distance sort silently drops some near places from EVERY
    # page (live 2026-11-30: Taste Kitchen & Bar, 22 m from a downtown
    # Houston search point, is in no distance-sorted page out to offset
    # 190 but sits in page 0 of the same query with no sort_by —
    # best_match). So also take best_match page 0 and merge it;
    # _yelp_parse drops anything outside the radius and re-sorts by
    # true distance, so the extra page can only add in-range places
    # the distance sort missed. Either page may fail on its own; only
    # both failing means no Yelp results.
    best_base = dict(base)
    del best_base["sort_by"]
    best = _yelp_page(key, urllib.parse.urlencode(dict(best_base, offset=0)))
    if first is None and best is None:
        return []
    out = []
    for _page in (first, best):
        if _page:
            out.extend(_yelp_parse(_page, lat, lon, radius_miles, kind))
    futs = []
    if radius_miles > 2:
        # Sub-area queries, all in parallel with each other so the total
        # wait stays bounded by the single 8s wait below. Results are
        # parsed against the MAIN centre and radius so only places inside
        # the big circle come back. The centre takes its nearest page
        # only (the near places it recovers sit in the top few); each
        # ring takes two pages, because a far place can sit past the
        # nearest 50 of its ring centre.
        for idx, (clat, clon) in enumerate(_yelp_subcentres(lat, lon, radius_miles)):
            sub_base = {"latitude": clat, "longitude": clon,
                        "radius": int(2 * 1609.34),
                        "categories": cats, "limit": 50, "sort_by": "distance"}
            for off in ((0,) if idx == 0 else (0, 50)):
                futs.append(_YELP_POOL.submit(
                    _yelp_page, key,
                    urllib.parse.urlencode(dict(sub_base, offset=off))))
    if futs:
        done, _ = concurrent.futures.wait(futs, timeout=8)
        for f in done:
            try:
                page = f.result(timeout=0)
            except Exception:
                continue
            if page:
                out.extend(_yelp_parse(page, lat, lon, radius_miles, kind))
        for f in futs:
            f.cancel()
    # Dedupe: a place can come back from the wide query and a sub-query.
    seen = {}
    for r in out:
        try:
            k = (_normalize_place_name(r["name"]), round(float(r["lat"]), 4), round(float(r["lon"]), 4))
        except (KeyError, TypeError, ValueError):
            continue
        seen.setdefault(k, r)
    return sorted(seen.values(), key=lambda x: x["distance"])


_HOTEL_NAME_RE = re.compile(
    r"hotel|motel|\binn\b|suites?|resort|lodge|hostel|westin|marriott|hilton|"
    r"hyatt|sheraton|wyndham|baymont|wingate|doubletree|courtyard|"
    r"best western|la quinta|red roof|super 8|extended stay", re.IGNORECASE)


def google_places_search(lat, lon, radius_miles, kind):
    """Google Places (New) Nearby Search — a fourth source, merged last.

    Pro field mask only (name, address, location, types): rating, review
    count, phone and photo are Enterprise-priced fields, and Yelp already
    fills them in the merge when it has the same place. Returns standard
    result dicts, nearest first, or [] when the key is unset, the request
    fails, or the kind has no Places category (FBOs). Never raises — a
    dead Google must never break the search. Key comes from the
    GOOGLE_PLACES_API_KEY env var. One call per search (20 places max),
    ranked by distance.
    """
    key = os.environ.get("GOOGLE_PLACES_API_KEY")
    types = {"hotel": ["hotel", "motel", "hostel"],
             "restaurant": ["restaurant", "cafe", "fast_food_restaurant", "coffee_shop"],
             "attraction": ["tourist_attraction", "museum", "art_gallery", "zoo",
                            "aquarium", "amusement_park"]}.get(kind)
    if not key or not types:
        return []
    body = json.dumps({
        "includedTypes": types,
        "maxResultCount": 20,
        "rankPreference": "DISTANCE",
        "locationRestriction": {"circle": {
            "center": {"latitude": lat, "longitude": lon},
            "radius": min(radius_miles * 1609.34, 50000.0)}},
    }).encode("utf-8")
    try:
        req = urllib.request.Request(
            "https://places.googleapis.com/v1/places:searchNearby",
            data=body, method="POST",
            headers={"Content-Type": "application/json",
                     "X-Goog-Api-Key": key,
                     "X-Goog-FieldMask": "places.id,places.displayName,places.formattedAddress,places.location,places.types",
                     "User-Agent": USER_AGENT})
        with urllib.request.urlopen(req, timeout=8) as resp:
            data = json.loads(resp.read().decode("utf-8"))
    except Exception:
        return []
    out = []
    for p in (data or {}).get("places", []) or []:
        try:
            loc = p.get("location") or {}
            plat, plon = float(loc["latitude"]), float(loc["longitude"])
            name = (p.get("displayName") or {}).get("text") or ""
        except (KeyError, TypeError, ValueError):
            continue
        if not name:
            continue
        if kind == "hotel" and not _HOTEL_NAME_RE.search(name):
            # Google mistypes some non-hotels as hotels (a convention and
            # a private estate near DTW both claim primaryType "hotel").
            # A real hotel's name carries a lodging or brand word; the
            # mistyped places don't, and genuine hotels Google alone
            # finds still surface through the other sources' records.
            continue
        dist = haversine_miles(lat, lon, plat, plon)
        if dist > radius_miles + 0.05:
            continue
        address = p.get("formattedAddress") or ""
        if address.endswith(", USA"):
            address = address[:-5]
        out.append({
            "name": name, "brand": "",
            "lat": plat, "lon": plon,
            "address": address,
            "phone": "", "website": "", "cuisine": "", "hours": "",
            "atype": kind,
            "distance": round(dist, 1),
            "rating": None, "review_count": None,
            "image": "",
        })
    out.sort(key=lambda x: x["distance"])
    return out


def places_at_coords(lat, lon, radius_miles, kind, display=None, city_hint="", tail_timeout=30):
    """Real results around a coordinate pair, crosschecked across sources.

    Overpass, the Nominatim fallback and Yelp run in parallel and their
    results are MERGED (deduped by name + location, Overpass copy wins),
    so a place any source has shows up. Overpass is the complete source
    (every place in the radius); Nominatim is capped and importance-ranked
    but shares OSM's data; Yelp keeps its own database, so it can catch
    places missing from OSM entirely (FBOs have no Yelp category).
    The wait stays bounded: 6s for the first source to land, then a 3s
    grace for the others before returning what has landed. A slow source
    never blocks the results already in hand.
    tail_timeout bounds the wait for a slow source (FBOs use a short one —
    the Nominatim fallback can't find FBOs, so a long wait is pure delay).
    """
    if kind == "hotel":
        filt = 'tourism~"hotel|motel|guest_house|hostel"'
    elif kind == "restaurant":
        filt = 'amenity~"restaurant|cafe|fast_food"'
    elif kind == "fbo":
        filt = ('~"^name$"~"(FBO|Fixed Base|Jet Center|Flight Support|Million Air|'
                'Signature Flight|Atlantic Aviation|Sheltair|TAC Air|Jet Aviation)",i')
    else:
        filt = 'tourism~"attraction|museum|gallery|zoo|aquarium|theme_park|viewpoint|artwork"'
    centre = (lat, lon, display or f"{lat:.4f}, {lon:.4f}")

    def _overpass_results():
        try:
            return _parse_overpass_elements(overpass_query(lat, lon, radius_miles, filt), lat, lon, radius_miles)
        except Exception:
            return []

    search_t0 = time.time()
    over_fut = _SEARCH_POOL.submit(_overpass_results)
    nom_fut = _SEARCH_POOL.submit(nominatim_fallback, lat, lon, radius_miles, kind, city_hint)
    yelp_fut = _SEARCH_POOL.submit(yelp_search, lat, lon, radius_miles, kind)
    goog_fut = _SEARCH_POOL.submit(google_places_search, lat, lon, radius_miles, kind)
    futs = [over_fut, nom_fut, yelp_fut, goog_fut]

    def _collect(fut, timeout):
        try:
            return fut.result(timeout=timeout) or []
        except Exception:
            return []

    def _grace(fut):
        # Yelp is the only source with photos and ratings, but also the
        # slowest (9-11s at 10 miles: ~15 calls spaced so Yelp doesn't
        # throttle them). A grace counted from the first source landing
        # kept cutting it off (the first source lands fast, so Yelp lost
        # the race and no card got a photo). Yelp's deadline is absolute
        # instead — until ~10.5s from the search start (Bobby's middle
        # choice, 2026-12-10); the others get a flat 3s.
        if fut is yelp_fut:
            return max(4.0, 10.5 - (time.time() - search_t0))
        return 3

    try:
        concurrent.futures.wait(futs, timeout=6,
                                return_when=concurrent.futures.FIRST_COMPLETED)
        landed = [_collect(f, 0) for f in futs]
        if any(landed):
            # At least one source landed with results: give the others a
            # grace, then merge in priority order (Overpass, Nominatim,
            # Yelp) regardless of who finished first.
            results = [r if r else _collect(f, _grace(f)) for f, r in zip(futs, landed)]
            merged = _merge_place_results(*results)
            if merged:
                return centre, merged, None
            return centre, [], "Listing service is busy — try again in a moment."
        # Nothing usable landed in 6s (a source can finish instantly with
        # no results, e.g. Yelp with no key set): wait for the first usable
        # results, then give the other sources a short grace. When at least
        # one source has already finished (empty), cap the wait at 12s — a
        # hung source (e.g. Overpass mirrors down, ~30s to fail) must not
        # hold the search hostage once the others have answered.
        try:
            phase2_timeout = (min(12, tail_timeout)
                              if any(f.done() for f in futs) else tail_timeout)
            for fut in concurrent.futures.as_completed(futs, timeout=phase2_timeout):
                first = _collect(fut, 0)
                if first:
                    results = [first if f is fut else _collect(f, _grace(f)) for f in futs]
                    return centre, _merge_place_results(*results), None
            # Every source finished and none had results: genuinely empty,
            # not a service failure.
            return centre, [], None
        except concurrent.futures.TimeoutError:
            # Still waiting past the cap. If at least two sources already
            # finished empty, call it empty rather than busy.
            done_empty = sum(1 for f in futs if f.done() and not _collect(f, 0))
            if done_empty >= 2:
                return centre, [], None
            pass  # slow source; fall through to the busy message
        return centre, [], "Listing service is busy — try again in a moment."
    finally:
        for fut in futs:
            fut.cancel()


def places_at_checkin(checkin, radius_miles, kind, tail_timeout=30):
    """Real OpenStreetMap results around the check-in place. No device location."""
    centre = None
    # Fast path: the bundled airport dataset (~53k airports) resolves real
    # codes to coordinates instantly — no Nominatim round-trips.
    code = (checkin["airport_code"] or "").strip().upper()
    if code in AIRPORT_COORDS:
        alat, alon, acity, aname = AIRPORT_COORDS[code]
        centre = (alat, alon, f"{aname}, {acity}")
    else:
        for query in (f"{checkin['airport_code']} airport {checkin['city']}",
                      f"{checkin['airport_code']} {checkin['city']}",
                      checkin["city"]):
            centre = geocode_place(query)
            if centre:
                break
    if not centre:
        return None, None, "Could not resolve the check-in place. Check the airport code and city, then try again."
    lat, lon, display = centre
    return places_at_coords_display(lat, lon, radius_miles, kind, display=display, city_hint=checkin["city"],
                            tail_timeout=tail_timeout)


def _merge_fetch_display(primary, supplemental, radius_miles):
    """Merge a primary (display-radius) result set with a supplemental
    wide-fetch set, then cut the union back to the display radius.

    The primary list goes first so it wins every duplicate under the
    existing name + location dedupe (with the usual backfill of fields
    it lacks); the supplemental fetch can only ADD places inside the
    display radius that the primary search missed — never anything
    beyond it. Sorted nearest first, exactly like a single search.
    """
    merged = _merge_place_results(primary or [], supplemental or [])
    return sorted((r for r in merged if r.get("distance", 999) <= radius_miles + 0.05),
                  key=lambda x: x.get("distance", 999))


def places_at_coords_display(lat, lon, radius_miles, kind, display=None, city_hint="", tail_timeout=30):
    """A hotel/restaurant/attraction search as the member sees it.

    Bobby's fetch-25 / display-10 design (2026-12-21): the normal
    SEARCH_RADIUS search runs as the primary, and a supplemental fetch
    at FETCH_RADIUS (25 mi) runs CONCURRENTLY through the same
    pipeline — the wider net catches in-range places a source's own
    caps or ranking dropped from the 10-mile query. The merged set is
    cut back to the display radius before it is returned, so nothing
    beyond SEARCH_RADIUS is ever displayed or cached. Other kinds
    (FBO) and the plain pipeline are untouched.
    """
    if kind not in ("hotel", "restaurant", "attraction"):
        return places_at_coords(lat, lon, radius_miles, kind, display=display,
                                city_hint=city_hint, tail_timeout=tail_timeout)
    box = {}

    def _run(key, radius):
        try:
            box[key] = places_at_coords(lat, lon, radius, kind, display=display,
                                        city_hint=city_hint, tail_timeout=tail_timeout)
        except Exception:
            box[key] = (None, None, "search failed")

    primary_t = threading.Thread(target=_run, args=("primary", radius_miles), daemon=True)
    supp_t = threading.Thread(target=_run, args=("supp", FETCH_RADIUS), daemon=True)
    primary_t.start()
    supp_t.start()
    primary_t.join()
    centre, results, error = box.get("primary", (None, None, "search failed"))
    # The supplemental fetch is a bonus, never a blocker: give it a
    # short grace past the primary's finish, then go with what we have.
    supp_t.join(timeout=6)
    supp = box.get("supp")
    if supp and supp[1]:
        merged = _merge_fetch_display(results, supp[1], radius_miles)
        if merged:
            return centre, merged, None
    return centre, results, error


# ---------------------------------------------------------------- rendering
CSS = """
:root{
--bg:#071B2E;--header:#0D2538;--card:#16334D;--card-elev:#204663;--card-hover:#1B3A56;
--primary:#2196F3;--primary-hover:#42A5F5;--link:#60B9FF;
--gold:#D4AF71;--gold-dim:rgba(212,175,113,.16);
--success:#2DD4BF;--text:#F1F5F9;--text-2:#9FB8CC;--text-3:#7A95AD;
--border:#2C4A61;--border-soft:#23405A;
--danger:#F87171;--warning:#FBBF24;
--input-bg:#0D2538;--chip-bg:#0D2538;
--accent-soft:rgba(96,185,255,.10);--accent-mid:rgba(96,185,255,.18);
--shadow:0 18px 40px rgba(0,0,0,.35);
}
html.light{
--bg:#F4F7FB;--header:#FFFFFF;--card:#FFFFFF;--card-elev:#EAF2FA;--card-hover:#EFF5FC;
--primary:#0072C6;--primary-hover:#005E9E;--link:#0072C6;
--gold:#856126;--gold-dim:rgba(133,97,38,.10);
--success:#087F72;--text:#071B2E;--text-2:#526579;--text-3:#6B7F92;
--border:#D6E0EA;--border-soft:#E2EAF2;
--danger:#C62828;--warning:#92400E;
--input-bg:#FFFFFF;--chip-bg:#EEF3F8;
--accent-soft:rgba(0,114,198,.07);--accent-mid:rgba(0,114,198,.12);
--shadow:0 8px 24px rgba(7,27,46,.08);
}
:focus-visible{outline:3px solid var(--primary);outline-offset:2px}
.bf-backrow{margin:12px 0 2px}
.bf-backrow .bf-backbtn{display:inline-flex;align-items:center;gap:6px;min-height:36px;padding:7px 14px;border-radius:999px;border:1px solid var(--border);background:var(--card);color:var(--text);font-weight:600;font-size:14px;text-decoration:none}
.bf-backrow .bf-backbtn:hover{background:var(--card-hover)}
@media (max-width:1020px){.wrap:has(.lg-open) .bf-backrow{display:none}}
html{-webkit-text-size-adjust:100%;overflow-x:hidden;overflow-x:clip;background:var(--bg)}
html.light{background:#F4F7FB}
body{font-family:'Manrope',system-ui,-apple-system,Segoe UI,Roboto,sans-serif;margin:0;background:var(--bg);color:var(--text);overflow-x:hidden;overflow-x:clip;-webkit-tap-highlight-color:transparent}
h1,h2,h3{font-family:'Poppins','Manrope',system-ui,-apple-system,Segoe UI,Roboto,sans-serif}
img{max-width:100%;height:auto}
a{color:var(--link)}.wrap{max-width:760px;margin:0 auto;padding:16px}.wrap-wide{max-width:1080px}
header{display:flex;justify-content:space-between;align-items:center;gap:12px}
nav{display:flex;gap:8px;flex-wrap:wrap;margin:12px 0}
nav a,.btn{background:var(--card);color:var(--text);text-decoration:none;padding:10px 14px;border-radius:10px;border:1px solid var(--border);display:inline-block;min-height:44px;box-sizing:border-box}
nav a.active{background:var(--primary);color:#fff;border-color:transparent}
.minimap{height:180px;border-radius:10px;margin:10px 0;position:relative;z-index:0}
.resultsmap{height:260px;border-radius:10px;margin:10px 0;position:relative;z-index:0}
#locmap{position:relative;z-index:0}
.you-pin-wrap{background:none;border:none}
.you-pin-shape{position:relative;width:24px;height:24px;background:var(--link);border:2px solid #fff;border-radius:50% 50% 50% 0;transform:rotate(-45deg);box-shadow:0 2px 8px rgba(0,0,0,.45)}
.you-pin-shape:after{content:"";position:absolute;left:6px;top:6px;width:8px;height:8px;background:#fff;border-radius:50%}
.friend-pin-wrap{background:none;border:none}
.friend-pin2{position:relative;width:40px;height:40px}
.friend-pin-face{position:absolute;inset:0;border-radius:50%;overflow:hidden;border:2px solid #fff;box-shadow:0 2px 8px rgba(0,0,0,.5);background:var(--card);box-sizing:border-box}
.friend-pin-face img{width:100%;height:100%;object-fit:cover;display:block;position:relative;z-index:1}
.friend-pin-initial{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;color:var(--text);font-weight:700;font-size:17px}
.friend-pin-count{position:absolute;top:-3px;right:-3px;z-index:2;min-width:17px;height:17px;padding:0 4px;border-radius:999px;background:var(--primary);color:#fff;border:1.5px solid #fff;font-size:10.5px;font-weight:700;display:flex;align-items:center;justify-content:center;box-sizing:border-box;box-shadow:0 1px 4px rgba(0,0,0,.4)}
.friend-pin-label{position:absolute;top:43px;left:50%;transform:translateX(-50%);max-width:88px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;background:rgba(7,27,46,.85);color:#fff;font-size:10.5px;font-weight:600;line-height:1.3;padding:1px 6px;border-radius:999px;pointer-events:none;box-shadow:0 1px 4px rgba(0,0,0,.4)}
.gm-style-iw,.leaflet-popup-content{color:#071B2E}
.topbar{position:sticky;top:0;z-index:40;display:flex;flex-wrap:wrap;align-items:center;gap:14px;padding:calc(10px + env(safe-area-inset-top)) 4px 10px;background:var(--header);border-bottom:1px solid var(--border)}
.brand-logo{display:inline-flex;align-items:center;flex:0 0 auto;flex-direction:column;text-decoration:none}
.brand-tag{font-family:'Poppins','Manrope',system-ui,sans-serif;font-style:italic;font-weight:400;font-size:8px;color:var(--text);white-space:nowrap;margin-top:0;line-height:1.1;text-decoration:none}
html.light .brand-tag{color:#0072C6}
.brand-logo img{height:40px;width:auto;display:block}
.topbar-right{margin-left:auto;display:flex;align-items:center;gap:6px}
.menu-btn{width:auto;background:var(--primary);color:#fff;border:none;font-weight:700;font-size:13px;border-radius:999px;padding:7px 12px;cursor:pointer;min-height:36px;font-family:inherit;white-space:nowrap;flex:0 0 auto}
.menu-panel{flex:1 1 100%;background:var(--card);border:1px solid var(--border);border-radius:18px;padding:14px;margin:2px 0 4px;box-shadow:0 18px 40px rgba(0,0,0,.35)}
.menu-grid{display:grid;grid-template-columns:repeat(3,1fr);gap:9px}
.menu-tile{position:relative;background:var(--accent-soft);border:1px solid var(--border);border-radius:14px;padding:12px 4px;text-align:center;text-decoration:none;color:var(--text);font-weight:700;font-size:12.5px;display:block;box-sizing:border-box}
.menu-tile .mi{font-size:21px;display:block;margin-bottom:3px}
.menu-tile.on{background:var(--primary);color:#fff;border-color:transparent}
.menu-badge{position:absolute;top:6px;right:8px;min-width:17px;height:17px;line-height:17px;border-radius:999px;background:var(--danger);color:#fff;font-size:10.5px;font-weight:700;padding:0 4px;box-sizing:border-box}
.menu-foot{text-align:center;color:var(--text-3);font-size:11.5px;margin-top:11px}
.menu-foot a{color:var(--text-3)}
html.light .menu-panel{background:#fff;border-color:#D6E0EA}
html.light .menu-tile{background:#EEF3F8;border-color:#D6E0EA;color:#071B2E}
html.light .menu-tile.on{background:var(--primary);color:#fff}
.icon-btn{background:none;border:none;font-size:18px;cursor:pointer;padding:8px;line-height:1;color:var(--text);min-height:44px;min-width:44px;box-sizing:border-box}
.topbar-div{width:1px;height:28px;background:var(--border);margin:0 4px}
.avatar-link{display:inline-flex;align-items:center;flex:0 0 auto;border-radius:50%;line-height:0}
.avatar-link img{width:40px;height:40px;box-sizing:border-box;border-radius:50%;object-fit:cover;object-position:center;display:block;border:2px solid var(--primary)}
.avatar-link .avatar-initial{display:inline-flex;align-items:center;justify-content:center;width:40px;height:40px;box-sizing:border-box;border-radius:50%;background:var(--accent-mid);color:var(--link);font-weight:700;font-size:18px;border:2px solid var(--primary)}
.logout_link{color:var(--text-3);text-decoration:none;font-size:13px;border:1px solid var(--border);border-radius:999px;padding:8px 14px;min-height:44px;display:inline-flex;align-items:center;box-sizing:border-box}
.topbar-logout{flex:0 0 auto;white-space:nowrap;margin-left:2px}
.msgdot{display:inline-block;min-width:16px;height:16px;line-height:16px;border-radius:999px;background:var(--danger);color:#fff;font-size:10px;font-weight:700;padding:0 4px;margin-left:2px;vertical-align:middle}
.card{background:var(--card);border:1px solid var(--border);border-radius:20px;padding:16px;margin:12px 0;box-shadow:0 18px 40px rgba(0,0,0,.35);min-width:0;overflow-wrap:break-word}
/* Public info pages (How it works / Privacy / Terms): approved copy in
   native cards; numbered steps mirror the preview's circles. */
.info-card h2{color:var(--link);font-size:18px;margin:0 0 10px}
.info-card p{margin:0 0 10px}.info-card p:last-child{margin-bottom:0}
.info-card ul{margin:0;padding-left:20px}.info-card li{margin-bottom:8px}.info-card li:last-child{margin-bottom:0}
.effective{color:var(--text-2);font-size:14px;margin:2px 0 4px}
.btn-name{font-weight:700;color:#fff}
.green-note{color:var(--success);font-weight:600}
ol.isteps{list-style:none;margin:0;padding:0;counter-reset:istep}
ol.isteps li{counter-increment:istep;position:relative;padding-left:50px;margin-bottom:16px}
ol.isteps li:last-child{margin-bottom:0}
ol.isteps li::before{content:counter(istep);position:absolute;left:0;top:0;width:34px;height:34px;border-radius:50%;background:var(--primary);color:#fff;font-weight:700;display:flex;align-items:center;justify-content:center}
.istep-title{display:block;font-weight:700;color:#fff;margin-bottom:2px}
.home-grid>*,.home-stack>*,.reviews-grid>*{min-width:0}
input,select,textarea{width:100%;padding:10px;margin:6px 0 12px;border-radius:8px;border:1px solid var(--border);background:var(--input-bg);color:var(--text);box-sizing:border-box;font-size:16px}
input[type="checkbox"],input[type="radio"]{width:auto;min-height:24px;min-width:24px}
.pw_wrap{position:relative}
.pw_wrap input{padding-right:64px}
.pw_toggle{position:absolute;right:6px;top:50%;transform:translateY(-50%);width:auto;background:none;border:0;color:var(--link);font-weight:600;font-size:13px;cursor:pointer;padding:6px 8px;margin:0;min-height:0}
html.light .pw_toggle{color:#0072C6}
button,.btn-primary{background:var(--primary);color:#fff;border:0;padding:12px 16px;border-radius:10px;font-size:16px;font-weight:700;cursor:pointer;width:100%;box-sizing:border-box;touch-action:manipulation;min-height:44px}
form[style*="inline"] button{min-height:36px}
label{font-weight:600}.muted{color:var(--text-2)}.stars{color:var(--gold);letter-spacing:2px}
.tag{display:inline-block;background:var(--accent-mid);border:1px solid var(--border);border-radius:999px;padding:2px 10px;margin:2px;font-size:13px;color:var(--link)}
.thumbs{display:flex;gap:8px;flex-wrap:wrap;margin:10px 0}
.thumbs img{width:96px;height:96px;object-fit:cover;border-radius:8px;border:1px solid var(--border)}
.flash{background:rgba(45,212,191,.10);border:1px solid var(--success);padding:10px;border-radius:10px;margin:12px 0}
.error{background:rgba(248,113,113,.10);border:1px solid var(--danger);padding:10px;border-radius:10px;margin:12px 0}
@media(max-width:600px){h1{font-size:22px}.wrap{padding:12px}.card{padding:14px}.minimap{height:160px}.resultsmap{height:220px}}
.dist-badge{display:inline-block;background:var(--link);color:var(--bg);font-weight:700;font-size:13px;border-radius:999px;padding:2px 10px;margin-left:6px;white-space:nowrap}
.rc-top{display:flex;gap:12px}
.rc-photo{flex:0 0 96px;width:96px;height:96px;object-fit:cover;border-radius:10px;border:1px solid var(--border)}
.rc-body{flex:1;min-width:0}
.rc-stars{color:var(--gold);letter-spacing:1px;font-size:14px;margin:2px 0}
.rc-stars .rc-count{color:var(--text-2);letter-spacing:0}
.dist-badge-big{font-size:16px;padding:6px 14px}
.rc-num{display:inline-flex;align-items:center;justify-content:center;width:26px;height:26px;border-radius:50%;background:var(--primary);color:#fff;font-weight:800;font-size:14px;margin-right:6px;vertical-align:middle;flex:0 0 auto}
.rc-photo-ph{display:flex;align-items:center;justify-content:center;background:var(--accent-mid);color:var(--link);font-weight:800;font-size:34px}
.rc-crew{color:var(--link);font-size:14px;font-weight:700;margin:4px 0}
.rc-crew .rc-count{color:var(--text-2);font-weight:400}
.rc-quote{color:var(--text);font-style:italic;font-size:14px;margin:6px 0;border-left:3px solid var(--primary);padding-left:10px}
.rc-quote-by{font-style:normal;color:var(--text-2)}
.rc-contact{color:var(--text-2);font-size:14px;margin:4px 0}
.rc-contact a{color:var(--text-2)}
.rc-actions{margin-top:10px}
.rc-actions .rc-links{margin:8px 0 0}
/* Search-result card ported from the search-results-redesign rendition:
   full-bleed hero photo with the distance badge on it, then a body column
   (numbered name, public rating, boxed crew score, meta, tags, quote) and
   one action row (attach CTA + Call/Directions icon buttons). Scoped to
   .xcard so the legacy FBO renderer (.rc-*) is untouched. */
.xcard{padding:0;overflow:hidden;border-radius:18px;background:var(--card);border:1px solid var(--border);display:flex;flex-direction:column}
.xc-hero{position:relative;flex:0 0 auto}
.xc-photo{width:100%;height:158px;object-fit:cover;display:block;border:0;border-radius:0}
.xc-photo-ph{display:flex;align-items:center;justify-content:center;background:linear-gradient(135deg,var(--header) 0%,var(--primary) 130%);color:rgba(255,255,255,.92);font-weight:800;font-size:64px}
.xc-hero:after{content:"";position:absolute;inset:0;background:linear-gradient(180deg,rgba(7,27,46,0) 42%,rgba(7,27,46,.5) 100%);pointer-events:none}
.xc-dist{position:absolute;left:12px;bottom:12px;z-index:1;background:#fff;color:#071B2E;border-radius:12px;padding:6px 11px;display:flex;flex-direction:column;line-height:1.05;box-shadow:0 4px 14px rgba(0,0,0,.35)}
.xc-dist-num{font-size:19px;font-weight:800}
.xc-dist-mi{font-size:12px;font-weight:700}
.xc-dist-sub{font-size:10.5px;font-weight:700;letter-spacing:.09em;color:#526579}
.xc-body{padding:15px 16px 16px;display:flex;flex-direction:column;gap:9px;min-width:0}
.xc-name{font-size:19px;font-weight:800;line-height:1.25}
.xc-name a{color:var(--text);text-decoration:none}
.xc-num{color:var(--link)}
.xc-stars{color:var(--gold);font-size:15px;font-weight:700}
.xc-stars .xc-pub{color:var(--text-2);font-weight:400}
.xc-stars.xc-yelp{display:flex;align-items:center;gap:9px;flex-wrap:wrap}
.xc-yelp-rate{display:inline-flex;align-items:center;text-decoration:none}
.xc-yelp-stars{display:block;width:108px;height:20px}
.xc-yelp-logo{display:inline-flex;align-items:center;line-height:0}
.xc-yelp-logo img{height:16px;width:auto}
.yelp-logo-light{display:none!important}
.xc-crew{display:flex;align-items:center;gap:9px;background:var(--accent-soft);border:1px solid var(--border);border-radius:10px;padding:8px 11px;font-weight:700;font-size:15px;color:var(--text)}
.xc-crew-badge{background:var(--primary);color:#fff;font-weight:800;border-radius:8px;padding:3px 9px;font-size:15px}
.xc-crew-n{color:var(--text-2);font-weight:400}
.xc-meta{color:var(--text-2);font-size:14px}
.xc-meta a{color:var(--text-2)}
.xc-tags{margin:-2px}
.xc-tags .tag{margin:2px}
.tag-more{background:transparent;border:1px dashed var(--border);color:var(--link)}
.xc-quote{color:var(--text);font-style:italic;font-size:14px;border-left:3px solid var(--primary);padding-left:10px}
.xc-quote-by{font-style:normal;color:var(--text-2)}
.xc-actions{display:flex;gap:9px;align-items:stretch}
.xc-actions form{flex:1;margin:0!important}
.xc-actions form button{height:48px;min-height:48px;border-radius:12px}
.xc-icon{flex:0 0 48px;width:48px;height:48px;display:flex;align-items:center;justify-content:center;border-radius:12px;background:var(--accent-soft);border:1px solid var(--border);color:var(--link);box-sizing:border-box}
.xc-icon svg{width:22px;height:22px;fill:currentColor}
.xc-addrev{display:block;text-align:center;padding:9px;border:1px solid var(--border);border-radius:10px;color:var(--link);font-weight:600;font-size:14px;text-decoration:none}
/* Business Discovery rows (approved rendition): Yelp-style listing row —
   square thumbnail left, then name / gold stars / crew / meta / quote and
   labeled action buttons. Scoped to .xrow; the wide-banner .xcard hero is
   gone from search results. */
.xrow{padding:14px 16px 16px}
.xr-top{display:flex;gap:12px}
.xr-side{flex:0 0 96px;width:96px}
.xr-photo{width:96px;height:96px;object-fit:cover;border-radius:12px;border:1px solid var(--border);display:block}
.xr-photo-ph{width:96px;height:96px;display:flex;align-items:center;justify-content:center;background:linear-gradient(135deg,var(--header) 0%,var(--primary) 130%);color:rgba(255,255,255,.92);font-weight:800;font-size:34px;border-radius:12px}
.xr-logo{width:96px;height:96px;object-fit:contain;background:#fff;border-radius:12px;border:1px solid var(--border);display:block;padding:6px;box-sizing:border-box}
.xc-dist.xr-dist-inline{position:static;margin-top:8px;box-shadow:none;border:1px solid var(--border);align-items:flex-start}
.xr-main{flex:1;min-width:0;display:flex;flex-direction:column;gap:7px}
.xr-namerow{display:flex;align-items:flex-start;gap:8px}
.xr-namerow .xc-name{flex:1;min-width:0}
.fav-btn{flex:0 0 auto;width:40px;height:40px;min-height:40px;display:flex;align-items:center;justify-content:center;background:transparent;border:1px solid var(--border);border-radius:10px;cursor:pointer;color:var(--text-2);padding:0}
.fav-btn svg{width:20px;height:20px;fill:none;stroke:currentColor;stroke-width:2;stroke-linejoin:round}
.fav-btn.on{color:var(--gold);border-color:var(--gold)}
.fav-btn.on svg{fill:var(--gold);stroke:var(--gold)}
.xr-rate{display:flex;align-items:center;gap:8px;flex-wrap:wrap;font-size:15px;color:var(--text)}
.xr-rate-num{font-weight:800}
.xr-stars{position:relative;display:inline-block;font-size:16px;line-height:1;letter-spacing:2px;color:#8CA3B8}
.xr-stars-fill{position:absolute;left:0;top:0;color:#F5B942;overflow:hidden;white-space:nowrap}
.xr-cats{margin:-2px}
.xr-cats .tag{margin:2px}
.xr-price{font-weight:800;color:var(--text)}
.xr-more-btn{background:none;border:0;color:var(--link);font-weight:700;cursor:pointer;padding:0 0 0 6px;font-size:14px;width:auto;min-height:0}
.xr-details{border-top:1px dashed var(--border);padding-top:9px;color:var(--text-2);font-size:14px;line-height:1.5}
.xr-details a{color:var(--link)}
.xr-btnrow{display:flex;gap:9px;flex-wrap:wrap}
.xr-btn{display:inline-flex;align-items:center;justify-content:center;width:auto;min-height:44px;padding:9px 16px;border:1px solid var(--border);border-radius:10px;color:var(--link);font-weight:700;font-size:14px;text-decoration:none;background:var(--accent-soft);cursor:pointer;box-sizing:border-box}
.rs-tools{margin:12px 0 2px;display:flex;flex-direction:column;gap:7px}
.rs-row{display:flex;align-items:center;gap:4px;flex-wrap:wrap}
.rs-lab{font-size:12px;font-weight:800;letter-spacing:.06em;color:var(--text-2);text-transform:uppercase;margin-right:3px}
.rs-tools .tag{width:auto;cursor:pointer;min-height:38px;padding:6px 13px;font-size:13.5px}
.rs-tools .tag.on{background:#0072C6;color:#fff;border-color:#0072C6}
.num-pin-wrap{background:none;border:none}
.num-pin{display:flex;align-items:center;justify-content:center;width:28px;height:28px;border-radius:50%;background:var(--primary);color:#fff;font-weight:800;font-size:14px;border:2px solid #fff;box-shadow:0 2px 8px rgba(0,0,0,.45)}
.search-empty{border:1px dashed var(--border);border-radius:12px;padding:18px 14px;text-align:center;margin:12px 0 4px}
.search-empty p{margin:4px 0}
input:disabled{opacity:.55}
/* Mini-card system ported from the search-results-redesign rendition
   ("the same system, everywhere else"): Friends, Messages, Check-in and
   FBOs share one card shell, one white search-box style, and one row
   style. Values copied from the rendition (.mini / .fake-search /
   .person-row / .airport-result / .fbo-row). */
.mini{background:var(--card);border:1px solid var(--border);border-radius:18px;padding:18px}
.mini-search{display:flex;align-items:center;background:#fff;border:1px solid var(--border);border-radius:12px;min-height:46px;margin:6px 0 12px}
.mini-search input{flex:1;min-width:0;background:transparent;border:0;color:var(--bg);margin:0;padding:12px 14px;font-size:16px}
.mini-search input::placeholder{color:var(--text-3)}
.mini-count{color:#64748b;font-size:13px;font-weight:700;padding:0 12px 0 4px;white-space:nowrap}
.person-list{list-style:none;margin:0;padding:0}
.person-row{display:flex;align-items:center;gap:12px;padding:10px 0;border-top:1px solid var(--border-soft);min-width:0}
.person-row:first-child{border-top:0}
.p-ava{flex:0 0 auto;line-height:0}
.p-main{flex:1;min-width:0}
.p-name{font-size:15px;font-weight:800;line-height:1.3}
.p-name a{color:var(--text);text-decoration:none}
.p-meta{color:var(--text-2);font-size:12.5px;line-height:1.45;overflow-wrap:break-word}
.p-act{display:flex;gap:8px;align-items:center;margin:0;flex:0 0 auto}
.p-btn{display:inline-flex;align-items:center;justify-content:center;background:var(--primary);color:#fff;border:0;border-radius:12px;padding:10px 18px;min-height:42px;font-size:15px;font-weight:700;cursor:pointer;width:auto;box-sizing:border-box;text-decoration:none}
.p-btn-ghost{background:transparent;border:1px solid var(--border);color:var(--text-2)}
.p-btn-danger{background:transparent;border:1px solid rgba(248,113,113,.55);color:var(--danger)}
.p-empty{padding:10px 0}
.code-search input{background:#fff;color:#071B2E;font-weight:800;letter-spacing:.14em;text-transform:uppercase;font-size:20px;border:1px solid var(--border);border-radius:12px;min-height:52px}
.airport-result{border:1px solid rgba(45,212,191,.45);background:rgba(45,212,191,.08);border-radius:14px;padding:14px 16px;margin:4px 0 12px}
.ar-top{display:flex;align-items:center;justify-content:space-between;gap:10px;flex-wrap:wrap}
.ar-code{font-size:24px;font-weight:800;letter-spacing:.1em}
.ar-name{font-weight:700;margin-top:2px}
.ar-meta{color:var(--text-2);font-size:13px;margin-top:2px}
.check-badge{display:inline-flex;align-items:center;background:rgba(45,212,191,.16);border:1px solid rgba(45,212,191,.5);color:var(--success);border-radius:999px;padding:4px 12px;font-size:12.5px;font-weight:700;white-space:nowrap}
.ap-chip{display:block;width:100%;text-align:left;margin:4px 0;padding:10px 12px;border:1px solid var(--border);border-radius:12px;background:var(--accent-soft);color:var(--text);font-size:15px;font-weight:400;cursor:pointer;box-sizing:border-box;min-height:44px}
.ap-chip strong{color:var(--link)}
.dest-wrap{position:relative}
.dest-suggest{position:absolute;left:0;right:0;top:100%;z-index:30;background:var(--card);border:1px solid var(--border);border-radius:12px;box-shadow:var(--shadow);padding:6px;max-height:320px;overflow:auto}
.dest-suggest .ap-chip{margin:2px 0}
.dest-detail{color:var(--text-2);font-size:13px}
.mode-toggle{display:flex;margin:0 0 12px;border:1px solid var(--border);border-radius:999px;overflow:hidden;background:var(--chip-bg)}
.mode-btn{flex:1 1 0;width:auto;background:transparent;border:0;color:var(--text);font-weight:700;padding:10px 4px;min-height:44px;cursor:pointer;font-size:15px}
.mode-btn.on{background:var(--primary);color:#fff}
.mode-panel{margin:0 0 4px}
.dest-radii{display:flex;gap:8px;flex-wrap:wrap;margin:4px 0 10px}
.dest-radii label{flex:1;min-width:64px;text-align:center;padding:10px 4px;border:1px solid var(--border);border-radius:999px;background:var(--chip-bg);color:var(--text);font-weight:700;cursor:pointer;box-sizing:border-box}
.dest-radii label.on{background:var(--primary);color:#fff;border-color:transparent}
.dest-radii input{position:absolute;opacity:0;width:1px;height:1px;min-width:0;min-height:0;margin:0;padding:0;border:0}
.fbo-row{display:flex;align-items:flex-start;gap:12px;padding:12px 0;border-top:1px solid var(--border-soft)}
.fbo-row:first-child{border-top:0}
.fbo-main{flex:1;min-width:0}
.fbo-name{font-size:15px;font-weight:800;line-height:1.3}
.fbo-name a{color:var(--text);text-decoration:none}
.fbo-logo{height:22px;max-width:110px;object-fit:contain;vertical-align:middle;margin-left:8px;background:rgba(255,255,255,.92);border-radius:4px;padding:2px 4px}
.fbo-meta{color:var(--text-2);font-size:12.5px;line-height:1.45;margin-top:2px;overflow-wrap:break-word}
.fbo-meta a{color:var(--text-2)}
.fbo-tags{margin-top:6px}
.fbo-addrev{margin-top:6px;font-size:13px}
.phone-link{flex:0 0 auto;color:var(--link);font-weight:700;font-size:14px;text-decoration:none;white-space:nowrap;padding-top:2px}
@media(max-width:560px){.person-row{flex-wrap:wrap;row-gap:8px}.p-main{flex:1 1 150px}.p-act{margin-left:auto}}
/* Message chat, ported from the message-chat-redesign rendition:
   two-pane shell (372px inbox + thread) above 820px, one column at or
   below it; sender-run bubble grouping with one meta line per run. */
.mc-shell{display:grid;grid-template-columns:372px 1fr;background:var(--card);border:1px solid var(--border);border-radius:26px;overflow:hidden;height:min(780px,calc(100dvh - 132px));min-height:520px;margin:12px 0 16px;box-shadow:0 24px 60px rgba(0,10,30,.45)}
.mc-inbox{border-right:1px solid var(--border-soft);display:flex;flex-direction:column;min-height:0;min-width:0}
.mc-inbox-head{padding:16px 16px 10px}
.mc-title-row{display:flex;align-items:center;justify-content:space-between;gap:10px}
.mc-title-row h2{margin:0;display:flex;align-items:center;gap:8px}
.mc-pill{background:var(--danger);color:#fff;font-size:12px;font-weight:800;min-width:24px;height:24px;border-radius:999px;padding:0 7px;display:inline-flex;align-items:center;justify-content:center}
.mc-new{display:inline-flex;align-items:center;gap:6px;background:var(--primary);color:#fff;border-radius:999px;padding:0 16px;min-height:38px;font-size:14px;font-weight:700;text-decoration:none}
.mc-new svg{width:15px;height:15px;fill:#fff}
.mc-search{display:flex;align-items:center;gap:8px;background:var(--accent-soft);border:1px solid var(--border);border-radius:13px;min-height:44px;padding:0 6px 0 12px;margin-top:12px}
.mc-search svg{width:18px;height:18px;fill:var(--text-2);flex:0 0 auto}
.mc-search input{flex:1;min-width:0;width:100%;background:transparent;border:0;color:var(--text);margin:0;padding:10px 0;font-size:16px}
.mc-search input::placeholder{color:var(--text-3)}
.mc-clear{flex:0 0 auto;width:32px;height:32px;border-radius:50%;border:0;background:var(--accent-mid);color:var(--text);font-size:14px;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;padding:0}
.mc-search-meta{font-size:12.5px;font-weight:700;color:var(--text-2);min-height:16px;margin:8px 2px 0}
.mc-search-meta b{color:var(--link)}
.mc-list{flex:1;overflow-y:auto;padding:4px 8px 12px;min-height:0}
.mc-conv{display:flex;gap:12px;align-items:flex-start;padding:11px 10px;border-radius:16px;text-decoration:none;color:var(--text);position:relative;min-width:0}
.mc-conv:hover{background:var(--accent-soft)}
.mc-conv.active{background:var(--accent-soft)}
.mc-conv.active::before{content:"";position:absolute;left:0;top:14px;bottom:14px;width:3.5px;border-radius:99px;background:var(--link)}
.mc-ava{position:relative;flex:0 0 auto;line-height:0}
.mc-ava img,.mc-ava>span,.mc-tava img,.mc-tava>span{margin-right:0!important}
.mc-dot{position:absolute;right:0;bottom:0;width:14px;height:14px;border-radius:50%;background:var(--success);border:2.5px solid var(--card);box-sizing:border-box}
.mc-main{flex:1;min-width:0;display:block}
.mc-top{display:flex;align-items:baseline;gap:8px}
.mc-name{font-size:15.5px;font-weight:800;color:var(--text);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.mc-time{margin-left:auto;font-size:12px;font-weight:700;color:var(--text-2);white-space:nowrap}
.mc-time.unread{color:var(--link)}
.mc-sub{display:block;font-size:12.5px;font-weight:700;color:var(--text-2);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;margin-top:1px}
.mc-loc{color:var(--success)}
.mc-loc-away{color:var(--text-2)}
.mc-sniprow{display:flex;align-items:center;gap:8px;margin-top:2px}
.mc-snip{flex:1;min-width:0;font-size:13.5px;font-weight:600;color:var(--text-2);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.mc-snip.unread{color:var(--text);font-weight:800}
.mc-badge{background:var(--danger);color:#fff;font-size:11.5px;font-weight:800;min-width:21px;height:21px;border-radius:999px;padding:0 6px;display:inline-flex;align-items:center;justify-content:center;flex:0 0 auto}
.mc-nomatch{padding:18px 10px}
.mc-nomatch-t{font-size:15px;font-weight:800;margin:0 0 4px}
.mc-kebab{flex:0 0 auto;width:34px;height:34px;margin:-3px -4px 0 0;border-radius:50%;display:inline-flex;align-items:center;justify-content:center;font-size:20px;font-weight:800;line-height:1;color:var(--text-2);cursor:pointer;user-select:none;-webkit-user-select:none}
.mc-kebab:hover,.mc-kebab.open{background:var(--accent-mid);color:var(--text)}
.mc-menu{position:fixed;z-index:1200;width:210px;background:var(--card);border:1px solid var(--border);border-radius:14px;padding:6px;box-shadow:0 10px 24px rgba(0,0,0,.45);box-sizing:border-box}
.mc-menu[hidden]{display:none}
.mc-menu-item{display:block;width:100%;box-sizing:border-box;text-align:left;padding:9px 11px;font-size:14px;font-weight:700;color:var(--text);text-decoration:none;background:none;border:0;border-radius:9px;cursor:pointer;font-family:inherit}
.mc-menu-item:hover{background:var(--accent-soft)}
.mc-menu-danger{color:var(--danger)}
.mc-dialog-back{position:fixed;inset:0;z-index:1300;background:rgba(2,12,24,.66);display:flex;align-items:center;justify-content:center;padding:18px;box-sizing:border-box}
.mc-dialog-back[hidden]{display:none}
.mc-dialog{background:var(--card);border:1px solid var(--border);border-radius:16px;padding:20px 18px;max-width:400px;width:100%;text-align:center;box-shadow:0 24px 60px rgba(0,10,30,.5);box-sizing:border-box}
.mc-dialog-title{font-size:17px;font-weight:700;color:var(--text);margin-bottom:8px}
.mc-dialog-body{font-size:13.5px;color:var(--text-2);line-height:1.55;margin:0 0 8px}
.mc-dialog-btns{display:flex;gap:9px;margin-top:14px}
.mc-dialog-cancel{flex:1;background:var(--accent-soft);border:1px solid var(--border);color:var(--text);font-weight:800;font-size:14px;border-radius:11px;padding:11px;cursor:pointer;font-family:inherit}
.mc-dialog-delete{flex:1;background:var(--danger);border:1px solid var(--danger);color:#071B2E;font-weight:800;font-size:14px;border-radius:11px;padding:11px;cursor:pointer;font-family:inherit}
.mc-thread{display:flex;flex-direction:column;min-height:0;min-width:0}
.mc-thread-head{display:flex;gap:12px;align-items:center;padding:13px 18px;border-bottom:1px solid var(--border-soft)}
.mc-members{flex:0 0 auto;text-decoration:none;font-size:13px;font-weight:800;color:var(--link);border:1px solid var(--primary);border-radius:999px;padding:7px 14px}
.mc-back{display:none;width:38px;height:38px;border-radius:50%;background:var(--accent-soft);align-items:center;justify-content:center;flex:0 0 auto;text-decoration:none}
.mc-back svg{width:19px;height:19px;fill:var(--text)}
.mc-who{flex:1;min-width:0}
.mc-tname{font-size:17px;font-weight:700;color:var(--text);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.mc-ava-ph{display:inline-flex;align-items:center;justify-content:center;width:46px;height:46px;border-radius:50%;background:var(--accent-soft);font-size:20px;flex:0 0 auto}
.mc-msgs{flex:1;overflow-y:auto;padding:14px 18px 10px;min-height:0}
.mc-day{text-align:center;margin:10px 0 14px}
.mc-day span{display:inline-block;text-transform:uppercase;font-size:11.5px;font-weight:800;letter-spacing:.06em;color:var(--text-2);background:var(--accent-soft);border-radius:999px;padding:4px 12px}
.mc-row{display:flex;align-items:flex-end;gap:12px;margin-bottom:3px}
.mc-row.tail{margin-bottom:12px}
.mc-row.mine{justify-content:flex-end}
.mc-tava{flex:0 0 28px;line-height:0}
.mc-ghost{flex:0 0 28px}
.mc-bubble{max-width:min(68%,520px);padding:10px 14px;border-radius:20px;font-size:15px;line-height:1.45;font-weight:550;white-space:pre-wrap;overflow-wrap:break-word;word-break:break-word}
.mc-bubble.mine{background:var(--primary);color:#fff;border-bottom-right-radius:7px;box-shadow:0 4px 14px rgba(33,150,243,.25)}
.mc-bubble.theirs{background:var(--card-elev);color:var(--text);border-bottom-left-radius:7px}
.mc-meta{display:flex;align-items:center;gap:6px;font-size:12px;font-weight:600;color:var(--text-2);margin:0 0 10px}
.mc-meta.mine{justify-content:flex-end}
.mc-meta.theirs{margin-left:40px}
.mc-sender{font-size:12px;font-weight:700;color:var(--text-2);margin:0 0 2px 40px}
.mc-read{color:var(--link);font-weight:700}
.mc-sending{color:var(--text-2)}
.mc-failed{color:var(--danger);font-weight:700;cursor:pointer}
.mc-row.failed .mc-bubble{opacity:.7}
.mc-greet{text-align:center;padding:48px 20px}
.mc-greet h3{margin:14px 0 6px}
.mc-empty{flex:1;display:flex;flex-direction:column;align-items:center;justify-content:center;text-align:center;padding:30px}
.mc-composer{border-top:1px solid var(--border-soft);padding:12px 16px calc(12px + env(safe-area-inset-bottom))}
.mc-composer-inner{display:flex;align-items:flex-end;gap:10px;max-width:860px;margin:0 auto}
.mc-composer textarea{flex:1;width:100%;margin:0;padding:11px 16px;border-radius:22px;border:1px solid var(--border);background:var(--input-bg);color:var(--text);font-size:15.5px;line-height:1.4;min-height:44px;max-height:120px;resize:none;box-sizing:border-box;font-family:inherit;scrollbar-width:none}
.mc-composer textarea::-webkit-scrollbar{display:none;width:0;height:0}
.mc-send{flex:0 0 auto;width:44px;height:44px;border-radius:50%;border:0;background:var(--primary);color:#fff;display:inline-flex;align-items:center;justify-content:center;cursor:pointer;box-shadow:0 6px 16px rgba(33,150,243,.35);padding:0}
.mc-send:disabled{opacity:.35;box-shadow:none;cursor:default}
.mc-send svg{width:20px;height:20px;fill:#fff;margin-left:2px}
.mc-mic{flex:0 0 auto;width:44px;height:44px;border-radius:50%;border:1px solid var(--border);background:var(--input-bg);font-size:19px;line-height:1;display:inline-flex;align-items:center;justify-content:center;cursor:pointer;padding:0}
.mc-mic:active{background:var(--card-elev)}
.mc-voice{display:flex;align-items:center;gap:10px;min-width:200px;padding:8px 12px}
.mc-vplay{flex:0 0 auto;width:34px;height:34px;border-radius:50%;border:0;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;font-size:13px;padding:0 0 0 2px;color:inherit}
.mc-vplay.pause{padding-left:0;font-size:11px}
.mc-bubble.mine .mc-vplay{background:#fff;color:var(--primary)}
.mc-bubble.theirs .mc-vplay{background:var(--link);color:var(--bg)}
.mc-vwave{display:flex;align-items:center;gap:2px;height:26px;flex:1}
.mc-vwave i{flex:0 0 3px;border-radius:2px;background:rgba(255,255,255,.45)}
.mc-bubble.theirs .mc-vwave i{background:rgba(96,185,255,.45)}
.mc-vwave i.on{background:#fff}
.mc-bubble.theirs .mc-vwave i.on{background:var(--link)}
.mc-vdur{font-size:12.5px;font-weight:700;min-width:30px;text-align:right}
.mc-recbar{display:flex;align-items:center;gap:10px;max-width:860px;margin:0 auto}
.mc-recbar[hidden]{display:none}
.mc-recdot{flex:0 0 auto;width:11px;height:11px;border-radius:50%;background:var(--danger);animation:mcpulse 1.1s ease-in-out infinite}
.mc-recdot.ready{animation:none;opacity:.45}
@keyframes mcpulse{0%,100%{opacity:1}50%{opacity:.25}}
.mc-rectime{font-size:14.5px;font-weight:700;color:var(--text);min-width:38px}
.mc-recwave{display:flex;align-items:center;gap:2px;height:26px;flex:1;overflow:hidden}
.mc-recwave i{flex:0 0 3px;border-radius:2px;background:var(--link);height:20%}
.mc-recbtn{flex:0 0 auto;width:40px;height:40px;border-radius:50%;border:0;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;font-size:15px;padding:0;color:inherit}
.mc-rec-cancel{background:rgba(255,255,255,.14);color:var(--text)}
.mc-rec-send{background:var(--primary);color:#fff;box-shadow:0 6px 16px rgba(33,150,243,.35);padding-left:3px}
.mc-verr{max-width:860px;margin:0 auto 8px;font-size:13px;font-weight:600;color:var(--danger)}
.mc-verr[hidden]{display:none}
.mc-composer-foot{display:flex;justify-content:space-between;gap:10px;max-width:860px;margin:6px auto 0;font-size:11.5px;font-weight:700;color:var(--text-2)}
.mc-count.warn{color:var(--warning)}
.mc-count.over{color:var(--danger)}
@media(max-width:820px){.mc-shell{grid-template-columns:1fr;height:calc(100dvh - 118px);min-height:460px;border-radius:20px}.mc-inbox{border-right:0}.mc-thread{display:none}.mc-shell.mc-showthread .mc-thread{display:flex}.mc-shell.mc-showthread .mc-inbox{display:none}.mc-back{display:inline-flex}.mc-bubble{max-width:80%}}
/* Chat screen (an open conversation): the page itself stays put — the
   top bar, thread header and composer are fixed and only the message
   list scrolls. The wrap becomes a full-viewport flex column and the
   shell grows to fill it, replacing its fixed card height. */
html.chat-lock,body.chat-lock{overflow:hidden;overscroll-behavior:none}
.wrap-chat{height:100vh;height:100dvh;box-sizing:border-box;display:flex;flex-direction:column}
.wrap-chat .topbar{flex:0 0 auto}
.wrap-chat .mc-shell{flex:1 1 auto;height:auto;min-height:0;margin:10px 0 12px}
.wrap-chat .page-foot{display:none}
.mc-msgs{overscroll-behavior:contain}
.map-toggle{background:none;border:1px solid var(--border);color:var(--text);border-radius:999px;padding:6px 14px;font-size:14px;cursor:pointer;min-height:44px}
html.hide-resultsmap .resultsmap{display:none}
.hero{position:relative;border-radius:20px;overflow:hidden;padding:26px 24px;margin:14px 0 20px;background:var(--card);border:1px solid var(--border);display:flex;gap:18px;align-items:center}
.hero:before{content:"";position:absolute;inset:0;background:linear-gradient(180deg,transparent 52%,var(--bg) 98%),linear-gradient(90deg,rgba(7,27,46,.94) 22%,rgba(13,37,56,.55) 52%,rgba(33,150,243,.22) 78%),url("/static/skyline.jpg") right center/cover no-repeat}
.hero>*{position:relative}
.hero>div:last-child{min-width:0}
.hero h1{margin:0;font-size:30px;line-height:1.15}
.hero-greet{color:var(--text);font-weight:600}
.hero-name{color:var(--link);display:block;font-weight:800}
.hero-sub{color:var(--text-2);margin:8px 0 0;font-size:16px}
.hero-avatar img{width:84px;height:84px;box-sizing:border-box;border-radius:50%;object-fit:cover;object-position:center;border:3px solid var(--primary);display:block}
.home-grid{display:grid;grid-template-columns:1.14fr 1fr 1fr;gap:20px;align-items:start}
.home-grid .card{margin:0}
.home-stack{display:flex;flex-direction:column;gap:20px;min-width:0}
.home-stack .card{margin:0}
@media(max-width:1020px){.home-grid{grid-template-columns:1fr 1fr}.home-stack{grid-column:1/-1;display:grid;grid-template-columns:1fr 1fr;gap:20px;align-items:start}.qa-grid{grid-template-columns:repeat(2,1fr)}}
@media(max-width:680px){.hero{padding:20px 16px}.hero h1{font-size:24px}.brand-logo img{height:32px}.menu-btn{padding:6px 9px;font-size:12px;min-height:34px}.brand-logo img{height:28px}.topbar{gap:5px}.topbar-logout{padding:6px 7px;font-size:12px;margin-left:0}.avatar-link img,.avatar-link .avatar-initial{width:32px;height:32px;font-size:15px}.hero-avatar img{max-width:64px;max-height:64px}.topbar{gap:6px;padding:calc(10px + env(safe-area-inset-top)) 2px 10px}.topbar-right{gap:2px}.topbar-div{display:none}.icon-btn{min-width:36px;padding:6px}.loc-actions{flex-direction:column}#locmap{height:240px!important}.rc-photo{flex:0 0 80px;width:80px;height:80px}.rc-top{gap:10px}}
.loc-card{background:var(--card);border:1px solid var(--border)}
.loc-head{display:flex;justify-content:space-between;align-items:center;gap:12px}
.loc-head>*{min-width:0}
.loc-head h2{margin:0}
.active-pill{display:inline-flex;align-items:center;gap:6px;border:1px solid var(--link);border-radius:999px;padding:4px 12px;font-size:13px;font-weight:700;color:var(--link);white-space:nowrap}
.active-pill .dot{width:8px;height:8px;border-radius:50%;background:var(--success);animation:pulse 2s infinite}
@keyframes pulse{0%,100%{opacity:1}50%{opacity:.35}}
.loc-place{font-size:24px;font-weight:800;margin:12px 0 4px}
.loc-actions{display:flex;gap:10px;margin-top:12px}
.ghost-btn{flex:1;background:transparent;border:1px solid var(--border);color:var(--text);border-radius:10px;padding:10px 12px;font-size:15px;font-weight:600;cursor:pointer;text-decoration:none;text-align:center;min-height:44px;display:inline-flex;align-items:center;justify-content:center;box-sizing:border-box}
.ghost-btn:hover{border-color:var(--link)}
.rev-prompt{margin-top:14px;border:1px solid rgba(212,175,113,.55);background:rgba(212,175,113,.07);border-radius:14px;padding:14px}
.stale-block{margin-top:14px;border:1px solid rgba(212,175,113,.55);background:rgba(212,175,113,.07);border-radius:14px;padding:14px}
.stale-title{font-weight:700;font-size:17px;margin:0 0 4px}
.stale-line{color:var(--muted);margin:0}
.stale-actions{display:flex;gap:10px;margin-top:10px}
.stale-actions form{flex:1;display:flex;margin:0}
.stale-actions form button{flex:1;width:auto}
.stale-actions .ghost-btn{flex:1}
.rev-title{color:var(--gold);font-weight:800;font-size:17px}
.rev-sub{color:var(--text);font-size:14px;margin:5px 0 2px}
.rev-row{display:flex;justify-content:space-between;align-items:center;gap:10px;background:rgba(7,27,46,.65);border:1px solid var(--border);border-radius:10px;padding:13px 14px;color:#fff;font-weight:700;text-decoration:none;margin-top:10px;min-height:44px;box-sizing:border-box}
a.rev-row:hover{border-color:var(--link)}
.rev-chev{color:var(--link);font-weight:800;font-size:20px;line-height:1}
.rev-row.done{background:rgba(7,27,46,.35);border-color:var(--border-soft);color:var(--text-2);font-weight:600}
.rev-done{color:var(--success);font-weight:700;white-space:nowrap}
.qa-grid{display:grid;grid-template-columns:repeat(2,1fr);gap:12px}
.qa-tile{background:var(--input-bg);border:1px solid var(--border);border-radius:15px;min-height:92px;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:6px;text-decoration:none;color:var(--text);font-weight:700;position:relative;padding:8px 4px;text-align:center;min-width:0;overflow-wrap:break-word}
.qa-tile .e{font-size:26px}
.qa-tile:hover{border-color:var(--link)}
.qa-tile .msgdot{position:absolute;top:8px;right:8px;margin-left:0}
.reviews-grid{display:grid;grid-template-columns:repeat(3,1fr);gap:20px;align-items:start}
.reviews-grid .card{margin:0}
@media(max-width:1020px){.reviews-grid{grid-template-columns:repeat(2,1fr)}}
@media(max-width:480px){.home-grid{grid-template-columns:1fr}.home-stack{grid-template-columns:1fr}.reviews-grid{grid-template-columns:1fr}.thumbs img{width:80px;height:80px}}
@media(max-width:380px){.wrap{padding:10px}.topbar{padding:calc(8px + env(safe-area-inset-top)) 2px 8px;gap:4px}.brand-logo img{height:26px}.brand-tag{font-size:6.5px}.topbar-logout{padding:6px 8px;font-size:12px}.topbar-div{display:none}.icon-btn{min-width:36px;min-height:40px;padding:6px}.avatar-link img,.avatar-link .avatar-initial{width:28px;height:28px;font-size:13px}.hero-avatar img{max-width:56px;max-height:56px}.loc-head h2{font-size:20px}.loc-place{font-size:22px}.active-pill{font-size:12px;padding:3px 10px}#locmap{height:220px!important}}
/* Landscape orientation: sideways screens are wide but short, so compact vertically */
@media (orientation:landscape) and (max-height:500px){.topbar{padding:calc(6px + env(safe-area-inset-top)) 4px 6px;gap:8px}.topbar-right{gap:4px}.brand-logo img{height:32px}.avatar-link img,.avatar-link .avatar-initial{width:32px;height:32px;font-size:15px}.hero{padding:14px 16px;margin:10px 0 14px;gap:14px}.hero h1{font-size:22px}.hero-sub{font-size:14px;margin-top:4px}.hero-avatar img{width:56px;height:56px}.home-grid{grid-template-columns:1fr 1fr}.home-stack{grid-template-columns:1fr 1fr}.reviews-grid{grid-template-columns:repeat(2,1fr)}.card{padding:12px;margin:10px 0}.home-grid,.home-stack,.reviews-grid{gap:14px}.wrap{padding:10px 16px}.minimap{height:140px}.resultsmap{height:180px}#locmap{height:180px!important}.qa-tile{min-height:72px}}
@media (orientation:landscape) and (max-height:400px){.hero{padding:10px 14px;margin:8px 0 10px;gap:12px}.hero h1{font-size:20px}.hero-avatar img{width:48px;height:48px}.card{padding:10px}.minimap{height:120px}.resultsmap{height:160px}#locmap{height:160px!important}.topbar{padding:calc(4px + env(safe-area-inset-top)) 4px 4px}}
@media (orientation:landscape) and (min-height:501px) and (max-height:850px){.hero{padding:18px 20px;margin:12px 0 16px}.hero h1{font-size:26px}.hero-avatar img{width:72px;height:72px}.card{padding:14px}.minimap{height:160px}.resultsmap{height:220px}#locmap{height:220px!important}}
/* Light theme (dark is the default) */
html.light body{background:#F4F7FB;color:#071B2E}
html.light a{color:#0072C6}
html.light nav a,html.light .btn{background:#fff;color:#071B2E;border-color:#D6E0EA}
html.light nav a.active{background:var(--primary);color:#fff}
html.light .card{background:#fff;border-color:#D6E0EA;box-shadow:0 8px 24px rgba(7,27,46,.08)}
html.light input,html.light select,html.light textarea{background:#fff;color:#071B2E;border-color:#D6E0EA}
html.light .muted{color:#526579}
html.light .tag{background:#EEF3F8;border-color:#D6E0EA}
html.light .logout_link{color:#526579;border-color:#D6E0EA}
.logo-light-img{display:none!important}
html.light .logo-light-img{display:block!important}
html.light .logo-dark-img{display:none!important}
html.light .flash{background:#ECFDF9;border-color:#087F72}
html.light .error{background:#FEF2F2;border-color:#C62828}
html.light .rc-photo{border-color:#D6E0EA}
html.light .map-toggle{border-color:#D6E0EA;color:#071B2E}
html.light .dist-badge{background:#0072C6;color:#fff}
html.light .rc-stars .rc-count{color:#526579}
html.light .rc-crew{color:#0072C6}
html.light .rc-crew .rc-count{color:#526579}
html.light .rc-quote{color:#526579;border-left-color:rgba(0,114,198,.4)}
html.light .rc-quote-by{color:#526579}
html.light .rc-contact{color:#526579}
html.light .rc-contact a{color:#526579}
html.light .rc-photo-ph{background:#EAF2FA;color:#0072C6}
html.light .xcard{background:#fff;border-color:#D6E0EA}
html.light .xc-name a{color:#071B2E}
html.light .xc-num{color:#0072C6}
html.light .xc-stars .xc-pub{color:#526579}
html.light .yelp-logo-light{display:block!important}
html.light .yelp-logo-dark{display:none!important}
html.light .xc-crew{background:#EAF2FA;border-color:#D6E0EA;color:#071B2E}
html.light .xc-crew-n{color:#526579}
html.light .xc-meta{color:#526579}
html.light .xc-meta a{color:#526579}
html.light .tag-more{background:transparent;border-color:#D6E0EA;color:#0072C6}
html.light .xc-quote{color:#526579;border-left-color:rgba(0,114,198,.4)}
html.light .xc-quote-by{color:#526579}
html.light .xc-icon{background:#EEF3F8;border-color:#D6E0EA;color:#0072C6}
html.light .xc-addrev{border-color:#D6E0EA;color:#0072C6}
html.light .xrow{background:#fff;border-color:#D6E0EA}
html.light .xr-photo-ph{background:#EAF2FA;color:#0072C6}
html.light .xr-btn{background:#EEF3F8;border-color:#D6E0EA;color:#0072C6}
html.light .xr-details{border-top-color:#D6E0EA;color:#526579}
html.light .rs-lab{color:#526579}
html.light .mini{background:#fff;border-color:#D6E0EA}
html.light .mini-search{border-color:#D6E0EA}
html.light .person-row{border-top-color:#D6E0EA}
html.light .p-name a{color:#071B2E}
html.light .p-meta{color:#526579}
html.light .p-btn-ghost{border-color:#D6E0EA;color:#526579}
html.light .p-btn-danger{border-color:rgba(198,40,40,.5);color:#C62828}
html.light .code-search input{border-color:#D6E0EA;color:#071B2E}
html.light .airport-result{border-color:rgba(8,127,114,.5);background:rgba(8,127,114,.07)}
html.light .ar-meta{color:#526579}
html.light .check-badge{background:rgba(8,127,114,.12);border-color:rgba(8,127,114,.5);color:#087F72}
html.light .ap-chip{background:#EEF3F8;border-color:#D6E0EA;color:#071B2E}
html.light .ap-chip strong{color:#0072C6}
html.light .fbo-row{border-top-color:#D6E0EA}
html.light .fbo-name a{color:#071B2E}
html.light .fbo-meta{color:#526579}
html.light .fbo-meta a{color:#526579}
html.light .phone-link{color:#0072C6}
html.light .mc-shell{background:#fff;border-color:#D6E0EA}
html.light .mc-inbox{border-right-color:#D6E0EA}
html.light .mc-name,html.light .mc-tname{color:#071B2E}
html.light .mc-time,html.light .mc-sub,html.light .mc-snip,html.light .mc-meta,html.light .mc-composer-foot,html.light .mc-search-meta{color:#526579}
html.light .mc-time.unread{color:#0072C6}
html.light .mc-snip.unread{color:#071B2E}
html.light .mc-loc{color:#087F72}
html.light .mc-loc-away{color:#526579}
html.light .mc-conv{color:#071B2E}
html.light .mc-conv:hover{background:#EEF3F8}
html.light .mc-conv.active{background:#EAF2FA}
html.light .mc-conv.active::before{background:#0072C6}
html.light .mc-dot{border-color:#fff}
html.light .mc-search{background:#EEF3F8;border-color:#D6E0EA}
html.light .mc-search svg{fill:#526579}
html.light .mc-search input{color:#071B2E}
html.light .mc-clear{background:#D6E0EA;color:#071B2E}
html.light .mc-search-meta b{color:#0072C6}
html.light .mc-thread-head{border-bottom-color:#D6E0EA}
html.light .mc-members{color:#0072C6;border-color:#0072C6}
html.light .mc-back{background:#EEF3F8}
html.light .mc-back svg{fill:#071B2E}
html.light .mc-ava-ph{background:#EAF2FA}
html.light .mc-day span{background:#D6E0EA;color:#526579}
html.light .mc-bubble.theirs{background:#EAF2FA;color:#071B2E}
html.light .mc-read{color:#0072C6}
html.light .mc-sender{color:#526579}
html.light .mc-failed{color:#C62828}
html.light .mc-composer{border-top-color:#D6E0EA}
html.light .mc-kebab{color:#526579}
html.light .mc-kebab:hover,html.light .mc-kebab.open{background:#D6E0EA;color:#071B2E}
html.light .mc-menu{background:#fff;border-color:#D6E0EA;box-shadow:0 10px 24px rgba(7,27,46,.18)}
html.light .mc-menu-item{color:#071B2E}
html.light .mc-menu-item:hover{background:#EEF3F8}
html.light .mc-menu-danger{color:#C62828}
html.light .mc-dialog{background:#fff;border-color:#D6E0EA;box-shadow:0 24px 60px rgba(7,27,46,.25)}
html.light .mc-dialog-title{color:#071B2E}
html.light .mc-dialog-body{color:#526579}
html.light .mc-dialog-cancel{background:#EEF3F8;border-color:#D6E0EA;color:#071B2E}
html.light .mc-composer textarea{background:#fff;color:#071B2E;border-color:#D6E0EA}
html.light .mc-mic{background:#fff;border-color:#D6E0EA}
html.light .mc-bubble.theirs .mc-vwave i{background:rgba(0,114,198,.28)}
html.light .mc-bubble.theirs .mc-vwave i.on{background:#0072C6}
html.light .mc-bubble.theirs .mc-vplay{background:#0072C6;color:#fff}
html.light .mc-rectime{color:#071B2E}
html.light .mc-rec-cancel{background:#D6E0EA;color:#071B2E}
html.light .mc-verr{color:#C62828}
html.light .mc-count.warn{color:#92400E}
html.light .mc-count.over{color:#C62828}
html.light .topbar{background:rgba(255,255,255,.92);border-bottom-color:#D6E0EA}
html.light .icon-btn{color:#071B2E}
html.light .topbar-div{background:#D6E0EA}
html.light .hero{background:linear-gradient(115deg,#EAF2FA 0%,#DCE9F5 45%,#F4F7FB 100%);border-color:#D6E0EA}
html.light .hero:before{background:linear-gradient(180deg,transparent 52%,#F4F7FB 98%),linear-gradient(90deg,#EAF2FA 20%,rgba(244,247,251,.35) 55%,transparent 80%),url("/static/skyline.jpg") right center/cover no-repeat}
html.light .hero-greet{color:#071B2E}
html.light .hero-name{color:#0072C6}
html.light .hero-sub{color:#526579}
html.light .qa-tile{background:#EFF5FC;border-color:#D6E0EA;color:#071B2E}
html.light .qa-tile:hover{border-color:#0072C6}
html.light .ghost-btn{border-color:#D6E0EA;color:#071B2E}
html.light .ghost-btn:hover{border-color:#0072C6}
html.light .loc-card{background:linear-gradient(155deg,#0072C6,#005E9E 52%,#0D2538);color:#fff}
html.light .loc-card h2{color:#fff}
html.light .loc-card .muted{color:#F1F5F9}
html.light .loc-card a{color:#60B9FF}
html.light .loc-card .ghost-btn{color:#fff;border-color:rgba(255,255,255,.5)}
html.light .rev-prompt{background:rgba(255,255,255,.14);border-color:rgba(212,175,113,.65)}
html.light .loc-card .rev-title{color:#D4AF71}
html.light .rev-sub{color:#F1F5F9}
html.light .loc-card .rev-row{background:rgba(255,255,255,.16);border-color:rgba(255,255,255,.35);color:#fff}
html.light .rev-chev{color:#856126}
html.light .loc-card .rev-row.done{background:rgba(255,255,255,.08);border-color:rgba(255,255,255,.18);color:#F1F5F9}
html.light .rev-done{color:#2DD4BF}

/* Crew Lounge (2026-12-25 redesign) */
.lg-layout{display:grid;grid-template-columns:300px minmax(0,1fr) 300px;gap:14px;align-items:start}
.lg-rail-left,.lg-rail-right{display:flex;flex-direction:column;min-width:0}
.lg-rail-left .card,.lg-rail-right .card{margin-top:0}
.lg-rail-right{gap:14px}
.lg-rail-right .card{margin:0}
.lg-main{min-width:0}
.lg-main .card:first-child{margin-top:0}
@media(max-width:1020px){.lg-layout{grid-template-columns:minmax(0,1fr)}}
.lg-all-link{display:none;margin:0 0 10px}
.lg-all-link a{font-weight:700;text-decoration:none}
@media(max-width:1020px){
.lg-layout:not(.lg-open) .lg-main{display:none}
.lg-layout.lg-open .lg-rail-left,.lg-layout.lg-open .lg-rail-right{display:none}
.lg-layout.lg-open .lg-all-link{display:block}
.lg-main>.card:first-of-type{margin-top:0}
}
.lg-group-title{font-size:20px;font-weight:600;letter-spacing:.08em;margin:4px 0 10px;color:#fff;font-family:'Poppins','Manrope',system-ui,sans-serif}
.lg-lounge-row{display:flex;align-items:center;gap:6px;border:1px solid var(--border);border-radius:14px;padding:6px;margin-bottom:8px}
.lg-lounge-row.on{background:var(--card-elev);border-color:var(--primary)}
.lg-lounge-link{flex:1;display:flex;align-items:center;gap:10px;text-decoration:none;color:inherit;min-width:0;padding:4px 2px}
.lg-badge{flex:0 0 auto;width:44px;height:44px;border-radius:12px;border:1px solid var(--border);background:var(--accent-soft);display:inline-flex;align-items:center;justify-content:center;font-size:21px;box-sizing:border-box}
.lg-badge-code{font-size:12.5px;font-weight:800;letter-spacing:.03em;font-family:'Poppins',sans-serif}
.lg-badge-big{width:58px;height:58px;font-size:28px;border-radius:16px}
.lg-badge-big.lg-badge-code{font-size:15px}
.lg-badge-code{background:#16334D;color:#D4AF71;border-color:#D4AF71}
.lg-lounge-meta{display:flex;flex-direction:column;min-width:0}
.lg-lounge-name{font-weight:700;font-size:15.5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.lg-lounge-sub{color:var(--text-2);font-size:13px}
.lg-star-form{margin:0;display:inline-flex}
.lg-star{background:none;border:0;width:auto;min-height:0;padding:6px;font-size:21px;line-height:1;color:var(--text-3);cursor:pointer;text-decoration:none}
.lg-star.on{color:var(--gold)}
.lg-add-row{display:block;border:1.5px dashed var(--primary);border-radius:14px;padding:13px 14px;margin:10px 0 14px;color:var(--text);font-weight:700;text-decoration:none}
.lg-help{color:var(--text-2);font-size:13.5px;line-height:1.45;margin:6px 0 0}
.lg-head-top{display:flex;gap:14px;align-items:center}
.lg-head-titles h1{font-size:24px;margin:0}
.lg-head-sub{color:var(--text-2);font-size:14px;margin-top:2px}
.lg-stats{display:flex;gap:26px;margin:16px 0 6px;flex-wrap:wrap}
.lg-stat-n{font-size:21px;font-weight:800;font-family:'Poppins',sans-serif}
.lg-stat-l{color:var(--text-2);font-size:13px}
.lg-head-actions{display:flex;gap:10px;flex-wrap:wrap;margin:12px 0 4px;align-items:center}
.lg-primary{background:var(--primary);color:#fff;border:0;border-radius:12px;padding:12px 18px;font-weight:700;font-size:15px;cursor:pointer;text-decoration:none;display:inline-flex;align-items:center;justify-content:center;min-height:44px;box-sizing:border-box;width:auto}
.lg-ghost{background:transparent;border:1px solid var(--border);color:var(--text);border-radius:12px;padding:11px 16px;font-weight:600;font-size:15px;cursor:pointer;text-decoration:none;display:inline-flex;align-items:center;justify-content:center;min-height:44px;box-sizing:border-box;width:auto}
.lg-follow-form{margin:0}
.lg-head-actions{flex-wrap:nowrap}
.lg-head-actions .lg-primary{flex:0 1 auto;min-width:0}
.lg-head-actions .lg-follow-form{display:flex;flex:0 1 auto;min-width:0}
@media(max-width:600px){.lg-head-actions .lg-primary{flex:1 1 0}.lg-head-actions .lg-follow-form{flex:1.3 1 0}.lg-head-actions .lg-ghost{flex:1}.lg-head-actions>.lg-ghost{flex:1.3 1 0}.lg-head-actions .lg-primary,.lg-head-actions .lg-ghost{font-size:13px;padding-left:8px;padding-right:8px;white-space:nowrap}}
.lg-admin-row{margin-top:10px}
.lg-remove-form{margin:0}
.lg-remove-btn{background:transparent;border:1px solid rgba(248,113,113,.45);color:var(--danger);border-radius:12px;padding:9px 14px;font-weight:600;font-size:13.5px;cursor:pointer;min-height:40px;box-sizing:border-box;width:auto}
html.light .lg-remove-btn{color:#C62828;border-color:rgba(198,40,40,.45)}
.lg-head-tools{border-top:1px solid var(--border-soft);margin-top:14px;padding-top:14px}
.lg-search input{margin:0}
.lg-tabs{display:flex;gap:8px;flex-wrap:wrap;margin-top:10px}
.lg-tab{padding:8px 14px;border-radius:999px;border:1px solid var(--border);color:var(--text);text-decoration:none;font-weight:600;font-size:14px}
.lg-tab.on{background:var(--primary);color:#fff;border-color:transparent}
.lg-topic-head{display:flex;align-items:flex-start;gap:4px}
.lg-topic-who{flex:1;min-width:0}
.lg-topic-name{font-weight:700;font-size:15.5px}
.lg-topic-role{color:var(--text-2);font-size:13px}
.lg-topic-time{color:var(--text-2);font-size:13px;white-space:nowrap}
.lg-topic-title{margin:10px 0 6px;font-size:19px}
.lg-topic-title a{color:inherit;text-decoration:none}
.lg-topic-body{margin:0 0 10px;line-height:1.5;white-space:pre-wrap;overflow-wrap:break-word}
.lg-photo{width:118px;height:118px;object-fit:cover;border-radius:12px;margin:4px 0 8px}
.lg-photos{display:flex;gap:8px;flex-wrap:wrap;margin:4px 0 8px}
.lg-photos .lg-photo{margin:0}
.lg-prevs{display:none;gap:8px;flex-wrap:wrap;margin:4px 0 8px}
.lg-prevs .lg-photo{margin:0}
.lg-chips{display:flex;gap:8px;flex-wrap:wrap;margin:8px 0}
.lg-chip{background:var(--accent-soft);border:1px solid var(--border);border-radius:999px;padding:4px 11px;font-size:13px;font-weight:600}
.lg-chip-air{background:#16334D;color:#D4AF71;border-color:#D4AF71}
.lg-actions{display:flex;gap:8px;flex-wrap:wrap;align-items:center;border-top:1px solid var(--border-soft);padding-top:10px;margin-top:6px}
.lg-act-form{margin:0;display:inline-flex}
.lg-act{background:var(--accent-soft);border:1px solid var(--border);color:var(--text);border-radius:999px;padding:7px 13px;font-size:14px;font-weight:600;cursor:pointer;text-decoration:none;width:auto;min-height:36px;display:inline-flex;align-items:center;box-sizing:border-box}
.lg-act.on{background:rgba(212,175,113,.18);border-color:rgba(212,175,113,.55);color:var(--gold)}
.lg-act-edit{background:rgba(212,175,113,.18);border-color:rgba(212,175,113,.55);color:var(--gold)}
.lg-report-link{margin-left:auto}
.lg-push{margin-left:auto}
.lg-comments{display:grid;gap:9px;margin-top:14px;scroll-margin-top:84px}
.lg-comment{background:var(--card-elev);border:1px solid var(--border);border-radius:12px;padding:10px 12px 8px;margin-left:26px}
.lg-comment .lg-topic-name{font-size:14px}
.lg-comment .lg-topic-role,.lg-comment .lg-topic-time{font-size:12px}
.lg-comment .lg-topic-body{font-size:14px;margin:4px 0 2px 40px}
.lg-comment .lg-actions{border-top:0;padding-top:4px;margin:2px 0 0 40px}
.lg-comment .lg-act{min-height:32px;padding:5px 11px;font-size:13px}
.lg-comment .lg-photo{width:96px;height:96px;margin:6px 0 4px 40px}
.lg-comment .lg-photos{margin:6px 0 4px 40px}
.lg-comment .lg-photos .lg-photo{margin:0}
.lg-act-danger{color:var(--danger);border-color:rgba(248,113,113,.45)}
html.light .lg-act-danger{color:#C62828;border-color:rgba(198,40,40,.45)}
.lg-comment-empty{margin-left:26px}
@media(max-width:600px){.lg-comment{margin-left:14px}.lg-comment .lg-topic-body{margin-left:37px}.lg-comment .lg-actions{margin-left:37px}.lg-comment .lg-photo{margin-left:37px}.lg-comment .lg-photos{margin-left:37px}.lg-comment-empty{margin-left:14px}}
.lg-back{margin:2px 0 10px}
.lg-back a{font-weight:700;text-decoration:none}
.lg-pref-row{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:9px 0;border-top:1px solid var(--border-soft);margin:0}
.lg-pref-row input[type=checkbox]{width:22px;height:22px;margin:0;flex:0 0 auto;padding:0}
.lg-rail-card h3{margin-top:0}
.lg-mod-row{display:flex;align-items:center;gap:10px}
.lg-mod-count{background:var(--danger);color:#fff;font-weight:800;border-radius:999px;min-width:26px;height:26px;display:inline-flex;align-items:center;justify-content:center;padding:0 7px;box-sizing:border-box}
.lg-mod-btn{margin-top:12px;width:100%}
.lg-mod-item{border-top:1px solid var(--border-soft);padding:12px 0}
.lg-mod-item-head{display:flex;gap:10px;align-items:center}
.lg-overlay{position:fixed;inset:0;background:rgba(2,10,24,.66);display:none;align-items:flex-end;justify-content:center;z-index:90}
.lg-overlay.open{display:flex}
.lg-sheet{background:var(--card);border:1px solid var(--border);border-radius:20px 20px 0 0;width:100%;max-width:560px;max-height:92dvh;overflow-y:auto;padding:20px;box-sizing:border-box}
@media(min-width:700px){.lg-overlay{align-items:center;padding:20px;box-sizing:border-box}.lg-sheet{border-radius:20px}}
.lg-sheet h2{margin:0 0 4px}
.lg-sheet-sub{color:var(--text-2);margin:0 0 12px}
.lg-sheet label{font-weight:600;font-size:14px}
.lg-sheet-btns{display:flex;gap:10px;margin-top:6px}
.lg-sheet-btns .lg-primary{flex:1}
.lg-sheet-btns .lg-ghost{flex:0 0 auto}
.lg-icon-pick{display:flex;flex-wrap:wrap;gap:8px;margin:6px 0 12px}
.lg-icon-btn{width:44px;height:44px;min-height:44px;border-radius:12px;border:1px solid var(--border);background:var(--accent-soft);font-size:20px;cursor:pointer;padding:0}
.lg-icon-btn.on{border-color:var(--gold);background:rgba(212,175,113,.15)}
.lg-no-icon{width:auto;padding:0 12px;font-size:13.5px;font-weight:700;color:var(--text)}
.lg-file-pick{display:block;border:1.5px dashed var(--border);border-radius:12px;padding:13px 14px;text-align:center;cursor:pointer;margin:6px 0 12px;font-weight:600}
.lg-airport-suggest{display:flex;flex-direction:column;gap:6px;margin:-6px 0 8px}
.lg-suggest-row{background:var(--accent-soft);border:1px solid var(--border);color:var(--text);border-radius:10px;padding:10px 12px;text-align:left;font-size:14.5px;cursor:pointer;width:100%;min-height:44px}
.lg-airport-match{color:var(--success);font-size:14px;margin:-4px 0 10px;font-weight:600}
.lg-airport-err{color:var(--danger);font-size:14px;margin:-4px 0 10px;display:none}
.lg-form-err{margin-bottom:10px}
.lg-empty{color:var(--text-2);text-align:center;padding:28px 16px}
.lg-visitor-bar{position:fixed;left:0;right:0;bottom:0;z-index:80;background:var(--header);border-top:1px solid var(--border);padding:12px 16px calc(12px + env(safe-area-inset-bottom));display:flex;gap:14px;align-items:center;justify-content:space-between;box-sizing:border-box}
.lg-visitor-bar p{margin:0;font-size:14px;line-height:1.4;max-width:640px}
.lg-visitor-bar .lg-primary{flex:0 0 auto}
html.light .lg-group-title{color:#071B2E}
html.light .lg-lounge-sub,html.light .lg-help,html.light .lg-head-sub,html.light .lg-stat-l,html.light .lg-topic-role,html.light .lg-topic-time,html.light .lg-sheet-sub,html.light .lg-empty{color:#526579}
html.light .lg-lounge-row{border-color:#D6E0EA}
html.light .lg-lounge-row.on{background:#EAF2FA;border-color:#0072C6}
html.light .lg-badge{background:#EEF3F8;border-color:#D6E0EA}
html.light .lg-badge-code{background:#16334D;color:#D4AF71;border-color:#D4AF71}
html.light .lg-add-row{border-color:#0072C6;color:#071B2E}
html.light .lg-ghost{border-color:#D6E0EA;color:#071B2E}
html.light .lg-tab{color:#071B2E;border-color:#D6E0EA}
html.light .lg-tab.on{color:#fff}
html.light .lg-chip{background:#EEF3F8;border-color:#D6E0EA}
html.light .lg-chip-air{background:#16334D;color:#D4AF71;border-color:#D4AF71}
html.light .lg-act{background:#EEF3F8;border-color:#D6E0EA;color:#071B2E}
html.light .lg-act.on{background:rgba(133,97,38,.10);border-color:#856126;color:#856126}
html.light .lg-act-edit{background:rgba(133,97,38,.10);border-color:#856126;color:#856126}
html.light .lg-sheet{background:#fff}
html.light .lg-no-icon{color:#071B2E}
html.light .lg-suggest-row{background:#EEF3F8;color:#071B2E;border-color:#D6E0EA}
html.light .lg-file-pick{border-color:#D6E0EA}
html.light .lg-visitor-bar{background:rgba(255,255,255,.97);border-top-color:#D6E0EA;color:#071B2E}
html.light .lg-head-tools,html.light .lg-actions,html.light .lg-comment,html.light .lg-mod-item,html.light .lg-pref-row{border-color:#D6E0EA}
html.light .lg-star{color:#6B7F92}
html.light .lg-star.on{color:#856126}
html.light .lg-airport-match{color:#087F72}
html.light .lg-airport-err{color:#C62828}
"""

# Auto-fills the city when an airport code is typed on the Check-In form.
# Data: static/airports.json (OurAirports, public domain; large + medium airports).
AUTOFILL_JS = """<script>
(function(){
  var codeEl=document.getElementById('airport_code'),cityEl=document.getElementById('city');
  var stateEl=document.getElementById('state');
  if(!codeEl||!cityEl)return;
  var db=null,loading=false;
  function fillState(){
    if(!stateEl)return;
    var code=codeEl.value.trim().toUpperCase();
    if(code.length<3)return;
    fetch('/airport-info?code='+encodeURIComponent(code)).then(function(r){return r.json();}).then(function(d){
      if(d.state){
        stateEl.value=d.state;
        // Load this state's cities into the city type-ahead, keeping the
        // auto-filled city in the field.
        if(window.loadCitiesForState){ window.loadCitiesForState(d.city||null); }
      }
      if(d.city){ cityEl.value=d.city; cityEl.dataset.auto='1'; }
    }).catch(function(){});
  }
  function lookup(){
    var code=codeEl.value.trim().toUpperCase();
    if(code.length<3||!db)return;
    var city=db[code];
    if(city&&(!cityEl.value||cityEl.dataset.auto==='1')){cityEl.value=city;cityEl.dataset.auto='1';}
    fillState();
  }
  function ensure(){
    if(db){lookup();return;}
    if(loading)return;loading=true;
    fetch('/static/airports.json?v=2').then(function(r){return r.json();}).then(function(j){db=j;loading=false;lookup();}).catch(function(){loading=false;});
  }
  codeEl.addEventListener('input',ensure);
  codeEl.addEventListener('change',ensure);
  cityEl.addEventListener('input',function(){cityEl.dataset.auto='';});
})();
</script>"""

# "Find me" button: one tap-initiated GPS fix -> nearest airport fills the form.
# Nothing is stored or tracked; coordinates are only used for the lookup.
LOCMAP_JS = """
<script>
(function(){
  var btn=document.getElementById('locmap_btn'),msg=document.getElementById('locmap_msg'),div=document.getElementById('locmap');
  var fbtn=document.getElementById('locmap_friends_btn'),fmsg=document.getElementById('locmap_friends_msg');
  if(!btn)return;
  // Friends currently checked in, grouped by airport — rendered server-side
  // from their stored check-ins (see friends_on_map). The phone's own
  // coordinates never leave the device; they are only used locally to fit
  // the map view around the markers.
  var FRIENDS=[];
  var fdata=document.getElementById('locmap_friends_data');
  if(fdata){ try{ FRIENDS=JSON.parse(fdata.textContent||'[]'); }catch(e){ FRIENDS=[]; } }
  var map=null,loaded=false,loading=false;
  var meMarker=null,meCircle=null,myPos=null;
  var friendGroup=null,friendsOn=false,savedView=null,pendingFriends=false,noteTimer=null;
  // Google Maps is the primary provider when the browser key is set
  // (window.__gmapsLoad comes from the page bootstrap); any failure —
  // no key, blocked load, auth error — settles on Leaflet instead.
  var provider=null,providerWait=[];
  var gmap=null,gMe=null,gCircle=null,gOverlays=[],gInfo=null,gSavedView=null;
  function say(t){ if(msg)msg.textContent=t; }
  function fsay(t){ if(fmsg)fmsg.textContent=t; }
  function note(t){
    fsay(t);
    if(noteTimer)clearTimeout(noteTimer);
    noteTimer=setTimeout(function(){ fsay(''); },5000);
  }
  function escHtml(s){return String(s).replace(/[&<>"']/g,function(c){return {"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c];});}
  function loadLeaflet(cb){
    if(loaded)return cb();
    if(loading){ var iv=setInterval(function(){ if(loaded){clearInterval(iv);cb();} },200); return; }
    loading=true;
    var l=document.createElement('link'); l.rel='stylesheet';
    l.href='https://unpkg.com/leaflet@1.9.4/dist/leaflet.css';
    document.head.appendChild(l);
    var s=document.createElement('script');
    s.src='https://unpkg.com/leaflet@1.9.4/dist/leaflet.js';
    s.onload=function(){ loaded=true; cb(); };
    s.onerror=function(){ loading=false; say('Could not load the map. Check your connection and try again.'); };
    document.head.appendChild(s);
  }
  function withProvider(cb){
    if(provider){ cb(); return; }
    providerWait.push(cb);
    if(providerWait.length>1)return;
    function settle(p){
      provider=p;
      var c=providerWait; providerWait=[];
      c.forEach(function(f){ f(); });
    }
    if(window.__gmapsLoad){
      window.__gmapsLoad(function(ok){
        if(ok)settle('g');
        else loadLeaflet(function(){ settle('l'); });
      });
    }else{
      loadLeaflet(function(){ settle('l'); });
    }
  }
  function friendIcon(g){
    var f=(g.friends&&g.friends.length)?g.friends[0]:null;
    var initial=f?escHtml(f.initial||'?'):'?';
    var face='<span class="friend-pin-initial">'+initial+'</span>';
    if(f&&f.photo)face+='<img src="'+escHtml(f.photo)+'" alt="" onerror="this.remove()">';
    var badge=(g.friends&&g.friends.length>1)?'<span class="friend-pin-count">'+g.friends.length+'</span>':'';
    var html='<div class="friend-pin2"><div class="friend-pin-face">'+face+'</div>'+badge+friendLabel(g)+'</div>';
    return L.divIcon({className:'friend-pin-wrap',html:html,iconSize:[40,60],iconAnchor:[20,20]});
  }
  function friendLabel(g){
    var f=(g.friends&&g.friends.length)?g.friends[0]:null;
    if(!f||!f.name)return '';
    var nm=String(f.name).trim().split(/\\s+/)[0]||'';
    if(!nm)return '';
    if(g.friends.length>1)nm+=' +'+(g.friends.length-1);
    return '<span class="friend-pin-label">'+escHtml(nm)+'</span>';
  }
  function friendLines(g){
    return g.names.map(function(n){
      return '<strong>'+escHtml(n)+'</strong> — '+escHtml(g.code)+' · '+escHtml(g.city)+(g.state?', '+escHtml(g.state):'');
    }).join('<br>');
  }
  function makeFriendOverlay(g){
    function Ov(){ this.div=null; }
    Ov.prototype=new google.maps.OverlayView();
    Ov.prototype.onAdd=function(){
      var f=(g.friends&&g.friends.length)?g.friends[0]:null;
      var initial=f?escHtml(f.initial||'?'):'?';
      var face='<span class="friend-pin-initial">'+initial+'</span>';
      if(f&&f.photo)face+='<img src="'+escHtml(f.photo)+'" alt="" onerror="this.remove()">';
      var badge=(g.friends&&g.friends.length>1)?'<span class="friend-pin-count">'+g.friends.length+'</span>':'';
      var d=document.createElement('div');
      d.className='friend-pin-wrap';
      d.style.position='absolute';
      d.style.cursor='pointer';
      d.innerHTML='<div class="friend-pin2"><div class="friend-pin-face">'+face+'</div>'+badge+friendLabel(g)+'</div>';
      d.addEventListener('click',function(){
        if(!gInfo)gInfo=new google.maps.InfoWindow();
        gInfo.setContent(friendLines(g));
        gInfo.setPosition({lat:g.lat,lng:g.lon});
        gInfo.open(gmap);
      });
      this.div=d;
      this.getPanes().overlayMouseTarget.appendChild(d);
    };
    Ov.prototype.draw=function(){
      if(!this.div)return;
      var p=this.getProjection().fromLatLngToDivPixel(new google.maps.LatLng(g.lat,g.lon));
      if(p){ this.div.style.left=(p.x-20)+'px'; this.div.style.top=(p.y-20)+'px'; }
    };
    Ov.prototype.onRemove=function(){
      if(this.div&&this.div.parentNode)this.div.parentNode.removeChild(this.div);
      this.div=null;
    };
    return new Ov();
  }
  function fitFriends(){
    if(provider==='g'){
      var gpts=FRIENDS.map(function(g){return {lat:g.lat,lng:g.lon};});
      if(myPos)gpts.push({lat:myPos.lat,lng:myPos.lon});
      if(gpts.length>1){
        var b=new google.maps.LatLngBounds();
        gpts.forEach(function(p){ b.extend(p); });
        gmap.fitBounds(b,36);
      }else if(gpts.length){ gmap.setCenter(gpts[0]); gmap.setZoom(10); }
      return;
    }
    var pts=FRIENDS.map(function(g){return [g.lat,g.lon];});
    if(myPos)pts.push([myPos.lat,myPos.lon]);
    if(pts.length>1)map.fitBounds(pts,{padding:[36,36]});
    else if(pts.length)map.setView(pts[0],10);
  }
  function showFriends(){
    if(!FRIENDS.length){ note('No friends checked in right now'); return; }
    if(!map&&!gmap){ pendingFriends=true; locate(); return; }
    if(provider==='g'){
      if(!gOverlays.length){
        FRIENDS.forEach(function(g){ gOverlays.push(makeFriendOverlay(g)); });
      }
      gSavedView={center:gmap.getCenter(),zoom:gmap.getZoom()};
      gOverlays.forEach(function(o){ o.setMap(gmap); });
      friendsOn=true;
      if(fbtn)fbtn.textContent='Hide friends';
      fsay('');
      fitFriends();
      return;
    }
    if(!friendGroup){
      friendGroup=L.layerGroup();
      FRIENDS.forEach(function(g){
        L.marker([g.lat,g.lon],{icon:friendIcon(g)}).bindPopup(friendLines(g)).addTo(friendGroup);
      });
    }
    savedView={center:map.getCenter(),zoom:map.getZoom()};
    friendGroup.addTo(map);
    friendsOn=true;
    if(fbtn)fbtn.textContent='Hide friends';
    fsay('');
    fitFriends();
  }
  function hideFriends(){
    if(provider==='g'){
      gOverlays.forEach(function(o){ o.setMap(null); });
      friendsOn=false;
      if(fbtn)fbtn.textContent='Show friends';
      if(gmap&&gSavedView){ gmap.setCenter(gSavedView.center); gmap.setZoom(gSavedView.zoom); }
      gSavedView=null;
      return;
    }
    if(map&&friendGroup)map.removeLayer(friendGroup);
    friendsOn=false;
    if(fbtn)fbtn.textContent='Show friends';
    if(map&&savedView)map.setView(savedView.center,savedView.zoom);
    savedView=null;
  }
  function locateLeaflet(pos){
    var lat=pos.coords.latitude,lon=pos.coords.longitude;
    myPos={lat:lat,lon:lon};
    div.style.display='block';
    if(!map){
      map=L.map('locmap').setView([lat,lon],14);
      div._leaflet=map;
      L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{
        maxZoom:19,attribution:'© <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a> contributors'
      }).addTo(map);
    }else if(!friendsOn){ map.setView([lat,lon],14); }
    if(meMarker)map.removeLayer(meMarker);
    if(meCircle)map.removeLayer(meCircle);
    meMarker=L.marker([lat,lon]).addTo(map).bindPopup('You are here');
    if(pos.coords.accuracy)meCircle=L.circle([lat,lon],{radius:pos.coords.accuracy}).addTo(map);
    if(friendsOn){ fitFriends(); }else{ meMarker.openPopup(); }
    setTimeout(function(){ map.invalidateSize(); },100);
    say('');
    if(pendingFriends){ pendingFriends=false; showFriends(); }
  }
  function locateGoogle(pos){
    var lat=pos.coords.latitude,lon=pos.coords.longitude;
    myPos={lat:lat,lon:lon};
    div.style.display='block';
    var center={lat:lat,lng:lon};
    if(!gmap){
      gmap=new google.maps.Map(div,{center:center,zoom:14,clickableIcons:false});
      div._gmap=gmap;
    }else if(!friendsOn){ gmap.setCenter(center); gmap.setZoom(14); }
    if(gMe)gMe.setMap(null);
    if(gCircle)gCircle.setMap(null);
    gMe=new google.maps.Marker({position:center,map:gmap});
    if(!gInfo)gInfo=new google.maps.InfoWindow({content:'You are here'});
    gInfo.setContent('You are here');
    if(pos.coords.accuracy)gCircle=new google.maps.Circle({map:gmap,center:center,radius:pos.coords.accuracy,strokeColor:'#2196F3',strokeOpacity:.7,strokeWeight:1,fillColor:'#2196F3',fillOpacity:.14});
    if(friendsOn){ fitFriends(); }else{ gInfo.open(gmap,gMe); }
    say('');
    if(pendingFriends){ pendingFriends=false; showFriends(); }
  }
  function bfGetPos(ok,err){
    var fresh=false;
    function fail(e){
      if((e&&e.code===1)||fresh){ err(e); return; }
      fresh=true;
      navigator.geolocation.getCurrentPosition(ok,err,{enableHighAccuracy:true,timeout:20000,maximumAge:0});
    }
    navigator.geolocation.getCurrentPosition(ok,fail,{enableHighAccuracy:false,timeout:8000,maximumAge:300000});
  }
  function locate(){
    if(!navigator.geolocation){ say('Location is not available on this device.'); return; }
    say('Getting your location…');
    bfGetPos(function(pos){
      withProvider(function(){
        if(provider==='g')locateGoogle(pos);
        else locateLeaflet(pos);
      });
    },function(err){
      pendingFriends=false;
      say(err.code===1?'Location permission was denied.':'Could not get your location. Try again.');
    });
  }
  btn.addEventListener('click',locate);
  if(fbtn)fbtn.addEventListener('click',function(){ if(friendsOn)hideFriends(); else showFriends(); });
  locate();
})();
</script>
"""

LOCMAP_HTML = """<div class="card"><h2>📍 My Location</h2>
      <p class="muted">Show your phone\u2019s current location on a map. One-time fix \u2014 your coordinates stay on your phone and are never stored.</p>
      <p><button type="button" id="locmap_btn">Show my location on a map</button></p>
      <p class="muted" id="locmap_msg"></p>
      <p><button type="button" id="locmap_friends_btn">Show friends</button></p>
      <p class="muted" id="locmap_friends_msg"></p>
      <div id="locmap" style="display:none;height:320px;border-radius:12px;overflow:hidden"></div></div>"""

FINDME_JS = """<script>
(function(){
  var btn=document.getElementById('findme'),msg=document.getElementById('findme_msg');
  var codeEl=document.getElementById('airport_code'),cityEl=document.getElementById('city');
  if(!btn||!codeEl||!cityEl)return;
  function say(t){ if(msg)msg.textContent=t; }
  // Container for the airport list (created once).
  var list=document.createElement('div'); list.id='nearby_airports';
  msg.parentNode.insertBefore(list, msg.nextSibling);
  btn.addEventListener('click',function(){
    if(!navigator.geolocation){ say('Location is not supported on this device. Type the airport code instead.'); return; }
    btn.disabled=true; var orig=btn.textContent; btn.textContent='Locating…';
    list.innerHTML='';
    function done(){ btn.disabled=false; btn.textContent=orig; }
    function onPos(pos){
      fetch('/nearby-airports?lat='+pos.coords.latitude+'&lon='+pos.coords.longitude+'&radius=20')
        .then(function(r){ return r.json(); })
        .then(function(d){
          var aps=d.airports||[];
          if(!aps.length){ say('No airports within 50 miles. Type the airport code instead.'); done(); return; }
          say('Airports near you (tap one):');
          var html='<div style="margin-top:8px">';
          aps.forEach(function(a){
            html+='<button type="button" class="ap-pick ap-chip" data-code="'+a.code+'" data-city="'+a.city.replace(/"/g,'&quot;')+'"><strong>'+a.code+'</strong> &middot; '+a.name+' &middot; '+a.distance_mi+' mi</button>';
          });
          html+='</div>';
          list.innerHTML=html;
          list.querySelectorAll('.ap-pick').forEach(function(b){
            b.addEventListener('click',function(){
              codeEl.value=b.dataset.code; cityEl.value=b.dataset.city; cityEl.dataset.auto='1';
              say('Selected '+b.dataset.code+'.');
              list.innerHTML='';
            });
          });
          done();
        })
        .catch(function(){ say('Lookup failed. Type the airport code instead.'); done(); });
    }
    function onErr(err){
      var why=err.code===1?'permission denied':err.code===2?'unavailable':err.code===3?'timed out':'unavailable';
      say('Could not get your location ('+why+'). Type the airport code instead.');
      done();
    }
    var fresh=false;
    function onFail(err){ if((err&&err.code===1)||fresh){ onErr(err); return; } fresh=true; navigator.geolocation.getCurrentPosition(onPos,onErr,{enableHighAccuracy:true,timeout:20000,maximumAge:0}); }
    navigator.geolocation.getCurrentPosition(onPos,onFail,{enableHighAccuracy:false,timeout:8000,maximumAge:300000});
  });
})();
</script>"""

# City dropdown: picking a state loads that state's cities into the city <select>.
CITY_DROPDOWN_JS = """<script>
(function(){
  var stateEl=document.getElementById('state'),cityEl=document.getElementById('city');
  var suggEl=document.getElementById('city_suggest');
  if(!stateEl||!cityEl)return;
  var allCities=[];
  function showSuggest(){
    if(!suggEl)return;
    var q=cityEl.value.trim().toLowerCase();
    if(!q||!allCities.length){ suggEl.innerHTML=''; return; }
    var matches=[];
    for(var i=0;i<allCities.length&&matches.length<8;i++){
      if(allCities[i].toLowerCase().indexOf(q)===0)matches.push(allCities[i]);
    }
    if(!matches.length){ suggEl.innerHTML=''; return; }
    var html='';
    matches.forEach(function(c){
      html+='<button type="button" class="city-opt ap-chip" data-city="'+c.replace(/"/g,'&quot;')+'">'+c+'</button>';
    });
    suggEl.innerHTML=html;
    suggEl.querySelectorAll('.city-opt').forEach(function(b){
      b.addEventListener('click',function(){
        cityEl.value=b.dataset.city;
        suggEl.innerHTML='';
        cityEl.dispatchEvent(new Event('change',{bubbles:true}));
      });
    });
  }
  function loadCities(keep){
    var state=stateEl.value.trim();
    if(!state){ allCities=[]; if(suggEl)suggEl.innerHTML=''; return; }
    fetch('/cities-in-state?state='+encodeURIComponent(state))
      .then(function(r){ return r.json(); })
      .then(function(d){
        allCities=d.cities||[];
        if(keep){ cityEl.value=keep; }
      })
      .catch(function(){});
  }
  stateEl.addEventListener('change',function(){ cityEl.value=''; allCities=[]; loadCities(null); });
  cityEl.addEventListener('input',showSuggest);
  cityEl.addEventListener('focus',showSuggest);
  document.addEventListener('click',function(e){
    if(suggEl&&!suggEl.contains(e.target)&&e.target!==cityEl)suggEl.innerHTML='';
  });
  // If the state is already set (edit form), load its cities now.
  if(stateEl.value.trim())loadCities(null);
  // Exposed for the airport-code autofill, which sets state + city together.
  window.loadCitiesForState=loadCities;
})();
</script>"""

CITY_AIRPORTS_JS = """<script>
(function(){
  var cityEl=document.getElementById('city'),codeEl=document.getElementById('airport_code');
  var stateEl=document.getElementById('state'),box=document.getElementById('city_airports');
  if(!cityEl||!codeEl||!box)return;
  var timer=null;
  function lookup(){
    var city=cityEl.value.trim(),state=stateEl?stateEl.value.trim():'';
    if(city.length<3||!state){ box.innerHTML=''; return; }
    fetch('/airports-near-city?city='+encodeURIComponent(city)+'&state='+encodeURIComponent(state))
      .then(function(r){ return r.json(); })
      .then(function(d){
        var aps=d.airports||[];
        if(!aps.length){
          if(state && !d.verified){ box.innerHTML='<p class="muted" style="margin:8px 0">Could not find '+city+' in that state — check the spelling.</p>'; }
          else { box.innerHTML=''; }
          return;
        }
        var html='<p class="muted" style="margin:8px 0 4px">Airports near '+city+(state?', '+state:'')+' (tap one):</p>';
        aps.forEach(function(a){
          html+='<button type="button" class="city-ap ap-chip" data-code="'+a.code+'" data-city="'+a.city.replace(/"/g,'&quot;')+'"><strong>'+a.code+'</strong> &middot; '+a.name+' &middot; '+a.distance_mi+' mi</button>';
        });
        box.innerHTML=html;
        box.querySelectorAll('.city-ap').forEach(function(b){
          b.addEventListener('click',function(){
            codeEl.value=b.dataset.code; cityEl.value=b.dataset.city;
            box.innerHTML='';
          });
        });
      })
      .catch(function(){ box.innerHTML=''; });
  }
  cityEl.addEventListener('input',function(){ clearTimeout(timer); timer=setTimeout(lookup,500); });
  cityEl.addEventListener('change',lookup);
  if(stateEl)stateEl.addEventListener('change',lookup);
})();
</script>"""

# Rendition check-in design: when the typed airport code resolves, show the
# verified airport in a green result box; the "Code · City · State agree"
# badge appears only when the form's city and state actually match the
# dataset values for that code. Display only — the server still verifies
# code/city/state on submit (verify_checkin), unchanged.
AIRPORT_RESULT_JS = """<script>
(function(){
  var codeEl=document.getElementById('airport_code'),cityEl=document.getElementById('city');
  var stateEl=document.getElementById('state'),box=document.getElementById('airport_result');
  if(!codeEl||!box)return;
  function escHtml(s){return String(s==null?'':s).replace(/[&<>"']/g,function(c){return {"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c];});}
  var info=null,seq=0;
  function render(){
    var code=codeEl.value.trim().toUpperCase();
    if(!info||info.code!==code){ box.innerHTML=''; return; }
    var cityOk=!!(cityEl&&cityEl.value.trim().toLowerCase()===String(info.city||'').toLowerCase());
    var stateOk=!!(info.state&&stateEl&&stateEl.value.trim().toUpperCase()===String(info.state).toUpperCase());
    var badge=(cityOk&&stateOk)?'<span class="check-badge">✓ Code · City · State agree</span>':'';
    var meta=escHtml(info.city)+(info.state?', '+escHtml(info.state):'');
    if(cityEl&&cityEl.dataset.auto==='1')meta+=' · City & state auto-filled';
    box.innerHTML='<div class="airport-result"><div class="ar-top"><span class="ar-code">'+escHtml(info.code)+'</span>'+badge+'</div>'
      +'<div class="ar-name">'+escHtml(info.name)+'</div>'
      +'<div class="ar-meta">'+meta+'</div></div>';
  }
  function lookup(){
    var code=codeEl.value.trim().toUpperCase();
    if(code.length<3){ info=null; render(); return; }
    var my=++seq;
    fetch('/airport-info?code='+encodeURIComponent(code)).then(function(r){return r.ok?r.json():null;}).then(function(d){
      if(my!==seq)return;
      info=(d&&d.code===code)?d:null;
      render();
      setTimeout(render,700);
    }).catch(function(){});
  }
  codeEl.addEventListener('input',lookup);
  codeEl.addEventListener('change',lookup);
  if(cityEl){ cityEl.addEventListener('input',render); cityEl.addEventListener('change',render); }
  if(stateEl){ stateEl.addEventListener('change',render); }
  document.addEventListener('click',function(e){
    var t=e.target;
    if(t&&t.closest&&t.closest('.ap-pick,.city-ap,.city-opt'))setTimeout(lookup,60);
  });
  lookup();
})();
</script>"""

TZ_JS = ("<script>(function(){try{var z=Intl.DateTimeFormat().resolvedOptions().timeZone;"
         "if(!z)return;var m=document.cookie.match(/(?:^|;\\s*)tz=([^;]*)/);"
         "if(m&&decodeURIComponent(m[1])===z)return;"
         "document.cookie='tz='+encodeURIComponent(z)+';path=/;max-age=31536000;SameSite=Lax';"
         "try{if(!sessionStorage.getItem('tzr')){sessionStorage.setItem('tzr','1');location.reload();}}catch(e){}"
         "}catch(e){}})();</script>")

OG_HEAD = ('<meta name="description" content="Crew-rated hotels, restaurants, attractions and FBOs near the airport, reviewed by pilots — plus see which friends are in the area. Free, for pilots and crew.">'
           '<meta property="og:type" content="website">'
           '<meta property="og:site_name" content="BtwnFlghts">'
           '<meta property="og:title" content="BtwnFlghts — Where pilots share real layover intel">'
           '<meta property="og:description" content="Crew-rated hotels, restaurants, attractions and FBOs near the airport, reviewed by pilots — plus see which friends are in the area. Free, for pilots and crew.">'
           '<meta property="og:url" content="https://btwnflghts.com/">'
           '<meta property="og:image" content="https://btwnflghts.com/static/og-image2.jpg">'
           '<meta property="og:image:width" content="1200">'
           '<meta property="og:image:height" content="630">'
           '<meta name="twitter:card" content="summary_large_image">'
           '<meta name="twitter:title" content="BtwnFlghts — Where pilots share real layover intel">'
           '<meta name="twitter:description" content="Crew-rated hotels, restaurants, attractions and FBOs near the airport, reviewed by pilots — plus see which friends are in the area. Free, for pilots and crew.">'
           '<meta name="twitter:image" content="https://btwnflghts.com/static/og-image2.jpg">')


def gmaps_bootstrap():
    """Google Maps JavaScript API loader, emitted once per page before the
    map scripts. Carries the browser key (referrer-locked to
    btwnflghts.com, Maps JavaScript API only — public by design) and a
    window.__gmapsLoad(cb): cb(true) once the API is ready, cb(false) on
    any failure (blocked load, auth error, 8s timeout), so every map can
    fall back to Leaflet. Empty string when no key is configured, which
    keeps Leaflet the only provider."""
    key = os.environ.get("GOOGLE_MAPS_BROWSER_KEY") or ""
    if not key:
        return ""
    return ("<script>window.__gmapsKey='" + key + "';"
            "window.__gmapsState=0;window.__gmapsCbs=[];"
            "window.__gmapsLoad=function(cb){"
            "if(window.__gmapsState===2){cb(true);return;}"
            "if(window.__gmapsState===3){cb(false);return;}"
            "window.__gmapsCbs.push(cb);"
            "if(window.__gmapsState===1)return;"
            "window.__gmapsState=1;"
            "var done=function(ok){if(window.__gmapsState===3)return;"
            "window.__gmapsState=ok?2:3;"
            "var c=window.__gmapsCbs;window.__gmapsCbs=[];"
            "c.forEach(function(f){try{f(ok);}catch(e){}});};"
            "window.__gmapsReady=function(){done(true);};"
            "window.gm_authFailure=function(){done(false);};"
            "var s=document.createElement('script');"
            "s.src='https://maps.googleapis.com/maps/api/js?key='+encodeURIComponent(window.__gmapsKey)+'&v=weekly&callback=__gmapsReady';"
            "s.onerror=function(){done(false);};"
            "document.head.appendChild(s);"
            "setTimeout(function(){if(window.__gmapsState===1)done(false);},8000);"
            "};</script>")


MENU_JS = """
<script>
(function(){
  var btn = document.getElementById('menu_btn');
  var panel = document.getElementById('menu_panel');
  if(!btn || !panel) return;
  btn.addEventListener('click', function(e){
    e.stopPropagation();
    var open = panel.hidden;
    panel.hidden = !open;
    btn.setAttribute('aria-expanded', open ? 'true' : 'false');
  });
  document.addEventListener('click', function(e){
    if(!panel.hidden && !panel.contains(e.target)){ panel.hidden = true; btn.setAttribute('aria-expanded', 'false'); }
  });
})();
</script>
"""


def _menu_html(user, title):
    """The global Menu panel (Bobby's design, 2026-12-10): every main page
    one tap from any page. Tiles carry the same counts as elsewhere —
    pending friend requests on Friends, unread on Messages — and the
    current page's tile is lit. FBOs live on Home, so that tile anchors
    to the Home FBO card."""
    try:
        db = get_db()
        unread = _dm_unread_count(user["id"]) + _group_unread_count(user["id"])
    except Exception:
        unread = 0
    try:
        db = get_db()
        pending = db.execute(
            "SELECT COUNT(*) AS n FROM friend_requests WHERE to_user_id = ?",
            (user["id"],)).fetchone()["n"]
    except Exception:
        pending = 0
    items = [
        ("home", "🏠", "Home", url_for("index"), 0),
        ("checkin", "📍", "Check-In", url_for("board"), 0),
        ("hotels", "🛏", "Hotels", url_for("hotels"), 0),
        ("restaurants", "🍽", "Restaurants", url_for("restaurants"), 0),
        ("attractions", "🎡", "Attractions", url_for("attractions"), 0),
        ("friends", "👥", "Friends", url_for("friends"), pending),
        ("messages", "💬", "Messages", url_for("messages"), unread),
        ("profile", "👤", "My Profile", url_for("profile"), 0),
        ("myreviews", "⭐", "My Reviews", url_for("my_reviews"), 0),
        ("lounge", "🛋️", "Crew Lounge", url_for("lounge_home"), 0),
    ]
    active = {"Home": "home", "Check-In": "checkin", "Hotels": "hotels",
              "Restaurants": "restaurants", "Attractions": "attractions",
              "Friends": "friends", "Messages": "messages",
              "My Profile": "profile", "My Reviews": "myreviews",
              "Crew Lounge": "lounge"}.get(title, "")
    tiles = "".join(
        f'<a class="menu-tile{" on" if key == active else ""}" href="{href}">'
        f'<span class="mi">{icon}</span>{label}'
        + (f'<span class="menu-badge">{badge}</span>' if badge else "")
        + '</a>'
        for key, icon, label, href, badge in items)
    return (f'<div id="menu_panel" class="menu-panel" hidden><div class="menu-grid">{tiles}</div>'
            '<div class="menu-foot"><a href="/how-it-works">How BtwnFlghts works</a> · '
            '<a href="/privacy">Privacy</a> · <a href="/terms">Terms</a></div></div>')


# Site-wide back button (Bobby, 2026-12-26): every page except Home gets
# one, at the top of the content. Pages whose body already carries a
# clear contextual back control keep theirs only: the lounge topic
# view's "Back to <lounge>" (lg-back), the mobile lounge page's "All
# lounges", the message threads' chevron (mc-back), the admin user
# page's "Back to admin", the group members page's "Back to the
# conversation", the auth utility pages' "Back to log in", and the
# public info pages' _PUBLIC_BACK when signed out. The lounge is the
# one two-state case: its pages carry the standard button too, but the
# CSS hides it on phone widths while a lounge is open (.lg-open), where
# the "All lounges" link is the back control instead.
# The pill is a plain Home link on EVERY page (Bobby, 2026-12-30,
# "make sure its consistent thru out the app"). It used to walk
# browser history (BACK_BTN_HTML, kept below for reference), but where
# a page is reached through an in-page back control — the lounge
# selector after "All lounges" (2026-12-28), the Messages list after a
# thread's chevron (2026-12-30) — history.back() walked back INTO the
# page just left and the two screens looped. One tap Home, everywhere,
# is the consistent rule; contextual controls handle returns within a
# section.
BACK_BTN_HTML = ('<div class="bf-backrow"><a class="bf-backbtn" href="/" '
                 'onclick="if(document.referrer.indexOf(location.origin)===0'
                 '&&window.history.length>1){window.history.back();return false;}">'
                 '&larr; Back</a></div>')
BACK_BTN_HOME_HTML = ('<div class="bf-backrow"><a class="bf-backbtn" href="/">'
                      '&larr; Back</a></div>')
_OWN_BACK_MARKERS = ("lg-back", "mc-back", "← Back",
                     "Back to log in", "&larr; Back")


def page(title, user, body, flash=None, error=None, chat=False):
    msg = f'<div class="flash">{flash}</div>' if flash else ""
    err = f'<div class="error">{error}</div>' if error else ""
    chrome, after = "", ""
    wrap_cls = "wrap wrap-wide" if title in ("Home", "Messages", "Crew Lounge") else "wrap"
    if user:
        if chat:
            wrap_cls += " wrap-chat"
        sound_btn = ('<button id="sound_toggle" class="icon-btn" onclick="pccToggleSound(this)" title="Check-in and message sounds">🔔</button>')
        theme_btn = ('<button id="theme_toggle" class="icon-btn" onclick="pccToggleTheme(this)" title="Switch light / dark">☀️</button>')
        avatar = _topbar_avatar(user)
        logout_btn = f'<a href="{url_for("logout")}" class="logout_link topbar-logout">Log out</a>'
        menu_btn = ('<button type="button" id="menu_btn" class="menu-btn" '
                    'aria-haspopup="true" aria-expanded="false">☰ Menu</button>')
        # The menu panel lives INSIDE the sticky topbar (full-width flex
        # row): as a plain in-flow sibling after the bar it rendered at
        # the top of the document, so opening it while scrolled showed
        # it off-screen and the Menu tap looked dead (Bobby's report,
        # 2027-01-02). Inside the sticky bar it opens under the header
        # at any scroll position.
        chrome = (f'<div class="topbar">'
                  f'<a href="{url_for("index")}" class="brand-logo"><img class="logo-dark-img" src="/static/logo-words.webp" alt="BtwnFlghts"><img class="logo-light-img" src="/static/logo-words-light.webp?v=4" alt="BtwnFlghts"><span class="brand-tag">&ldquo;Life Happens Between Flights.&rdquo;</span></a>'
                  f'{menu_btn}'
                  f'<div class="topbar-right">{sound_btn}{theme_btn}<span class="topbar-div"></span>{avatar}{logout_btn}</div>'
                  f'{_menu_html(user, title)}'
                  f'</div>')
        after = (f'{gmaps_bootstrap()}{MINIMAP_JS}'
                 '<script>if("serviceWorker" in navigator){navigator.serviceWorker.register("/sw.js");}</script>'
                 f'{NATIVE_PUSH_JS}'
                 f'{MENU_JS}'
                 f'{SOUND_JS}'
                 f'{RESULT_SEARCH_JS}'
                 f'{THEME_JS}'
                 f'{MAP_TOGGLE_JS}'
                 f'{AVATAR_JS}')
    pwa_head = ('<link rel="manifest" href="/manifest.json">'
                '<link rel="apple-touch-icon" href="/apple-touch-icon.png">'
                '<meta name="theme-color" content="#071B2E">'
                '<meta name="mobile-web-app-capable" content="yes">'
                '<meta name="apple-mobile-web-app-capable" content="yes">'
                '<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">')
    fonts_head = ('<link rel="preconnect" href="https://fonts.googleapis.com">'
                  '<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>'
                  '<link href="https://fonts.googleapis.com/css2?family=Manrope:wght@400;600;700;800&family=Poppins:wght@500;600;700;800&display=swap" rel="stylesheet">')
    lock_cls = ' class="chat-lock"' if chat else ""
    back = ""
    if title != "Home" and not any(m in body for m in _OWN_BACK_MARKERS):
        back = BACK_BTN_HOME_HTML
    return render_template_string(f"""<!doctype html><html lang="en"{lock_cls}><head>
      <meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
      {OG_HEAD}
      {pwa_head}
      {fonts_head}
      <title>{{{{ title }}}} - BtwnFlghts</title><style>{CSS}</style>
      <script>try{{var t=localStorage.getItem('pcc_theme');if(t==='light')document.documentElement.classList.add('light');if(localStorage.getItem('pcc_map_hidden')==='1')document.documentElement.classList.add('hide-resultsmap');}}catch(e){{}}</script>{TZ_JS}</head>
      <body{lock_cls}><div class="{wrap_cls}">{chrome}{back}{msg}{err}{body}{after}<div class="page-foot" style="text-align:center;color:#7A95AD;font-size:12px;padding:20px 0 28px">© 2026 BtwnFlghts · Version 1.6<div style="font-size:13px;margin-top:6px"><a href="/how-it-works" style="color:#7A95AD">How BtwnFlghts works</a> · <a href="/privacy" style="color:#7A95AD">Privacy</a> · <a href="/terms" style="color:#7A95AD">Terms</a></div></div></div></body></html>""",
      title=title)

def esc(s):
    import html
    return html.escape(str(s or ""))


def state_dropdown(selected="", field_id="state", field_name="state"):
    """State <select> for the check-in form. selected is a 2-letter code."""
    sel = (selected or "").strip().upper()
    opts = ['<option value="">Select state</option>']
    for code, name in US_STATES:
        s = ' selected' if code == sel else ''
        opts.append(f'<option value="{code}"{s}>{name}</option>')
    return (f'<select name="{field_name}" id="{field_id}" style="display:block;width:100%">'
            + "".join(opts) + '</select>')

def stars(n):
    return "★" * int(n) + "☆" * (5 - int(n))

def _save_review_photos(db, review_id, files):
    """Store up to 5 uploaded images for a review, resized to JPEG. Returns count saved."""
    if not _PIL_OK:
        return 0
    saved = 0
    for f in files or []:
        if saved >= 5 or not f or not f.filename:
            continue
        try:
            img = Image.open(f.stream)
            img.verify()
            f.stream.seek(0)
            img = ImageOps.exif_transpose(Image.open(f.stream)).convert("RGB")
            img.thumbnail((1200, 1200))
            buf = io.BytesIO()
            img.save(buf, "JPEG", quality=72)
            db.execute("INSERT INTO photos (review_id, data) VALUES (?,?)",
                       (review_id, base64.b64encode(buf.getvalue()).decode()))
            saved += 1
        except Exception:
            continue
    return saved

def _resize_photo_b64(f, max_px):
    """Resize one uploaded image to a base64 JPEG, or None if unusable."""
    if not _PIL_OK or not f or not f.filename:
        return None
    try:
        img = Image.open(f.stream)
        img.verify()
        f.stream.seek(0)
        img = ImageOps.exif_transpose(Image.open(f.stream)).convert("RGB")
        img.thumbnail((max_px, max_px))
        buf = io.BytesIO()
        img.save(buf, "JPEG", quality=72)
        return base64.b64encode(buf.getvalue()).decode()
    except Exception:
        return None

def _avatar_info(user_id):
    """(name, has_photo, photo_ver) for avatar rendering, memoised per
    request. Never selects the profile_photo blob itself — rendering a
    page full of avatars used to haul every user's base64 photo out of
    the database once per avatar."""
    cache = getattr(g, "_avatar_info_cache", None)
    if cache is None:
        # Prime the whole cache with one skinny query: pages render
        # avatars for many users at once.
        cache = g._avatar_info_cache = {}
        for row in get_db().execute(
                "SELECT id, name, photo_ver, profile_photo IS NOT NULL AS has_photo "
                "FROM users").fetchall():
            cache[row["id"]] = (row["name"], bool(row["has_photo"]),
                                row["photo_ver"] or 0)
    if user_id not in cache:
        row = get_db().execute(
            "SELECT name, photo_ver, profile_photo IS NOT NULL AS has_photo "
            "FROM users WHERE id=?", (user_id,)).fetchone()
        cache[user_id] = None if row is None else (
            row["name"], bool(row["has_photo"]), row["photo_ver"] or 0)
    return cache[user_id]


def _photo_url(user_id, ver):
    """Versioned profile-photo URL: the version changes whenever the
    photo does, so browsers may cache each version indefinitely."""
    return url_for("profile_photo", user_id=user_id, v=ver)


def _avatar_html(user_id, size=36, lazy=False):
    """Round profile photo, or a circle with the user's first initial."""
    info = _avatar_info(user_id)
    if info is None:
        return ""
    name, has_photo, ver = info
    initial = esc((name or "?").strip()[:1].upper() or "?")
    st = (f"width:{size}px;height:{size}px;border-radius:50%;object-fit:cover;"
          f"vertical-align:middle;margin-right:6px;")
    if has_photo:
        lz = ' loading="lazy"' if lazy else ""
        return (f'<img src="{_photo_url(user_id, ver)}" alt=""{lz} '
                f'style="{st}cursor:pointer" title="Tap to enlarge" onclick="showAvatar(this.src,event)">')
    return (f'<span style="display:inline-flex;align-items:center;justify-content:center;'
            f'{st}background:#16334D;color:#F1F5F9;font-weight:700">{initial}</span>')


def _topbar_avatar(user):
    """Round profile photo (or first-initial circle) linking to My Profile."""
    try:
        info = _avatar_info(user["id"])
    except Exception:
        info = None
    if info and info[1]:
        inner = f'<img src="{_photo_url(user["id"], info[2])}" alt="My Profile">'
    else:
        initial = esc((user["name"] or "?").strip()[:1].upper() or "?")
        inner = f'<span class="avatar-initial">{initial}</span>'
    return f'<a href="{url_for("profile")}" class="avatar-link" title="My Profile">{inner}</a>'


def review_photos_html(review_id):
    rows = get_db().execute("SELECT id FROM photos WHERE review_id=? ORDER BY id", (review_id,)).fetchall()
    if not rows:
        return ""
    thumbs = "".join(
        f'<a href="{url_for("photo", photo_id=r["id"])}" target="_blank" rel="noopener">'
        f'<img src="{url_for("photo", photo_id=r["id"])}" alt="Review photo" loading="lazy"></a>'
        for r in rows)
    return f'<div class="thumbs">{thumbs}</div>'

MINIMAP_JS = """
<script>
(function(){
  var singles=document.querySelectorAll('.minimap');
  var multis=document.querySelectorAll('.resultsmap');
  if(!singles.length&&!multis.length)return;
  function tiles(m){
    L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'© OpenStreetMap contributors'}).addTo(m);
  }
  function escHtml(s){return String(s).replace(/[&<>"']/g,function(c){return {"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c];});}
  function initGoogle(){
    singles.forEach(function(d){
      var lat=parseFloat(d.getAttribute('data-lat')),lon=parseFloat(d.getAttribute('data-lon'));
      if(!isFinite(lat)||!isFinite(lon))return;
      var m=new google.maps.Map(d,{center:{lat:lat,lng:lon},zoom:15,disableDefaultUI:true,gestureHandling:'cooperative',clickableIcons:false});
      d._gmap=m;
      new google.maps.Marker({position:{lat:lat,lng:lon},map:m});
    });
    multis.forEach(function(d){
      var markers;
      try{markers=JSON.parse(d.getAttribute('data-markers'));}catch(e){return;}
      if(!markers||!markers.length)return;
      var m=new google.maps.Map(d,{center:{lat:markers[0].lat,lng:markers[0].lon},zoom:12,disableDefaultUI:true,gestureHandling:'cooperative',clickableIcons:false});
      d._gmap=m;
      var bounds=new google.maps.LatLngBounds();
      var iw=new google.maps.InfoWindow();
      var n=0;
      markers.forEach(function(p){
        if(!isFinite(p.lat)||!isFinite(p.lon))return;
        var pos={lat:p.lat,lng:p.lon};
        var mk;
        if(p.you){
          mk=new google.maps.Marker({position:pos,map:m,icon:{path:google.maps.SymbolPath.CIRCLE,scale:11,fillColor:'#2196F3',fillOpacity:1,strokeColor:'#ffffff',strokeWeight:3}});
          mk.addListener('click',function(){iw.setContent('You are here');iw.open(m,mk);});
        }else{
          var opts={position:pos,map:m};
          if(p.num)opts.label={text:String(p.num),color:'#ffffff',fontWeight:'700',fontSize:'13px'};
          mk=new google.maps.Marker(opts);
          (function(mm,name){mm.addListener('click',function(){iw.setContent(escHtml(name));iw.open(m,mm);});})(mk,p.name||'');
        }
        bounds.extend(pos); n++;
      });
      if(n>1)m.fitBounds(bounds,24);
    });
  }
  function initLeaflet(){
    singles.forEach(function(d){
      var lat=parseFloat(d.getAttribute('data-lat')),lon=parseFloat(d.getAttribute('data-lon'));
      if(!isFinite(lat)||!isFinite(lon))return;
      var m=L.map(d,{zoomControl:false}).setView([lat,lon],15);
      d._leaflet=m;
      tiles(m);
      L.marker([lat,lon]).addTo(m);
      m.scrollWheelZoom.disable();
      setTimeout(function(){m.invalidateSize();},150);
    });
    multis.forEach(function(d){
      var markers;
      try{markers=JSON.parse(d.getAttribute('data-markers'));}catch(e){return;}
      if(!markers||!markers.length)return;
      var m=L.map(d,{zoomControl:false}).setView([markers[0].lat,markers[0].lon],12);
      d._leaflet=m;
      tiles(m);
      var bounds=[];
      markers.forEach(function(p){
        if(!isFinite(p.lat)||!isFinite(p.lon))return;
        if(p.you){
          L.marker([p.lat,p.lon],{icon:L.divIcon({className:"you-pin-wrap",html:'<div class="you-pin-shape"></div>',iconSize:[28,28],iconAnchor:[14,28]})}).addTo(m).bindPopup("You are here");
        }else{
          var num=p.num?String(p.num):"";
          if(num){
            L.marker([p.lat,p.lon],{icon:L.divIcon({className:"num-pin-wrap",html:'<div class="num-pin">'+escHtml(num)+'</div>',iconSize:[28,28],iconAnchor:[14,28]})}).addTo(m).bindPopup(escHtml(p.name));
          }else{
            L.marker([p.lat,p.lon]).addTo(m).bindPopup(escHtml(p.name));
          }
        }
        bounds.push([p.lat,p.lon]);
      });
      if(bounds.length>1)m.fitBounds(bounds,{padding:[24,24]});
      m.scrollWheelZoom.disable();
      setTimeout(function(){m.invalidateSize();},150);
    });
  }
  function leafletStart(){
    if(window.L&&window.L.map){initLeaflet();return;}
    var l=document.createElement('link');l.rel='stylesheet';l.href='https://unpkg.com/leaflet@1.9.4/dist/leaflet.css';document.head.appendChild(l);
    var s=document.createElement('script');s.src='https://unpkg.com/leaflet@1.9.4/dist/leaflet.js';s.onload=initLeaflet;document.head.appendChild(s);
  }
  // Google Maps first when the browser key is set; Leaflet on any failure.
  if(window.__gmapsLoad){
    window.__gmapsLoad(function(ok){
      if(ok){ try{ initGoogle(); }catch(e){ leafletStart(); } }
      else leafletStart();
    });
  } else leafletStart();
})();
</script>
"""

RESULT_SEARCH_JS = """
<script>
(function(){
  var box = document.getElementById("result_search");
  if(!box) return;
  var list = document.getElementById("result_list");
  var saved = document.querySelectorAll("#saved_list .review-card");
  var count = document.getElementById("result_count");
  var none = document.getElementById("result_none");
  var mode = "contains";
  var modeBtns = document.querySelectorAll(".rs-mode");
  function paintModes(){
    for(var i = 0; i < modeBtns.length; i++){
      var on = modeBtns[i].getAttribute("data-mode") === mode;
      modeBtns[i].style.background = on ? "#0072C6" : "";
      modeBtns[i].style.color = on ? "#fff" : "";
      modeBtns[i].style.borderColor = on ? "#0072C6" : "";
    }
  }
  function norm(s){
    return (s || "").trim().toLowerCase().replace(/\s+/g, " ");
  }
  function hitName(name, q, words){
    if(mode === "exact"){
      return !q || name.indexOf(q) === 0;
    }
    for(var w = 0; w < words.length; w++){
      if(name.indexOf(words[w]) < 0) return false;
    }
    return true;
  }
  // Saved pilot reviews are fully rendered server-side: filter in place,
  // in lockstep with the results filter (unchanged behavior).
  function runSaved(q, words){
    for(var s = 0; s < saved.length; s++){
      saved[s].style.display = hitName(norm(saved[s].getAttribute("data-name")), q, words) ? "" : "none";
    }
  }
  // Sort + filter chips above the results (Business Discovery tools).
  // State is shared by both run() paths below; bindTools(run) wires the
  // chips once the branch's run() exists. Every chip acts on fields the
  // rows actually carry — no chip exists for data no source provides.
  var sortKey = "near", priceSel = "", crewOnly = false, savedOnly = false;
  function metaOf(m){
    m = m || {};
    return {d: (m.d === null || m.d === undefined || m.d === "") ? 9999 : (parseFloat(m.d) || 9999),
            r: (m.r === null || m.r === undefined || m.r === "") ? -1 : (parseFloat(m.r) || 0),
            c: parseInt(m.c || 0, 10) || 0,
            p: m.p || "", w: m.w ? 1 : 0, s: m.s ? 1 : 0};
  }
  function metaOfCard(card){
    return metaOf({d: card.getAttribute("data-dist"), r: card.getAttribute("data-rating"),
                   c: card.getAttribute("data-reviews"), p: card.getAttribute("data-price"),
                   w: card.getAttribute("data-crew") === "1", s: card.getAttribute("data-saved") === "1"});
  }
  function passChips(m){
    if(priceSel && m.p !== priceSel) return false;
    if(crewOnly && !m.w) return false;
    if(savedOnly && !m.s) return false;
    return true;
  }
  function chipsOn(){ return !!(priceSel || crewOnly || savedOnly); }
  function cmpMeta(a, b){
    if(sortKey === "rated" && b.r !== a.r) return b.r - a.r;
    if(sortKey === "reviewed" && b.c !== a.c) return b.c - a.c;
    return a.d - b.d;
  }
  function paintChips(sel, val, attr){
    var btns = document.querySelectorAll(sel);
    for(var i = 0; i < btns.length; i++){
      btns[i].classList.toggle("on", btns[i].getAttribute(attr) === val);
    }
  }
  function bindTools(run){
    var sorts = document.querySelectorAll(".rs-sort");
    for(var i = 0; i < sorts.length; i++){
      sorts[i].addEventListener("click", function(){
        sortKey = this.getAttribute("data-sort");
        paintChips(".rs-sort", sortKey, "data-sort");
        run();
      });
    }
    var prices = document.querySelectorAll(".rs-price");
    for(var j = 0; j < prices.length; j++){
      prices[j].addEventListener("click", function(){
        priceSel = this.getAttribute("data-price") || "";
        paintChips(".rs-price", priceSel, "data-price");
        run();
      });
    }
    var chips = document.querySelectorAll(".rs-chip");
    for(var k = 0; k < chips.length; k++){
      chips[k].addEventListener("click", function(){
        var f = this.getAttribute("data-filter");
        if(f === "crew") crewOnly = !crewOnly;
        if(f === "saved") savedOnly = !savedOnly;
        this.classList.toggle("on", f === "crew" ? crewOnly : savedOnly);
        run();
      });
    }
  }
  // Controls inside the result rows (bookmark, Read More, View Details),
  // delegated so chunk-appended rows work too. A bookmark tap does only
  // its own action — it never follows the row's links.
  function setFavVisual(btn, on){
    btn.classList.toggle("on", !!on);
    btn.setAttribute("aria-pressed", on ? "true" : "false");
    var card = btn.closest(".result-card");
    if(card) card.setAttribute("data-saved", on ? "1" : "0");
  }
  document.addEventListener("click", function(e){
    var t = e.target;
    if(!t || !t.closest) return;
    var more = t.closest(".xr-more-btn");
    if(more){
      var quote = more.closest(".xc-quote");
      if(quote){
        var full = quote.querySelector(".xr-q-full");
        var prev = quote.querySelector(".xr-q-prev");
        var open = full && full.style.display !== "none";
        if(full) full.style.display = open ? "none" : "";
        if(prev) prev.style.display = open ? "" : "none";
        more.textContent = open ? "Read More" : "Read Less";
      }
      return;
    }
    var det = t.closest(".xr-details-btn");
    if(det){
      var row = det.closest(".result-card");
      var panel = row ? row.querySelector(".xr-details") : null;
      if(panel){
        var dopen = panel.style.display !== "none";
        panel.style.display = dopen ? "none" : "";
        det.textContent = dopen ? "View Details" : "Hide Details";
      }
      return;
    }
    var fav = t.closest(".fav-btn");
    if(fav){
      e.preventDefault();
      var fd = new FormData();
      fd.append("kind", fav.getAttribute("data-kind") || "");
      fd.append("name", fav.getAttribute("data-name") || "");
      fd.append("lat", fav.getAttribute("data-lat") || "");
      fd.append("lon", fav.getAttribute("data-lon") || "");
      fetch("/places/favorite", {method: "POST", body: fd, credentials: "same-origin"})
        .then(function(resp){ return resp.json(); })
        .then(function(out){
          if(!out || typeof out.saved !== "boolean") return;
          setFavVisual(fav, out.saved);
          if(window.__rsFavSync) window.__rsFavSync(fav, out.saved);
          if(savedOnly && window.__rsRun) window.__rsRun();
        })
        .catch(function(){});
    }
  });
  function wire(run){
    for(var b = 0; b < modeBtns.length; b++){
      modeBtns[b].addEventListener("click", function(){
        mode = this.getAttribute("data-mode");
        paintModes();
        run();
      });
    }
    paintModes();
    box.addEventListener("input", run);
  }
  var dataEl = document.getElementById("result_data");
  var data = null;
  if(dataEl){
    try{ data = JSON.parse(dataEl.textContent); }catch(e){ data = null; }
  }
  if(!data || !data.cards || !data.cards.length){
    // Legacy path: small result sets and the FBO list render in full
    // server-side — filter the DOM cards directly, as before.
    var cards = list ? list.querySelectorAll(".result-card") : [];
    function run(){
      var q = norm(box.value);
      var words = q ? q.split(" ") : [];
      runSaved(q, words);
      if(!cards.length){
        if(count)count.textContent="";
        if(none)none.style.display="none";
        return;
      }
      var shown = 0;
      for(var i = 0; i < cards.length; i++){
        var h = hitName(norm(cards[i].getAttribute("data-name")), q, words) && passChips(metaOfCard(cards[i]));
        cards[i].style.display = h ? "" : "none";
        if(h) shown++;
      }
      // Reorder the full set by the chosen sort (hidden cards keep
      // their relative places; the visible sequence follows the sort).
      var arr = Array.prototype.slice.call(cards);
      arr.sort(function(a, b){ return cmpMeta(metaOfCard(a), metaOfCard(b)); });
      for(var j = 0; j < arr.length; j++){
        if(arr[j].parentNode) arr[j].parentNode.appendChild(arr[j]);
      }
      var isFbo = list && list.querySelector(".fbo-list");
      if(count) count.textContent = (q || chipsOn()) ? ("Showing " + shown + " of " + cards.length + " places") : (isFbo ? "" : (cards.length + " places"));
      if(none) none.style.display = shown === 0 ? "" : "none";
    }
    wire(run);
    bindTools(run);
    window.__rsRun = run;
    run();
    return;
  }
  // Chunked path: the full result set is in `data`; only the first chunk
  // is in the DOM. Filtering applies to the full data and re-renders from
  // the filtered set; scrolling appends further chunks of the current view.
  var CHUNK = 50;
  var allNames = [];
  for(var n = 0; n < data.names.length; n++) allNames.push(norm(data.names[n]));
  var allCards = data.cards;
  var allMeta = [];
  for(var mi = 0; mi < allCards.length; mi++) allMeta.push(metaOf(data.meta ? data.meta[mi] : null));
  var view = [];
  for(var v = 0; v < allCards.length; v++) view.push(v);
  var rendered = list ? list.querySelectorAll(".result-card").length : 0;
  var sentinel = document.getElementById("result_more");
  function appendChunk(){
    if(!list) return;
    var end = Math.min(rendered + CHUNK, view.length);
    if(end <= rendered) return;
    var html = "";
    for(var i = rendered; i < end; i++) html += allCards[view[i]];
    var t = document.createElement("template");
    t.innerHTML = html;
    list.appendChild(t.content);
    rendered = end;
    syncFavs();
  }
  // Card HTML strings carry the saved state from server render time; a
  // bookmark toggled since then lives in allMeta — re-apply it whenever
  // chunks (re)enter the DOM so the button never shows a stale state.
  function syncFavs(){
    if(!list) return;
    var cs = list.querySelectorAll(".result-card");
    for(var i = 0; i < cs.length; i++){
      var idx = parseInt(cs[i].getAttribute("data-idx"), 10);
      if(isNaN(idx) || !allMeta[idx]) continue;
      cs[i].setAttribute("data-saved", allMeta[idx].s ? "1" : "0");
      var b = cs[i].querySelector(".fav-btn");
      if(b){
        b.classList.toggle("on", !!allMeta[idx].s);
        b.setAttribute("aria-pressed", allMeta[idx].s ? "true" : "false");
      }
    }
  }
  window.__rsFavSync = function(btn, on){
    var card = btn.closest(".result-card");
    if(!card) return;
    var idx = parseInt(card.getAttribute("data-idx"), 10);
    if(!isNaN(idx) && allMeta[idx]) allMeta[idx].s = on ? 1 : 0;
  };
  function pump(){
    // Append chunks while the sentinel is near the viewport (also covers
    // tall screens where the first chunk does not fill the page).
    var guard = 0;
    while(sentinel && rendered < view.length && guard < 40){
      var rect = sentinel.getBoundingClientRect();
      if(rect.top > window.innerHeight + 1200) break;
      appendChunk();
      guard++;
    }
  }
  if("IntersectionObserver" in window && sentinel){
    var io = new IntersectionObserver(function(entries){
      if(entries[0].isIntersecting) pump();
    }, {rootMargin: "1200px"});
    io.observe(sentinel);
  }
  var scrollTick = false;
  window.addEventListener("scroll", function(){
    if(scrollTick) return;
    scrollTick = true;
    window.requestAnimationFrame(function(){ scrollTick = false; pump(); });
  }, {passive: true});
  window.addEventListener("resize", pump);
  function run(){
    var q = norm(box.value);
    var words = q ? q.split(" ") : [];
    runSaved(q, words);
    view = [];
    for(var i = 0; i < allNames.length; i++){
      if(hitName(allNames[i], q, words) && passChips(allMeta[i])) view.push(i);
    }
    view.sort(function(a, b){ return cmpMeta(allMeta[a], allMeta[b]); });
    if(list) list.innerHTML = "";
    rendered = 0;
    appendChunk();
    if(count) count.textContent = (q || chipsOn()) ? ("Showing " + view.length + " of " + allCards.length + " places") : (allCards.length + " places");
    if(none) none.style.display = view.length === 0 ? "" : "none";
    pump();
  }
  wire(run);
  bindTools(run);
  window.__rsRun = run;
  if(count) count.textContent = allCards.length + " places";
  pump();
})();
</script>
"""

# Light/dark theme toggle. The app is dark by default; the choice persists
# per device in localStorage. The toggle button shows the mode it switches to.
THEME_JS = """
<script>
function pccToggleTheme(btn){
  var h=document.documentElement;
  var light=h.classList.toggle('light');
  try{localStorage.setItem('pcc_theme',light?'light':'dark');}catch(e){}
  if(btn)btn.textContent=light?'\\uD83C\\uDF19':'\\u2600\\uFE0F';
}
(function(){
  var b=document.getElementById('theme_toggle');
  if(b)b.textContent=document.documentElement.classList.contains('light')?'\\uD83C\\uDF19':'\\u2600\\uFE0F';
})();
</script>
"""

# Show/hide the results map. The choice persists per device in localStorage.
# The Leaflet map instance is kept on the div (MINIMAP_JS) so showing it
# again can re-size the map correctly.
MAP_TOGGLE_JS = """
<script>
function pccToggleMap(){
  var h=document.documentElement;
  var hidden=h.classList.toggle('hide-resultsmap');
  try{localStorage.setItem('pcc_map_hidden',hidden?'1':'0');}catch(e){}
  var b=document.getElementById('map_toggle');
  if(b)b.textContent=hidden?'Show map':'Hide map';
  if(!hidden){
    var d=document.querySelector('.resultsmap');
    if(d&&d._leaflet){d._leaflet.invalidateSize();}
    if(d&&d._gmap&&window.google&&google.maps){try{google.maps.event.trigger(d._gmap,'resize');}catch(e){}}
  }
}
(function(){
  var b=document.getElementById('map_toggle');
  if(!b)return;
  if(document.documentElement.classList.contains('hide-resultsmap'))b.textContent='Show map';
})();
// Redraw every map after a rotation or resize (iPad landscape <-> portrait):
// the map containers change size but Leaflet only re-renders when told to.
function pccInvalidateMaps(){
  document.querySelectorAll('.resultsmap,.minimap,#locmap').forEach(function(d){
    if(d&&d._leaflet){try{d._leaflet.invalidateSize();}catch(e){}}
    if(d&&d._gmap&&window.google&&google.maps){try{google.maps.event.trigger(d._gmap,'resize');}catch(e){}}
  });
}
var _pccRsz=null;
window.addEventListener('resize',function(){clearTimeout(_pccRsz);_pccRsz=setTimeout(pccInvalidateMaps,150);});
window.addEventListener('orientationchange',function(){setTimeout(pccInvalidateMaps,300);});
</script>
"""

SOUND_JS = """
<script>(function(){
var on = localStorage.getItem("pcc_sounds") !== "off";
function soundsOn(){ return localStorage.getItem("pcc_sounds") !== "off"; }
var seen = {}, lastCheckin = null, lastUnread = null, primed = false, ac = null;
var pushAlertAt = {}; /* conversation path -> time a foreground push alerted for it (poller dedupe) */
function ensureAudio(){ if(!ac){ try{ ac = new (window.AudioContext||window.webkitAudioContext)(); }catch(e){ return null; } } if(ac && (ac.state === "suspended" || ac.state === "interrupted")){ var p = ac.resume(); if(p && p.catch){ p.catch(function(){}); } } return ac; }
["pointerdown", "touchend", "keydown"].forEach(function(ev){ document.addEventListener(ev, function(){ ensureAudio(); }, {once: true, passive: true}); });
function tone(f, delay, dur, vol){ var ctx = ensureAudio(); if(!ctx || ctx.state !== "running") return; var o = ctx.createOscillator(), g = ctx.createGain(); o.type = "sine"; o.frequency.value = f; var t = ctx.currentTime + delay; g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(vol || 0.25, t + 0.02); g.gain.exponentialRampToValueAtTime(0.0001, t + dur); o.connect(g); g.connect(ctx.destination); o.start(t); o.stop(t + dur + 0.05); }
function sendTone(){ var ctx = ensureAudio(); if(!ctx || ctx.state !== "running") return; var o = ctx.createOscillator(), g = ctx.createGain(); o.type = "sine"; var t = ctx.currentTime; o.frequency.setValueAtTime(540, t); o.frequency.exponentialRampToValueAtTime(880, t + 0.09); g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(0.10, t + 0.015); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.16); o.connect(g); g.connect(ctx.destination); o.start(t); o.stop(t + 0.2); }
var SOUND_PATTERNS = {
  ding: [[1046.5, 0, 0.3]],
  chime: [[880, 0, 0.25], [1318.5, 0.12, 0.25]],
  beep: [[1200, 0, 0.12], [1200, 0.16, 0.12]],
  pop: [[660, 0, 0.15]],
  ring: [[880, 0, 0.5], [1318.5, 0.18, 0.5]],
  triple: [[523.25, 0, 0.3], [659.25, 0.15, 0.3], [783.99, 0.3, 0.3]],
  phone: [[880, 0, 0.4], [1174.66, 0.12, 0.4]],
  soft: [[523.25, 0, 0.6, 0.15], [783.99, 0.25, 0.6, 0.15]]
};
function playPattern(key){ var p = SOUND_PATTERNS[key] || SOUND_PATTERNS.ding; p.forEach(function(n){ tone(n[0], n[1], n[2], n[3]); }); }
function msgSound(){ return localStorage.getItem("pcc_msg_sound") || "chime"; }
function ringSound(){ return localStorage.getItem("pcc_ring_sound") || "phone"; }
function ring(){ playPattern(ringSound()); }
function ding(){ playPattern(msgSound()); }
function playPatternOr(key, fallback){ var ctx = ensureAudio(); if(!ctx){ if(fallback) fallback(); return; } if(ctx.state === "running"){ playPattern(key); return; } var p = null; try{ p = ctx.resume(); }catch(e){} if(p && p.then){ p.then(function(){ if(ctx.state === "running"){ playPattern(key); } else if(fallback){ fallback(); } }).catch(function(){ if(fallback) fallback(); }); } else if(fallback){ fallback(); } }
function dingOr(fallback){ playPatternOr(msgSound(), fallback); }
function ringOr(fallback){ playPatternOr(ringSound(), fallback); }
function audioAwake(){ return !!(ac && ac.state === "running"); }
window.pccSendBlip = function(){ if(soundsOn()){ sendTone(); } };
function requestSystemSound(title, body, url){
  try{
    var msg = {type:"pcc-notify", title:title, body:body, url:url};
    var sw = navigator.serviceWorker && navigator.serviceWorker.controller;
    if(sw){ sw.postMessage(msg); return; }
    if(navigator.serviceWorker && navigator.serviceWorker.ready){ navigator.serviceWorker.ready.then(function(reg){ if(reg && reg.active){ reg.active.postMessage(msg); } }).catch(function(){}); }
  }catch(_){}
}
function tag(text, url){ var b = document.getElementById("pcc_alert"); if(!b){ b = document.createElement("div"); b.id = "pcc_alert"; b.style.cssText = "position:fixed;top:50%;left:50%;transform:translate(-50%,-50%);background:#16334D;color:#fff;padding:10px 14px;border-radius:10px;z-index:9999;box-shadow:0 4px 16px rgba(0,0,0,.3);max-width:92%;text-align:center"; document.body.appendChild(b); } if(url){ b.textContent = text + "  (tap to open)"; b.onclick = function(){ b.remove(); window.location.href = url; }; } else { b.textContent = text + "  (tap to dismiss)"; b.onclick = function(){ b.remove(); }; } }
function banner(text){ tag(text, null); }
function bannerLink(text, url){ tag(text, url); }
function check(){ if(document.visibilityState !== "visible") return; fetch("/api/updates").then(function(r){ return r.json(); }).then(function(d){
if(!primed){ primed = true; lastCheckin = d.checkin_id; lastUnread = d.unread; d.friends.forEach(function(f){ seen[f.id] = 1; }); return; }
if(d.checkin_id !== lastCheckin){ lastCheckin = d.checkin_id; seen = {}; d.friends.forEach(function(f){ seen[f.id] = 1; }); lastUnread = d.unread; return; }
d.friends.forEach(function(f){ if(!seen[f.id]){ seen[f.id] = 1; if(soundsOn()){ (function(f){ ringOr(function(){ requestSystemSound(f.name + " checked in at " + f.airport + " / " + f.city, f.name + " just checked in at " + f.airport + " / " + f.city + ", where you are checked in too.", "/"); }); })(f); } banner("🔔 " + f.name + " just checked in at " + f.airport + " · " + f.city); } });
if(d.unread > lastUnread){ var target = d.latest_from_id ? "/messages/" + d.latest_from_id : "/"; var pushedAt = pushAlertAt[target]; if(pushedAt && (Date.now() - pushedAt) < 15000){ delete pushAlertAt[target]; /* a foreground push already alerted for this conversation */ } else { var watching = !!(d.latest_from_id && window.location.pathname === target); if(soundsOn() && !watching){ dingOr(function(){ requestSystemSound("BtwnFlghts", "You have a new message. Log in to read it.", target); }); } banner("💬 New message" + (d.latest_from ? " from " + d.latest_from : "")); } }
lastUnread = d.unread;
}).catch(function(){}); }
setInterval(check, 10000);
if ("serviceWorker" in navigator) {
  navigator.serviceWorker.addEventListener("message", function(ev){
    if (ev.data && ev.data.type === "pcc-push") { check(); }
  });
}
/* Native app only: a push that arrives while the app is in the foreground is
   handed to JS with NO system banner, so surface it here with the same tag +
   message sound the poller uses. On the very conversation it points to, stay
   silent (that thread's own live poller shows the message). Stamp the
   conversation so the poller does not alert a second time for it. */
(function(){ try{ if(!(window.Capacitor && Capacitor.getPlatform && Capacitor.getPlatform() !== "web" && Capacitor.Plugins && Capacitor.Plugins.PushNotifications)) return; var pn = Capacitor.Plugins.PushNotifications; if(pn.__pccFgBound) return; pn.__pccFgBound = true; pn.addListener("pushNotificationReceived", function(n){ try{ var data = (n && n.data) || {}; var url = data.url || data.path || (n && n.url) || ""; if(typeof url !== "string" || url.indexOf("/messages/") !== 0) return; if(window.location.pathname === url) return; pushAlertAt[url] = Date.now(); if(soundsOn()){ dingOr(function(){ requestSystemSound("BtwnFlghts", "You have a new message. Log in to read it.", url); }); } bannerLink("💬 New message", url); }catch(e){} }); }catch(e){} })();
document.addEventListener("visibilitychange", function(){ if(document.visibilityState === "visible"){ ensureAudio(); check(); } });
try{ if(window.Capacitor && Capacitor.getPlatform && Capacitor.getPlatform() !== "web"){ ensureAudio(); } }catch(e){}
check();
var t = document.getElementById("sound_toggle"); if(t){ t.textContent = on ? "🔔" : "🔕"; }
window.pccToggleSound = function(btn){ on = !on; localStorage.setItem("pcc_sounds", on ? "on" : "off"); btn.textContent = on ? "🔔" : "🔕"; };
window.pccTestSound = function(which){ var id = which === "msg" ? "msg_sound" : "ring_sound"; var el = document.getElementById(id); playPattern(el ? el.value : (which === "msg" ? msgSound() : ringSound())); };
var ms = document.getElementById("msg_sound"); if(ms){ ms.value = msgSound(); ms.addEventListener("change", function(){ localStorage.setItem("pcc_msg_sound", ms.value); }); }
var rs = document.getElementById("ring_sound"); if(rs){ rs.value = ringSound(); rs.addEventListener("change", function(){ localStorage.setItem("pcc_ring_sound", rs.value); }); }
})();</script>
"""

NATIVE_PUSH_JS = """
<script>
(function(){ try{ if(!(window.Capacitor && Capacitor.getPlatform && Capacitor.getPlatform() !== "web" && Capacitor.Plugins && Capacitor.Plugins.PushNotifications)) return; var pn = Capacitor.Plugins.PushNotifications; pn.checkPermissions().then(function(res){ if(!(res && res.receive === "granted")) return; if(Capacitor.getPlatform() === "android" && pn.createChannel){ pn.createChannel({ id: "btwnflghts_alerts", name: "Messages & alerts", description: "New messages and check-in alerts", importance: 5, visibility: 1, vibration: true }).catch(function(){}); } pn.addListener("registration", function(t){ window._pccNativeToken = t.value; fetch("/push/native-subscribe", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ platform: Capacitor.getPlatform(), token: t.value }) }).catch(function(){}); }); pn.register(); }).catch(function(){}); }catch(e){} })();
</script>
"""

PUSH_JS = """
<script>
function pccB64ToU8(s){ var pad = "=".repeat((4 - s.length % 4) % 4); var b64 = (s + pad).replace(/-/g, "+").replace(/_/g, "/"); var raw = window.atob(b64); var out = new Uint8Array(raw.length); for (var i = 0; i < raw.length; i++) out[i] = raw.charCodeAt(i); return out; }
function pccPushStatus(t){ var el = document.getElementById("push_status"); if(el) el.textContent = t; }
function pccPushButtons(on){ var e = document.getElementById("push_enable"), d = document.getElementById("push_disable"); if(e) e.style.display = on ? "none" : ""; if(d) d.style.display = on ? "" : "none"; }
function pccIsIOS(){ return /iPhone|iPad|iPod/.test(navigator.userAgent) || (navigator.platform === "MacIntel" && navigator.maxTouchPoints > 1); }
function pccStandalone(){ return window.matchMedia("(display-mode: standalone)").matches || navigator.standalone === true; }
function pccNativePlugin(){ try{ if(window.Capacitor && Capacitor.getPlatform && Capacitor.getPlatform() !== "web" && Capacitor.Plugins && Capacitor.Plugins.PushNotifications) return Capacitor.Plugins.PushNotifications; }catch(e){} return null; }
var _pccNativeToken = null; var _pccNativeListening = false;
function pccNativeListen(){ if(_pccNativeListening) return; var pn = pccNativePlugin(); if(!pn) return; _pccNativeListening = true; pn.addListener("registration", function(t){ _pccNativeToken = t.value; window._pccNativeToken = t.value; fetch("/push/native-subscribe", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ platform: Capacitor.getPlatform(), token: t.value }) }).then(function(r){ if(r && r.ok){ pccPushStatus("Push notifications are on for this device."); pccPushButtons(true); } else { pccPushStatus("Couldn't turn push on — try again."); pccPushButtons(false); } }).catch(function(){ pccPushStatus("Couldn't turn push on — try again."); pccPushButtons(false); }); }); pn.addListener("registrationError", function(){ pccPushStatus("Couldn't turn push on — try again."); pccPushButtons(false); }); }
function pccNativeRefresh(){ var pn = pccNativePlugin(); pn.checkPermissions().then(function(res){ var st = res && res.receive; if(st === "granted"){ pccNativeListen(); pccPushStatus("Turning push on for this device…"); pn.register(); } else if(st === "denied"){ pccPushStatus("Notifications are blocked for BtwnFlghts — allow them in your phone's Settings, then come back here."); var e = document.getElementById("push_enable"); if(e) e.style.display = "none"; var d = document.getElementById("push_disable"); if(d) d.style.display = "none"; } else { pccPushStatus("Push notifications are off."); pccPushButtons(false); } }).catch(function(){ pccPushStatus("Push notifications are off."); pccPushButtons(false); }); }
function pccNativeChannel(){ try{ var pn = pccNativePlugin(); if(pn && Capacitor.getPlatform() === "android" && pn.createChannel){ pn.createChannel({ id: "btwnflghts_alerts", name: "Messages & alerts", description: "New messages and check-in alerts", importance: 5, visibility: 1, vibration: true }).catch(function(){}); } }catch(e){} }
function pccNativeEnable(){ var pn = pccNativePlugin(); pn.requestPermissions().then(function(res){ if(res && res.receive === "granted"){ pccNativeChannel(); pccNativeListen(); pccPushStatus("Turning push on for this device…"); return pn.register(); } pccPushStatus("Notifications not allowed."); }).catch(function(){ pccPushStatus("Couldn't turn push on — try again."); }); }
function pccNativeDisable(){ var pn = pccNativePlugin(); var tok = _pccNativeToken || window._pccNativeToken || null; pn.unregister().then(function(){ if(tok){ fetch("/push/native-unsubscribe", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ token: tok }) }).catch(function(){}); } _pccNativeToken = null; pccPushStatus("Push notifications are off."); pccPushButtons(false); }).catch(function(){ pccPushStatus("Couldn't turn push off — try again."); }); }
function pccPushRefresh(){ if(pccNativePlugin()){ pccNativeRefresh(); return; } var e=document.getElementById("push_enable"); if(pccIsIOS() && !pccStandalone()){ pccPushStatus("On iPhone or iPad: add this app to your Home Screen first (Share → Add to Home Screen), then open it from the Home Screen and turn notifications on there."); if(e) e.style.display="none"; var d=document.getElementById("push_disable"); if(d) d.style.display="none"; return; } if(!("serviceWorker" in navigator) || !("PushManager" in window)){ pccPushStatus(pccIsIOS() ? "Push notifications need iOS 16.4 or later." : "Push isn't supported in this browser."); if(e) e.style.display="none"; return; } navigator.serviceWorker.ready.then(function(reg){ return reg.pushManager.getSubscription(); }).then(function(sub){ pccPushStatus(sub ? "Push notifications are on for this device." : "Push notifications are off."); pccPushButtons(!!sub); }).catch(function(){ pccPushStatus("Push notifications are off."); pccPushButtons(false); }); }
function pccPushEnable(){ if(pccNativePlugin()){ pccNativeEnable(); return; } if(Notification.permission === "denied"){ pccPushStatus("Notifications are blocked for this site — allow them in your browser settings, then try again."); return; } Notification.requestPermission().then(function(perm){ if(perm !== "granted"){ pccPushStatus("Notifications not allowed."); return; } return fetch("/push/vapid-public-key").then(function(r){ return r.json(); }).then(function(d){ if(!d.public_key) throw new Error("no key"); return navigator.serviceWorker.ready.then(function(reg){ return reg.pushManager.subscribe({ userVisibleOnly: true, applicationServerKey: pccB64ToU8(d.public_key) }); }); }).then(function(sub){ return fetch("/push/subscribe", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(sub.toJSON()) }).then(function(){ pccPushStatus("Push notifications are on for this device."); pccPushButtons(true); }); }); }).catch(function(){ pccPushStatus("Couldn't turn push on — try again."); }); }
function pccPushDisable(){ if(pccNativePlugin()){ pccNativeDisable(); return; } navigator.serviceWorker.ready.then(function(reg){ return reg.pushManager.getSubscription(); }).then(function(sub){ if(!sub) return null; var ep = sub.endpoint; return sub.unsubscribe().then(function(){ return fetch("/push/unsubscribe", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ endpoint: ep }) }); }); }).then(function(){ pccPushStatus("Push notifications are off."); pccPushButtons(false); }).catch(function(){ pccPushStatus("Couldn't turn push off — try again."); }); }
pccPushRefresh();
</script>
"""

AVATAR_JS = """
<script>
function showAvatar(src, ev){
  if(ev){ ev.stopPropagation(); ev.preventDefault(); }
  var o = document.getElementById("avatar_overlay");
  if(!o){
    o = document.createElement("div");
    o.id = "avatar_overlay";
    o.style.cssText = "position:fixed;inset:0;background:rgba(2,6,23,0.92);display:flex;align-items:center;justify-content:center;z-index:9999;padding:16px;box-sizing:border-box";
    o.innerHTML = '<img id="avatar_full" style="max-width:92vw;max-height:88vh;border-radius:12px;object-fit:contain">';
    o.onclick = function(){ o.style.display = "none"; };
    document.body.appendChild(o);
  }
  document.getElementById("avatar_full").src = src;
  o.style.display = "flex";
}
</script>
"""

def hidden_review_ids():
    """Review ids flagged by 3+ pilots -> report count. Cached per request."""
    if not hasattr(g, "_hidden"):
        rows = get_db().execute(
            "SELECT review_id, COUNT(*) AS c FROM reports GROUP BY review_id HAVING COUNT(*) >= 3").fetchall()
        g._hidden = {r["review_id"]: r["c"] for r in rows}
    return g._hidden

def visible_reviews(rows, user):
    hidden = hidden_review_ids()
    uid = user["id"] if user else None
    blocked = blocked_ids(uid) if uid else set()
    return [r for r in rows
            if (r["id"] not in hidden or r["user_id"] == uid)
            and (r["user_id"] not in blocked or r["user_id"] == uid)]


def blocked_ids(user_id):
    """Ids this user has blocked: their reviews vanish from the user's
    views instantly. Cached per request, keyed by user."""
    if not hasattr(g, "_blocked_map"):
        g._blocked_map = {}
    if user_id not in g._blocked_map:
        rows = get_db().execute(
            "SELECT blocked_id FROM blocks WHERE blocker_id = ?", (user_id,)).fetchall()
        g._blocked_map[user_id] = {r["blocked_id"] for r in rows}
    return g._blocked_map[user_id]


def blocked_by_ids(user_id):
    """Ids of users who have blocked this user. Cached per request,
    keyed by user."""
    if not hasattr(g, "_blocked_by_map"):
        g._blocked_by_map = {}
    if user_id not in g._blocked_by_map:
        rows = get_db().execute(
            "SELECT blocker_id FROM blocks WHERE blocked_id = ?", (user_id,)).fetchall()
        g._blocked_by_map[user_id] = {r["blocker_id"] for r in rows}
    return g._blocked_by_map[user_id]


def blocked_either_way(a, b):
    row = get_db().execute(
        "SELECT 1 AS x FROM blocks WHERE (blocker_id = ? AND blocked_id = ?) "
        "OR (blocker_id = ? AND blocked_id = ?)", (a, b, b, a)).fetchone()
    return bool(row)


# Objectionable-content filter (Apple Guideline 1.2): reviews and messages
# are screened server-side before they are stored. Word-boundary matching,
# so innocent words that merely contain a listed string are not caught.
_OBJECTIONABLE_RE = re.compile(
    r"\b(fuck\w*|motherfucker|shit\w*|bullshit|bitch\w*|bastard\w*|"
    r"asshole\w*|arsehole\w*|cunt\w*|whore\w*|slut\w*|dickhead\w*|"
    r"nigger\w*|nigga\w*|faggot\w*|spic|kike|chink|wetback|"
    r"porn\w*|retard(ed)?)\b",
    re.IGNORECASE)


def _contains_objectionable(text):
    return bool(text) and bool(_OBJECTIONABLE_RE.search(text))

def review_card(r, user):
    tags = "".join(f'<span class="tag">{esc(t.strip())}</span>' for t in (r["tags"] or "").split(",") if t.strip())
    own = ""
    if user and r["user_id"] == user["id"]:
        own = f"""<p style="margin:10px 0 0"><a href="{url_for('edit_review', review_id=r['id'])}">Edit my review</a></p>
          <form method="post" action="{url_for('delete_review', review_id=r['id'])}" style="margin-top:6px">
          <button type="submit" style="background:#F87171;color:#071B2E;width:auto;padding:8px 12px">Delete my review</button></form>"""
    loc_query = ", ".join(p for p in [r["place_name"] or "", r["city"] or ""] if p)
    # Tapping a review's place name opens it in the device's own map app
    # (Apple Maps on Apple devices, Google Maps elsewhere) — at the exact
    # coordinates when known, by name + city search when not.
    if r["lat"] is not None and r["lon"] is not None:
        loc_url = _directions_url(r["lat"], r["lon"], r["place_name"] or "")
    else:
        loc_url = _map_search_url(loc_query)
    photos = review_photos_html(r["id"])
    hidden = hidden_review_ids()
    report = ""
    if user and r["user_id"] != user["id"]:
        report = (f'<p style="margin:8px 0 0"><a class="muted" href="{url_for("report_review", review_id=r["id"])}">'
                  f'Report review</a></p>')
    elif user and r["id"] in hidden:
        report = (f'<p class="muted">Hidden from other pilots — flagged by {hidden[r["id"]]} pilots.</p>')
    contact = ""
    if r["address"]:
        contact += f'<div>{esc(r["address"])}</div>'
    if r["phone"]:
        contact += f'<div><a href="tel:{esc(r["phone"])}">{esc(r["phone"])}</a></div>'
    minimap = ""
    if r["lat"] is not None and r["lon"] is not None:
        try:
            minimap = f'<div class="minimap" data-lat="{float(r["lat"])}" data-lon="{float(r["lon"])}"></div>'
        except (TypeError, ValueError):
            pass
    code = (r["airport_code"] or "").strip()
    code_html = (f'<a href="{url_for("airport_hub", code=code.upper())}">{esc(code)}</a>' if code
                 else '<span class="muted">—</span>')
    byline_avatar = "" if r["is_anonymous"] else _avatar_html(r["user_id"], 28)
    safety = _safety_val(r)
    safety_html = (f' <span title="Safety — how safe the pilot felt here">🛡 {safety}/5</span>'
                   if safety else "")
    return f"""<div class="card review-card" data-name="{esc((r['place_name'] or '').lower())}"><a href="{loc_url}" target="_blank" rel="noopener"><strong>{esc(r['place_name'])}</strong></a> <span class="stars">{stars(r['rating'])}</span>{safety_html}
      <div class="muted">{code_html} · {esc(r['city'])} · {byline_avatar}by {esc(_author_name(r))}</div>
      {contact}{minimap}<div>{tags}</div><p>{esc(r['notes'])}</p>{photos}{own}{report}</div>"""

def place_aggregates(rows):
    """Aggregate reviews by place: avg rating + count, best first."""
    agg = {}
    for r in rows:
        key = ((r["place_name"] or "").strip().lower(), (r["airport_code"] or "").strip().upper(),
               (r["city"] or "").strip().lower())
        a = agg.setdefault(key, {"name": (r["place_name"] or "").strip(), "code": r["airport_code"],
                                 "city": r["city"], "total": 0, "n": 0, "stotal": 0, "sn": 0,
                                 "lat": None, "lon": None})
        try:
            a["total"] += int(r["rating"] or 0)
        except (TypeError, ValueError):
            pass
        s = _safety_val(r)
        if s is not None:
            a["stotal"] += s
            a["sn"] += 1
        a["n"] += 1
        if a["lat"] is None and r["lat"] is not None:
            a["lat"], a["lon"] = r["lat"], r["lon"]
    out = [{"name": a["name"], "code": a["code"], "city": a["city"], "avg": a["total"] / a["n"],
            "n": a["n"], "savg": (a["stotal"] / a["sn"]) if a["sn"] else None, "sn": a["sn"],
            "lat": a["lat"], "lon": a["lon"]}
           for a in agg.values() if a["n"]]
    out.sort(key=lambda x: (-x["avg"], -x["n"], x["name"].lower()))
    return out

def saved_reviews_section(kind, user, q, scope, sort="new", tag="", mode="contains"):
    if mode not in ("contains", "exact"):
        mode = "contains"
    in_results, all_results, checkin = search_saved_reviews(kind, q, scope, user, mode)
    label = "hotel" if kind == "hotel" else "restaurant"
    if not checkin:
        return (f'<div class="card"><h2>Saved pilot {label} reviews</h2>'
                f'<p class="muted">Check in on the <a href="{url_for("board")}">Check-In</a> '
                f'page to see saved reviews.</p></div>')
    if sort not in ("new", "top", "safe"):
        sort = "new"
    tag = (tag or "").strip()
    if tag:
        tl = tag.lower()
        in_results = [r for r in in_results
                      if any(x.strip().lower() == tl for x in (r["tags"] or "").split(","))]
        all_results = [r for r in all_results
                       if any(x.strip().lower() == tl for x in (r["tags"] or "").split(","))]
    if sort == "top":
        in_results = sorted(in_results, key=lambda r: (-(r["rating"] or 0), -(r["id"] or 0)))
    if sort == "safe":
        in_results = sorted(in_results,
                            key=lambda r: (-(_safety_val(r) or 0), -(r["id"] or 0)))
    def _qs(**kw):
        base = {"q": q or "", "scope": scope, "sort": sort, "tag": tag, "mode": mode}
        base.update(kw)
        return "?" + urllib.parse.urlencode({k: v for k, v in base.items() if v})
    other_count = 0
    hint = ""
    if scope == "in" and checkin and not in_results and all_results:
        other_count = len(all_results)
        hint = (f'<div class="card">Found in another area — see all areas. '
                f'<a href="{_qs(scope="all")}">See all areas ({other_count})</a></div>')
    scope_links = (f'<p>Scope: <a href="{_qs(scope="in")}">In this area</a> | '
                   f'<a href="{_qs(scope="all")}">All areas</a> '
                   f'(current check-in: {esc(checkin["airport_code"])} · {esc(checkin["city"])})</p>')
    sort_links = (f'<p>Sort: {"<strong>Newest</strong>" if sort == "new" else f"<a href=\"{_qs(sort="new")}\">Newest</a>"} | '
                  f'{"<strong>Top rated</strong>" if sort == "top" else f"<a href=\"{_qs(sort="top")}\">Top rated</a>"} | '
                  f'{"<strong>Safest</strong>" if sort == "safe" else f"<a href=\"{_qs(sort="safe")}\">Safest</a>"}</p>')
    tag_list = _tags_for_kind(kind)
    tag_chips = []
    for t in tag_list:
        if t.lower() == tag.lower() and tag:
            tag_chips.append(f'<a class="tag" href="{_qs(tag="")}" style="background:#0072C6">{esc(t)} ✕</a>')
        else:
            tag_chips.append(f'<a class="tag" href="{_qs(tag=t)}">{esc(t)}</a>')
    tag_html = f'<p style="line-height:2.2">{" ".join(tag_chips)}</p>' if tag_chips else ""
    base_rows = in_results if scope == "in" else all_results
    aggs = place_aggregates(base_rows)[:6]
    top_html = ""
    if aggs:
        chips = "".join(
            f'<a class="tag" href="{_qs(q=a["name"], tag="")}">{esc(_agg_chip_text(a))}</a> '
            for a in aggs)
        top_html = f'<div class="card"><h2>Top rated {label}s</h2><p style="line-height:2.2">{chips}</p></div>'
    cards = ('<div id="saved_list">'
             + ("".join(review_card(r, user) for r in in_results)
                or '<p class="muted">No saved reviews match yet.</p>')
             + '</div>')
    help_contains = ("Searches pilot reviews saved in this app — place name, airport code, "
                     "city, phone, address, notes, and tags. Every word must match somewhere.")
    help_exact = ("Searches pilot reviews saved in this app — only places whose name "
                  "starts with exactly what you type.")
    help_text = help_exact if mode == "exact" else help_contains
    def _pill_style(m):
        base = "width:auto;cursor:pointer;min-height:40px"
        if mode == m:
            return f' style="{base};background:#0072C6;color:#fff;border-color:#0072C6"'
        return f' style="{base}"'
    sv_js = ("<script>(function(){"
             "var hidden=document.getElementById('sv_mode');if(!hidden)return;"
             "var help=document.getElementById('sv_mode_help');"
             "var btns=document.querySelectorAll('.sv-mode');"
             "var texts={contains:" + json.dumps(help_contains)
             + ",exact:" + json.dumps(help_exact) + "};"
             "function paint(){for(var i=0;i<btns.length;i++){"
             "var on=btns[i].getAttribute('data-mode')===hidden.value;"
             "btns[i].style.background=on?'#0072C6':'';"
             "btns[i].style.color=on?'#fff':'';"
             "btns[i].style.borderColor=on?'#0072C6':'';}"
             "if(help)help.textContent=texts[hidden.value]||texts.contains;}"
             "for(var b=0;b<btns.length;b++){btns[b].addEventListener('click',function(){"
             "hidden.value=this.getAttribute('data-mode');paint();});}"
             "paint();})();</script>")
    return f"""
      <div class="card"><h2>Search saved pilot {label} reviews</h2>
      <form method="get"><label>Search saved pilot {label} reviews</label>
      <input type="text" name="q" value="{esc(q)}" placeholder="Place, airport code, city, notes, or tag">
      <input type="hidden" name="scope" value="{esc(scope)}">
      <input type="hidden" name="sort" value="{esc(sort)}">
      <input type="hidden" name="tag" value="{esc(tag)}">
      <input type="hidden" name="mode" id="sv_mode" value="{esc(mode)}">
      <button type="submit">Search</button>
      <p style="line-height:2.2;margin:2px 0"><button type="button" class="tag sv-mode" data-mode="contains"{_pill_style("contains")}>Name contains</button> <button type="button" class="tag sv-mode" data-mode="exact"{_pill_style("exact")}>Exact name</button></p></form>
      <p class="muted" id="sv_mode_help">{help_text}</p>
      {scope_links}{sort_links}{tag_html}</div>{top_html}{hint}{cards}{sv_js}"""

# ---------------------------------------------------------------- auth
@app.route("/register", methods=["GET", "POST"])
def register():
    if request.method == "POST":
        name = request.form.get("name", "").strip()
        email = request.form.get("email", "").strip().lower()
        password = request.form.get("password", "")
        username = request.form.get("username", "").strip().lower()
        if not name or not email or not password or not username:
            return page("Register", None, register_form(), error="Name, username, email, and password are required.")
        if not request.form.get("terms"):
            return page("Register", None, register_form(), error="Please agree to the Terms of Use to create your account.")
        db = get_db()
        uerr = _username_error(db, username)
        if uerr:
            return page("Register", None, register_form(), error=uerr)
        role = request.form.get("role", "pilot")
        if role not in ("pilot", "crew", "other"):
            role = "pilot"
        if role == "pilot":
            position = request.form.get("position_pilot", "pilot")
            if position not in PILOT_POSITIONS:
                position = "pilot"
        elif role == "crew":
            position = request.form.get("position_crew", "flight_attendant")
            if position not in CREW_POSITIONS:
                position = "flight_attendant"
        else:
            position = None
        existing = db.execute("SELECT * FROM users WHERE email = ?", (email,)).fetchone()
        if existing:
            if not existing["email_verified"]:
                # Registered before but never verified: send a fresh link.
                _send_verification(db, existing["id"], existing["name"], email)
                return _check_email_page(email)
            return page("Register", None, register_form(), error="That email is already registered. Try logging in.")
        params = (name, request.form.get("airline", "").strip(), request.form.get("base", "").strip(),
                  request.form.get("aircraft", "").strip(), email, generate_password_hash(password), role,
                  username, position, int(time.time()))
        try:
            if USE_POSTGRES:
                cur = db.execute(
                    "INSERT INTO users (name, airline, base, aircraft, email, password_hash, role, username, email_verified, position, terms_accepted_at) "
                    "VALUES (?,?,?,?,?,?,?,?,0,?,?) RETURNING id", params)
                new_id = cur.fetchone()["id"]
            else:
                cur = db.execute(
                    "INSERT INTO users (name, airline, base, aircraft, email, password_hash, role, username, email_verified, position, terms_accepted_at) VALUES (?,?,?,?,?,?,?,?,0,?,?)",
                    params)
                new_id = cur.lastrowid
            db.commit()
        except _INTEGRITY_ERRORS:
            db.rollback()
            uerr = _username_error(db, username)
            if uerr:
                return page("Register", None, register_form(), error=uerr)
            return page("Register", None, register_form(), error="That email is already registered. Try logging in.")
        admin_email = os.environ.get("ADMIN_EMAIL", "").strip()
        if admin_email:
            send_email(admin_email, "BtwnFlghts: new member registered",
                       f"{name} just registered on BtwnFlghts.\n\n"
                       f"Name: {name}\nEmail: {email}\nUsername: {username}\n"
                       f"Role: {role}" + (f" ({position})" if position else "") + "\n\n"
                       "The account is waiting on email verification.")
        if not _send_verification(db, new_id, name, email):
            return page("Register", None,
                        '<div class="card"><h2>Could not send verification email</h2>'
                        '<p class="error">Your account was created, but the verification email could not be sent '
                        'right now. Try resending it in a moment.</p>'
                        f'<p><a href="{url_for("resend_verification")}">Resend the verification email</a></p></div>')
        return _check_email_page(email)
    return page("Register", None, register_form())

def register_form():
    return """<div class="card"><h2>Create an account</h2><p class="muted">Open to all pilots and crew.</p>
    <form method="post"><label>Name</label><input name="name" required>
    <label>Username</label><input name="username" required autocomplete="username">
    <label>Role</label><select name="role" id="reg_role"><option value="pilot">Pilot</option><option value="crew">Crew</option><option value="other">Other</option></select>
    <div id="pos_wrap_pilot"><label>Position</label><select name="position_pilot"><option value="captain">Captain</option><option value="first_officer">First Officer</option><option value="sic">SIC</option><option value="pilot" selected>Pilot</option></select></div>
    <div id="pos_wrap_crew"><label>Position</label><select name="position_crew"><option value="flight_attendant" selected>Flight Attendant</option><option value="airmed_crew">Airmed Crew</option><option value="crew_other">Other</option></select></div>
    <label>Airline</label><input name="airline"><label>Base</label><input name="base">
    <label>Aircraft</label><input name="aircraft"><label>Email</label><input type="email" name="email" required>
    <label>Password</label><div class="pw_wrap"><input type="password" name="password" required autocomplete="new-password"><button type="button" class="pw_toggle">Show</button></div>
    <label><input type="checkbox" name="terms" value="1" required style="width:auto"> I agree to the <a href="/terms">Terms of Use</a>, including its zero-tolerance policy for objectionable content and abusive behavior.</label>
    <button type="submit">Register</button></form>
    <p class="muted">We'll email you a link to verify your email and finish signing up.</p>
    <p>Already have an account? <a href="/login">Log in</a></p></div>
    <script>(function(){var r=document.getElementById('reg_role'),wp=document.getElementById('pos_wrap_pilot'),wc=document.getElementById('pos_wrap_crew');function t(){wp.style.display=(r.value==='pilot')?'':'none';wc.style.display=(r.value==='crew')?'':'none';}r.addEventListener('change',t);t();})();</script>
    <script>document.querySelectorAll('.pw_toggle').forEach(function(b){b.addEventListener('click',function(){var i=b.parentElement.querySelector('input');var s=i.type==='password';i.type=s?'text':'password';b.textContent=s?'Hide':'Show';});});</script>"""

@app.route("/login", methods=["GET", "POST"])
def login():
    if request.method == "POST":
        ident = request.form.get("email", "").strip().lower()
        row = get_db().execute("SELECT * FROM users WHERE email = ? OR username = ?",
                               (ident, ident)).fetchone()
        if row and check_password_hash(row["password_hash"], request.form.get("password", "")):
            if not row["email_verified"]:
                return login_page(error='Your email isn\'t verified yet. Tap the link in the verification '
                                        'email to finish signing up, or <a href="/resend-verification">resend it</a>.')
            import time
            db = get_db()
            # One tap can submit the form twice (double-tap before the redirect).
            # Record the login only if this user has no event in the last minute.
            now = int(time.time())
            last = db.execute("SELECT MAX(logged_in_at) AS t FROM login_events WHERE user_id = ?",
                              (row["id"],)).fetchone()["t"]
            if not last or now - last >= 60:
                db.execute("INSERT INTO login_events (user_id, logged_in_at) VALUES (?,?)",
                           (row["id"], now))
                db.commit()
            session.permanent = True
            session["user_id"] = row["id"]
            import secrets
            sid = secrets.token_urlsafe(32)
            db.execute("INSERT INTO web_sessions (token, user_id, last_seen) VALUES (?,?,?)",
                       (sid, row["id"], now))
            db.commit()
            session["sid"] = sid
            return redirect(_safe_next() or url_for("index"))
        return login_page(error="Email/username or password did not match.")
    return login_page()


@app.route("/accept-terms", methods=["GET", "POST"])
@login_required
def accept_terms():
    """One-time Terms of Use acceptance for accounts created before the
    agreement step existed (new accounts agree when they register)."""
    user = current_user()
    if _terms_accepted(user):
        return redirect(_safe_next() or url_for("index"))
    if request.method == "POST":
        db = get_db()
        db.execute("UPDATE users SET terms_accepted_at=? WHERE id=?",
                   (int(time.time()), user["id"]))
        db.commit()
        return redirect(_safe_next() or url_for("index"))
    nxt = request.args.get("next") or ""
    nxt_field = (f'<input type="hidden" name="next" value="{esc(nxt)}">'
                 if nxt.startswith("/") and not nxt.startswith("//") else "")
    body = """<div class="card"><h2>Terms of Use</h2>
    <p>Before you continue, please agree to the BtwnFlghts <a href="/terms">Terms of Use</a>.</p>
    <p>BtwnFlghts has <strong>no tolerance for objectionable content or abusive behavior</strong>. Reviews and messages are screened, members can report and block, and accounts that break the terms are removed.</p>
    <form method="post">""" + nxt_field + """<button type="submit">I agree to the Terms of Use</button></form>
    <p class="muted">If you don&rsquo;t agree, you can <a href="/logout">log out</a> instead.</p></div>"""
    return page("Terms of Use", user, body)

# ------------------------------------------------------- public info pages
# How BtwnFlghts Works / Privacy Policy / Terms of Use. Public on purpose
# (no login): the app stores require a reachable privacy URL, and the
# shared footer links here from every page, logged in or out. Copy is the
# Bobby-approved draft, ported verbatim from the preview.

HOW_IT_WORKS_BODY = """<h1>How BtwnFlghts Works</h1>
<div class="card info-card">
<ol class="isteps">
<li><span class="istep-title">Create an account</span>
BtwnFlghts is open to all pilots and crew. Sign up with your name, a username, email, and a password. Pilots pick a position (Captain, First Officer, SIC, or Pilot); crew pick Flight Attendant, Airmed Crew, or Other. We email you a verification link — tap it to finish creating your account. After that, you can log in with your username or your email. You can add your airline, base, and aircraft type to your profile.</li>
<li><span class="istep-title">Set your airport location</span>
Tap <span class="btn-name">Locate</span>, type the airport code, and tap <span class="btn-name">&ldquo;In the area.&rdquo;</span> <span class="green-note">A green box confirms the code, city, and state agree.</span></li>
<li><span class="istep-title">Search near you</span>
From Quick Actions on Home, open Hotels, Restaurants, or Attractions and tap the <span class="btn-name">&ldquo;Search &hellip; near me&rdquo;</span> button. Each card shows the distance from you, public ratings, and a Crew score based on pilot reviews.</li>
<li><span class="istep-title">Add reviews</span>
Tap <span class="btn-name">Add review</span> on any place. Tap <span class="btn-name">&ldquo;Staying Here,&rdquo;</span> <span class="btn-name">&ldquo;Eating here,&rdquo;</span> or <span class="btn-name">&ldquo;Visiting here&rdquo;</span> to attach the place to your stay.</li>
<li><span class="istep-title">Add friends</span>
Add pilots you&rsquo;ve flown with or met on the road. When you&rsquo;re checked in to the same area, you see each other.</li>
<li><span class="istep-title">Message your connections</span>
Send messages to your connections from the app. Message alerts never show the message itself — you see the content only after you log in.</li>
</ol>
</div>
<div class="card info-card">
<h2>When you leave</h2>
<p>Tap <span class="btn-name">&ldquo;Leaving the area&rdquo;</span> on Home. That ends your check-in.</p>
</div>"""

PRIVACY_BODY = """<h1>Privacy Policy</h1>
<p class="effective">Effective November 24, 2026</p>
<div class="card info-card">
<h2>What BtwnFlghts collects</h2>
<ul>
<li><strong>Your account:</strong> your name, username, email address, your password (stored hashed, never in plain text), your Pilot, Crew or Other role and your position, and your airline, base, and aircraft type.</li>
<li><strong>Your profile photo</strong>, if you add one. It&rsquo;s optional.</li>
<li><strong>Your check-ins:</strong> the airport code, city, and state, the dates, and any hotel, restaurant, or attraction you attach to your stay.</li>
<li><strong>Your reviews:</strong> the text, star rating, optional safety rating, tags, and photos. If you add a place&rsquo;s phone number or address to a review, that is stored too.</li>
<li><strong>Messages you send</strong>, and your friend connections and requests.</li>
<li><strong>A record of each successful sign-in</strong>, with the date and time. The app does not record IP addresses.</li>
<li><strong>A push-notification subscription</strong>, if you turn push notifications on.</li>
<li><strong>Two cookies:</strong> one remembers your device&rsquo;s time zone so times display in your local time, and one keeps you signed in. Your sound and theme choices are stored only on your device.</li>
</ul>
</div>
<div class="card info-card">
<h2>What other members can see</h2>
<ul>
<li>Your name, profile photo, role, airline, base, and aircraft type.</li>
<li>Your current check-in area, and the friends-in-area features built on it.</li>
<li>Your reviews. If you check &ldquo;Post anonymously,&rdquo; other members see &ldquo;Anonymous&rdquo; — but the account owner can still see the review is yours, for moderation.</li>
<li>Messages are visible only to you and the person you&rsquo;re messaging.</li>
</ul>
</div>
<div class="card info-card">
<h2>Location and outside services</h2>
<ul>
<li>When you tap a &ldquo;near me&rdquo; search, your location at that moment is sent to the mapping and listing services that answer it — OpenStreetMap services and Yelp. BtwnFlghts never tracks or stores your movements.</li>
<li>The &ldquo;My location&rdquo; map on Home runs on your phone only. Nothing from it is sent to or stored by the app.</li>
<li>Emails — friend requests, nearby alerts, password resets, and message notifications — are sent through the operator&rsquo;s Yahoo mail account. A message-notification email includes the first part of the message.</li>
<li>Push notifications go through your browser&rsquo;s or phone&rsquo;s push service. They carry no message content — they say &ldquo;You have a new message. Log in to read it.&rdquo;</li>
<li>FBO details come from AirNav. Only the airport code is requested.</li>
</ul>
</div>
<div class="card info-card">
<h2>What we don&rsquo;t do</h2>
<p>We don&rsquo;t sell personal data. We don&rsquo;t run advertising. We don&rsquo;t use third-party analytics or trackers.</p>
</div>
<div class="card info-card">
<h2>Your control</h2>
<ul>
<li>You can edit your profile and your reviews at any time.</li>
<li>You can delete your account and your data yourself in My Profile → Delete account, or email the operator at <a href="mailto:bobby@btwnflghts.com">bobby@btwnflghts.com</a>.</li>
<li>BtwnFlghts is for pilots and crew. It is not directed at children.</li>
<li>If this policy changes, the updated version will be posted on this page with a new date.</li>
</ul>
</div>"""

TERMS_BODY = """<h1>Terms of Use</h1>
<p class="effective">Effective December 11, 2026</p>
<div class="card info-card">
<h2>Who may use BtwnFlghts</h2>
<p>BtwnFlghts is for pilots and crew. One account per person — don&rsquo;t share your account with anyone else. Give accurate information when you sign up, and keep your sign-in details secure. You&rsquo;re responsible for activity on your account, so tell the operator if you think someone else has used it.</p>
</div>
<div class="card info-card">
<h2>Your content</h2>
<ul>
<li>You keep ownership of the reviews, photos, and messages you post. By posting, you give BtwnFlghts permission to store and display them inside the service.</li>
<li>Post honestly. A review must reflect your real experience.</li>
<li>You can edit your reviews after posting.</li>
<li>Posting anonymously hides your name from other members. It does not hide it from the operator.</li>
</ul>
</div>
<div class="card info-card">
<h2>Rules</h2>
<ul>
<li>No harassment, hate, or spam.</li>
<li>No impersonation — don&rsquo;t pretend to be someone else.</li>
<li>No illegal content.</li>
<li>Don&rsquo;t post other people&rsquo;s private information.</li>
<li>Don&rsquo;t scrape the service, and don&rsquo;t do anything that disrupts it.</li>
</ul>
</div>
<div class="card info-card">
<h2>Moderation</h2>
<p>BtwnFlghts has no tolerance for objectionable content or abusive behavior. Reviews and messages are screened by an automated filter before they are posted. Members can report reviews — a review flagged by three or more members is hidden automatically (you can still see your own hidden review, with a notice that it&rsquo;s hidden). Members can also block another member at any time: blocking instantly removes that member&rsquo;s reviews and messages from your view and ends your connection with them. The operator is notified of every report and block, reviews reports within 24 hours, and may remove content or close the accounts of members who break these terms.</p>
</div>
<div class="card info-card">
<h2>Information and the service</h2>
<ul>
<li>Listings, FBO details, and ratings come from members and outside sources. They aren&rsquo;t guaranteed to be accurate or current, so check details with the business before you rely on them.</li>
<li>Ratings are the opinions of the members who posted them.</li>
<li>A safety rating is another pilot&rsquo;s reported experience. It is not a guarantee of safety.</li>
<li>The service is provided &ldquo;as is,&rdquo; without warranties. Liability is limited as far as the law allows.</li>
</ul>
</div>
<div class="card info-card">
<h2>Governing law and changes</h2>
<ul>
<li>These terms are governed by the laws of the State of Michigan.</li>
<li>If these terms change, the updated version will be posted on this page with a new date.</li>
<li>Questions: <a href="mailto:bobby@btwnflghts.com">bobby@btwnflghts.com</a>.</li>
</ul>
</div>"""

_PUBLIC_BACK = '<p style="margin:0 0 14px"><a href="/login" onclick="if(window.history.length>1){window.history.back();return false;}">&larr; Back</a></p>'


@app.route("/robots.txt")
def robots_txt():
    return Response(
        "User-agent: *\nAllow: /\n\nSitemap: https://btwnflghts.com/sitemap.xml\n",
        mimetype="text/plain",
    )


@app.route("/sitemap.xml")
def sitemap_xml():
    return Response(
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        "<url><loc>https://btwnflghts.com/</loc><lastmod>2026-12-23</lastmod><priority>1.0</priority></url>\n"
        "<url><loc>https://btwnflghts.com/how-it-works</loc><lastmod>2026-12-23</lastmod><priority>0.8</priority></url>\n"
        "<url><loc>https://btwnflghts.com/privacy</loc><lastmod>2026-12-23</lastmod><priority>0.5</priority></url>\n"
        "<url><loc>https://btwnflghts.com/terms</loc><lastmod>2026-12-23</lastmod><priority>0.5</priority></url>\n"
        "</urlset>\n",
        mimetype="application/xml",
    )


@app.route("/how-it-works")
def how_it_works():
    user = current_user()
    html = page("How BtwnFlghts Works", user, HOW_IT_WORKS_BODY if user else _PUBLIC_BACK + HOW_IT_WORKS_BODY)
    return html.replace("</head>", '<link rel="canonical" href="https://btwnflghts.com/how-it-works"></head>', 1)

@app.route("/privacy")
def privacy():
    user = current_user()
    html = page("Privacy Policy", user, PRIVACY_BODY if user else _PUBLIC_BACK + PRIVACY_BODY)
    return html.replace("</head>", '<link rel="canonical" href="https://btwnflghts.com/privacy"></head>', 1)

@app.route("/terms")
def terms():
    user = current_user()
    html = page("Terms of Use", user, TERMS_BODY if user else _PUBLIC_BACK + TERMS_BODY)
    return html.replace("</head>", '<link rel="canonical" href="https://btwnflghts.com/terms"></head>', 1)

# ------------------------------------------------------- device timezone
# The page shell sets a "tz" cookie from the device clock
# (Intl.DateTimeFormat().resolvedOptions().timeZone). All user-facing times
# and dates are rendered in that zone; storage is never changed. Stored
# timestamps are UTC-based: SQLite created_at text comes from
# datetime('now') (UTC), Postgres TIMESTAMPTZ comes back from psycopg2 as an
# aware datetime (the instant is exact whatever the session zone is), and
# login_events.logged_in_at is epoch seconds.

def _device_tz():
    """ZoneInfo named by the tz cookie, or UTC when it is missing/invalid."""
    name = ""
    try:
        name = (request.cookies.get("tz") or "").strip()
    except RuntimeError:
        pass  # no request context
    if name:
        # TZ_JS stores the zone percent-encoded (encodeURIComponent) and
        # Werkzeug does not decode cookie values, so the raw cookie reads
        # "America%2FLos_Angeles" — not a ZoneInfo key. Decode it first,
        # or every real browser silently falls back to UTC.
        name = urllib.parse.unquote(name).strip().strip('"')
        try:
            return ZoneInfo(name)
        except (ZoneInfoNotFoundError, ValueError):
            pass
    return timezone.utc


def _device_today():
    """Today's date on the device whose request this is."""
    return datetime.now(_device_tz()).date()


def _to_device_dt(ts):
    """A stored timestamp as an aware datetime in the device timezone.

    Naive values are read as UTC (SQLite text / naive datetimes are UTC by
    construction); aware values keep their instant and are converted.
    Returns None for missing/unparseable values."""
    if ts is None:
        return None
    if isinstance(ts, datetime):
        dt = ts
    else:
        try:
            dt = datetime.fromisoformat(str(ts).strip().replace("Z", "+00:00"))
        except ValueError:
            return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(_device_tz())


def _fmt_stamp(ts):
    """A stored timestamp as 'MM/DD/YYYY HH:MM ZZZ' in the device zone."""
    dt = _to_device_dt(ts)
    return dt.strftime("%m/%d/%Y %H:%M %Z") if dt else ""


def _fmt_login_ts(ts):
    """Epoch seconds -> 'MM/DD/YYYY HH:MM ZZZ' in the device zone; None -> 'never'."""
    if not ts:
        return "never"
    return datetime.fromtimestamp(ts, tz=_device_tz()).strftime("%m/%d/%Y %H:%M %Z")

def _hash_reset_token(token):
    import hashlib
    return hashlib.sha256(token.encode("utf-8")).hexdigest()

@app.route("/forgot-password", methods=["GET", "POST"])
def forgot_password():
    """Email a one-hour, single-use password reset link."""
    if request.method == "POST":
        import secrets, time
        email = request.form.get("email", "").strip().lower()
        db = get_db()
        db.execute("DELETE FROM password_resets WHERE expires_at <= ?", (int(time.time()),))
        db.commit()
        user = db.execute("SELECT * FROM users WHERE email = ?", (email,)).fetchone()
        if user:
            db.execute("DELETE FROM password_resets WHERE user_id = ?", (user["id"],))
            token = secrets.token_urlsafe(32)
            db.execute("INSERT INTO password_resets (user_id, token_hash, expires_at) VALUES (?,?,?)",
                       (user["id"], _hash_reset_token(token), int(time.time()) + 3600))
            db.commit()
            link = request.host_url.rstrip("/") + url_for("reset_password", token=token)
            sent = send_email(email, "Reset your BtwnFlghts password",
                              f"Hi {user['name']},\n\nSomeone asked to reset the password for this account.\n\n"
                              f"Reset it here (valid 1 hour, one-time use):\n{link}\n\n"
                              "If that wasn't you, just ignore this email.")
            if not sent:
                return redirect(url_for("forgot_password", error=1))
        # Same message whether or not the email is registered. Redirect
        # (Post/Redirect/Get) so the confirmation is a GET in history —
        # a page rendered from the POST makes the app WebView die with
        # ERR_CACHE_MISS when the member navigates back to it.
        return redirect(url_for("forgot_password", sent=1))
    if request.args.get("sent"):
        return page("Forgot password", None,
                    '<div class="card"><h2>Check your email</h2>'
                    '<p>If that email is registered, a reset link is on its way (valid 1 hour).</p>'
                    f'<p><a href="{url_for("login")}">Back to log in</a></p></div>')
    if request.args.get("error"):
        return page("Forgot password", None,
                    '<div class="card"><h2>Forgot password</h2>'
                    '<p class="error">Could not send the reset email right now. Try again later.</p>'
                    f'<p><a href="{url_for("login")}">Back to log in</a></p></div>')
    return page("Forgot password", None,
                f"""<div class="card"><h2>Forgot password</h2>
                <p class="muted">Enter your account email and we'll send you a reset link.</p>
                <form method="post"><label>Email</label>
                <input type="email" name="email" required autocomplete="email">
                <button type="submit">Send reset link</button></form>
                <p><a href="{url_for("login")}">Back to log in</a></p></div>""")

@app.route("/reset-password/<token>", methods=["GET", "POST"])
def reset_password(token):
    """Consume a reset token and set a new password."""
    import time
    db = get_db()
    db.execute("DELETE FROM password_resets WHERE expires_at <= ?", (int(time.time()),))
    db.commit()
    row = db.execute("SELECT * FROM password_resets WHERE token_hash = ?",
                     (_hash_reset_token(token),)).fetchone()
    if not row:
        return page("Reset password", None,
                    '<div class="card"><h2>Link expired</h2>'
                    '<p class="muted">That reset link is invalid or expired. Request a new one.</p>'
                    f'<p><a href="{url_for("forgot_password")}">Forgot password</a></p></div>')
    if request.method == "POST":
        new = request.form.get("new_password", "")
        if len(new) < 8:
            return redirect(url_for("reset_password", token=token, error="short"))
        db.execute("UPDATE users SET password_hash=? WHERE id=?",
                   (generate_password_hash(new), row["user_id"]))
        db.execute("DELETE FROM password_resets WHERE id=?", (row["id"],))
        db.commit()
        return redirect(url_for("login", reset=1))
    err = ('<p class="error">Password must be at least 8 characters.</p>'
           if request.args.get("error") == "short" else "")
    return page("Reset password", None,
                f"""<div class="card"><h2>Choose a new password</h2>
                {err}
                <form method="post"><label>New password (at least 8 characters)</label>
                <input type="password" name="new_password" required autocomplete="new-password">
                <button type="submit">Set new password</button></form></div>""")


# ------------------------------------------------- usernames, positions, verification
PILOT_POSITIONS = {"captain": "Captain", "first_officer": "First Officer", "sic": "SIC", "pilot": "Pilot"}
CREW_POSITIONS = {"flight_attendant": "Flight Attendant", "airmed_crew": "Airmed Crew", "crew_other": "Other"}


def _position_options(selected, options):
    sel = selected if selected in options else next(iter(options))
    return "".join(f'<option value="{v}"{" selected" if v == sel else ""}>{label}</option>'
                   for v, label in options.items())


_USERNAME_RE = re.compile(r"^[a-z0-9_.]{3,20}$")


def _username_error(db, username, exclude_id=None):
    """None when the username is usable, else the error message to show."""
    if not _USERNAME_RE.match(username or ""):
        return "Username must be 3-20 characters: letters, numbers, dots or underscores."
    row = db.execute("SELECT id FROM users WHERE username = ?", (username,)).fetchone()
    if row and row["id"] != exclude_id:
        return "That username is taken. Pick another."
    return None


def _send_verification(db, user_id, name, email):
    """Create a fresh 24-hour verification token and email the link.
    Earlier unexpired tokens for the same account stay valid: deleting
    them on every send meant a member who re-registered or re-requested
    a link killed the link in the email they already had open, and their
    tap showed 'Link expired' seconds after the email arrived.
    Returns True when the email was sent."""
    import secrets, time
    token = secrets.token_urlsafe(32)
    db.execute("INSERT INTO email_verifications (user_id, token_hash, expires_at) VALUES (?,?,?)",
               (user_id, _hash_reset_token(token), int(time.time()) + 86400))
    db.commit()
    link = request.host_url.rstrip("/") + url_for("verify_email", token=token)
    return send_email(email, "Verify your email for BtwnFlghts",
                      f"Hi {name},\n\nThanks for signing up for BtwnFlghts. Tap the link below to verify "
                      f"your email and finish creating your account:\n\n{link}\n\n"
                      "The link expires in 24 hours. If you didn't sign up, just ignore this email.")


def _check_email_page(email):
    return page("Verify your email", None,
                '<div class="card"><h2>Almost done — verify your email</h2>'
                f'<p>We sent a verification link to {esc(email)}. Tap the link in that email to finish '
                'creating your account, then log in. The link expires in 24 hours.</p>'
                f'<p>Didn\'t get it? <a href="{url_for("resend_verification")}">Resend the verification email</a></p>'
                f'<p><a href="{url_for("login")}">Back to log in</a></p></div>')


@app.route("/verify-email/<token>", methods=["GET", "POST"])
def verify_email(token):
    """Verify an email token. The GET only shows a confirm button — mail
    scanners and link prefetchers fetch links automatically, and consuming
    the token on GET burned it before the owner ever tapped (the account
    got verified by the scanner, and the owner's own tap then showed
    'Link expired'). Only the button's POST consumes the token — the same
    pattern as /reset-password/<token>."""
    import secrets, time
    db = get_db()
    db.execute("DELETE FROM email_verifications WHERE expires_at <= ?", (int(time.time()),))
    db.commit()
    row = db.execute("SELECT * FROM email_verifications WHERE token_hash = ?",
                     (_hash_reset_token(token),)).fetchone()
    if not row:
        return page("Verify email", None,
                    '<div class="card"><h2>Link expired</h2>'
                    '<p class="muted">That verification link is invalid or expired. Request a new one.</p>'
                    f'<p><a href="{url_for("resend_verification")}">Resend verification email</a></p></div>')
    if request.method != "POST":
        # GET and HEAD both land here: mail gateways prefetch with both, and
        # Flask serves HEAD through this route with method "HEAD" — an
        # == "GET" check let HEAD fall through and consume the token.
        return page("Verify email", None,
                    '<div class="card"><h2>Verify your email</h2>'
                    '<p>Tap the button below to finish creating your account.</p>'
                    '<form method="post"><button type="submit">Verify my email</button></form></div>')
    db.execute("UPDATE users SET email_verified=1 WHERE id=?", (row["user_id"],))
    db.execute("DELETE FROM email_verifications WHERE user_id=?", (row["user_id"],))
    db.commit()
    session.permanent = True
    session["user_id"] = row["user_id"]
    sid = secrets.token_urlsafe(32)
    db.execute("INSERT INTO web_sessions (token, user_id, last_seen) VALUES (?,?,?)",
               (sid, row["user_id"], int(time.time())))
    db.commit()
    session["sid"] = sid
    flask_flash("Email verified — welcome to BtwnFlghts!")
    return redirect(url_for("index"))


@app.route("/resend-verification", methods=["GET", "POST"])
def resend_verification():
    """Email a fresh verification link to a not-yet-verified account."""
    if request.method == "POST":
        import time
        email = request.form.get("email", "").strip().lower()
        db = get_db()
        db.execute("DELETE FROM email_verifications WHERE expires_at <= ?", (int(time.time()),))
        db.commit()
        user = db.execute("SELECT * FROM users WHERE email = ?", (email,)).fetchone()
        if user and not user["email_verified"]:
            if not _send_verification(db, user["id"], user["name"], email):
                return page("Resend verification", None,
                            '<div class="card"><h2>Resend verification</h2>'
                            '<p class="error">Could not send the verification email right now. Try again later.</p>'
                            f'<p><a href="{url_for("login")}">Back to log in</a></p></div>')
        # Same message whether or not a pending account matches.
        return page("Resend verification", None,
                    '<div class="card"><h2>Check your email</h2>'
                    '<p>If that email has an account waiting on verification, a new link is on its way (valid 24 hours).</p>'
                    f'<p><a href="{url_for("login")}">Back to log in</a></p></div>')
    return page("Resend verification", None,
                """<div class="card"><h2>Resend verification email</h2>
                <p class="muted">Enter your account email and we'll send a new verification link.</p>
                <form method="post"><label>Email</label>
                <input type="email" name="email" required autocomplete="email">
                <button type="submit">Send verification link</button></form>
                <p><a href="/login">Back to log in</a></p></div>""")



def login_page(error=None):
    """Full-bleed photo login page. Standalone document, not wrapped in page()."""
    err = f'<div class="error">{error}</div>' if error else ""
    note = '<div class="notice">Your account has been deleted.</div>' if request.args.get("deleted") else \
        ('<div class="notice">Password updated. Log in with your new password.</div>' if request.args.get("reset") else "")
    return render_template_string(f"""<!doctype html><html lang="en"><head>
      <meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
      {OG_HEAD}
      <title>Log in - BtwnFlghts</title><style>
      body{{margin:0;font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;color:#F1F5F9;
        min-height:100vh;min-height:100dvh;display:flex;align-items:center;justify-content:center;padding:16px;box-sizing:border-box}}
      .bg{{position:fixed;inset:0;background:url('{url_for("static", filename="login-bg.jpg")}') center/cover no-repeat}}
      .scrim{{position:fixed;inset:0;background:linear-gradient(180deg,rgba(5,9,22,.45),rgba(5,9,22,.72))}}
      .card{{position:relative;width:100%;max-width:380px;background:rgba(13,37,56,.88);
        border:1px solid #2C4A61;border-radius:18px;padding:30px 26px;box-sizing:border-box;
        box-shadow:0 18px 50px rgba(0,0,0,.45)}}
      .login-logo{{display:block;width:300px;max-width:100%;height:auto;margin:0 auto 16px}}
      .logo-light-img{{display:none!important}}
      html.light .logo-light-img{{display:block!important}}
      html.light .logo-dark-img{{display:none!important}}
      .tagline{{font-family:'Poppins','Manrope',system-ui,sans-serif;text-align:center;font-size:15.5px;font-weight:400;font-style:italic;color:#ffffff;margin:-9px 0 16px}}
      .tag{{color:#60B9FF;font-size:14px;margin:0 0 22px}}
      label{{font-weight:600;font-size:14px}}
      input{{width:100%;padding:11px;margin:6px 0 14px;border-radius:10px;border:1px solid #2C4A61;
        background:#0D2538;color:#F1F5F9;box-sizing:border-box;font-size:16px}}
      .pw_wrap{{position:relative}}
      .pw_wrap input{{padding-right:64px}}
      .pw_toggle{{position:absolute;right:4px;top:6px;width:auto;background:none;border:0;color:#60B9FF;
        font-size:13px;font-weight:600;padding:11px 10px;cursor:pointer}}
      button{{width:100%;background:#2196F3;color:#fff;border:0;padding:13px;
        border-radius:10px;font-size:16px;font-weight:700;cursor:pointer}}
      .reg{{text-align:center;margin:14px 0 0;font-size:14px;color:#9FB8CC}}
      .copy{{text-align:center;margin:18px 0 0;font-size:12px;color:#7A95AD}}
      .footlinks{{text-align:center;margin:8px 0 0;font-size:13px;color:#7A95AD}}
      .footlinks a{{color:#7A95AD}}
      .reg a{{color:#60B9FF}}
      .error{{background:rgba(248,113,113,.14);border:1px solid #F87171;padding:10px;border-radius:10px;margin:0 0 14px}}
      .notice{{background:rgba(45,212,191,.12);border:1px solid #2DD4BF;padding:10px;border-radius:10px;margin:0 0 14px}}
      </style></head><body><div class="bg"></div><div class="scrim"></div>
      <div class="card"><img class="login-logo logo-dark-img" src="/static/logo-words.webp" alt="BtwnFlghts"><img class="login-logo logo-light-img" src="/static/logo-words-light.webp?v=4" alt="BtwnFlghts">
      <p class="tagline">&ldquo;Life Happens Between Flights.&rdquo;</p><p class="tag">BtwnFlghts is where pilots share real layover intel. Check in at your overnight, leave your honest opinion of the hotels and restaurants nearby, and read what other pilots thought before you book, eat, or sleep.</p>
      {note}{err}<form method="post" id="login_form">
      <label>Email or username</label><input type="text" name="email" required autocomplete="username">
      <label>Password</label><div class="pw_wrap"><input type="password" name="password" id="pw" required autocomplete="current-password"><button type="button" class="pw_toggle" id="pw_toggle">Show</button></div>
      <button type="button" id="login_btn">Log in</button></form>
      <p class="reg"><a href="/forgot-password">Forgot password?</a></p>
      <p class="reg"><a href="/resend-verification">Didn't get a verification email?</a></p>
      <p class="reg">No account yet? <a href="/register">Register</a></p>
      <p class="copy">© 2026 BtwnFlghts · Version 1.6</p>
      <p class="footlinks"><a href="/how-it-works">How BtwnFlghts works</a> · <a href="/privacy">Privacy</a> · <a href="/terms">Terms</a></p></div>
      <script>var _lf=document.getElementById('login_form');var _lb=document.getElementById('login_btn');_lf.addEventListener('keydown',function(e){{if(e.key==='Enter'){{e.preventDefault();}}}});_lb.addEventListener('click',function(){{if(_lf.checkValidity()){{_lb.disabled=true;_lf.submit();}}else{{_lf.reportValidity();}}}});var _pw=document.getElementById('pw');var _pt=document.getElementById('pw_toggle');_pt.addEventListener('click',function(){{var show=_pw.type==='password';_pw.type=show?'text':'password';_pt.textContent=show?'Hide':'Show';}});</script>
      </body></html>""")

# ------------------------------------------------------- public landing page
# What a logged-out visitor sees at btwnflghts.com (rendition approved by
# Bobby 2026-12-16): the real wordmark, the pitch, a taste of member
# reviews, and the two front doors (register / sign in). Members never
# see it — a signed-in visit to / goes straight to Home.

# Featured member reviews on the landing page, by production review id.
# Swap these ids to change which reviews are featured. The Hilton hotel
# review first picked (id 105, Jake's) has no review text, so the hotel
# slot features his Crowne Plaza review (id 15) instead.
LANDING_FEATURED_USER_ID = 8  # Jake, the demo account (fallback source)
LANDING_FEATURED_REVIEWS = {"hotel": 15, "restaurant": 66}

_LANDING_KIND_LABELS = {"hotel": "Hotel", "restaurant": "Restaurant",
                        "fbo": "FBO", "attraction": "Attraction"}


def _landing_trim(text, limit=160):
    """Review text for a landing card: whitespace-collapsed, trimmed at
    a word boundary with an ellipsis when longer than the limit."""
    text = " ".join((text or "").split())
    if len(text) <= limit:
        return text
    cut = text[:limit].rsplit(" ", 1)[0].rstrip(",.;:")
    return (cut or text[:limit]) + "\u2026"


def _landing_review_card(kind):
    """One featured-review card for the landing page, rendered from the
    database in the app's review-card style (place name, stars, text,
    then a 'kind · Reviewed by a member pilot' line — never a reviewer
    name). Falls back to another 5-star demo review of the same kind
    when the featured one is gone or has no usable text; returns an
    empty string (card hidden) when there is nothing to show."""
    db = get_db()
    r = None
    rid = LANDING_FEATURED_REVIEWS.get(kind)
    if rid:
        row = db.execute("SELECT * FROM reviews WHERE id = ?",
                         (rid,)).fetchone()
        if row and row["kind"] == kind and (row["notes"] or "").strip():
            r = row
    if r is None:
        r = db.execute(
            """SELECT * FROM reviews WHERE user_id = ? AND kind = ? AND rating = 5
               AND TRIM(COALESCE(notes, '')) <> ''
               ORDER BY created_at DESC, id DESC LIMIT 1""",
            (LANDING_FEATURED_USER_ID, kind)).fetchone()
    if r is None:
        return ""
    meta = _LANDING_KIND_LABELS.get(kind, kind.title())
    city = (r["city"] or "").strip()
    if city:
        meta += f" \u00b7 {esc(city)}"
    return (f'<div class="card"><strong>{esc(r["place_name"])}</strong> '
            f'<span class="stars">{stars(r["rating"])}</span>'
            f'<p>{esc(_landing_trim(r["notes"]))}</p>'
            f'<div class="muted">{meta} \u00b7 Reviewed by a member pilot</div></div>')


_LANDING_CSS = """<style>
:root {
  --navy: #0D2538;
  --navy-2: #16334D;
  --navy-3: #204663;
  --ink: #F1F5F9;
  --muted: #9FB8CC;
  --bg: #071B2E;
  --bg-soft: #0D2538;
  --card: #16334D;
  --line: #2C4A61;
  --blue: #2196F3;
  --blue-dark: #42A5F5;
  --sky: #60B9FF;
  --amber: #D4AF71;
  --green: #2DD4BF;
  --radius: 18px;
  --shadow: 0 10px 30px rgba(0, 0, 0, .35);
  --bottom-padding: 0px;
}
html.light {
  --ink: #071B2E;
  --muted: #526579;
  --bg: #F4F7FB;
  --bg-soft: #EEF3F8;
  --card: #ffffff;
  --line: #D6E0EA;
  --shadow: 0 10px 30px rgba(7, 27, 46, .12);
  --blue: #0072C6;
  --blue-dark: #005E9E;
  --amber: #856126;
  --green: #087F72;
}
* { box-sizing: border-box; }
html { scroll-behavior: smooth; }
body {
  margin: 0;
  font-family: "Manrope", system-ui, -apple-system, sans-serif;
  color: var(--ink);
  background: var(--bg);
  line-height: 1.55;
  padding-bottom: max(env(safe-area-inset-bottom, 0px), var(--bottom-padding, 0px));
}
h1, h2, h3 { font-family: "Poppins", "Manrope", sans-serif; }
img { display: block; max-width: 100%; }
a { color: var(--sky); }
html.light a { color: var(--blue-dark); }
button, [role="button"], select, summary, input:not([type="checkbox"], [type="radio"]) { min-height: 2rem; }
.wrap { max-width: 1120px; margin: 0 auto; padding: 0 20px; }

/* ---------- header ---------- */
header.site {
  position: sticky; top: 0; z-index: 40;
  background: color-mix(in srgb, var(--bg) 88%, transparent);
  backdrop-filter: blur(10px);
  border-bottom: 1px solid var(--line);
}
.site-in { display: flex; align-items: center; gap: 18px; height: 62px; }
.brand-logo img { height: 30px; width: auto; }
.logo-light-img { display: none; }
html.light .logo-light-img { display: block; }
html.light .logo-dark-img { display: none; }
nav.main { display: flex; gap: 4px; margin-left: 10px; }
nav.main a {
  color: var(--muted); text-decoration: none; font-weight: 600; font-size: .95rem;
  padding: 8px 12px; border-radius: 999px; min-height: 36px; display: inline-flex; align-items: center;
}
nav.main a:hover { color: var(--ink); background: var(--bg-soft); }
.site-actions { margin-left: auto; display: flex; align-items: center; gap: 10px; }
.signin { font-weight: 700; text-decoration: none; padding: 8px 10px; min-height: 36px; display: inline-flex; align-items: center; }
.btn {
  display: inline-flex; align-items: center; justify-content: center; gap: 8px;
  font-family: "Poppins", sans-serif; font-weight: 600; text-decoration: none;
  border-radius: 999px; border: 0; cursor: pointer; transition: transform .12s ease, box-shadow .12s ease, background .12s ease;
}
.btn:active { transform: translateY(1px); }
.btn-primary { background: var(--blue); color: #fff; padding: 10px 20px; box-shadow: 0 6px 18px rgba(33, 150, 243, .35); }
.btn-primary:hover { background: var(--blue-dark); }
html.light a.btn-primary, html.light a.btn-hero { color: #fff; }
.btn-hero { background: var(--blue); color: #fff; padding: 14px 28px; font-size: 1.05rem; box-shadow: 0 8px 22px rgba(33, 150, 243, .40); }
.btn-hero:hover { background: var(--blue-dark); }
.btn-ghost { background: transparent; color: #fff; border: 1.5px solid rgba(255,255,255,.55); padding: 13px 24px; font-size: 1.05rem; }
.btn-ghost:hover { border-color: #fff; }
html.light .btn-ghost { color: #fff; }
.btn-sm { padding: 8px 16px; font-size: .92rem; }

/* ---------- hero ---------- */
.hero {
  background:
    radial-gradient(1100px 500px at 85% -10%, rgba(33,150,243,.30), transparent 60%),
    linear-gradient(160deg, var(--navy) 0%, var(--navy-2) 55%, var(--navy-3) 130%);
  color: #F1F5F9;
  overflow: hidden;
}
.hero-in { display: grid; grid-template-columns: 1.05fr .95fr; gap: 44px; align-items: center; padding: 56px 0 64px; }
.hero h1 { font-size: clamp(2.1rem, 4.6vw, 3.4rem); line-height: 1.12; margin: 0 0 18px; font-weight: 800; letter-spacing: -.015em; color: #fff; }
.hero h1 em { font-style: normal; color: var(--sky); }
.hero p.lede { font-size: clamp(1.02rem, 1.6vw, 1.2rem); color: #9FB8CC; margin: 0 0 28px; max-width: 34rem; }
.hero-ctas { display: flex; flex-wrap: wrap; gap: 12px; align-items: center; }
.hero-note { margin-top: 18px; font-size: .92rem; color: #9FB8CC; display: flex; flex-wrap: wrap; gap: 6px 16px; }
.hero-note b { color: #fff; font-weight: 700; }
.trust-line { margin-top: 22px; display: flex; gap: 10px; align-items: flex-start; font-size: .95rem; color: #9FB8CC; max-width: 33rem; }
.trust-line .tl-ic { width: 26px; height: 26px; border-radius: 9px; background: rgba(33,150,243,.22); color: var(--sky); display: grid; place-items: center; flex: none; margin-top: 1px; }
.trust-line b { color: #fff; font-weight: 700; }

/* phone demo */
.phone-stage { position: relative; display: flex; justify-content: center; }
.phone {
  width: min(320px, 84vw); aspect-ratio: 320 / 620;
  background: #071B2E; border-radius: 44px; padding: 11px;
  box-shadow: 0 34px 70px rgba(0,0,0,.45), 0 0 0 2px #2C4A61;
  position: relative; z-index: 2;
}
.phone-screen { background: #edf4fa; border-radius: 34px; height: 100%; overflow: hidden; display: flex; flex-direction: column; color: #071B2E; position: relative; }
.app-video { width: 100%; height: 100%; object-fit: cover; display: block; }
.phone-notch { position: absolute; top: 9px; left: 50%; transform: translateX(-50%); width: 92px; height: 22px; background: #071B2E; border-radius: 999px; z-index: 5; }
.phone-caption { text-align: center; margin-top: 16px; font-size: .9rem; color: #9FB8CC; position: relative; z-index: 2; }
.phone-caption b { color: #fff; }
.float-chip {
  position: absolute; z-index: 3; background: #fff; color: #071B2E; border-radius: 14px;
  box-shadow: 0 14px 34px rgba(0,0,0,.30); padding: 10px 14px; font-size: .82rem; font-weight: 700;
  display: flex; gap: 9px; align-items: center; max-width: 240px;
}
.float-chip .fc-ic { width: 30px; height: 30px; border-radius: 10px; display: grid; place-items: center; flex: none; color: #fff; }
.float-chip small { display: block; font-weight: 600; color: #526579; font-size: .72rem; }
.chip-msg { top: 168px; left: -10px; animation: bob 5s ease-in-out infinite; }
.chip-pin { bottom: 88px; right: -4px; animation: bob 6s ease-in-out 1.2s infinite; }
@keyframes bob { 0%, 100% { transform: translateY(0); } 50% { transform: translateY(-8px); } }
@media (prefers-reduced-motion: reduce) {
  .chip-msg, .chip-pin { animation: none; }
  html { scroll-behavior: auto; }
}

/* ---------- sections ---------- */
section.block { padding: 64px 0; }
section.block.soft { background: var(--bg-soft); }
.sec-head { max-width: 640px; margin-bottom: 30px; }
.sec-head h2 { font-size: clamp(1.55rem, 3vw, 2.15rem); margin: 0 0 10px; letter-spacing: -.01em; line-height: 1.2; }
.sec-head p { color: var(--muted); margin: 0; font-size: 1.03rem; }

/* hub browser — two-level toggle: location, then search category */
.toggle-label { display: flex; align-items: center; gap: 8px; font-size: .74rem; font-weight: 800; letter-spacing: .1em; text-transform: uppercase; color: var(--sky); margin: 0 0 9px; }
html.light .toggle-label { color: var(--blue-dark); }
.toggle-label .step-dot { width: 20px; height: 20px; border-radius: 50%; background: var(--blue); color: #fff; display: grid; place-items: center; font-size: .72rem; letter-spacing: 0; flex: none; }
.hub-tabs { display: flex; gap: 10px; flex-wrap: wrap; margin-bottom: 22px; }
.hub-tab {
  font-family: "Poppins", sans-serif; font-weight: 600; font-size: 1rem;
  border: 1.5px solid var(--line); background: var(--card); color: var(--muted);
  border-radius: 999px; padding: 10px 20px; cursor: pointer; min-height: 44px;
  display: inline-flex; align-items: center; gap: 8px;
}
.hub-tab .code { font-weight: 800; }
.hub-tab[aria-selected="true"] { background: var(--navy); border-color: var(--navy); color: #fff; }
.hub-tab[aria-selected="true"] .code { color: var(--sky); }
.cat-tabs { display: flex; gap: 8px; flex-wrap: wrap; margin-bottom: 18px; }
.cat-tab {
  font-family: "Poppins", sans-serif; font-weight: 600; font-size: .88rem;
  border: 1.5px solid var(--line); background: transparent; color: var(--muted);
  border-radius: 999px; padding: 7px 14px; cursor: pointer; min-height: 38px;
  display: inline-flex; align-items: center; gap: 7px;
}
.cat-tab .cnt { font-size: .7rem; font-weight: 800; background: var(--bg-soft); color: var(--sky); border-radius: 99px; padding: 2px 7px; line-height: 1.3; }
html.light .cat-tab .cnt { color: var(--blue-dark); }
.cat-tab[aria-selected="true"] { background: var(--blue); border-color: var(--blue); color: #fff; }
.cat-tab[aria-selected="true"] .cnt { background: rgba(255,255,255,.25); color: #fff; }
.hub-meta { display: flex; flex-wrap: wrap; gap: 8px 22px; color: var(--muted); font-size: .95rem; margin-bottom: 6px; }
.hub-meta b { color: var(--ink); }
.result-line { color: var(--muted); font-size: .9rem; margin: 0 0 16px; }
.result-line b { color: var(--ink); }
/* smaller, compact cards */
.cards { display: grid; grid-template-columns: repeat(2, 1fr); gap: 14px; }
.cards.filtered { grid-template-columns: 1fr; max-width: 640px; }
.place-card { background: var(--card); border: 1px solid var(--line); border-radius: 14px; overflow: hidden; box-shadow: 0 6px 18px rgba(0, 0, 0, .30); display: flex; flex-direction: row; }
html.light .place-card { box-shadow: 0 6px 18px rgba(7, 27, 46, .10); }
.place-card .pc-img { position: relative; flex: 0 0 118px; }
.place-card .pc-img img { width: 118px; height: 100%; min-height: 138px; object-fit: cover; }
.pc-thumb-fallback {
  width: 118px; height: 100%; min-height: 138px; background: linear-gradient(150deg, var(--navy-2), var(--navy));
  color: var(--sky); display: flex; flex-direction: column; align-items: center; justify-content: center; gap: 7px;
  font-family: "Poppins", sans-serif; font-weight: 800; font-size: .78rem; letter-spacing: .1em; text-align: center; padding: 8px;
}
.pc-cat {
  position: absolute; top: 8px; left: 8px; background: rgba(7,27,46,.85); color: #fff;
  font-size: .63rem; font-weight: 800; letter-spacing: .07em; text-transform: uppercase;
  padding: 3px 8px; border-radius: 99px;
}
.pc-dist { position: absolute; bottom: 8px; left: 8px; background: #fff; color: #071B2E; font-size: .7rem; font-weight: 800; padding: 3px 8px; border-radius: 99px; box-shadow: 0 4px 12px rgba(0,0,0,.2); white-space: nowrap; }
.pc-body { padding: 12px 14px 13px; display: flex; flex-direction: column; gap: 5px; flex: 1; min-width: 0; }
.pc-body h3 { margin: 0; font-size: .97rem; line-height: 1.3; }
.pc-rate { display: flex; align-items: center; gap: 8px; font-size: .78rem; color: var(--muted); font-weight: 600; }
.pc-rate .stars { font-size: .82rem; }
.stars { color: var(--amber); font-size: .78rem; letter-spacing: 1px; }
.stars .off { opacity: .35; }
.pc-review { margin: 2px 0 0; font-size: .86rem; line-height: 1.45; color: var(--ink); display: -webkit-box; -webkit-line-clamp: 3; -webkit-box-orient: vertical; overflow: hidden; }
.cards.filtered .pc-review { -webkit-line-clamp: unset; }
.pc-review::before { content: "“"; color: var(--blue); font-weight: 800; }
.pc-review::after { content: "”"; color: var(--blue); font-weight: 800; }
.pc-tags { margin: 2px 0 0; display: flex; flex-wrap: wrap; gap: 5px; }
.pc-tags span { font-size: .68rem; font-weight: 700; color: var(--muted); border: 1px solid var(--line); border-radius: 99px; padding: 2px 8px; }
.pc-by { margin-top: auto; padding-top: 3px; font-size: .74rem; color: var(--muted); font-weight: 700; display: flex; align-items: center; gap: 7px; }
.pc-by .tick { color: var(--green); font-weight: 800; }
.pc-empty { grid-column: 1 / -1; border: 1.5px dashed var(--line); border-radius: var(--radius); padding: 20px 22px; color: var(--muted); font-weight: 600; margin: 0; }
.more-strip {
  margin-top: 22px; border: 1.5px dashed var(--line); border-radius: var(--radius);
  padding: 18px 22px; display: flex; flex-wrap: wrap; gap: 12px; align-items: center; justify-content: space-between;
  background: var(--card);
}
.more-strip p { margin: 0; font-weight: 600; color: var(--muted); }
.more-strip p b { color: var(--ink); }

/* steps */
.steps { display: grid; grid-template-columns: repeat(3, 1fr); gap: 20px; }
.step { padding: 6px 2px; }
.step .num {
  width: 44px; height: 44px; border-radius: 14px; background: var(--blue); color: #fff;
  font-family: "Poppins", sans-serif; font-weight: 800; font-size: 1.15rem; display: grid; place-items: center; margin-bottom: 14px;
}
.step h3 { margin: 0 0 7px; font-size: 1.12rem; }
.step p { margin: 0; color: var(--muted); font-size: .97rem; }

/* features */
.feats { display: grid; grid-template-columns: repeat(4, 1fr); gap: 16px; }
.feat { background: var(--card); border: 1px solid var(--line); border-radius: var(--radius); padding: 20px; }
a.feat { display: block; text-decoration: none; color: inherit; }
.feat .fic { width: 42px; height: 42px; border-radius: 12px; background: var(--bg-soft); color: var(--sky); display: grid; place-items: center; margin-bottom: 12px; }
html.light .feat .fic { color: var(--blue-dark); }
.feat h3 { margin: 0 0 6px; font-size: 1rem; }
.feat p { margin: 0; color: var(--muted); font-size: .9rem; }

/* final cta */
.final { background: linear-gradient(150deg, var(--navy) 0%, var(--navy-2) 60%, var(--navy-3) 130%); color: #F1F5F9; text-align: center; }
.final h2 { color: #fff; font-size: clamp(1.7rem, 3.4vw, 2.5rem); margin: 0 0 12px; line-height: 1.2; }
.final p { color: #9FB8CC; max-width: 560px; margin: 0 auto 28px; font-size: 1.05rem; }
.store-row { display: flex; gap: 12px; justify-content: center; flex-wrap: wrap; margin-top: 22px; }
.store-btn {
  display: inline-flex; align-items: center; gap: 10px; background: #fff; color: #071B2E; text-decoration: none;
  border-radius: 12px; padding: 10px 18px; font-weight: 700; min-height: 48px;
}
.store-btn small { display: block; font-size: .68rem; font-weight: 600; color: #526579; line-height: 1.1; }
.store-btn .sb-name { font-family: "Poppins", sans-serif; font-size: 1rem; line-height: 1.15; }

footer.site { padding: 28px 0 90px; color: var(--muted); font-size: .9rem; }
.foot-in { display: flex; flex-wrap: wrap; gap: 10px 26px; align-items: center; justify-content: space-between; }
footer.site a { color: var(--muted); font-weight: 600; text-decoration: none; padding: 6px 2px; display: inline-block; }
footer.site a:hover { color: var(--ink); }
.foot-links { display: flex; gap: 20px; flex-wrap: wrap; }

/* sticky mobile cta */
.sticky-cta {
  position: fixed; left: 0; right: 0; bottom: 0; z-index: 50;
  background: color-mix(in srgb, var(--bg) 92%, transparent); backdrop-filter: blur(10px);
  border-top: 1px solid var(--line);
  padding: 10px 16px calc(10px + max(env(safe-area-inset-bottom, 0px), var(--bottom-padding, 0px)));
  display: none; gap: 10px; align-items: center;
  transform: translateY(110%); transition: transform .3s ease;
}
.sticky-cta.show { transform: none; }
.sticky-cta .btn { flex: 1; padding: 13px 18px; font-size: 1rem; }
.sticky-cta .sc-signin { flex: none; font-weight: 800; text-decoration: none; padding: 10px 8px; }

@media (max-width: 900px) {
  .hero-in { grid-template-columns: 1fr; padding: 40px 0 52px; gap: 40px; }
  .cards { grid-template-columns: 1fr; }
  .steps { grid-template-columns: 1fr; }
  .feats { grid-template-columns: 1fr 1fr; }
  nav.main { display: none; }
  .chip-msg { left: 0; }
  .chip-pin { right: 0; }
  .sticky-cta { display: flex; }
  footer.site { padding-bottom: 110px; }
}
@media (max-width: 560px) {
  .site-in { gap: 10px; }
  .brand-logo img { height: 24px; }
  .site-actions { gap: 4px; }
  .site-actions .btn { white-space: nowrap; padding: 8px 13px; font-size: .85rem; }
  .signin { font-size: .92rem; padding: 8px 4px; }
}
@media (max-width: 460px) {
  .feats { grid-template-columns: 1fr; }
  .float-chip { display: none; }
  .place-card .pc-img { flex-basis: 92px; }
  .place-card .pc-img img, .pc-thumb-fallback { width: 92px; min-height: 120px; }
  .cards.filtered { max-width: none; }
}
</style>"""


# First-party time-on-page beacon for the landing page only: notes which
# front door (if any) the visitor clicked, then reports how long the page
# was open when it closes or hides. One row per visit lands in
# landing_visits via /api/landing-beacon; the admin dashboard reads the
# last 7 days back. No cookies, no third party.
_LANDING_BEACON_JS = """<script>
(function(){
  var t0 = Date.now(), cta = null, sent = false;
  function bind(sel, val){
    var els = document.querySelectorAll(sel);
    for (var i = 0; i < els.length; i++)
      els[i].addEventListener("click", function(){ cta = val; });
  }
  bind(".ld-cta-primary", "register");
  bind(".ld-cta-secondary", "signin");
  bind(".ld-cta-lounge", "lounge");
  function send(){
    if (sent) return; sent = true;
    try {
      navigator.sendBeacon("/api/landing-beacon",
        JSON.stringify({d: Date.now() - t0, to: cta}));
    } catch (e) {}
  }
  window.addEventListener("pagehide", send);
  document.addEventListener("visibilitychange", function(){
    if (document.visibilityState === "hidden") send();
  });
})();
</script>"""


# Hub browser on the landing page (redesign approved by Bobby 2026-12-24):
# visitors toggle a location (DTW / ORD / ATL), then a search category
# (Hotels / Eats / Attractions / FBOs), and browse compact cards built
# from REAL member reviews near that hub — place name, crew stars, a
# trimmed quote (star-only reviews show tags instead of a quote) and a
# role-only attribution ("Reviewed by a member
# pilot"), never a member's name. Reviews hidden by 3+ member reports
# are excluded, as everywhere else. A hub/category with no reviewed
# places simply shows fewer (or no) cards; nothing is invented.
_LANDING_HUBS = [
    {"key": "dtw", "code": "DTW", "codes": {"DTW", "KDTW"},
     "lat": 42.2162, "lon": -83.3554,
     "name": "Detroit Metro (DTW)",
     "meta": ("<b>Detroit Metro Wayne County</b><span>Romulus, Michigan</span>"
              "<span><b>Readable here</b> \u2014 no account needed</span>")},
    {"key": "ord", "code": "ORD", "codes": {"ORD", "KORD"},
     "lat": 41.9742, "lon": -87.9073,
     "name": "Chicago O'Hare (ORD)",
     "meta": ("<b>Chicago O'Hare International</b><span>Chicago, Illinois</span>"
              "<span><b>Readable here</b> \u2014 no account needed</span>")},
    {"key": "atl", "code": "ATL", "codes": {"ATL", "KATL"},
     "lat": 33.6407, "lon": -84.4277,
     "name": "Hartsfield\u2013Jackson Atlanta (ATL)",
     "meta": ("<b>Hartsfield\u2013Jackson Atlanta International</b>"
              "<span>Atlanta, Georgia</span>"
              "<span><b>Readable here</b> \u2014 no account needed</span>")},
]


def _landing_member_label(position):
    """Role-only attribution for a landing card, from the reviewer's
    position — never their name."""
    p = (position or "").strip().lower()
    if p in ("pilot", "captain", "first_officer", "sic"):
        return "Reviewed by a member pilot"
    if p == "flight_attendant":
        return "Reviewed by a member flight attendant"
    if p == "airmed_crew":
        return "Reviewed by an airmed crew member"
    return "Reviewed by a crew member"


def _landing_miles(lat1, lon1, lat2, lon2):
    """Great-circle distance in miles between two lat/lon points."""
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = (math.sin(dp / 2) ** 2
         + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2)
    return 3958.8 * 2 * math.asin(math.sqrt(a))


# Real photos for the places currently shown in the landing hub browser,
# self-hosted under static/place-photos/ (they ship as .jpg.b64 files and
# are decoded at startup). Keyed by hub + normalized place name; places
# without a mapped photo keep the designed fallback thumbnail panel.
def _landing_norm_name(name):
    return " ".join(re.sub(r"[^a-z0-9]+", " ", (name or "").lower()).split())


_LANDING_PLACE_PHOTOS = {
    ("dtw", "the henry autograph collection"): "the-henry-dearborn.jpg",
    ("dtw", "charleys philly steaks"): "charleys-dtw.jpg",
    ("dtw", "totoro"): "totoro-ann-arbor.jpg",
    ("ord", "doubletree"): "doubletree-ohare.jpg",
    ("ord", "taco loco"): "tacos-locos-schiller-park.jpg",
    ("atl", "doubletree"): "doubletree-atlanta-airport.jpg",
    ("atl", "noodles company"): "noodles-and-company.jpg",
    ("atl", "jpresso"): "jpresso-hapeville.jpg",
}


def _landing_hub_data():
    """The hub browser's data, keyed by hub: up to 2 reviewed places per
    category from real member reviews filed under the hub's airport
    codes or within 25 miles of it. Reviews with written notes come
    first (rating, then longest note, then newest); star-only reviews
    (no notes) fill any remaining slots and render without a quote.
    All text is HTML-escaped here — the page script injects it as
    markup."""
    db = get_db()
    hidden = {row["review_id"] for row in db.execute(
        "SELECT review_id, COUNT(*) AS c FROM reports "
        "GROUP BY review_id HAVING COUNT(*) >= 3").fetchall()}
    rows = db.execute(
        """SELECT r.*, u.position AS reviewer_position FROM reviews r
           JOIN users u ON u.id = r.user_id""").fetchall()
    hubs = {}
    for hub in _LANDING_HUBS:
        cands = []
        for r in rows:
            if r["id"] in hidden:
                continue
            code = (r["airport_code"] or "").strip().upper()
            dist = None
            if r["lat"] is not None and r["lon"] is not None:
                try:
                    dist = _landing_miles(hub["lat"], hub["lon"],
                                          float(r["lat"]), float(r["lon"]))
                except (TypeError, ValueError):
                    dist = None
            if code not in hub["codes"] and not (dist is not None and dist <= 25):
                continue
            cands.append((r, dist))
        cands.sort(key=lambda t: (0 if (t[0]["notes"] or "").strip() else 1,
                                  -(t[0]["rating"] or 0),
                                  -len(t[0]["notes"] or ""), -t[0]["id"]))
        by_kind = {}
        for r, dist in cands:
            kind = r["kind"]
            if len(by_kind.get(kind, [])) >= 2:
                continue
            card = {
                "cat": _LANDING_KIND_LABELS.get(kind, kind.title()),
                "name": esc(r["place_name"]),
                "stars": int(r["rating"] or 0),
                "by": _landing_member_label(r["reviewer_position"]),
            }
            _photo = _LANDING_PLACE_PHOTOS.get(
                (hub["key"], _landing_norm_name(r["place_name"])))
            if _photo:
                card["img"] = "/static/place-photos/" + _photo
                card["alt"] = esc(r["place_name"])
            if (r["notes"] or "").strip():
                card["quote"] = esc(_landing_trim(r["notes"], 240))
            else:
                tags = [esc(t.strip()) for t in (r["tags"] or "").split(",")
                        if t.strip()]
                if tags:
                    card["tags"] = tags
            if dist is not None:
                card["dist"] = "On airport" if dist < 0.1 else f"{dist:.1f} mi"
            by_kind.setdefault(kind, []).append(card)
        places = []
        for kind in ("hotel", "restaurant", "attraction", "fbo"):
            places.extend(by_kind.get(kind, []))
        hubs[hub["key"]] = {
            "name": hub["name"],
            "meta": hub["meta"],
            "more": (f"<b>Near {hub['code']}:</b> more crew-reviewed hotels, "
                     "restaurants and FBOs are inside \u2014 with an account."),
            "places": places,
        }
    return hubs


_LANDING_JS = """<script>
/* ---------- Hub browser (data: real member reviews, server-rendered) ---------- */
var HUBS = /*__HUBS__*/;

function starRow(n) {
  var s = "";
  for (var i = 1; i <= 5; i++) s += i <= n ? "★" : '<span class="off">★</span>';
  return s;
}

var hubCards = document.getElementById("hubCards");
var hubMeta = document.getElementById("hubMeta");
var moreText = document.getElementById("moreText");
var resultLine = document.getElementById("resultLine");

/* two-level toggle state: location first, then search category */
var CAT_KEYS = { "Hotel": "hotel", "Restaurant": "eats", "Attraction": "attraction", "FBO": "fbo" };
var CAT_LABELS = { all: "All", hotel: "Hotels", eats: "Eats", attraction: "Attractions", fbo: "FBOs" };
var currentHub = "dtw";
var currentCat = "all";

function placeThumb(p) {
  var dist = p.dist ? '<span class="pc-dist">' + p.dist + '</span>' : '';
  if (p.img) {
    return '<div class="pc-img"><img src="' + p.img + '" alt="' + (p.alt || '') + '" loading="lazy" />' +
      '<span class="pc-cat">' + p.cat + '</span>' + dist + '</div>';
  }
  return '<div class="pc-img"><div class="pc-thumb-fallback" aria-hidden="true">' +
    '<svg width="26" height="26" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M22 2 11 13"/><path d="M22 2 15 22l-4-9-9-4z"/></svg>' + p.cat.toUpperCase() + '</div>' +
    '<span class="pc-cat">' + p.cat + '</span>' + dist + '</div>';
}

function renderHub() {
  var hub = HUBS[currentHub];
  hubMeta.innerHTML = hub.meta;
  moreText.innerHTML = hub.more;

  /* per-category counts for the search toggle */
  var counts = { all: hub.places.length, hotel: 0, eats: 0, attraction: 0, fbo: 0 };
  hub.places.forEach(function (p) { counts[CAT_KEYS[p.cat]]++; });
  document.querySelectorAll(".cat-tab .cnt").forEach(function (el) {
    el.textContent = counts[el.getAttribute("data-cnt")];
  });

  var places = hub.places.filter(function (p) {
    return currentCat === "all" || CAT_KEYS[p.cat] === currentCat;
  });
  resultLine.innerHTML = currentCat === "all"
    ? "<b>" + places.length + " crew picks</b> near " + hub.name + " — hotels, eats, attractions and FBOs."
    : "<b>" + CAT_LABELS[currentCat] + "</b> near " + hub.name + " — " + places.length + (places.length === 1 ? " crew pick" : " crew picks") + " shown, more inside.";
  hubCards.classList.toggle("filtered", currentCat !== "all");
  if (!places.length) {
    hubCards.innerHTML = '<p class="pc-empty">No member reviews here yet — the full list for ' + hub.name + ' is inside the app.</p>';
    return;
  }
  hubCards.innerHTML = places.map(function (p) {
    return '<article class="place-card">' + placeThumb(p) +
      '<div class="pc-body"><h3>' + p.name + '</h3>' +
      '<div class="pc-rate"><span class="stars">' + starRow(p.stars) + '</span><span>Crew reviewed</span></div>' +
      (p.quote ? '<p class="pc-review">' + p.quote + '</p>' : '') +
      (p.tags ? '<div class="pc-tags">' + p.tags.map(function (t) { return '<span>' + t + '</span>'; }).join("") + '</div>' : '') +
      '<div class="pc-by"><span class="tick">✓</span>' + p.by + '</div></div></article>';
  }).join("");
}

var hubTabs = document.querySelectorAll(".hub-tab");
hubTabs.forEach(function (tab) {
  tab.addEventListener("click", function () {
    hubTabs.forEach(function (t) { t.setAttribute("aria-selected", "false"); });
    tab.setAttribute("aria-selected", "true");
    currentHub = tab.getAttribute("data-hub");
    renderHub();
  });
});

var catTabs = document.querySelectorAll(".cat-tab");
catTabs.forEach(function (tab) {
  tab.addEventListener("click", function () {
    catTabs.forEach(function (t) { t.setAttribute("aria-selected", "false"); });
    tab.setAttribute("aria-selected", "true");
    currentCat = tab.getAttribute("data-cat");
    renderHub();
  });
});
renderHub();

/* ---------- Hero app video ---------- */
var vid = document.querySelector(".app-video");
var reduceMotion = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
if (vid && reduceMotion) { vid.removeAttribute("autoplay"); vid.pause(); }
if (vid && "IntersectionObserver" in window) {
  new IntersectionObserver(function (entries) {
    if (reduceMotion) return;
    if (entries[0].isIntersecting) { vid.play(); } else { vid.pause(); }
  }, { threshold: 0.2 }).observe(vid);
}

/* ---------- Sticky mobile CTA ---------- */
var sticky = document.getElementById("stickyCta");
var hero = document.querySelector(".hero");
if (sticky && hero && "IntersectionObserver" in window) {
  var heroSeen = true;
  new IntersectionObserver(function (entries) {
    heroSeen = entries[0].isIntersecting;
    sticky.classList.toggle("show", !heroSeen);
  }, { threshold: 0.12 }).observe(hero);
}
</script>"""


def landing_page():
    """The public front door for logged-out visitors: the redesign
    approved by Bobby 2026-12-24 (real-app video hero, trust line, and
    a hub browser of real member reviews), as a standalone document in
    the login page's style — page()'s shell is only 760px wide, too
    narrow for this layout. Members never see it: a signed-in visit
    to / goes straight to Home. Carries the same head furniture as
    page() (OG tags, PWA links, fonts, the saved-theme script), the
    time-on-page beacon and the landing-view pixel, plus the canonical
    link and JSON-LD added for SEO on 2026-12-23."""
    hubs_json = json.dumps(_landing_hub_data()).replace("</", "<\\/")
    js = _LANDING_JS.replace("/*__HUBS__*/", hubs_json)
    register_url = url_for("register")
    login_url = url_for("login")
    html = f"""<!doctype html><html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
{OG_HEAD}
<link rel="manifest" href="/manifest.json">
<link rel="apple-touch-icon" href="/apple-touch-icon.png">
<meta name="theme-color" content="#071B2E">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Manrope:wght@400;600;700;800&family=Poppins:wght@500;600;700;800&display=swap" rel="stylesheet">
<title>BtwnFlghts \u2014 The layover app for pilots &amp; crew</title>
{_LANDING_CSS}
<script>try{{var t=localStorage.getItem('pcc_theme');if(t==='light')document.documentElement.classList.add('light');}}catch(e){{}}</script>{TZ_JS}
</head>
<body>
<header class="site">
  <div class="wrap site-in">
    <a class="brand-logo" href="/"><img class="logo-dark-img" src="/static/logo-words.webp" alt="BtwnFlghts"><img class="logo-light-img" src="/static/logo-words-light.webp?v=4" alt="BtwnFlghts"></a>
    <nav class="main" aria-label="Page">
      <a href="#look">Look around</a>
      <a href="#how">How it works</a>
      <a href="#features">What's inside</a>
    </nav>
    <div class="site-actions">
      <a class="signin ld-cta-secondary" href="{login_url}">Sign in</a>
      <a class="btn btn-primary btn-sm ld-cta-primary" href="{register_url}">Create account</a>
    </div>
  </div>
</header>

<main id="top">
  <!-- ================= HERO ================= -->
  <div class="hero">
    <div class="wrap hero-in">
      <div>
        <h1>See where your <em>crew friends</em> are on your layover.</h1>
        <p class="lede">Check in at your layover city and BtwnFlghts shows you which friends are in town \u2014 plus the hotels, restaurants and spots crews actually recommend there. No more spending a layover alone in a hotel room.</p>
        <div class="hero-ctas">
          <a class="btn btn-hero ld-cta-primary" href="{register_url}">Create account</a>
          <a class="btn btn-ghost" href="#look">Look around first</a>
        </div>
        <p class="trust-line">
          <span class="tl-ic" aria-hidden="true"><svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/><path d="m9 12 2 2 4-4"/></svg></span>
          <span><b>For aviation professionals.</b> Share your availability only when you choose.</span>
        </p>
        <div class="hero-note">
          <span>For pilots &amp; crew</span>
          <span>Now on iPhone</span>
          <span>Life happens between flights.</span>
        </div>
      </div>

      <div>
        <div class="phone-stage">
          <div class="float-chip chip-msg" aria-hidden="true">
            <span class="fc-ic" style="background:#2196F3">
              <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="#fff" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M21 11.5a8.38 8.38 0 0 1-.9 3.8 8.5 8.5 0 0 1-7.6 4.7 8.38 8.38 0 0 1-3.8-.9L3 21l1.9-5.7a8.38 8.38 0 0 1-.9-3.8 8.5 8.5 0 0 1 4.7-7.6 8.38 8.38 0 0 1 3.8-.9h.5a8.48 8.48 0 0 1 8 8v.5z"/></svg>
            </span>
            <span>New message<small>Jake \u2014 \u201cDinner tonight?\u201d</small></span>
          </div>
          <div class="float-chip chip-pin" aria-hidden="true">
            <span class="fc-ic" style="background:#2DD4BF">
              <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="#fff" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M20 10c0 6-8 12-8 12S4 16 4 10a8 8 0 0 1 16 0z"/><circle cx="12" cy="10" r="3"/></svg>
            </span>
            <span>Crew in town<small>Opt-in availability \u00b7 A crew friend just checked in at DTW</small></span>
          </div>

          <div class="phone">
            <div class="phone-notch"></div>
            <div class="phone-screen">
              <video class="app-video" autoplay muted loop playsinline preload="auto" poster="/static/app-poster.jpg" aria-label="Screen recording of the real BtwnFlghts app: a member checks in at Chicago O'Hare and sees friends on the map">
                <source src="/static/app-loop.mp4" type="video/mp4" />
              </video>
            </div>
          </div>
        </div>
        <p class="phone-caption">The real app, recorded live: <b>check in at ORD \u2192 see where your friends are.</b></p>
      </div>
    </div>
  </div>

  <!-- ================= BROWSE ================= -->
  <section class="block" id="look">
    <div class="wrap">
      <div class="sec-head">
        <h2>Look around before you sign up</h2>
        <p>Toggle through the locations, then toggle through the search \u2014 hotels, eats, attractions and FBOs that pilots and crew review at each hub. Readable by anyone, no account needed. The full lists open up with an account.</p>
      </div>

      <p class="toggle-label"><span class="step-dot">1</span> Pick a location</p>
      <div class="hub-tabs" role="tablist" aria-label="Choose a hub airport">
        <button type="button" class="hub-tab" role="tab" data-hub="dtw" aria-selected="true"><span class="code">DTW</span> Detroit</button>
        <button type="button" class="hub-tab" role="tab" data-hub="ord" aria-selected="false"><span class="code">ORD</span> Chicago</button>
        <button type="button" class="hub-tab" role="tab" data-hub="atl" aria-selected="false"><span class="code">ATL</span> Atlanta</button>
      </div>

      <p class="toggle-label"><span class="step-dot">2</span> Then flip through the search</p>
      <div class="cat-tabs" role="tablist" aria-label="Choose a search category">
        <button type="button" class="cat-tab" role="tab" data-cat="all" aria-selected="true">All<span class="cnt" data-cnt="all"></span></button>
        <button type="button" class="cat-tab" role="tab" data-cat="hotel" aria-selected="false">Hotels<span class="cnt" data-cnt="hotel"></span></button>
        <button type="button" class="cat-tab" role="tab" data-cat="eats" aria-selected="false">Eats<span class="cnt" data-cnt="eats"></span></button>
        <button type="button" class="cat-tab" role="tab" data-cat="attraction" aria-selected="false">Attractions<span class="cnt" data-cnt="attraction"></span></button>
        <button type="button" class="cat-tab" role="tab" data-cat="fbo" aria-selected="false">FBOs<span class="cnt" data-cnt="fbo"></span></button>
      </div>

      <div class="hub-meta" id="hubMeta"></div>
      <p class="result-line" id="resultLine"></p>
      <div class="cards" id="hubCards"></div>

      <div class="more-strip">
        <p id="moreText"></p>
        <a class="btn btn-primary ld-cta-primary" href="{register_url}">Create account</a>
      </div>
    </div>
  </section>

  <!-- ================= HOW ================= -->
  <section class="block soft" id="how">
    <div class="wrap">
      <div class="sec-head">
        <h2>How it works</h2>
        <p>Built around the way crews actually lay over.</p>
      </div>
      <div class="steps">
        <div class="step">
          <div class="num">1</div>
          <h3>Check in where you land</h3>
          <p>Drop a check-in at your layover airport and city. It takes ten seconds, and it's how friends know you're in town.</p>
        </div>
        <div class="step">
          <div class="num">2</div>
          <h3>Crew in town \u00b7 Opt-in availability</h3>
          <p>Friends appear only when they've chosen to check in \u2014 within 25 miles, nearest-first \u2014 and you get a nudge when a friend checks in near you. No check-in, no sharing.</p>
        </div>
        <div class="step">
          <div class="num">3</div>
          <h3>Go somewhere good</h3>
          <p>Every hotel, restaurant and attraction is reviewed by crew who've actually stayed there \u2014 then message the group and go together.</p>
        </div>
      </div>
    </div>
  </section>

  <!-- ================= FEATURES ================= -->
  <section class="block" id="features" style="padding-top:20px">
    <div class="wrap">
      <div class="sec-head">
        <h2>What's inside</h2>
      </div>
      <div class="feats">
        <div class="feat">
          <div class="fic"><svg width="21" height="21" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M20 10c0 6-8 12-8 12S4 16 4 10a8 8 0 0 1 16 0z"/><circle cx="12" cy="10" r="3"/></svg></div>
          <h3>Friends on the map</h3>
          <p>See where your crew friends are checked in, right now, on one map.</p>
        </div>
        <div class="feat">
          <div class="fic"><svg width="21" height="21" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><polygon points="12 2 15.09 8.26 22 9.27 17 14.14 18.18 21.02 12 17.77 5.82 21.02 7 14.14 2 9.27 8.91 8.26 12 2"/></svg></div>
          <h3>Crew-reviewed places</h3>
          <p>Hotels, restaurants, attractions and FBOs \u2014 rated by pilots and crew, not tourists.</p>
        </div>
        <div class="feat">
          <div class="fic"><svg width="21" height="21" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M21 11.5a8.38 8.38 0 0 1-.9 3.8 8.5 8.5 0 0 1-7.6 4.7 8.38 8.38 0 0 1-3.8-.9L3 21l1.9-5.7a8.38 8.38 0 0 1-.9-3.8 8.5 8.5 0 0 1 4.7-7.6 8.38 8.38 0 0 1 3.8-.9h.5a8.48 8.48 0 0 1 8 8v.5z"/></svg></div>
          <h3>Messages &amp; voice notes</h3>
          <p>Message friends one-to-one or in crew group chats \u2014 text or voice, whichever's faster on the go.</p>
        </div>
        <a class="feat ld-cta-lounge" href="/lounge">
          <div class="fic"><svg width="21" height="21" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M17 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2"/><circle cx="9" cy="7" r="4"/><path d="M23 21v-2a4 4 0 0 0-3-3.87"/><path d="M16 3.13a4 4 0 0 1 0 7.75"/></svg></div>
          <h3>Crew Lounge</h3>
          <p>Talk shop with crew between flights \u2014 lounges by topic and by airport, from commuting and crashpads to where to eat on the layover.</p>
        </a>
      </div>
    </div>
  </section>

  <!-- ================= FINAL CTA ================= -->
  <section class="block final">
    <div class="wrap">
      <h2>Your next layover doesn't have to be a solo one.</h2>
      <p>Join and see who's in town on your next trip. It takes a minute \u2014 check in once and your crew finds you.</p>
      <a class="btn btn-hero ld-cta-primary" href="{register_url}">Create account</a>
      <div class="store-row">
        <a class="store-btn" href="https://apps.apple.com/us/app/btwnflghts/id6845087526">
          <svg width="22" height="22" viewBox="0 0 24 24" fill="currentColor"><path d="M17.05 12.54c-.03-2.89 2.36-4.27 2.47-4.34-1.35-1.97-3.44-2.24-4.18-2.27-1.78-.18-3.47 1.05-4.37 1.05-.9 0-2.29-1.02-3.77-1-1.94.03-3.72 1.13-4.72 2.86-2.01 3.49-.51 8.66 1.45 11.5.96 1.39 2.1 2.94 3.6 2.88 1.45-.06 2-.93 3.74-.93s2.24.93 3.77.9c1.56-.02 2.55-1.41 3.5-2.8 1.1-1.61 1.55-3.17 1.58-3.25-.04-.02-3.03-1.16-3.07-4.6zM14.16 4.06c.8-.97 1.34-2.31 1.19-3.65-1.15.05-2.55.77-3.38 1.74-.74.86-1.39 2.23-1.22 3.55 1.29.1 2.6-.65 3.41-1.64z"/></svg>
          <span><small>Download on the</small><span class="sb-name">App Store</span></span>
        </a>
      </div>
    </div>
  </section>
</main>

<footer class="site">
  <div class="wrap foot-in">
    <span><strong style="color:var(--ink)">BtwnFlghts</strong> \u00b7 Life Happens Between Flights.</span>
    <span>\u00a9 2026 BtwnFlghts \u00b7 Version 1.6</span>
    <div class="foot-links">
      <a href="/how-it-works">How BtwnFlghts works</a>
      <a href="/privacy">Privacy</a>
      <a href="/terms">Terms</a>
    </div>
  </div>
</footer>

<div class="sticky-cta" id="stickyCta">
  <a class="btn btn-primary ld-cta-primary" href="{register_url}">Create account</a>
  <a class="sc-signin ld-cta-secondary" href="{login_url}">Sign in</a>
</div>

<img src="/landing-view.gif" alt="" width="1" height="1" aria-hidden="true" style="position:absolute;left:-9999px;width:1px;height:1px;opacity:0">
{_LANDING_BEACON_JS}
{js}
</body></html>"""
    html = html.replace(
        "Crew-rated hotels, restaurants, attractions and FBOs near the airport, reviewed by pilots \u2014 plus see which friends are in the area. Free, for pilots and crew.",
        "See where your friends are, find crew-reviewed hotels and food near your layover, and message your crew \u2014 all in one place. Made for pilots and crew.")
    html = html.replace(
        "</head>",
        '<link rel="canonical" href="https://btwnflghts.com/">'
        '<script type="application/ld+json">'
        '{"@context":"https://schema.org","@graph":[{"@type":"Organization","@id":"https://btwnflghts.com/#organization","name":"BtwnFlghts","alternateName":"Between Flights","url":"https://btwnflghts.com/","logo":"https://btwnflghts.com/static/logo-words.webp","slogan":"Life Happens Between Flights."},{"@type":"WebSite","@id":"https://btwnflghts.com/#website","url":"https://btwnflghts.com/","name":"BtwnFlghts","publisher":{"@id":"https://btwnflghts.com/#organization"}},{"@type":"MobileApplication","name":"BtwnFlghts","operatingSystem":"iOS","applicationCategory":"TravelApplication","url":"https://apps.apple.com/us/app/btwnflghts/id6845087526","description":"The layover app for pilots & crew: see where your friends are, find crew-reviewed hotels and food near your layover, and message your crew.","offers":{"@type":"Offer","price":"0","priceCurrency":"USD"},"publisher":{"@id":"https://btwnflghts.com/#organization"}}]}'
        "</script></head>",
        1)
    return html


# 1x1 transparent GIF loaded only by the landing page: it puts one line
# in the nginx access log per landing-page view, which is how the VPS
# traffic stats count non-member arrivals for the admin dashboard (the
# login page alone was that signal before the landing page existed).
_LANDING_PIXEL_GIF = base64.b64decode(
    "R0lGODlhAQABAIAAAAAAAP///yH5BAEAAAAALAAAAAABAAEAAAIBRAA7")


@app.route("/landing-view.gif")
def landing_view_pixel():
    return Response(_LANDING_PIXEL_GIF, mimetype="image/gif")


@app.route("/api/landing-beacon", methods=["POST"])
def landing_beacon():
    """Receives the landing page's time-on-page beacon (see
    _LANDING_BEACON_JS). Public by design — the landing page is the
    logged-out front door — so the payload is parsed leniently and
    clamped hard: duration 0..1 hour, CTA one of the tracked values,
    user agent truncated. One row per visit in landing_visits."""
    try:
        data = request.get_json(force=True) or {}
    except Exception:
        data = {}
    try:
        duration = int(data.get("d") or 0)
    except (TypeError, ValueError):
        duration = 0
    duration = max(0, min(duration, 3600000))
    cta = data.get("to")
    if cta not in ("register", "signin", "lounge"):
        cta = None
    ua = (request.headers.get("User-Agent") or "")[:400]
    db = get_db()
    db.execute("INSERT INTO landing_visits (duration_ms, cta, ua) VALUES (?,?,?)",
               (duration, cta, ua))
    db.commit()
    return Response(status=204)


@app.route("/logout")
def logout():
    uid = session.get("user_id")
    if uid:
        # Wipe the user's cached hotel/restaurant/attraction search results.
        # Reviews, check-ins, and friends are their data and stay.
        db = get_db()
        db.execute("DELETE FROM search_cache WHERE user_id = ?", (uid,))
        sid = session.get("sid")
        if sid:
            db.execute("DELETE FROM web_sessions WHERE token = ?", (sid,))
        db.commit()
    session.clear()
    return redirect(url_for("login"))

@app.route("/profile", methods=["GET", "POST"])
@login_required
def profile():
    user = current_user()
    db = get_db()
    if request.method == "POST" and request.form.get("form") == "delete_account":
        row = db.execute("SELECT password_hash FROM users WHERE id=?", (user["id"],)).fetchone()
        if not row or not check_password_hash(row["password_hash"], request.form.get("delete_password", "")):
            return page("My Profile", user, profile_form(user), error="Password did not match — your account was not deleted.")
        uid = user["id"]
        # Delete everything the account owns, children before parents, so no
        # foreign key is left pointing at the user row.
        db.execute("DELETE FROM photos WHERE review_id IN (SELECT id FROM reviews WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM reports WHERE review_id IN (SELECT id FROM reviews WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM reports WHERE reporter_id=?", (uid,))
        db.execute("DELETE FROM reviews WHERE user_id=?", (uid,))
        db.execute("DELETE FROM lounge_photos WHERE discussion_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM lounge_reports WHERE target_type='discussion' AND target_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM lounge_reports WHERE target_type='comment' AND target_id IN (SELECT id FROM lounge_comments WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM lounge_reports WHERE reporter_id=?", (uid,))
        db.execute("DELETE FROM lounge_comments WHERE discussion_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM lounge_comments WHERE user_id=?", (uid,))
        db.execute("DELETE FROM lounge_likes WHERE target_type='discussion' AND target_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM lounge_likes WHERE user_id=?", (uid,))
        db.execute("DELETE FROM lounge_bookmarks WHERE user_id=?", (uid,))
        db.execute("DELETE FROM place_favorites WHERE user_id=?", (uid,))
        db.execute("DELETE FROM lounge_bookmarks WHERE discussion_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM lounge_discussion_follows WHERE user_id=?", (uid,))
        db.execute("DELETE FROM lounge_discussion_follows WHERE discussion_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
        db.execute("DELETE FROM lounge_discussions WHERE user_id=?", (uid,))
        db.execute("DELETE FROM lounge_follows WHERE user_id=?", (uid,))
        db.execute("DELETE FROM lounge_notif_prefs WHERE user_id=?", (uid,))
        db.execute("UPDATE lounges SET created_by=NULL WHERE created_by=?", (uid,))
        db.execute("DELETE FROM checkins WHERE user_id=?", (uid,))
        db.execute("DELETE FROM friends WHERE user_id=? OR friend_id=?", (uid, uid))
        db.execute("DELETE FROM friend_requests WHERE from_user_id=? OR to_user_id=?", (uid, uid))
        db.execute("DELETE FROM group_reads WHERE user_id=?", (uid,))
        db.execute("DELETE FROM group_messages WHERE sender_id=?", (uid,))
        db.execute("DELETE FROM group_members WHERE user_id=?", (uid,))
        db.execute("DELETE FROM group_messages WHERE group_id IN (SELECT id FROM group_conversations WHERE creator_id=?)", (uid,))
        db.execute("DELETE FROM group_members WHERE group_id IN (SELECT id FROM group_conversations WHERE creator_id=?)", (uid,))
        db.execute("DELETE FROM group_reads WHERE group_id IN (SELECT id FROM group_conversations WHERE creator_id=?)", (uid,))
        db.execute("DELETE FROM group_conversations WHERE creator_id=?", (uid,))
        db.execute("DELETE FROM messages WHERE sender_id=? OR recipient_id=?", (uid, uid))
        db.execute("DELETE FROM hidden_chats WHERE user_id=? OR other_id=?", (uid, uid))
        db.execute("DELETE FROM blocks WHERE blocker_id=? OR blocked_id=?", (uid, uid))
        db.execute("DELETE FROM search_cache WHERE user_id=?", (uid,))
        db.execute("DELETE FROM push_subscriptions WHERE user_id=?", (uid,))
        db.execute("DELETE FROM password_resets WHERE user_id=?", (uid,))
        db.execute("DELETE FROM email_verifications WHERE user_id=?", (uid,))
        db.execute("DELETE FROM login_events WHERE user_id=?", (uid,))
        db.execute("DELETE FROM web_sessions WHERE user_id=?", (uid,))
        db.execute("DELETE FROM users WHERE id=?", (uid,))
        db.commit()
        session.clear()
        return redirect(url_for("login") + "?deleted=1")
    if request.method == "POST" and request.form.get("form") == "password":
        new = request.form.get("new_password", "")
        row = db.execute("SELECT password_hash FROM users WHERE id=?", (user["id"],)).fetchone()
        if not row or not check_password_hash(row["password_hash"], request.form.get("current_password", "")):
            return page("My Profile", user, profile_form(user), error="Current password did not match.")
        if len(new) < 8:
            return page("My Profile", user, profile_form(user), error="New password must be at least 8 characters.")
        db.execute("UPDATE users SET password_hash=? WHERE id=?",
                   (generate_password_hash(new), user["id"]))
        db.commit()
        return page("My Profile", user, profile_form(user), flash="Password changed.")
    if request.method == "POST" and request.form.get("form") == "photo":
        if request.form.get("remove") == "1":
            db.execute("UPDATE users SET profile_photo=NULL, photo_ver=photo_ver+1 WHERE id=?", (user["id"],))
            db.commit()
            return page("My Profile", user, profile_form(current_user()), flash="Profile photo removed.")
        data = _resize_photo_b64(request.files.get("photo"), 512)
        if not data:
            return page("My Profile", user, profile_form(user),
                        error="That photo could not be used — try a JPG or PNG.")
        db.execute("UPDATE users SET profile_photo=?, photo_ver=photo_ver+1 WHERE id=?", (data, user["id"]))
        db.commit()
        return page("My Profile", user, profile_form(current_user()), flash="Profile photo updated.")
    if request.method == "POST":
        name = request.form.get("name", "").strip()
        email = request.form.get("email", "").strip().lower()
        if not name or not email:
            return page("My Profile", user, profile_form(user), error="Name and email are required.")
        clash = db.execute("SELECT id FROM users WHERE email = ? AND id != ?", (email, user["id"])).fetchone()
        if clash:
            return page("My Profile", user, profile_form(user), error="That email is already used by another account.")
        username = request.form.get("username", "").strip().lower()
        if username:
            uerr = _username_error(db, username, exclude_id=user["id"])
            if uerr:
                return page("My Profile", user, profile_form(user), error=uerr)
        else:
            username = None
        role = request.form.get("role", "pilot")
        if role not in ("pilot", "crew", "other"):
            role = "pilot"
        try:
            position = user["position"]
        except (KeyError, IndexError):
            position = None
        if role == "pilot":
            _p = request.form.get("position_pilot", "pilot")
            position = _p if _p in PILOT_POSITIONS else "pilot"
        elif role == "crew":
            _p = request.form.get("position_crew", "flight_attendant")
            position = _p if _p in CREW_POSITIONS else "flight_attendant"
        try:
            db.execute("UPDATE users SET name=?, airline=?, base=?, aircraft=?, email=?, role=?, username=?, position=? WHERE id=?",
                       (name, request.form.get("airline", "").strip(), request.form.get("base", "").strip(),
                        request.form.get("aircraft", "").strip(), email, role, username, position, user["id"]))
            db.commit()
        except _INTEGRITY_ERRORS:
            db.rollback()
            uerr = _username_error(db, username, exclude_id=user["id"]) if username else None
            return page("My Profile", user, profile_form(user),
                        error=uerr or "That email is already used by another account.")
        user = current_user()
        return page("My Profile", user, profile_form(user), flash="Profile updated.")
    admin_card = (f'<div class="card"><h2>Admin</h2><p><a href="{url_for("admin")}">View app stats</a> — '
                  'registered users, check-ins, reviews.</p></div>') if _is_admin(user) else ""
    blocked_rows = db.execute(
        "SELECT u.id, u.name FROM blocks b JOIN users u ON u.id = b.blocked_id "
        "WHERE b.blocker_id = ? ORDER BY u.name", (user["id"],)).fetchall()
    blocked_card = ""
    if blocked_rows:
        _bitems = "".join(
            f'<li class="person-row"><span class="p-ava">{_avatar_html(b["id"], 46)}</span>'
            f'<div class="p-main"><div class="p-name">{esc(b["name"])}</div></div>'
            f'<form method="post" class="p-act" action="{url_for("unblock_user", user_id=b["id"])}">'
            f'<button type="submit" class="p-btn">Unblock</button></form></li>'
            for b in blocked_rows)
        blocked_card = ('<div class="card"><h2>Blocked members</h2>'
                        '<p class="muted">You don&rsquo;t see reviews or messages from members you block.</p>'
                        f'<ul class="person-list">{_bitems}</ul></div>')
    return page("My Profile", user, profile_form(user) + blocked_card + admin_card)

def _is_admin(user):
    """The app owner: the account matching ADMIN_OWNER_EMAIL (kept out of
    the repo). ADMIN_EMAIL is only the notification destination; it falls
    back as the owner match when ADMIN_OWNER_EMAIL is unset."""
    owner = os.environ.get("ADMIN_OWNER_EMAIL", "").strip().lower() \
        or os.environ.get("ADMIN_EMAIL", "").strip().lower()
    return bool(owner) and (user["email"] or "").strip().lower() == owner

def _traffic_stats():
    """Non-member view totals for the admin dashboard (landing-page and
    login-page views), written by
    /usr/local/bin/btwnflghts-traffic.sh on the VPS alongside the GoAccess
    report (cumulative counts from the nginx logs; no new tracking).
    Returns (views, unique_connections, since_label) or None when the
    stats file is missing or unreadable."""
    path = os.environ.get("TRAFFIC_STATS_PATH", "/opt/btwnflghts/traffic-stats.json")
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        views = int(data["login_views"])
        unique = int(data["login_unique_ips"])
        since = date.fromisoformat(str(data["since"]))
    except (OSError, ValueError, KeyError, TypeError):
        return None
    return views, unique, f"{since.strftime('%b')} {since.day}"


def _traffic_daily():
    """Per-day non-member view counts (landing page + login page) for the admin dashboard,
    from the same VPS traffic state the totals come from
    (/opt/btwnflghts/traffic-daily.json, written by
    btwnflghts-traffic-stats.py; the IPs stored there are SHA-256 hashes
    and are never read here). Returns {date: views}, or {} when the file
    is missing or unreadable."""
    path = os.environ.get("TRAFFIC_DAILY_PATH", "/opt/btwnflghts/traffic-daily.json")
    try:
        with open(path, "r", encoding="utf-8") as f:
            days = (json.load(f) or {}).get("days") or {}
        out = {}
        for key, slot in days.items():
            try:
                out[date.fromisoformat(str(key))] = int((slot or {}).get("views") or 0)
            except ValueError:
                continue
        return out
    except (OSError, ValueError, TypeError, AttributeError):
        return {}

def _to_date(value):
    """Normalize a created_at value — SQLite text 'YYYY-MM-DD HH:MM:SS' or a
    Postgres TIMESTAMPTZ datetime — to a date in the device timezone, or None."""
    dt = _to_device_dt(value)
    if dt is not None:
        return dt.date()
    s = str(value or "").strip()
    if len(s) < 10:
        return None
    try:
        return date.fromisoformat(s[:10])
    except ValueError:
        return None


@app.route("/my-reviews")
@login_required
def my_reviews():
    """Every review the signed-in pilot has written, newest first. This is
    the author's own list, so the check-in / in-area gates that scope other
    pilots' reviews do not apply here. Cards render through review_card,
    which already carries the owner's Edit / Delete controls."""
    user = current_user()
    rows = get_db().execute(
        """SELECT r.*, u.name AS author FROM reviews r JOIN users u ON u.id = r.user_id
           WHERE r.user_id = ? ORDER BY r.created_at DESC, r.id DESC""",
        (user["id"],)).fetchall()
    if not rows:
        body = ('<div class="card"><h2>My Reviews</h2>'
                '<p class="muted">You have not written any reviews yet. Search '
                f'<a href="{url_for("hotels")}">Hotels</a> or '
                f'<a href="{url_for("restaurants")}">Restaurants</a> '
                'to find a place and share what you thought of it.</p></div>')
        return page("My Reviews", user, body)
    kind_labels = {"hotel": "Hotel", "restaurant": "Restaurant",
                   "fbo": "FBO", "attraction": "Attraction"}
    counts = {}
    for r in rows:
        counts[r["kind"]] = counts.get(r["kind"], 0) + 1
    tab_defs = [("all", "All", len(rows)),
                ("hotel", "Hotels", counts.get("hotel", 0)),
                ("restaurant", "Restaurants", counts.get("restaurant", 0)),
                ("attraction", "Attractions", counts.get("attraction", 0)),
                ("fbo", "FBOs", counts.get("fbo", 0))]
    tabs_html = "".join(
        f'<button type="button" class="tag mr-tab" data-filter="{k}" '
        f'style="width:auto;cursor:pointer;min-height:40px">{esc(label)} ({n})</button>'
        for k, label, n in tab_defs)
    parts = ['<div class="card"><h2>My Reviews</h2>'
             f'<p class="muted">{len(rows)} review{"s" if len(rows) != 1 else ""} '
             'written by you.</p>'
             '<input type="search" id="mr_search" placeholder="Search your reviews" '
             'autocomplete="off">'
             f'<p style="line-height:2.2;margin:2px 0">{tabs_html}</p>'
             '<p class="muted" id="mr_count" style="margin:4px 0"></p>'
             '<p class="muted" id="mr_none" style="display:none">No reviews match '
             'your search. <a href="#" id="mr_reset">Show all your reviews</a></p>'
             '</div><div id="mr_list">']
    for r in rows:
        d = _to_date(r["created_at"])
        when = d.strftime("%b %d, %Y") if d else ""
        meta = " · ".join(p for p in [kind_labels.get(r["kind"], r["kind"]), when] if p)
        search_text = " ".join(" ".join(
            str(r[c] or "") for c in ("place_name", "notes", "city", "airport_code")
        ).split()).lower()
        parts.append(f'<div class="mr-item" data-kind="{esc(r["kind"] or "")}" '
                     f'data-search="{esc(search_text)}">')
        parts.append(f'<p class="muted" style="margin:14px 0 4px">{esc(meta)}</p>')
        parts.append(review_card(r, user))
        parts.append('</div>')
    parts.append('</div>')
    parts.append("""
<script>
(function(){
  var box=document.getElementById("mr_search");
  var items=document.querySelectorAll(".mr-item");
  var tabs=document.querySelectorAll(".mr-tab");
  var none=document.getElementById("mr_none");
  var count=document.getElementById("mr_count");
  var kind="all";
  function paintTabs(){
    for(var i=0;i<tabs.length;i++){
      var on=tabs[i].getAttribute("data-filter")===kind;
      tabs[i].style.background=on?"#0072C6":"";
      tabs[i].style.color=on?"#fff":"";
      tabs[i].style.borderColor=on?"#0072C6":"";
    }
  }
  function run(){
    var q=box.value.trim().toLowerCase();
    var words=q?q.split(/\\s+/):[];
    var shown=0;
    for(var i=0;i<items.length;i++){
      var it=items[i];
      var hit=kind==="all"||it.getAttribute("data-kind")===kind;
      if(hit&&words.length){
        var hay=it.getAttribute("data-search")||"";
        for(var w=0;w<words.length;w++){
          if(hay.indexOf(words[w])<0){hit=false;break;}
        }
      }
      it.style.display=hit?"":"none";
      if(hit)shown++;
    }
    if(none)none.style.display=shown===0?"":"none";
    if(count)count.textContent=(q||kind!=="all")?("Showing "+shown+" of "+items.length+" reviews"):"";
    if(window.pccInvalidateMaps)setTimeout(pccInvalidateMaps,60);
  }
  for(var t=0;t<tabs.length;t++){
    tabs[t].addEventListener("click",function(){kind=this.getAttribute("data-filter")||"all";paintTabs();run();});
  }
  box.addEventListener("input",run);
  var reset=document.getElementById("mr_reset");
  if(reset)reset.addEventListener("click",function(e){e.preventDefault();box.value="";kind="all";paintTabs();run();});
  paintTabs();
  run();
})();
</script>
""")
    return page("My Reviews", user, "".join(parts))


@app.route("/admin")
@login_required
def admin():
    """Owner-only dashboard: totals, recent activity, top places, moderation,
    plus the user list and recent logins."""
    user = current_user()
    if not _is_admin(user):
        return page("Admin", user, '<div class="card"><p class="muted">Not available.</p></div>')
    db = get_db()
    today = _device_today()
    week_ago = today - timedelta(days=6)  # last 7 days including today

    def _in_week(d):
        return d is not None and d >= week_ago

    users = db.execute(
        "SELECT id, name, email, role, airline, base, aircraft, created_at, "
        "profile_photo IS NOT NULL AS has_photo FROM users ORDER BY created_at").fetchall()
    checkins = db.execute("SELECT * FROM checkins").fetchall()
    reviews = db.execute("SELECT * FROM reviews").fetchall()
    messages = db.execute("SELECT * FROM messages").fetchall()
    logins = db.execute("SELECT * FROM login_events").fetchall()
    n_push = db.execute("SELECT count(*) AS n FROM push_subscriptions").fetchone()["n"]
    n_pending_requests = db.execute("SELECT count(*) AS n FROM friend_requests").fetchone()["n"]
    flagged = db.execute(
        "SELECT review_id, COUNT(*) AS c FROM reports GROUP BY review_id "
        "ORDER BY c DESC, review_id").fetchall()

    # --- totals + this week ---
    n_users_w = sum(1 for u in users if _in_week(_to_date(u["created_at"])))
    n_checkins_w = sum(1 for c in checkins if _in_week(_to_date(c["created_at"])))
    n_reviews_w = sum(1 for r in reviews if _in_week(_to_date(r["created_at"])))
    n_messages_w = sum(1 for m in messages if _in_week(_to_date(m["created_at"])))
    login_dates = [datetime.fromtimestamp(r["logged_in_at"], tz=_device_tz()).date()
                   for r in logins]
    n_logins_today = sum(1 for d in login_dates if d == today)
    n_logins_w = sum(1 for d in login_dates if d >= week_ago)

    # --- currently checked in ---
    current_by_user = {}
    for c in sorted(checkins, key=lambda c: (str(c["created_at"]), c["id"]), reverse=True):
        if c["user_id"] not in current_by_user and is_current(c):
            current_by_user[c["user_id"]] = c
    n_current = len(current_by_user)

    # --- 14-day activity (signups, check-ins, reviews per day) ---
    days = [today - timedelta(days=i) for i in range(13, -1, -1)]
    day_counts = {d: [0, 0, 0] for d in days}
    for u in users:
        d = _to_date(u["created_at"])
        if d in day_counts:
            day_counts[d][0] += 1
    for c in checkins:
        d = _to_date(c["created_at"])
        if d in day_counts:
            day_counts[d][1] += 1
    for r in reviews:
        d = _to_date(r["created_at"])
        if d in day_counts:
            day_counts[d][2] += 1
    max_day = max((max(v) for v in day_counts.values()), default=0)

    def _bar(h, color, label):
        pct = (h / max_day * 100) if max_day else 0
        return (f'<div title="{label}: {h}" style="flex:1;background:{color};'
                f'height:{max(pct, 2) if h else 2}%;border-radius:3px 3px 0 0"></div>')

    chart_cols = ""
    for d in days:
        u_n, c_n, r_n = day_counts[d]
        chart_cols += (f'<div style="flex:1;display:flex;flex-direction:column;align-items:stretch;'
                       f'justify-content:flex-end;height:110px;min-width:0">'
                       f'<div style="display:flex;gap:2px;align-items:flex-end;height:100%">'
                       f'{_bar(u_n, "#60B9FF", "Signups")}{_bar(c_n, "#2DD4BF", "Check-ins")}'
                       f'{_bar(r_n, "#FBBF24", "Reviews")}</div>'
                       f'<div class="muted" style="font-size:10px;text-align:center;margin-top:4px">'
                       f'{d.strftime("%m/%d")}</div></div>')
    chart = (f'<div class="card"><h2>Activity — last 14 days</h2>'
             f'<p class="muted" style="font-size:13px">'
             f'<span style="color:#60B9FF">■</span> Signups &nbsp;'
             f'<span style="color:#2DD4BF">■</span> Check-ins &nbsp;'
             f'<span style="color:#FBBF24">■</span> Reviews</p>'
             f'<div style="display:flex;gap:4px;align-items:flex-end">{chart_cols}</div></div>')

    # --- non-member landing page views, per day (same 14 days as the chart) ---
    daily_views = _traffic_daily()

    # --- landing time-on-page beacon, last 7 days (see /api/landing-beacon) ---
    lv_cutoff = (datetime.now(timezone.utc) - timedelta(days=7)).strftime("%Y-%m-%d %H:%M:%S")
    lv_rows = db.execute(
        "SELECT duration_ms, cta FROM landing_visits WHERE created_at >= ?",
        (lv_cutoff,)).fetchall()
    lv_durs = sorted(r["duration_ms"] for r in lv_rows)
    n_lv = len(lv_durs)
    if n_lv:
        lv_mid = n_lv // 2
        lv_median_ms = (lv_durs[lv_mid] if n_lv % 2
                        else (lv_durs[lv_mid - 1] + lv_durs[lv_mid]) / 2)
        lv_reg = sum(1 for r in lv_rows if r["cta"] == "register")
        lv_sign = sum(1 for r in lv_rows if r["cta"] == "signin")
        lv_lounge = sum(1 for r in lv_rows if r["cta"] == "lounge")
        beacon_line = (f'<p class="muted" style="font-size:13px">Time on page (beacon, last 7 days): '
                       f'{n_lv} timed visit{"s" if n_lv != 1 else ""} \u00b7 median {lv_median_ms / 1000:.1f}s \u00b7 '
                       f'clicked Create account {lv_reg} \u00b7 Sign in {lv_sign} \u00b7 Crew Lounge {lv_lounge}</p>')
    else:
        beacon_line = ('<p class="muted" style="font-size:13px">Time on page (beacon, last 7 days): '
                       'no timed visits yet</p>')
    if daily_views:
        dv_max = max((daily_views.get(d, 0) for d in days), default=0)
        dv_cols = ""
        for d in days:
            n = daily_views.get(d, 0)
            pct = (n / dv_max * 100) if dv_max else 0
            dv_cols += (f'<div style="flex:1;display:flex;flex-direction:column;align-items:stretch;'
                        f'justify-content:flex-end;height:110px;min-width:0">'
                        f'<div style="display:flex;align-items:flex-end;height:100%">'
                        f'<div title="{d.strftime("%b %d")}: {n} views" style="flex:1;background:#D4AF71;'
                        f'height:{max(pct, 2) if n else 2}%;border-radius:3px 3px 0 0"></div></div>'
                        f'<div class="muted" style="font-size:10px;text-align:center;margin-top:4px">'
                        f'{d.strftime("%m/%d")}</div>'
                        f'<div style="font-size:11px;text-align:center">{n}</div></div>')
        dv_today = daily_views.get(today, 0)
        dv_week = sum(n for d, n in daily_views.items() if d >= week_ago)
        daily_card = (f'<div class="card"><h2>Non-member landing page views \u2014 daily</h2>'
                      f'<p class="muted" style="font-size:13px">{dv_today} today \u00b7 {dv_week} in the last 7 days \u00b7 '
                      f'views of the landing and login pages by people not logged in, from the server logs</p>'
                      f'<div style="display:flex;gap:4px;align-items:flex-end">{dv_cols}</div>'
                      f'{beacon_line}</div>')
    else:
        daily_card = ""

    # --- top airports by check-ins ---
    from collections import Counter
    top_airports = Counter(c["airport_code"] for c in checkins if c["airport_code"]).most_common(5)
    airport_rows = "".join(
        f"<li><strong>{esc(code)}</strong> — {n} check-in{'s' if n != 1 else ''}</li>"
        for code, n in top_airports) or '<li class="muted">No check-ins yet.</li>'

    # --- top-rated places (min 2 reviews) ---
    place_stats = {}
    for r in reviews:
        key = (r["place_name"], r["kind"], r["city"] or "")
        s = place_stats.setdefault(key, [0, 0])
        s[0] += r["rating"]
        s[1] += 1
    top_places = sorted(
        ((name, kind, city, total / n, n) for (name, kind, city), (total, n)
         in place_stats.items() if n >= 2),
        key=lambda t: (-t[3], -t[4]))[:5]
    place_rows = "".join(
        f"<li><strong>{esc(name)}</strong> ({esc(kind)} · {esc(city)}) — "
        f"★ {avg:.1f} · {n} reviews</li>"
        for name, kind, city, avg, n in top_places) or '<li class="muted">No place has 2+ reviews yet.</li>'

    # --- needs attention: flagged reviews + pending friend requests ---
    flagged_rows = ""
    for f in flagged:
        r = next((x for x in reviews if x["id"] == f["review_id"]), None)
        if not r:
            continue
        hidden = " — hidden from others" if f["c"] >= 3 else ""
        author = next((u for u in users if u["id"] == r["user_id"]), None)
        author_name = author["name"] if author else "Unknown"
        flagged_rows += (f"<li><strong>{esc(r['place_name'])}</strong> ({esc(r['kind'])} · "
                         f"{esc(r['city'] or '')}) by {esc(author_name)} — {f['c']} report{'s' if f['c'] != 1 else ''}"
                         f"{hidden} "
                         f'<form method="post" action="{url_for("admin_delete_review", review_id=r["id"])}" '
                         f'style="display:inline;margin-left:8px">'
                         f'<button type="submit" style="background:#F87171;color:#071B2E;width:auto;padding:4px 10px" '
                         f'onclick="return confirm(\'Delete this review?\')">Delete review</button></form>'
                         f'<form method="post" action="{url_for("admin_dismiss_reports", review_id=r["id"])}" '
                         f'style="display:inline;margin-left:8px">'
                         f'<button type="submit" style="width:auto;padding:4px 10px" '
                         f'onclick="return confirm(\'Dismiss the report(s) and keep this review?\')">Dismiss report</button></form>'
                         + (f'<form method="post" action="{url_for("admin_remove_user", user_id=r["user_id"])}" '
                            f'style="display:inline;margin-left:8px">'
                            f'<button type="submit" style="background:#F87171;color:#071B2E;width:auto;padding:4px 10px" '
                            f'onclick="return confirm(\'Remove {esc(author_name)} and delete their account and all their content? This cannot be undone.\')">Remove author</button></form>'
                            if author and r["user_id"] != user["id"] else "")
                         + '</li>')
    attention = ""
    if flagged_rows or n_pending_requests:
        attention = (f'<div class="card"><h2>Needs attention</h2><ul>'
                     f'{flagged_rows}'
                     + (f"<li><strong>{n_pending_requests}</strong> pending friend request"
                        f"{'s' if n_pending_requests != 1 else ''}</li>"
                        if n_pending_requests else "")
                     + '</ul></div>')
    else:
        attention = ('<div class="card"><h2>Needs attention</h2>'
                     '<p class="muted">Nothing flagged. No pending friend requests.</p></div>')

    # --- recent activity: latest signups, check-ins, reviews ---
    events = []
    for u in users:
        events.append((_to_date(u["created_at"]), "Signed up", u["name"], ""))
    for c in checkins:
        label = f"{c['airport_code']} · {c['city']}"
        events.append((_to_date(c["created_at"]), "Checked in",
                       next((u["name"] for u in users if u["id"] == c["user_id"]), "?"), label))
    for r in reviews:
        events.append((_to_date(r["created_at"]), "Reviewed",
                       next((u["name"] for u in users if u["id"] == r["user_id"]), "?"),
                       f"{r['place_name']} ({r['kind']})"))
    events = [e for e in events if e[0] is not None]
    events.sort(key=lambda e: e[0], reverse=True)
    activity_rows = "".join(
        f"<li>{d.isoformat()} — <strong>{esc(kind)}</strong> · {esc(who)}"
        + (f" — {esc(detail)}" if detail else "") + "</li>"
        for d, kind, who, detail in events[:10]) or '<li class="muted">No activity yet.</li>'

    # --- stat cards ---
    def _stat(label, total, sub):
        return (f'<div style="flex:1;min-width:120px;background:#16334D;border:1px solid #2C4A61;color:#F1F5F9;'
                f'border-radius:12px;padding:14px">'
                f'<div style="font-size:26px;font-weight:700">{total}</div>'
                f'<div style="font-weight:600">{label}</div>'
                f'<div class="muted" style="font-size:13px;color:#9FB8CC">{sub}</div></div>')

    tstats = _traffic_stats()
    if tstats:
        nm_views, nm_unique, nm_since = tstats
        nonmember = _stat("Non-member views", nm_views,
                          f"Landing & login page views since {nm_since} · {nm_unique} different connections. "
                          "The front door for people not logged in.")
    else:
        nonmember = _stat("Non-member views", "—",
                          "Landing & login page views — the front door for people not logged in.")

    stats = (f'<div style="display:flex;gap:10px;flex-wrap:wrap;margin:12px 0">'
             f'{_stat("Users", len(users), f"+{n_users_w} this week")}'
             f'{_stat("Check-ins", len(checkins), f"{n_current} checked in now · +{n_checkins_w} this week")}'
             f'{_stat("Reviews", len(reviews), f"+{n_reviews_w} this week")}'
             f'{_stat("Messages", len(messages), f"+{n_messages_w} this week")}'
             f'{_stat("Logins", len(logins), f"{n_logins_today} today · +{n_logins_w} this week")}'
             f'{_stat("Push subscribers", n_push, "devices with push enabled")}'
             f'{nonmember}'
             f'</div>')

    # --- user list (existing) + remove photo ---
    def _checkin_text(uid):
        c = current_by_user.get(uid)
        if not c:
            return "no current check-in"
        label = f"{c['airport_code']} · {c['city']}"
        if c["state"]:
            label += f", {c['state']}"
        return f"checked in at {label}"

    def _remove_photo_form(uid):
        return (f' <form method="post" action="{url_for("admin_remove_photo", user_id=uid)}" '
                f'style="display:inline;margin-left:8px">'
                f'<button type="submit" style="background:#F87171;color:#071B2E;width:auto;padding:4px 10px" onclick="return confirm(\'Remove this profile photo?\')">'
                f'Remove photo</button></form>')

    def _remove_user_form(uid):
        return (f' <form method="post" action="{url_for("admin_remove_user", user_id=uid)}" '
                f'style="display:inline;margin-left:8px">'
                f'<button type="submit" style="background:#F87171;color:#071B2E;width:auto;padding:4px 10px" onclick="return confirm(\'Remove this user and all their content? This cannot be undone.\')">'
                f'Remove user</button></form>')

    rows = "".join(
        f"<li>{_avatar_html(u['id'], 28)}<a href=\"{url_for('admin_user_profile', user_id=u['id'])}\">{esc(u['name'])}</a> — {esc(u['email'])} "
        f"({esc(u['role'] or 'pilot').title()} · {esc(u['airline'])} · {esc(u['base'])} · {esc(u['aircraft'])}) "
        f"<span class='muted'>joined {esc(_fmt_stamp(u['created_at']))}</span>"
        f"{_remove_photo_form(u['id']) if u['has_photo'] else ''}"
        f"{_remove_user_form(u['id']) if u['id'] != user['id'] else ''}</li>"
        for u in users)

    # --- every login, most recent first, 20 per page ---
    n_logins = len(logins)
    per_page = 20
    total_pages = max(1, (n_logins + per_page - 1) // per_page)
    logins_page = request.args.get("logins_page", 1, type=int) or 1
    logins_page = max(1, min(logins_page, total_pages))
    offset = (logins_page - 1) * per_page
    recent = db.execute(
        "SELECT u.id AS uid, u.name, u.email, le.logged_in_at AS login_at "
        "FROM login_events le JOIN users u ON u.id = le.user_id "
        "ORDER BY le.logged_in_at DESC, le.id DESC LIMIT ? OFFSET ?",
        (per_page, offset)).fetchall()
    login_rows = "".join(
        f"<li>{_fmt_login_ts(r['login_at'])} — {esc(r['name'])} ({esc(r['email'])}) · "
        f"{esc(_checkin_text(r['uid']))}</li>"
        for r in recent)
    first = offset + 1 if recent else 0
    last = offset + len(recent)
    nav = ""
    if logins_page > 1:
        nav += f'<a href="{url_for("admin", logins_page=logins_page - 1)}">← Previous</a> '
    if logins_page < total_pages:
        nav += f'<a href="{url_for("admin", logins_page=logins_page + 1)}">Next →</a>'
    paging = (f'<p>Showing {first}–{last} of {n_logins} logins · '
              f'Page {logins_page} of {total_pages}</p>{nav}')

    body = (f'<h2 style="margin:4px 0 0">Admin dashboard</h2>'
            f'<p style="margin:10px 0 0"><a href="{url_for("admin_premium")}" '
            f'style="display:inline-block;background:#16334D;border:1px solid #2C4A61;color:#F1F5F9;'
            f'border-radius:999px;padding:8px 18px;color:#F1F5F9;text-decoration:none;'
            f'font-weight:700">\u2b50 Premium</a> '
            f'<span class="muted" style="font-size:13px">Manage Premium options, member by member</span></p>'
            f'{stats}{chart}{daily_card}'
            f'<div style="display:flex;gap:12px;flex-wrap:wrap">'
            f'<div class="card" style="flex:1;min-width:260px"><h2>Top airports</h2><ul>{airport_rows}</ul></div>'
            f'<div class="card" style="flex:1;min-width:260px"><h2>Top-rated places</h2><ul>{place_rows}</ul></div>'
            f'</div>'
            f'{attention}'
            f'<div class="card"><h2>Website traffic</h2><p><a href="{url_for("admin_traffic")}">View traffic report</a> '
            f'— visits, pages, referrers and browsers from the server logs (GoAccess, refreshed every 30 minutes).</p></div>'
            f'<div class="card"><h2>All reviews</h2><p><a href="{url_for("admin_reviews")}">View all reviews</a> '
            f'— every member review in one place, newest first, with search, kind filters, flag counts and hidden state.</p></div>'
            f'<div class="card"><h2>Recent activity</h2><ul>{activity_rows}</ul></div>'
            f'<div class="card"><h2>Users ({len(users)})</h2><ul>{rows}</ul></div>'
            f'<div class="card"><h2>Recent logins</h2>'
            f'<p class="muted">Every login, most recent first, 20 at a time. Logins are recorded from the Nov 8 update onward; logins before it were not tracked.</p>'
            f'<ul>{login_rows or "<li class=\"muted\">No logins recorded yet.</li>"}</ul>{paging}</div>')
    return page("Admin", user, body)

@app.route("/admin/delete-review/<int:review_id>", methods=["POST"])
@login_required
def admin_delete_review(review_id):
    """Owner removes a reported review (reports are acted on within
    24 hours — Apple Guideline 1.2)."""
    user = current_user()
    if not _is_admin(user):
        return page("Admin", user, '<div class="card"><p class="muted">Not available.</p></div>')
    db = get_db()
    db.execute("DELETE FROM photos WHERE review_id=?", (review_id,))
    db.execute("DELETE FROM reports WHERE review_id=?", (review_id,))
    db.execute("DELETE FROM reviews WHERE id=?", (review_id,))
    db.commit()
    return redirect(url_for("admin"))


@app.route("/admin/dismiss-reports/<int:review_id>", methods=["POST"])
@login_required
def admin_dismiss_reports(review_id):
    """Owner judges a report unfounded: delete only the report rows.
    The review, its photos and its author are untouched (a review hidden
    by 3+ flags becomes visible again once its reports are gone)."""
    user = current_user()
    if not _is_admin(user):
        return page("Admin", user, '<div class="card"><p class="muted">Not available.</p></div>')
    db = get_db()
    db.execute("DELETE FROM reports WHERE review_id=?", (review_id,))
    db.commit()
    return redirect(url_for("admin"))


@app.route("/admin/remove-user/<int:user_id>", methods=["POST"])
@login_required
def admin_remove_user(user_id):
    """Owner ejects a member: the account and everything it owns is
    deleted, the same cascade as a self-service account deletion."""
    user = current_user()
    if not _is_admin(user) or user_id == user["id"]:
        return page("Admin", user, '<div class="card"><p class="muted">Not available.</p></div>')
    db = get_db()
    uid = user_id
    db.execute("DELETE FROM photos WHERE review_id IN (SELECT id FROM reviews WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM reports WHERE review_id IN (SELECT id FROM reviews WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM reports WHERE reporter_id=?", (uid,))
    db.execute("DELETE FROM reviews WHERE user_id=?", (uid,))
    db.execute("DELETE FROM lounge_photos WHERE discussion_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM lounge_reports WHERE target_type='discussion' AND target_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM lounge_reports WHERE target_type='comment' AND target_id IN (SELECT id FROM lounge_comments WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM lounge_reports WHERE reporter_id=?", (uid,))
    db.execute("DELETE FROM lounge_comments WHERE discussion_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM lounge_comments WHERE user_id=?", (uid,))
    db.execute("DELETE FROM lounge_likes WHERE target_type='discussion' AND target_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM lounge_likes WHERE user_id=?", (uid,))
    db.execute("DELETE FROM lounge_bookmarks WHERE user_id=?", (uid,))
    db.execute("DELETE FROM place_favorites WHERE user_id=?", (uid,))
    db.execute("DELETE FROM lounge_bookmarks WHERE discussion_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM lounge_discussion_follows WHERE user_id=?", (uid,))
    db.execute("DELETE FROM lounge_discussion_follows WHERE discussion_id IN (SELECT id FROM lounge_discussions WHERE user_id=?)", (uid,))
    db.execute("DELETE FROM lounge_discussions WHERE user_id=?", (uid,))
    db.execute("DELETE FROM lounge_follows WHERE user_id=?", (uid,))
    db.execute("DELETE FROM lounge_notif_prefs WHERE user_id=?", (uid,))
    db.execute("UPDATE lounges SET created_by=NULL WHERE created_by=?", (uid,))
    db.execute("DELETE FROM checkins WHERE user_id=?", (uid,))
    db.execute("DELETE FROM friends WHERE user_id=? OR friend_id=?", (uid, uid))
    db.execute("DELETE FROM friend_requests WHERE from_user_id=? OR to_user_id=?", (uid, uid))
    db.execute("DELETE FROM group_reads WHERE user_id=?", (uid,))
    db.execute("DELETE FROM group_messages WHERE sender_id=?", (uid,))
    db.execute("DELETE FROM group_members WHERE user_id=?", (uid,))
    db.execute("DELETE FROM group_messages WHERE group_id IN (SELECT id FROM group_conversations WHERE creator_id=?)", (uid,))
    db.execute("DELETE FROM group_members WHERE group_id IN (SELECT id FROM group_conversations WHERE creator_id=?)", (uid,))
    db.execute("DELETE FROM group_reads WHERE group_id IN (SELECT id FROM group_conversations WHERE creator_id=?)", (uid,))
    db.execute("DELETE FROM group_conversations WHERE creator_id=?", (uid,))
    db.execute("DELETE FROM messages WHERE sender_id=? OR recipient_id=?", (uid, uid))
    db.execute("DELETE FROM hidden_chats WHERE user_id=? OR other_id=?", (uid, uid))
    db.execute("DELETE FROM blocks WHERE blocker_id=? OR blocked_id=?", (uid, uid))
    db.execute("DELETE FROM search_cache WHERE user_id=?", (uid,))
    db.execute("DELETE FROM push_subscriptions WHERE user_id=?", (uid,))
    db.execute("DELETE FROM password_resets WHERE user_id=?", (uid,))
    db.execute("DELETE FROM email_verifications WHERE user_id=?", (uid,))
    db.execute("DELETE FROM login_events WHERE user_id=?", (uid,))
    db.execute("DELETE FROM web_sessions WHERE user_id=?", (uid,))
    db.execute("DELETE FROM users WHERE id=?", (uid,))
    db.commit()
    return redirect(url_for("admin"))


@app.route("/admin/traffic")
@login_required
def admin_traffic():
    """Owner-only: serve the GoAccess website-traffic report generated on the
    server from the nginx access logs (refreshed every 30 minutes by
    /usr/local/bin/btwnflghts-traffic.sh on the VPS)."""
    user = current_user()
    if not _is_admin(user):
        return page("Admin", user, '<div class="card"><p class="muted">Not available.</p></div>')
    path = os.environ.get("TRAFFIC_REPORT_PATH", "/opt/btwnflghts/traffic-report.html")
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as f:
            report = f.read()
    except OSError:
        return page("Website traffic", user,
                    '<div class="card"><h2>Website traffic</h2>'
                    '<p class="muted">The traffic report has not been generated yet. '
                    'It is rebuilt from the server logs every 30 minutes — '
                    'check back shortly.</p></div>')
    return Response(_inject_traffic_backbar(report), mimetype="text/html")


# The GoAccess report is a standalone page with none of the site's navigation,
# which strands app users (no browser back button in the Capacitor shell).
# Inject a slim fixed back bar at serve time; the generated report file on the
# VPS is left untouched (a server script rebuilds it every 30 minutes).
_TRAFFIC_BACKBAR = (
    '<div id="bf-backbar" style="position:fixed;top:0;left:0;right:0;z-index:99999;'
    'background:#2196F3;color:#ffffff;font-family:sans-serif;font-size:15px;'
    'padding:10px 14px;display:flex;gap:18px;align-items:center;">'
    '<a href="/admin" style="color:#ffffff;text-decoration:none;font-weight:bold;">&#8592; Admin</a>'
    '<a href="/" style="color:#ffffff;text-decoration:none;font-weight:bold;">Home</a>'
    '<span>Website traffic</span></div>'
    '<style>body{padding-top:44px !important;}</style>'
)


def _inject_traffic_backbar(html):
    if "bf-backbar" in html:
        return html
    m = re.search(r"<body[^>]*>", html, re.IGNORECASE)
    if m:
        return html[:m.end()] + _TRAFFIC_BACKBAR + html[m.end():]
    return _TRAFFIC_BACKBAR + html

@app.route("/admin/remove-photo/<int:user_id>", methods=["POST"])
@login_required
def admin_remove_photo(user_id):
    """Owner removes a pilot's profile photo."""
    user = current_user()
    if not _is_admin(user):
        return page("Admin", user, '<div class="card"><p class="muted">Not available.</p></div>')
    db = get_db()
    db.execute("UPDATE users SET profile_photo=NULL, photo_ver=photo_ver+1 WHERE id=?", (user_id,))
    db.commit()
    return redirect(url_for("admin"))

@app.route("/admin/premium")
@login_required
def admin_premium():
    """Owner-only: manage Premium options member by member. Every option
    in PREMIUM_OPTIONS is its own per-member switch backed by its own
    users column; flipping one takes effect immediately and never
    touches the member's other options."""
    user = current_user()
    if not _is_admin(user):
        return page("Premium", user, '<div class="card"><p class="muted">Not available.</p></div>')
    db = get_db()
    cols = ", ".join(o["column"] for o in PREMIUM_OPTIONS)
    members = db.execute(
        f"SELECT id, name, username, position, {cols} FROM users ORDER BY name").fetchall()

    summary_lines = ""
    for o in PREMIUM_OPTIONS:
        n = sum(1 for m in members if _premium_on(m, o))
        summary_lines += (f'<p style="margin:4px 0">\u2713 <strong>{esc(o["label"])}</strong> \u2014 '
                          f'{n} member{"s" if n != 1 else ""} ha{"ve" if n != 1 else "s"} it on</p>')
    summary = (f'<div class="card"><h2>Premium options</h2>{summary_lines}'
               '<p class="muted" style="margin:8px 0 0">Each new Premium feature '
               'gets its own switch here.</p></div>')

    rows = ""
    for m in members:
        on_count = sum(1 for o in PREMIUM_OPTIONS if _premium_on(m, o))
        state = (f'{on_count} option{"s" if on_count != 1 else ""} on'
                 if on_count else "All off")
        meta = " \u00b7 ".join(x for x in [esc(m["username"] or ""),
                                           esc(m["position"] or "")] if x)
        switches = ""
        for o in PREMIUM_OPTIONS:
            on = _premium_on(m, o)
            bg = "#0072C6" if on else "#526579"
            switches += (
                f'<div style="display:flex;align-items:center;gap:10px;padding:8px 0 0 58px">'
                f'<span style="flex:1;min-width:0">'
                f'<span style="display:block;font-weight:700">{esc(o["label"])}</span>'
                f'<span class="muted" style="display:block;font-size:12.5px">{esc(o["subtext"])}</span></span>'
                f'<form method="post" style="margin:0" '
                f'action="{url_for("admin_premium_toggle", user_id=m["id"], option_key=o["key"])}">'
                f'<button type="submit" style="background:{bg};width:auto;padding:6px 16px;'
                f'border-radius:999px">{"On" if on else "Off"}</button></form></div>')
        search_text = " ".join(str(x or "") for x in
                               (m["name"], m["username"], m["position"])).lower()
        rows += (
            f'<div class="prem-member" id="prem-{m["id"]}" data-search="{esc(search_text)}">'
            f'<div class="prem-head" style="display:flex;align-items:center;gap:12px;'
            f'padding:10px 0;cursor:pointer;min-width:0">'
            f'<span class="p-ava">{_avatar_html(m["id"], 46, lazy=True)}</span>'
            f'<span class="p-main"><span class="p-name" style="display:block">{esc(m["name"])}</span>'
            f'<span class="p-meta" style="display:block">{meta}</span></span>'
            f'<span class="p-act"><span class="muted">{esc(state)}</span>'
            f'<span class="prem-chev" style="font-size:15px">\u25b8</span></span></div>'
            f'<div class="prem-opts" style="display:none">{switches}'
            f'<p class="muted" style="margin:8px 0 2px 58px;font-size:12.5px">'
            'Future Premium options appear here as their own switches.</p>'
            '</div></div>')

    body = (
        '<style>.prem-member{border-top:1px solid var(--border-soft)}'
        '.prem-member:first-child{border-top:0}'
        'html.light .prem-member{border-top-color:#D6E0EA}</style>'
        f'<p style="margin:4px 0 8px"><a href="{url_for("admin")}">\u2190 Admin</a></p>'
        '<div style="display:flex;align-items:center;gap:10px;margin:0 0 10px">'
        '<h2 style="margin:0">Premium</h2>'
        '<span class="tag" style="margin:0">Owner only</span></div>'
        f'{summary}'
        '<div class="card"><h2>Members</h2>'
        '<input type="search" id="prem_search" placeholder="Search members" autocomplete="off">'
        f'<div id="prem_list" style="margin-top:6px">{rows}</div>'
        '<p class="muted" id="prem_none" style="display:none;margin:10px 0 0">'
        'No members match your search.</p>'
        '</div>'
        '<p class="muted" style="text-align:center">Each switch takes effect '
        'immediately, per member.</p>'
        """
<script>
(function(){
  var box=document.getElementById("prem_search");
  var members=document.querySelectorAll(".prem-member");
  var none=document.getElementById("prem_none");
  function run(){
    var q=box.value.trim().toLowerCase();
    var words=q?q.split(/\\s+/):[];
    var shown=0;
    for(var i=0;i<members.length;i++){
      var m=members[i];
      var hay=m.getAttribute("data-search")||"";
      var hit=true;
      for(var w=0;w<words.length;w++){
        if(hay.indexOf(words[w])<0){hit=false;break;}
      }
      m.style.display=hit?"":"none";
      if(hit)shown++;
    }
    if(none)none.style.display=shown===0?"":"none";
  }
  box.addEventListener("input",run);
  var heads=document.querySelectorAll(".prem-head");
  for(var i=0;i<heads.length;i++){
    heads[i].addEventListener("click",function(){
      var wrap=this.parentNode;
      var opts=wrap.querySelector(".prem-opts");
      var chev=wrap.querySelector(".prem-chev");
      var open=opts.style.display!=="none";
      opts.style.display=open?"none":"";
      if(chev)chev.textContent=open?"\u25b8":"\u25be";
    });
  }
  if(location.hash.indexOf("#prem-")===0){
    var el=document.querySelector(location.hash);
    if(el){
      var o=el.querySelector(".prem-opts");
      if(o)o.style.display="";
      var c=el.querySelector(".prem-chev");
      if(c)c.textContent="\u25be";
    }
  }
  run();
})();
</script>
""")
    return page("Premium", user, body)


@app.route("/admin/premium/toggle/<int:user_id>/<option_key>", methods=["POST"])
@login_required
def admin_premium_toggle(user_id, option_key):
    """Owner flips one Premium option for one member. The column comes
    from the server-side PREMIUM_OPTIONS registry, never from the URL,
    and the change takes effect immediately."""
    user = current_user()
    if not _is_admin(user):
        return page("Premium", user, '<div class="card"><p class="muted">Not available.</p></div>')
    option = PREMIUM_OPTION_KEYS.get(option_key)
    if option is None:
        return redirect(url_for("admin_premium"))
    col = option["column"]
    db = get_db()
    db.execute(f"UPDATE users SET {col} = CASE WHEN COALESCE({col}, 0) = 0 "
               "THEN 1 ELSE 0 END WHERE id=?", (user_id,))
    db.commit()
    return redirect(url_for("admin_premium") + f"#prem-{user_id}")


@app.route("/admin/reviews")
@login_required
def admin_reviews():
    """Owner-only: every member review in one place, newest first, with
    search, a kind filter, a flagged-only toggle and pagination.
    Read-only — moderation actions (delete review, dismiss reports)
    stay on the /admin dashboard. Hidden state and flag counts come
    from the same reports data members' views use: a review flagged
    by 3+ members is hidden from everyone but its author
    (hidden_review_ids)."""
    user = current_user()
    if not _is_admin(user):
        return page("Admin Reviews", user, '<div class="card"><p class="muted">Not available.</p></div>')
    db = get_db()
    q = (request.args.get("q") or "").strip()
    kind = (request.args.get("kind") or "all").strip().lower()
    if kind not in ("all", "hotel", "restaurant", "fbo", "attraction"):
        kind = "all"
    flagged_only = request.args.get("flagged") == "1"

    where, params = [], []
    if kind != "all":
        where.append("r.kind = ?")
        params.append(kind)
    if flagged_only:
        # "Flagged" as the dashboard's Needs attention list uses it:
        # any review with at least one report. Hidden (3+) is a
        # separate state, badged on the row itself.
        where.append("r.id IN (SELECT review_id FROM reports)")
    if q:
        like = "%" + q.lower() + "%"
        where.append("(LOWER(r.notes) LIKE ? OR LOWER(r.place_name) LIKE ? "
                     "OR LOWER(u.name) LIKE ? OR LOWER(u.username) LIKE ?)")
        params += [like, like, like, like]
    where_sql = (" WHERE " + " AND ".join(where)) if where else ""

    total_all = db.execute("SELECT count(*) AS n FROM reviews").fetchone()["n"]
    total = db.execute(
        "SELECT count(*) AS n FROM reviews r JOIN users u ON u.id = r.user_id"
        + where_sql, params).fetchone()["n"]
    per_page = 20
    total_pages = max(1, (total + per_page - 1) // per_page)
    pg = request.args.get("page", 1, type=int) or 1
    pg = max(1, min(pg, total_pages))
    offset = (pg - 1) * per_page
    rows = db.execute(
        "SELECT r.*, u.name AS author, u.username AS author_username "
        "FROM reviews r JOIN users u ON u.id = r.user_id" + where_sql +
        " ORDER BY r.created_at DESC, r.id DESC LIMIT ? OFFSET ?",
        params + [per_page, offset]).fetchall()

    flag_counts = {r["review_id"]: r["c"] for r in db.execute(
        "SELECT review_id, COUNT(*) AS c FROM reports GROUP BY review_id").fetchall()}
    hidden = hidden_review_ids()

    items = ""
    for r in rows:
        n_flags = flag_counts.get(r["id"], 0)
        is_hidden = r["id"] in hidden
        tags = "".join(f'<span class="tag">{esc(t.strip())}</span>'
                       for t in (r["tags"] or "").split(",") if t.strip())
        safety = _safety_val(r)
        safety_html = (f' <span title="Safety — how safe the pilot felt here">'
                       f'\U0001f6e1 {safety}/5</span>' if safety else "")
        loc = " \u00b7 ".join(x for x in [esc(r["airport_code"] or ""),
                                          esc(r["city"] or "")] if x)
        anon = (' <span class="muted">(posted anonymously \u2014 members see '
                '&ldquo;Anonymous&rdquo;)</span>' if r["is_anonymous"] else "")
        flag_html = ""
        if n_flags:
            flag_html = (f'<p style="margin:6px 0 0;color:#F87171">\u2691 '
                         f'{n_flags} flag{"s" if n_flags != 1 else ""}'
                         + (' \u00b7 <strong>Hidden from members</strong> '
                            '(flagged by 3+ members)' if is_hidden else '')
                         + '</p>')
        items += (
            f'<div class="card review-card">'
            f'<strong>{esc(r["place_name"])}</strong> '
            f'<span class="tag" style="margin:0">'
            f'{esc(_LANDING_KIND_LABELS.get(r["kind"], r["kind"]))}</span> '
            f'<span class="stars">{stars(r["rating"])}</span>{safety_html}'
            f'<div class="muted">'
            + (f'{loc} \u00b7 ' if loc else '')
            + f'by {esc(r["author"])} (@{esc(r["author_username"] or "")}){anon}'
            f' \u00b7 {esc(_fmt_stamp(r["created_at"]))}</div>'
            + (f'<div>{tags}</div>' if tags else '')
            + f'<p style="white-space:pre-wrap">{esc(r["notes"])}</p>'
            + review_photos_html(r["id"])
            + flag_html +
            '</div>')
    if not rows:
        items = '<div class="card"><p class="muted">No reviews match.</p></div>'

    kind_opts = "".join(
        f'<option value="{v}"{" selected" if kind == v else ""}>{label}</option>'
        for v, label in [("all", "All kinds"), ("hotel", "Hotels"),
                         ("restaurant", "Restaurants"),
                         ("attraction", "Attractions"), ("fbo", "FBOs")])
    controls = (
        '<div class="card"><form method="get" action="/admin/reviews" '
        'style="display:flex;gap:10px;flex-wrap:wrap;align-items:flex-end;margin:0">'
        '<span style="flex:1;min-width:180px"><label for="q">Search</label>'
        f'<input type="search" id="q" name="q" value="{esc(q)}" '
        'placeholder="Review text, author, or place" autocomplete="off" '
        'style="margin-bottom:0"></span>'
        '<span style="min-width:150px"><label for="kind">Kind</label>'
        f'<select id="kind" name="kind" style="margin-bottom:0">{kind_opts}</select></span>'
        '<label style="display:flex;align-items:center;gap:6px;padding-bottom:8px">'
        f'<input type="checkbox" name="flagged" value="1"'
        f'{" checked" if flagged_only else ""}> Flagged only</label>'
        '<button type="submit" style="width:auto;padding:10px 22px">Filter</button>'
        '</form></div>')

    def _qs(page_no):
        args = {}
        if q:
            args["q"] = q
        if kind != "all":
            args["kind"] = kind
        if flagged_only:
            args["flagged"] = "1"
        args["page"] = page_no
        return url_for("admin_reviews") + "?" + urllib.parse.urlencode(args)

    nav = ""
    if pg > 1:
        nav += f'<a href="{_qs(pg - 1)}">\u2190 Previous</a> '
    if pg < total_pages:
        nav += f'<a href="{_qs(pg + 1)}">Next \u2192</a>'
    first = offset + 1 if rows else 0
    last = offset + len(rows)
    paging = (f'<p>Showing {first}\u2013{last} of {total} reviews \u00b7 '
              f'Page {pg} of {total_pages}</p>{nav}')

    body = (
        f'<p style="margin:4px 0 8px"><a href="{url_for("admin")}">\u2190 Admin</a></p>'
        '<div style="display:flex;align-items:center;gap:10px;margin:0 0 10px">'
        '<h2 style="margin:0">All reviews</h2>'
        '<span class="tag" style="margin:0">Owner only</span></div>'
        f'<p class="muted" style="margin:0 0 10px">{total_all} review'
        f'{"s" if total_all != 1 else ""} in total \u00b7 newest first \u00b7 '
        'read-only \u2014 deleting a review or dismissing its reports '
        'stays on the Admin dashboard.</p>'
        f'{controls}{items}'
        f'<div class="card">{paging}</div>')
    return page("Admin Reviews", user, body)


@app.route("/admin/user/<int:user_id>")
@login_required
def admin_user_profile(user_id):
    """Owner-only: view any user's full profile, read-only."""
    user = current_user()
    if not _is_admin(user):
        return page("Admin", user, '<div class="card"><p class="muted">Not available.</p></div>')
    db = get_db()
    u = db.execute(
        "SELECT id, name, email, username, role, position, airline, base, aircraft, "
        "created_at, email_verified, profile_photo IS NOT NULL AS has_photo "
        "FROM users WHERE id=?", (user_id,)).fetchone()
    if not u:
        return page("Admin", user, '<div class="card"><p class="muted">User not found.</p></div>')
    uid = u["id"]
    n_checkins = db.execute("SELECT count(*) AS n FROM checkins WHERE user_id=?", (uid,)).fetchone()["n"]
    n_reviews = db.execute("SELECT count(*) AS n FROM reviews WHERE user_id=?", (uid,)).fetchone()["n"]
    n_friends = db.execute("SELECT count(*) AS n FROM friends WHERE user_id=?", (uid,)).fetchone()["n"]
    n_logins = db.execute("SELECT count(*) AS n FROM login_events WHERE user_id=?", (uid,)).fetchone()["n"]
    last_login = db.execute(
        "SELECT max(logged_in_at) AS m FROM login_events WHERE user_id=?", (uid,)).fetchone()["m"]
    current = None
    for c in db.execute("SELECT * FROM checkins WHERE user_id=? ORDER BY id DESC", (uid,)).fetchall():
        if is_current(c):
            current = c
            break
    if current:
        cur_text = f"Checked in at {current['airport_code']} · {current['city']}"
        if current["state"]:
            cur_text += f", {current['state']}"
    else:
        cur_text = "Not checked in"

    def _row(label, value):
        if value is None or str(value).strip() == "":
            value = "—"
        return (f'<p style="margin:6px 0"><span class="muted">{esc(label)}:</span> '
                f'<strong>{esc(str(value))}</strong></p>')

    remove_form = ""
    if u["has_photo"]:
        remove_form = (f'<form method="post" action="{url_for("admin_remove_photo", user_id=uid)}" '
                       f'style="margin-top:10px">'
                       f'<button type="submit" style="background:#F87171;color:#071B2E;width:auto;padding:6px 12px" '
                       f'onclick="return confirm(\'Remove this profile photo?\')">Remove photo</button></form>')
    body = (f'<p><a href="{url_for("admin")}">← Back to admin</a></p>'
            f'<div class="card"><h2>{esc(u["name"])}</h2>'
            f'<p>{_avatar_html(uid, 72)}</p>'
            + _row("Email", u["email"])
            + _row("Username", ("@" + u["username"]) if u["username"] else None)
            + _row("Role", (u["role"] or "pilot").title())
            + _row("Position", u["position"])
            + _row("Airline", u["airline"])
            + _row("Base", u["base"])
            + _row("Aircraft", u["aircraft"])
            + _row("Joined", _fmt_stamp(u["created_at"]))
            + _row("Email verified", "Yes" if u["email_verified"] else "No")
            + _row("Status", cur_text)
            + _row("Activity", f"{n_checkins} check-ins · {n_reviews} reviews · "
                                f"{n_friends} friends · {n_logins} logins")
            + _row("Last login", _fmt_login_ts(last_login) if last_login else "Never")
            + remove_form
            + '</div>')
    return page("User profile", user, body)

def _role_options(selected):
    return "".join(
        f'<option value="{v}"{" selected" if v == selected else ""}>{v.title()}</option>'
        for v in ("pilot", "crew", "other"))

def profile_form(user):
    role = user["role"] if user["role"] in ("pilot", "crew", "other") else "pilot"
    try:
        _uname = user["username"] or ""
    except (KeyError, IndexError):
        _uname = ""
    try:
        _pos = user["position"]
    except (KeyError, IndexError):
        _pos = None
    try:
        _has_photo = bool(user["profile_photo"])
    except (KeyError, IndexError):
        _has_photo = False
    remove_form = ('<form method="post" style="margin-top:8px"><input type="hidden" name="form" value="photo">'
                   '<input type="hidden" name="remove" value="1">'
                   '<button type="submit" style="background:#F87171;color:#071B2E;width:auto;padding:8px 12px" onclick="return confirm(\'Remove your profile photo?\')">Remove photo</button></form>') if _has_photo else ""
    photo_card = (f'<div class="card"><h2>Profile photo</h2>'
                  f'<p>{_avatar_html(user["id"], 72)}</p>'
                  f'<form method="post" enctype="multipart/form-data"><input type="hidden" name="form" value="photo">'
                  f'<label>Choose a photo</label><input type="file" name="photo" accept="image/*" onchange="this.form.submit()">'
                  f'</form>{remove_form}</div>')
    return photo_card + f"""<div class="card"><h2>My Profile</h2>
    <form method="post"><label>Name</label><input name="name" value="{esc(user['name'])}" required>
    <label>Username</label><input name="username" value="{esc(_uname)}" autocomplete="username">
    <label>Role</label><select name="role" id="profile_role">{_role_options(role)}</select>
    <div id="pos_wrap_pilot"><label>Position</label><select name name="position_pilot">{_position_options(_pos, PILOT_POSITIONS)}</select></div>
    <div id="pos_wrap_crew"><label>Position</label><select name="position_crew">{_position_options(_pos, CREW_POSITIONS)}</select></div>
    <label>Airline</label><input name="airline" value="{esc(user['airline'])}">
    <label>Base</label><input name="base" value="{esc(user['base'])}">
    <label>Aircraft</label><input name="aircraft" value="{esc(user['aircraft'])}">
    <label>Email</label><input type="email" name="email" value="{esc(user['email'])}" required>
    <button type="submit">Save</button></form></div>
    <script>(function(){{var r=document.getElementById('profile_role'),wp=document.getElementById('pos_wrap_pilot'),wc=document.getElementById('pos_wrap_crew');function t(){{wp.style.display=(r.value==='pilot')?'':'none';wc.style.display=(r.value==='crew')?'':'none';}}r.addEventListener('change',t);t();}})();</script>
    <div class="card"><h2>Notification sounds</h2>
    <p class="muted">Saved on this device. Heard while the app is open.</p>
    <label>Message sound</label><select id="msg_sound"><option value="ding">Ding</option><option value="chime">Chime</option><option value="beep">Double beep</option><option value="pop">Pop</option></select>
    <button type="button" onclick="pccTestSound('msg')" style="width:auto">Test</button>
    <label>Check-in sound</label><select id="ring_sound"><option value="ring">Ring</option><option value="triple">Triple chime</option><option value="phone">Phone ring</option><option value="soft">Soft bell</option></select>
    <button type="button" onclick="pccTestSound('ring')" style="width:auto">Test</button></div>
    <div class="card"><h2>Push notifications</h2>
    <p class="muted">Alerts on this device even when the app is closed. Uses your phone's notification sound.</p>
    <p id="push_status">Checking…</p>
    <button type="button" id="push_enable" onclick="pccPushEnable()" style="width:auto;display:none">Enable notifications</button>
    <button type="button" id="push_disable" onclick="pccPushDisable()" style="width:auto;display:none">Disable notifications</button></div>{PUSH_JS}
    <div class="card"><h2>Change password</h2>
    <form method="post"><input type="hidden" name="form" value="password">
    <label>Current password</label><div class="pw_wrap"><input type="password" name="current_password" required autocomplete="current-password"><button type="button" class="pw_toggle">Show</button></div>
    <label>New password (at least 8 characters)</label><div class="pw_wrap"><input type="password" name="new_password" required autocomplete="new-password"><button type="button" class="pw_toggle">Show</button></div>
    <button type="submit">Change password</button></form></div>
    <div class="card"><h2>Delete account</h2>
    <p class="muted">This permanently deletes your account and everything in it — your reviews, check-ins, messages and friends. This cannot be undone.</p>
    <form method="post"><input type="hidden" name="form" value="delete_account">
    <label>Password</label><div class="pw_wrap"><input type="password" name="delete_password" required autocomplete="current-password"><button type="button" class="pw_toggle">Show</button></div>
    <button type="submit" style="background:#F87171;color:#071B2E" onclick="return confirm('Delete your account permanently? This cannot be undone.')">Delete my account</button></form></div>
    <script>document.querySelectorAll('.pw_toggle').forEach(function(b){{b.addEventListener('click',function(){{var i=b.parentElement.querySelector('input');var s=i.type==='password';i.type=s?'text':'password';b.textContent=s?'Hide':'Show';}});}});</script>"""

@app.route("/")
def index():
    user = current_user()
    if not user:
        # Logged-out visitors get the public landing page; members go
        # straight to Home, exactly as before (the terms gate below is
        # the one login_required used to apply here).
        return landing_page()
    if not _terms_accepted(user):
        return redirect(url_for("accept_terms", next=request.path))
    db = get_db()
    checkin = current_checkin(user["id"])
    notes = get_flashed_messages()
    try:
        _unread = _dm_unread_count(user["id"]) + _group_unread_count(user["id"])
    except Exception:
        _unread = 0
    first = esc(user["name"].split()[0]) if user["name"] else ""
    hero = (f'<div class="hero"><div class="hero-avatar">{_avatar_html(user["id"], 84)}</div>'
            f'<div><h1><span id="hero_greet">Good morning,</span> <span class="hero-name">{first}</span></h1>'
            f'<p class="hero-sub">Where are you between flights today?</p></div></div>'
            f'<script>(function(){{var h=new Date().getHours();'
            f'var g=h<12?"Good morning":h<18?"Good afternoon":"Good evening";'
            f'document.getElementById("hero_greet").textContent=g+", ";}})();</script>')
    msg_badge = f' <span class="msgdot">{_unread}</span>' if _unread else ""
    quick = (f'<div class="card"><h2>⚡ Quick Actions</h2><div class="qa-grid">'
             f'<a class="qa-tile" href="{url_for("hotels")}"><span class="e">🛏</span>Hotels</a>'
             f'<a class="qa-tile" href="{url_for("restaurants")}"><span class="e">🍽</span>Restaurants</a>'
             f'<a class="qa-tile" href="{url_for("attractions")}"><span class="e">🎡</span>Attractions</a>'
             f'<a class="qa-tile" href="{url_for("messages")}"><span class="e">💬</span>Messages{msg_badge}</a>'
             f'</div></div>')
    fmap_json = json.dumps(friends_on_map(db, user)).replace("<", "\\u003c")
    fmap_tag = f'<script type="application/json" id="locmap_friends_data">{fmap_json}</script>'
    body = (hero
            + '<div class="home-grid">'
            + current_checkin_html(checkin, user)
            + LOCMAP_HTML
            + fmap_tag
            + '<div class="home-stack">' + friends_nearby_html(db, user, checkin) + quick + '</div>'
            + '</div>'
            + LOCMAP_JS
            + upcoming_checkins_html(user)
            + fbo_area_html(db, user, checkin)
            + area_reviews_html(db, user, checkin))
    return page("Home", user, body, flash=" ".join(notes) if notes else None)

# ---------------------------------------------------------------- board
def airports_within(lat, lon, radius_miles=20):
    """Airports within radius_miles, sorted by distance. Each is (code, city, name, distance_mi).

    Dedupes by coordinates — the dataset lists the same airport under both its
    ICAO (KCKB) and IATA (CKB) codes. Prefers the ICAO (K-prefixed) code.
    """
    if not AIRPORT_COORDS:
        return []
    by_coord = {}
    for code, (alat, alon, city, name) in AIRPORT_COORDS.items():
        p1, p2 = math.radians(lat), math.radians(alat)
        dphi = math.radians(alat - lat)
        dlmb = math.radians(alon - lon)
        a = math.sin(dphi / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dlmb / 2) ** 2
        d = 2 * 3958.8 * math.asin(math.sqrt(a))
        if d <= radius_miles:
            key = (round(alat, 4), round(alon, 4))
            existing = by_coord.get(key)
            # Prefer ICAO (K-prefixed, 4-letter) over IATA (3-letter).
            if existing is None or (len(code) == 4 and code.startswith("K") and len(existing[0]) != 4):
                by_coord[key] = (code, city, name, round(d, 1))
    out = list(by_coord.values())
    out.sort(key=lambda x: x[3])
    return out


def airports_near_city(city, state=None, radius_miles=20):
    """Airports within radius_miles of a city (and state, when given).

    Verifies the city + state against the bundled US cities dataset (local,
    no network — Nominatim rate-limits the server's shared IP): the city must
    appear in that state's list. The city's coordinates from the same dataset
    are the search centre.

    Returns ([(code, city, name, dist)], matched_city, verified_bool).
    verified_bool is True only when the city was confirmed in the state.
    """
    city = (city or "").strip()
    state = (state or "").strip().upper()
    if not city or not state or not AIRPORT_COORDS:
        return [], None, False
    cities = load_us_cities().get(state, {})
    # Case-insensitive city lookup.
    match = None
    for name, coords in cities.items():
        if name.lower() == city.lower():
            match = (name, coords)
            break
    if match is None:
        return [], None, False
    matched, (lat, lon) = match
    return airports_within(lat, lon, radius_miles), matched, True


def nearest_airport_for(lat, lon):
    """(code, city, name, distance_mi) of the nearest bundled airport, or Nones."""
    if not AIRPORT_COORDS:
        return None, None, None, None
    best, best_d = None, None
    for code, (alat, alon, city, name) in AIRPORT_COORDS.items():
        # Haversine distance in miles.
        p1, p2 = math.radians(lat), math.radians(alat)
        dphi = math.radians(alat - lat)
        dlmb = math.radians(alon - lon)
        a = math.sin(dphi / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dlmb / 2) ** 2
        d = 2 * 3958.8 * math.asin(math.sqrt(a))
        if best_d is None or d < best_d:
            best, best_d = (code, city, name), d
    if best is None:
        return None, None, None, None
    code, city, name = best
    return code, city, name, round(best_d, 1)


@app.route("/nearby-airports")
@login_required
def nearby_airports():
    """Airports within 20 miles of a tap-initiated GPS fix. Nothing is stored."""
    try:
        lat = float(request.args.get("lat", ""))
        lon = float(request.args.get("lon", ""))
    except (TypeError, ValueError):
        return jsonify({"error": "bad coordinates"}), 400
    radius = float(request.args.get("radius", "20"))
    found = airports_within(lat, lon, radius)
    return jsonify({"airports": [{"code": c, "city": ci, "name": n, "distance_mi": d}
                                 for c, ci, n, d in found]})


# In-memory cache: airport code -> state code (from Nominatim reverse geocode).
_AIRPORT_STATE_CACHE = {}


def airport_state(code):
    """State code for an airport code (reverse geocode, cached). Returns "" when unknown."""
    code = (code or "").strip().upper()
    if not code or code not in AIRPORT_COORDS:
        return ""
    state = _AIRPORT_STATE_CACHE.get(code)
    if state is None:
        lat, lon, _city, _name = AIRPORT_COORDS[code]
        params = urllib.parse.urlencode({
            "lat": lat, "lon": lon, "format": "json", "addressdetails": 1})
        try:
            r = http_get_json(f"https://nominatim.openstreetmap.org/reverse?{params}")
            addr = (r or {}).get("address", {})
            state = (addr.get("ISO3166-2-lvl4") or "").replace("US-", "").upper()
            if not state:
                state = (addr.get("state_code") or addr.get("state") or "").strip().upper()
                if len(state) > 2:
                    state = {v.upper(): k for k, v in US_STATES}.get(state, "")
        except Exception:
            state = ""
        _AIRPORT_STATE_CACHE[code] = state or ""
    return state


def verify_checkin(code, city, state):
    """Verify an airport code, city, and state agree. Returns (ok, error).

    - Unknown code -> not ok.
    - City must match the dataset city for that code.
    - State, when given, must match the airport's state (reverse geocode).
      If the state lookup fails (network), the state check is skipped.
    """
    code = (code or "").strip().upper()
    city = (city or "").strip()
    state = (state or "").strip().upper()
    if not code or code not in AIRPORT_COORDS:
        return False, f"Unknown airport code {code}."
    _lat, _lon, db_city, _name = AIRPORT_COORDS[code]
    if city.lower() != db_city.strip().lower():
        return False, f"{code} is in {db_city}, not {city}."
    if state:
        real_state = airport_state(code)
        if real_state and state != real_state:
            return False, f"{code} is in {real_state}, not {state}."
    return True, ""


@app.route("/airport-info")
@login_required
def airport_info():
    """City + state for an airport code. State comes from a reverse geocode
    of the airport's coordinates (cached in-memory after the first lookup)."""
    code = request.args.get("code", "").strip().upper()
    if not code or code not in AIRPORT_COORDS:
        return jsonify({"error": "unknown code"}), 404
    _lat, _lon, city, name = AIRPORT_COORDS[code]
    return jsonify({"code": code, "city": city, "state": airport_state(code), "name": name})


# US cities by state (bundled dataset, public domain — kelvins/US-Cities-Database).
# Format: {STATE: {CITY: [lat, lon]}}.
_US_CITIES = None


def load_us_cities():
    """Load the bundled cities dataset once (cached in memory)."""
    global _US_CITIES
    if _US_CITIES is None:
        try:
            with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                   "static", "us_cities.json"), encoding="utf-8") as f:
                _US_CITIES = json.load(f)
        except Exception:
            _US_CITIES = {}
    return _US_CITIES


@app.route("/cities-in-state")
@login_required
def cities_in_state():
    """All cities in a state, sorted. Used to populate the city dropdown."""
    state = request.args.get("state", "").strip().upper()
    if not state:
        return jsonify({"cities": []})
    cities = load_us_cities().get(state, {})
    return jsonify({"cities": sorted(cities.keys())})


@app.route("/airports-near-city")
@login_required
def airports_near_city_route():
    """Airports within 20 miles of a typed city + state.

    Both city and state are required before the search begins. The city and
    state are verified against Nominatim first — if the city isn't in that
    state, no airports are returned (verified: false).
    """
    city = request.args.get("city", "").strip()
    state = request.args.get("state", "").strip()
    if not city or not state:
        return jsonify({"airports": [], "matched_city": None, "verified": False})
    found, matched, verified = airports_near_city(city, state)
    return jsonify({"airports": [{"code": c, "city": ci, "name": n, "distance_mi": d}
                                 for c, ci, n, d in found],
                    "matched_city": matched, "verified": verified})


@app.route("/nearest_airport")
@login_required
def nearest_airport():
    """Nearest airport to a tap-initiated GPS fix. Nothing is stored."""
    try:
        lat = float(request.args.get("lat", ""))
        lon = float(request.args.get("lon", ""))
    except (TypeError, ValueError):
        return jsonify({"error": "bad coordinates"}), 400
    code, city, name, dist = nearest_airport_for(lat, lon)
    if code is None:
        return jsonify({"error": "airport data unavailable"}), 503
    return jsonify({"code": code, "city": city, "name": name, "distance_mi": dist})


@app.route("/api/updates")
@login_required
def api_updates():
    """Polled by the open app (every 30s): friends newly checked in at the
    user's place, plus the unread message count. Powers the ring/ding sounds."""
    user = current_user()
    db = get_db()
    checkin = current_checkin(user["id"])
    friends = []
    if checkin:
        rows = db.execute(
            """SELECT c.*, u.name FROM checkins c
               JOIN friends f ON f.friend_id = c.user_id
               JOIN users u ON u.id = c.user_id
               WHERE f.user_id = ? AND c.checked_out = 0""", (user["id"],)).fetchall()
        friends = [{"id": r["id"], "name": r["name"],
                    "airport": r["airport_code"], "city": r["city"]}
                   for r in rows if is_current(r) and area_matches(checkin, r["airport_code"], r["city"])]
    unread = _dm_unread_count(user["id"]) + _group_unread_count(user["id"])
    latest = db.execute(
        """SELECT u.id AS sender_id, u.name, m.id AS mid, m.created_at FROM messages m JOIN users u ON u.id = m.sender_id
           LEFT JOIN hidden_chats h ON h.user_id = ? AND h.other_id = m.sender_id
           WHERE m.recipient_id = ? AND m.is_read = 0 AND m.id > COALESCE(h.hidden_up_to_id, 0)
           ORDER BY m.created_at DESC, m.id DESC LIMIT 1""",
        (user["id"], user["id"])).fetchone()
    latest_from = latest["name"] if latest else None
    latest_from_id = latest["sender_id"] if latest else None
    glatest = db.execute(
        """SELECT u.id AS sender_id, u.name, gm.group_id, gm.id AS mid, gm.created_at
           FROM group_messages gm JOIN users u ON u.id = gm.sender_id
           JOIN group_members gmb ON gmb.group_id = gm.group_id AND gmb.user_id = ?
           LEFT JOIN group_reads gr ON gr.group_id = gm.group_id AND gr.user_id = ?
           WHERE gm.sender_id != ? AND gm.id > COALESCE(gr.last_read_id, 0)
           ORDER BY gm.created_at DESC, gm.id DESC LIMIT 1""",
        (user["id"], user["id"], user["id"])).fetchone()
    if glatest and (not latest or (glatest["created_at"], glatest["mid"]) >= (latest["created_at"], latest["mid"])):
        # The newest unread is a group message: name the sender, and point
        # the tap-through at the group thread (the poller builds
        # "/messages/" + latest_from_id).
        latest_from = glatest["name"]
        latest_from_id = f"group/{glatest['group_id']}"
    return jsonify({"checkin_id": checkin["id"] if checkin else None,
                    "friends": friends, "unread": unread,
                    "latest_from": latest_from,
                    "latest_from_id": latest_from_id})

def _slot_checkout_form(slot, label):
    """Small form that checks the user out of one place (hotel or restaurant)."""
    return (f'<form method="post" action="{url_for("checkout_place")}" style="display:block;margin:2px 0 6px" '
            f'onsubmit="return confirm(\'Check out of this {label}?\')">'
            f'<input type="hidden" name="slot" value="{slot}">'
            f'<button type="submit" style="width:auto;padding:4px 10px">Leaving</button></form>')


def upcoming_checkins_html(user):
    """Card listing the user's future-dated check-ins, with edit/cancel."""
    rows = upcoming_checkins(user["id"])
    if not rows:
        return ""
    items = "".join(
        f"<li>{checkin_label(r)} <span class='muted'>— {esc(r['start_date'])} to {esc(r['end_date'] or 'open')}</span> "
        f"<a href=\"{url_for('edit_checkin', id=r['id'])}\">Edit</a> "
        f"<form method=\"post\" action=\"{url_for('cancel_checkin')}\" style=\"display:inline\" "
        f"onsubmit=\"return confirm('Cancel this upcoming check-in?')\">"
        f"<input type=\"hidden\" name=\"id\" value=\"{r['id']}\">"
        f"<button type=\"submit\" style=\"width:auto;padding:4px 10px;background:#F87171;color:#071B2E\">Cancel</button></form></li>"
        for r in rows)
    return f'<div class="card"><h2>Upcoming</h2><ul>{items}</ul></div>'


def current_checkin_html(checkin, user=None):
    """Card showing the user's active check-in (hotel/restaurant places link to the review form)."""
    if not checkin:
        return (f'<div class="card loc-card"><div class="loc-head">'
                f'<h2>📍 Airport Location</h2></div>'
                f'<p style="color:#F1F5F9">No active check-in.</p>'
                f'<p><a href="{url_for("board")}" class="ghost-btn">Locate</a></p></div>')
    def _review_url(place, kind):
        return (url_for("new_review") + "?" + urllib.parse.urlencode(
            {"kind": kind, "place": place,
             "airport": checkin["airport_code"], "city": checkin["city"]}))
    def _place_link(place, kind):
        return f'<a href="{_review_url(place, kind)}">{esc(place)}</a>'
    status_lines = []
    entered = []  # (place, kind) in display order, for the review prompt box
    if checkin["hotel_place"]:
        status_lines.append(f"Hotel: {_place_link(checkin['hotel_place'], 'hotel')}")
        status_lines.append(_slot_checkout_form('hotel', 'hotel'))
        entered.append((checkin["hotel_place"], "hotel"))
    if checkin["restaurant_place"]:
        status_lines.append(f"Restaurant: {_place_link(checkin['restaurant_place'], 'restaurant')}")
        status_lines.append(_slot_checkout_form('restaurant', 'restaurant'))
        entered.append((checkin["restaurant_place"], "restaurant"))
    if checkin["attraction_place"]:
        status_lines.append(f"Attraction: {_place_link(checkin['attraction_place'], 'attraction')}")
        status_lines.append(_slot_checkout_form('attraction', 'attraction'))
        entered.append((checkin["attraction_place"], "attraction"))
    if not status_lines and checkin["place_name"]:
        # Legacy rows (pre hotel/restaurant split).
        kind = checkin["kind"] or "hotel"
        status_lines.append(f"{_place_link(checkin['place_name'], kind)}")
        status_lines.append(_slot_checkout_form(kind, kind))
        entered.append((checkin["place_name"], kind))
    # Gold "Leave a review" prompt (approved rendition, 2026-12-19): one row
    # per place entered on this check-in. A place flips to the flat
    # "✓ Reviewed" row once THIS member has a review for it — matched on the
    # same identity the review form stores: kind + place name (whitespace/
    # case-normalized), at this check-in's airport when the review carries
    # one. Another member's review never flips the row.
    prompt_html = ""
    if entered and user:
        def _norm_place(s):
            return " ".join((s or "").lower().split())
        def _airport_key(raw):
            # Same airport, different code form: a review created from a
            # place card can carry the ICAO code (KORD, PANC, CYYZ) while
            # the check-in carries the IATA code (ORD, ANC, YYZ), or the
            # reverse. The bundled dataset lists both forms at identical
            # coordinates, so known codes key by those coordinates — that
            # equates only codes for the SAME airport (KAAA and AAA are
            # different airports and stay different), unlike stripping a
            # prefix. A typed K/P/C-prefixed form the dataset doesn't list
            # (e.g. KHNL for Honolulu) keys by its 3-letter form when that
            # is a known airport. Blank stays blank (matches any airport,
            # as before); unknown codes key by themselves.
            c = (raw or "").strip().upper()
            if not c:
                return ""
            coords = AIRPORT_COORDS.get(c)
            if coords is None and len(c) == 4 and c[0] in "KPC":
                coords = AIRPORT_COORDS.get(c[1:])
            if coords is not None:
                return (coords[0], coords[1])
            return c
        my_codes = {}
        for r in get_db().execute(
                "SELECT kind, place_name, airport_code FROM reviews WHERE user_id = ?",
                (user["id"],)).fetchall():
            my_codes.setdefault((r["kind"], _norm_place(r["place_name"])), set()).add(
                _airport_key(r["airport_code"]))
        code = _airport_key(checkin["airport_code"])
        rows = []
        for place, kind in entered:
            codes = my_codes.get((kind, _norm_place(place)))
            if codes and ("" in codes or code in codes):
                rows.append(f'<div class="rev-row done"><span>{esc(place)}</span>'
                            f'<span class="rev-done">✓ Reviewed</span></div>')
            else:
                rows.append(f'<a class="rev-row" href="{_review_url(place, kind)}">'
                            f'<span>Review {esc(place)}</span>'
                            f'<span class="rev-chev">›</span></a>')
        prompt_html = ('<div class="rev-prompt"><div class="rev-title">⭐ Leave a review</div>'
                       '<p class="rev-sub">Tap a place from your check-in and tell the crew how it was.</p>'
                       + "".join(rows) + '</div>')
    # Stale check-in prompt, merged into this card (Bobby, 2026-12-28 —
    # rendition approved): replaces the separate Home card. Same due rule
    # as stale_prompt_html used: over two weeks, no end date, and not
    # confirmed "still here" within the last two weeks.
    stale_html = ""
    if _stale_age_due(checkin) and not _stale_recent(checkin, "stale_confirmed_at"):
        stale_html = (f'<div class="stale-block"><p class="stale-title">📍 Still in {esc(checkin["city"] or checkin["airport_code"])}?</p>'
                      f'<p class="stale-line">You\'ve been checked in there for over two weeks.</p>'
                      f'<div class="stale-actions"><form method="post" action="{url_for("checkin_still_here")}"><button type="submit">Still here</button></form>'
                      f'<a href="{url_for("edit_checkin")}" class="ghost-btn">Update check-in</a></div></div>')
    loc = f'{esc(checkin["airport_code"])} – {esc(checkin["city"])}'
    try:
        _st = checkin["state"]
    except (KeyError, IndexError):
        _st = None
    if _st:
        loc += f', {esc(_st)}'
    status_html = "<br>".join(status_lines)
    return f"""<div class="card loc-card"><div class="loc-head"><h2>📍 Airport Location</h2><span class="active-pill"><span class="dot"></span>Active</span></div>
      <p class="loc-place">{loc}</p>
      <p style="color:#F1F5F9">📅 {esc(checkin['start_date'])} to {esc(checkin['end_date'] or 'open')}</p>
      {stale_html}
      <p><strong>{status_html}</strong></p>
      {prompt_html}
      <div class="loc-actions"><a href="{url_for('edit_checkin')}" class="ghost-btn">✏️ Edit location</a><a href="{url_for('board')}" class="ghost-btn">🎯 Locate again</a></div>
      <form method="post" action="{url_for('board')}" onsubmit="return confirm('Check out of this location?')"><input type="hidden" name="action" value="checkout">
      <button type="submit">✈️ Leaving the area</button></form></div>"""


def friends_on_map(db, user):
    """Friends currently checked in, grouped by airport, for the Home map.

    Returns [{code, city, state, lat, lon, names, friends}] — one entry
    per airport that has bundled coordinates. friends carries one
    {name, photo, initial} per friend for the map pins: photo is the
    versioned profile-photo URL (via _avatar_info/_photo_url, which
    never select the photo blob) or None when the friend has no photo.
    Current check-ins only: current_checkin already excludes upcoming
    (future) and checked-out stays. Coordinates come from the bundled
    airport dataset, never from anyone's phone."""
    friend_rows = db.execute(
        "SELECT u.* FROM friends f JOIN users u ON u.id = f.friend_id WHERE f.user_id = ?", (user["id"],)
    ).fetchall()
    groups = {}
    for fr in friend_rows:
        fc = current_checkin(fr["id"])
        if not fc:
            continue
        code = (fc["airport_code"] or "").strip().upper()
        coords = AIRPORT_COORDS.get(code)
        if not coords:
            continue
        g = groups.get(code)
        if g is None:
            g = groups[code] = {"code": code, "city": fc["city"] or "",
                                "state": fc["state"] or "",
                                "lat": coords[0], "lon": coords[1],
                                "names": [], "friends": []}
        g["names"].append(fr["name"])
        info = _avatar_info(fr["id"])
        photo = None
        if info and info[1]:
            photo = _photo_url(fr["id"], info[2])
        initial = (fr["name"] or "?").strip()[:1].upper() or "?"
        g["friends"].append({"name": fr["name"], "photo": photo,
                             "initial": initial})
    return list(groups.values())


def friends_nearby_html(db, user, checkin):
    """Friends in the same area: checked in at an airport within 25 miles
    of the user's check-in airport, measured airport-to-airport on the
    bundled dataset coordinates (never anyone's phone location). When
    either airport has no bundled coordinates, the older same-airport /
    same-city match decides, so nobody who showed up before disappears.
    Nearest first."""
    friend_rows = db.execute(
        "SELECT u.* FROM friends f JOIN users u ON u.id = f.friend_id WHERE f.user_id = ?", (user["id"],)
    ).fetchall()
    my_coords = None
    if checkin:
        my_coords = AIRPORT_COORDS.get((checkin["airport_code"] or "").strip().upper())
    scored = []
    for fr in friend_rows:
        fc = current_checkin(fr["id"])
        if not (checkin and fc):
            continue
        fc_coords = AIRPORT_COORDS.get((fc["airport_code"] or "").strip().upper())
        if my_coords and fc_coords:
            dist = haversine_miles(my_coords[0], my_coords[1], fc_coords[0], fc_coords[1])
            if dist > 25:
                continue
        elif not ((fc["airport_code"] or "").upper() == (checkin["airport_code"] or "").upper()
                  or (fc["city"] or "").strip().lower() == (checkin["city"] or "").strip().lower()):
            continue
        else:
            dist = 0.0
        scored.append((dist, fr, fc))
    scored.sort(key=lambda t: t[0])
    nearby = [f"{_avatar_html(fr['id'], 28)}{esc(fr['name'])} — {checkin_label(fc)}"
              for _dist, fr, fc in scored]
    nearby_html = "".join(f"<li>{n}</li>" for n in nearby) or "<li class='muted'>No friends checked in to the same area.</li>"
    try:
        _pending = db.execute(
            "SELECT COUNT(*) AS n FROM friend_requests WHERE to_user_id = ?",
            (user["id"],)).fetchone()["n"]
    except Exception:
        _pending = 0
    badge = f' <span class="msgdot">{_pending}</span>' if _pending else ""
    return (f'<div class="card"><h2>👥 Friends in the same area</h2><ul>{nearby_html}</ul>'
            f'<p><a href="{url_for("friends")}">Manage friends</a>{badge}</p></div>')


def area_reviews_html(db, user, checkin):
    """Newest pilot reviews in the user's check-in area."""
    if not checkin:
        return ""
    rev_rows = db.execute(
        """SELECT r.*, u.name AS author FROM reviews r JOIN users u ON u.id = r.user_id
           ORDER BY r.created_at DESC, r.id DESC""").fetchall()
    rev_rows = [r for r in visible_reviews(rev_rows, user)
                if review_in_area(checkin, r)][:20]
    html = '<div class="card"><h2>✏️ Pilot reviews in this area</h2>'
    if rev_rows:
        html += (f'<p class="muted">{len(rev_rows)} reviews at '
                 f'{esc(checkin["airport_code"])} · {esc(checkin["city"])}</p></div>')
        html += '<div class="reviews-grid">' + "".join(review_card(r, user) for r in rev_rows) + '</div>'
    else:
        html += '<p class="muted">No pilot reviews here yet — be the first.</p></div>'
    return html


def fbo_area_html(db, user, checkin):
    """FBOs in the area, server-rendered from the check-in airport code.

    Uses AirNav (fast, ~2s) with per-check-in caching. No JavaScript —
    the list renders with the page so there's nothing to get stuck.
    """
    if not checkin:
        return ""
    radius = 3
    manual = (url_for("new_review") + "?" + urllib.parse.urlencode(
        {"kind": "fbo", "airport": checkin["airport_code"] or "", "city": checkin["city"] or ""}))
    # Cached?
    cached = load_search_cache(user["id"], "fbo", checkin)
    if cached and cached[0] == radius:
        _r, centre, results = cached
        error = None
    else:
        fbos, _err = airnav_fbos(checkin["airport_code"])
        if fbos is None:
            # AirNav errored — fall back to OSM (slow, but better than nothing).
            centre, results, error = places_at_checkin(checkin, radius, "fbo")
            if results is not None and not error:
                save_search_cache(user["id"], "fbo", checkin, radius, centre, results)
        else:
            results = [{"name": f["name"], "brand": "", "lat": None, "lon": None,
                        "address": "", "phone": f["phone"], "website": "", "cuisine": "",
                        "hours": "", "atype": "", "distance": 0.0, "logo": f.get("logo", "")} for f in fbos]
            centre = None
            code = (checkin["airport_code"] or "").strip().upper()
            if code in AIRPORT_COORDS:
                _lat, _lon, _city, _name = AIRPORT_COORDS[code]
                centre = (_lat, _lon, f"{_name}, {_city}")
            error = None
            save_search_cache(user["id"], "fbo", checkin, radius, centre, results)
    html = f'<div class="card mini" id="fbo-area"><h2>FBOs in the area</h2>'
    if results is None:
        html += '<p class="muted">Could not resolve the check-in location.</p>'
    else:
        html += external_results_html("fbo", (centre, results, error, radius, checkin), user, with_map=False)
    html += (f'<p><a href="{manual}">Add FBO review</a> '
             f'<span class="muted">— don\u2019t see yours? add it by name.</span></p></div>')
    # FBO reviews live in "Pilot reviews in this area" below — rendering them
    # here too showed each one twice on Home.
    return html


def airnav_fbos(airport_code):
    """FBOs at a US airport from AirNav (fast, reliable; OSM has sparse FBO data).

    Returns (list of {name, phone}, error). Empty list (no error) means the
    airport page loaded but listed no FBOs.
    """
    import re
    code = (airport_code or "").strip().upper()
    if not code:
        return [], "no airport code"
    url = f"https://www.airnav.com/airport/{code}"
    req = urllib.request.Request(url, headers={"User-Agent": "BtwnFlghts/1.0 (pilot FBO directory)"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            h = r.read().decode("utf-8", "ignore")
    except Exception as e:
        return None, str(e)[:100]
    start = h.find("FBO, Fuel Providers")
    if start == -1:
        return [], "no FBO section"
    section = h[start:start + 40000]
    seen = {}
    # FBO links use the canonical ICAO code (e.g. KTEB) even when the page
    # was fetched via the IATA code (TEB) — match any airport code here.
    for m in re.finditer(r"/airport/[A-Z0-9]{3,4}/([A-Z0-9_]{2,})", section):
        fcode = m.group(1)
        if fcode in seen:
            continue
        ahead = section[m.end():m.end() + 600]
        # Name is either IMG alt text or the link text itself.
        name = None
        alt_m = re.search(r'alt="([^"]+)"', ahead)
        if alt_m:
            name = alt_m.group(1).strip()
        if not name:
            txt_m = re.search(r">([^<]{2,80})</A>", ahead)
            if txt_m:
                name = txt_m.group(1).strip()
        if not name or "Add a business" in name or "://" in name:
            continue
        phone_m = re.search(r"(\d{3}-\d{3}-\d{4})", ahead)
        phone = phone_m.group(1) if phone_m else ""
        # Logo: IMG src (make absolute). Not all FBOs have one.
        logo = ""
        img_m = re.search(r'<IMG[^>]*src="([^"]+)"', ahead)
        if img_m:
            logo = img_m.group(1)
            if logo.startswith("//"):
                logo = "https:" + logo
            # Skip spacer/pixel images
            if "1dot.gif" in logo or "width=1" in ahead[ahead.find(logo)-50:ahead.find(logo)]:
                logo = ""
        seen[fcode] = {"name": name, "phone": phone, "logo": logo}
    return list(seen.values()), None


@app.route("/fbos")
@login_required
def fbo_list():
    """FBO search fragment for the Home page (lazy-loaded; cached per check-in).

    Primary source is AirNav (real FBO directory for US airports, fast).
    Falls back to the OSM name search when AirNav has nothing.
    Anchored tightly to the check-in airport (3 mi) — FBOs are on the field.
    ?lat=&lon= searches around a one-time GPS fix instead (never stored);
    the nearest airport supplies the Add-review context.
    Failed searches are NOT cached, so the list retries on the next Home
    visit and fills in on its own once the listing service recovers.
    """
    user = current_user()
    checkin = current_checkin(user["id"])
    radius = 3
    lat_arg, lon_arg = request.args.get("lat"), request.args.get("lon")
    if lat_arg and lon_arg:
        try:
            glat, glon = float(lat_arg), float(lon_arg)
            if not (-90 <= glat <= 90 and -180 <= glon <= 180):
                raise ValueError
        except (TypeError, ValueError):
            return '<p class="muted">Could not read your location.</p>'
        code, city, _name, _dist = nearest_airport_for(glat, glon)
        # GPS "near me": AirNav for the nearest airport, else OSM.
        # Works without a check-in — uses the current GPS fix.
        fbos, _err = airnav_fbos(code) if code else (None, "no airport")
        if fbos is not None:
            results = [{"name": f["name"], "brand": "", "lat": None, "lon": None,
                        "address": "", "phone": f["phone"], "website": "", "cuisine": "",
                        "hours": "", "atype": "", "distance": 0.0, "logo": f.get("logo", "")} for f in fbos]
            place = {"airport_code": code or "", "city": city or ""}
            centre = (glat, glon, "your current location")
            return external_results_html("fbo", (centre, results, None, radius, place), user, with_map=False)
        centre, results, error = places_at_coords(
            glat, glon, radius, "fbo", display="your current location", city_hint=city or "")
        place = {"airport_code": code or "", "city": city or ""}
        if error and not results:
            return ('<p class="muted">The FBO directory is temporarily unavailable '
                    '(map service is slow right now) — try again in a moment.</p>')
        return external_results_html("fbo", (centre, results, error, radius, place), user, with_map=False)
    if not checkin:
        return ""
    cached = load_search_cache(user["id"], "fbo", checkin)
    if cached and cached[0] == radius:
        _r, centre, results = cached
        return external_results_html("fbo", (centre, results, None, radius, checkin), user, with_map=False)
    # Check-in airport: AirNav first (real FBO data), OSM fallback.
    fbos, _err = airnav_fbos(checkin["airport_code"])
    if fbos is not None:
        # AirNav answered (even if zero FBOs) — authoritative for US airports.
        # Don't fall back to the slow OSM search when AirNav says none.
        results = [{"name": f["name"], "brand": "", "lat": None, "lon": None,
                    "address": "", "phone": f["phone"], "website": "", "cuisine": "",
                    "hours": "", "atype": "", "distance": 0.0, "logo": f.get("logo", "")} for f in fbos]
        centre = None
        code = (checkin["airport_code"] or "").strip().upper()
        if code in AIRPORT_COORDS:
            _lat, _lon, _city, _name = AIRPORT_COORDS[code]
            centre = (_lat, _lon, f"{_name}, {_city}")
        save_search_cache(user["id"], "fbo", checkin, radius, centre, results)
        return external_results_html("fbo", (centre, results, None, radius, checkin), user, with_map=False)
    # AirNav errored — fall back to OSM.
    centre, results, error = places_at_checkin(checkin, radius, "fbo")
    if results is not None and not error:
        save_search_cache(user["id"], "fbo", checkin, radius, centre, results)
    if results is None:
        return '<p class="muted">Could not resolve the check-in location.</p>'
    if error and not results:
        return ('<p class="muted">The FBO directory is temporarily unavailable '
                '(map service is slow right now) — it will appear on its own. '
                'You can still <a href="' +
                esc(url_for("new_review") + "?" + urllib.parse.urlencode(
                    {"kind": "fbo", "airport": checkin["airport_code"] or "",
                     "city": checkin["city"] or ""})) +
                '">add an FBO review by name</a>.</p>')
    return external_results_html("fbo", (centre, results, error, radius, checkin), user, with_map=False)


@app.route("/board", methods=["GET", "POST"])
@login_required
def board():
    user = current_user()
    db = get_db()
    flash = None
    if request.method == "POST" and request.form.get("action") == "checkin":
        place = request.form.get("place_name", "").strip() or None
        code = request.form.get("airport_code", "").strip().upper()
        city = request.form.get("city", "").strip()
        state = request.form.get("state", "").strip().upper() or None
        kind = request.form.get("kind", "").strip()
        kind = kind if kind in ("hotel", "restaurant", "attraction") else None
        start = request.form.get("start_date") or _device_today().isoformat()
        end = request.form.get("end_date") or None
        # The airport code, city, and state must verify against each other
        # before a check-in is saved.
        verified = True
        if not place:
            verified, err = verify_checkin(code, city, state)
            if not verified:
                flash = err
        if not verified:
            pass  # flash already set; fall through to re-render the form.
        elif place and kind in ("hotel", "restaurant", "attraction"):
            # From a search result: attach the place to the matching slot of the
            # current check-in at this place instead of replacing the whole check-in.
            col = {"hotel": "hotel_place", "restaurant": "restaurant_place",
                   "attraction": "attraction_place"}[kind]
            cur = current_checkin(user["id"])
            if cur and (cur["airport_code"] or "").upper() == code and \
                    (cur["city"] or "").strip().lower() == city.strip().lower():
                db.execute(f"UPDATE checkins SET {col}=? WHERE id=?", (place, cur["id"]))
            else:
                db.execute(
                    f"INSERT INTO checkins (user_id, airport_code, city, state, {col}, start_date, end_date) "
                    "VALUES (?,?,?,?,?,?,?)",
                    (user["id"], code, city, state, place, start, end))
            db.execute("DELETE FROM search_cache WHERE user_id=? AND (upper(airport_code) != ? OR lower(city) != ?)",
                       (user["id"], code, city.strip().lower()))
            db.commit()
            return redirect(url_for("index"))
        else:
            # Main check-in form: a new check-in at a new place.
            db.execute(
                "INSERT INTO checkins (user_id, airport_code, city, state, start_date, end_date) VALUES (?,?,?,?,?,?)",
                (user["id"], code, city, state, start, end))
            # A new place means old search results no longer apply.
            db.execute("DELETE FROM search_cache WHERE user_id=? AND (upper(airport_code) != ? OR lower(city) != ?)",
                       (user["id"], code, city.strip().lower()))
            db.commit()
            # Friend nearby alerts go out only for a check-in that starts today —
            # a future-dated check-in stays silent until its date arrives.
            # "Today" is the device's date (tz cookie), not the server's.
            if start <= _device_today().isoformat():
                buds = []
                for fr in db.execute(
                        "SELECT u.* FROM friends f JOIN users u ON u.id = f.friend_id WHERE f.user_id = ?",
                        (user["id"],)).fetchall():
                    fc = current_checkin(fr["id"])
                    if fc and (fc["airport_code"].upper() == code
                               or fc["city"].strip().lower() == city.strip().lower()):
                        buds.append(fr)
                if buds:
                    for fr in buds:
                        _fa_push = _premium_on(fr, PREMIUM_OPTION_KEYS["friend_alert_push"])
                        if _fa_push:
                            # Premium (Friend arrival push): the alert
                            # arrives as a push; email is only the fallback
                            # when the friend has no push route — the same
                            # rule as message notifications.
                            if _send_push(fr["id"], f"{user['name']} checked in at {code} / {city}",
                                       f"{user['name']} just checked in at {code} / {city}, where you are checked in too.", "/"):
                                continue
                        send_email(fr["email"], f"{user['name']} checked in at {code} / {city}",
                                   f"{user['name']} just checked in at {code} / {city}, where you are checked in too.\n\n"
                                   "Open BtwnFlghts to say hi.")
            else:
                flask_flash(f"Check-in saved for {start} — it will become your current check-in on that date.")
            return redirect(url_for("index"))
    if request.method == "POST" and request.form.get("action") == "checkout":
        cur = current_checkin(user["id"])
        if cur:
            db.execute("UPDATE checkins SET checked_out = 1 WHERE id = ?", (cur["id"],))
        db.commit()
        flask_flash("Left the area.")
        return redirect(url_for("index"))
    checkin = current_checkin(user["id"])
    # Check-in history: past check-ins only (upcoming ones get their own card).
    all_rows = db.execute(
        "SELECT * FROM checkins WHERE user_id=? ORDER BY created_at DESC, id DESC", (user["id"],)).fetchall()
    upcoming_ids = {r["id"] for r in all_rows if is_upcoming(r)}
    past = [r for r in all_rows
            if r["id"] not in upcoming_ids and (not checkin or r["id"] != checkin["id"])]
    if past:
        items = "".join(
            f"<li>{checkin_label(r)} <span class='muted'>— {esc(r['start_date'])} to {esc(r['end_date'] or 'open')}</span></li>"
            for r in past)
        history_html = f'<div class="card"><h2>Location history</h2><ul>{items}</ul></div>'
    else:
        history_html = ""
    _state_dd = state_dropdown()
    body = f"""
      <div class="card mini"><h2>In the area</h2><p class="muted">Type the airport code — the city fills in automatically — or tap Find me for a one-time location fix. This is the only location this app uses.</p>
      <p><button type="button" id="findme">Find me</button></p><p class="muted" id="findme_msg"></p>
      <form method="post" onsubmit="return confirm('Check in at ' + document.getElementById('airport_code').value.toUpperCase() + ' / ' + document.getElementById('city').value + ' on ' + document.getElementsByName('start_date')[0].value + '?')"><input type="hidden" name="action" value="checkin">
      <label>Airport code</label><div class="code-search"><input id="airport_code" name="airport_code" placeholder="KTUL" autocomplete="off" required></div>
      <div id="airport_result"></div>
      <label>State</label>{_state_dd}
      <label>City</label><input name="city" id="city" placeholder="Start typing a city" autocomplete="off" required><div id="city_suggest"></div>
      <div id="city_airports"></div>
      <label>Start date</label><input type="date" name="start_date" value="{_device_today().isoformat()}">
      <label>End date (optional)</label><input type="date" name="end_date">
      <button type="submit">In the area</button></form></div>{AUTOFILL_JS}{FINDME_JS}{CITY_DROPDOWN_JS}{CITY_AIRPORTS_JS}{AIRPORT_RESULT_JS}
      {upcoming_checkins_html(user)}
      {friends_nearby_html(db, user, checkin)}{area_reviews_html(db, user, checkin)}{history_html}"""
    return page("Check-In", user, body, flash=flash)


@app.route("/checkout/place", methods=["POST"])
@login_required
def checkout_place():
    """Check out of one place (the hotel slot or the restaurant slot) without ending the check-in."""
    user = current_user()
    db = get_db()
    slot = request.form.get("slot")
    checkin = current_checkin(user["id"])
    if checkin and slot in ("hotel", "restaurant", "attraction"):
        col = {"hotel": "hotel_place", "restaurant": "restaurant_place",
               "attraction": "attraction_place"}[slot]
        db.execute(f"UPDATE checkins SET {col}=NULL WHERE id=? AND user_id=? AND checked_out=0",
                   (checkin["id"], user["id"]))
        # Legacy rows stored the place in place_name/kind instead of the slots.
        if checkin["place_name"] and (checkin["kind"] or "hotel") == slot:
            db.execute("UPDATE checkins SET place_name=NULL, kind=NULL "
                       "WHERE id=? AND user_id=? AND checked_out=0",
                       (checkin["id"], user["id"]))
        db.commit()
        flask_flash(f"Left the {slot}.")
    return redirect(url_for("index"))


@app.route("/checkin/still-here", methods=["POST"])
@login_required
def checkin_still_here():
    user = current_user()
    db = get_db()
    c = current_checkin(user["id"])
    if c:
        db.execute("UPDATE checkins SET stale_confirmed_at = CURRENT_TIMESTAMP "
                   "WHERE id = ?", (c["id"],))
        db.commit()
        flask_flash("Got it — still in %s. Enjoy!" % (c["city"] or c["airport_code"]))
    return redirect(url_for("index"))


@app.route("/checkin/edit", methods=["GET", "POST"])
@login_required
def edit_checkin():
    """Edit the current check-in, or an upcoming one via ?id=."""
    user = current_user()
    db = get_db()
    cid = request.values.get("id", type=int)
    if cid:
        checkin = db.execute(
            "SELECT * FROM checkins WHERE id=? AND user_id=?", (cid, user["id"])).fetchone()
        if not checkin or checkin["checked_out"] or not (is_current(checkin) or is_upcoming(checkin)):
            return redirect(url_for("board"))
    else:
        checkin = current_checkin(user["id"])
    if not checkin:
        return redirect(url_for("board"))
    if request.method == "POST":
        code = request.form.get("airport_code", "").strip().upper()
        city = request.form.get("city", "").strip()
        state = request.form.get("state", "").strip().upper() or None
        hotel = request.form.get("hotel_place", "").strip() or None
        restaurant = request.form.get("restaurant_place", "").strip() or None
        attraction = request.form.get("attraction_place", "").strip() or None
        start = request.form.get("start_date") or checkin["start_date"]
        end = request.form.get("end_date") or None
        ok, err = verify_checkin(code, city, state)
        if not ok:
            flask_flash(err)
            return redirect(url_for("edit_checkin", id=checkin["id"]))
        db.execute(
            "UPDATE checkins SET airport_code=?, city=?, state=?, hotel_place=?, restaurant_place=?, attraction_place=?, "
            "start_date=?, end_date=? WHERE id=? AND user_id=? AND checked_out=0",
            (code, city, state, hotel, restaurant, attraction, start, end, checkin["id"], user["id"]))
        # A new place means old cached search results no longer apply.
        db.execute("DELETE FROM search_cache WHERE user_id=? AND (upper(airport_code) != ? OR lower(city) != ?)",
                   (user["id"], code, city.strip().lower()))
        db.commit()
        flask_flash("Check-in updated.")
        return redirect(url_for("index"))
    try:
        _cur_state = checkin["state"]
    except (KeyError, IndexError):
        _cur_state = ""
    _edit_state_dd = state_dropdown(_cur_state)
    # Pre-populate the city type-ahead with the current state's cities.
    _cur_city = checkin["city"] or ""
    _edit_city_dd = (f'<input name="city" id="city" value="{esc(_cur_city)}" '
                     f'placeholder="Start typing a city" autocomplete="off" required>'
                     f'<div id="city_suggest"></div>')
    body = f"""
      <div class="card"><h2>Edit check-in</h2>
      <form method="post">
      <input type="hidden" name="id" value="{checkin['id']}">
      <label>Airport code</label><input id="airport_code" name="airport_code" value="{esc(checkin['airport_code'] or '')}" required>
      <label>State</label>{_edit_state_dd}
      <label>City</label>{_edit_city_dd}
      <label>Hotel</label><input name="hotel_place" value="{esc(checkin['hotel_place'] or '')}" placeholder="Hotel (optional)">
      <label>Restaurant</label><input name="restaurant_place" value="{esc(checkin['restaurant_place'] or '')}" placeholder="Restaurant (optional)">
      <label>Attraction</label><input name="attraction_place" value="{esc(checkin['attraction_place'] or '')}" placeholder="Attraction (optional)">
      <label>Start date</label><input type="date" name="start_date" value="{esc(checkin['start_date'] or '')}">
      <label>End date (optional)</label><input type="date" name="end_date" value="{esc(checkin['end_date'] or '')}">
      <button type="submit">Save changes</button></form>
      <p><a href="{url_for('index')}">Cancel</a></p></div>{CITY_DROPDOWN_JS}{AUTOFILL_JS}"""
    return page("Edit check-in", user, body)


@app.route("/checkin/cancel", methods=["POST"])
@login_required
def cancel_checkin():
    """Cancel an upcoming (future-dated) check-in. Ownership and upcoming status enforced."""
    user = current_user()
    db = get_db()
    cid = request.form.get("id", type=int)
    if cid:
        checkin = db.execute(
            "SELECT * FROM checkins WHERE id=? AND user_id=?", (cid, user["id"])).fetchone()
        if checkin and is_upcoming(checkin):
            db.execute("DELETE FROM checkins WHERE id=?", (cid,))
            db.commit()
            flask_flash("Upcoming check-in cancelled.")
    return redirect(url_for("index"))

# ---------------------------------------------------------------- reviews
def _parse_coord(val):
    try:
        f = float(val)
    except (TypeError, ValueError):
        return None
    return f if abs(f) <= 180 else None

def _parse_safety(val):
    """Safety rating 1-5 from a form value, or None when unrated."""
    try:
        s = int(val)
    except (TypeError, ValueError):
        return None
    return s if 1 <= s <= 5 else None

def _safety_val(r):
    """Safety rating 1-5 from a review row, or None when unrated."""
    try:
        s = r["safety"]
    except (KeyError, IndexError, TypeError):
        return None
    return _parse_safety(s)

def _safety_options(selected=None):
    """<option> list for the safety select; empty value means unrated."""
    labels = {5: "5 — Very safe", 4: "4 — Safe", 3: "3 — Okay",
              2: "2 — Uneasy", 1: "1 — Unsafe"}
    opts = [f'<option value=""{" selected" if selected is None else ""}>No safety rating</option>']
    opts += [f'<option value="{n}"{" selected" if selected == n else ""}>{labels[n]}</option>'
             for n in (5, 4, 3, 2, 1)]
    return "".join(opts)

def _agg_chip_text(a):
    """Top-rated chip text, with the safety average when any review rated it."""
    text = f"★{a['avg']:.1f} ({a['n']})"
    if a.get("savg") is not None:
        text += f" · 🛡 {a['savg']:.1f}"
    return text + f" · {a['name']}"
@app.route("/reviews/new", methods=["GET", "POST"])
@login_required
def new_review():
    user = current_user()
    checkin = current_checkin(user["id"])
    if request.method == "POST":
        kind = request.form.get("kind", "hotel")
        if kind not in ("hotel", "restaurant", "fbo", "attraction"):
            kind = "hotel"
        chosen = request.form.getlist("tag")
        custom = request.form.get("custom_tags", "").strip()
        tags = ", ".join([t for t in chosen] + ([custom] if custom else []))
        anon = 1 if request.form.get("anonymous") else 0
        if (_contains_objectionable(request.form.get("notes", ""))
                or _contains_objectionable(request.form.get("place_name", ""))
                or _contains_objectionable(custom)):
            return page("Add review", user,
                        '<div class="card"><h2>That language isn&rsquo;t allowed</h2>'
                        '<p>BtwnFlghts has no tolerance for objectionable content. '
                        'Please remove it and try again.</p>'
                        '<p><a href="javascript:history.back()">Go back</a></p></div>')
        db = get_db()
        params = (user["id"], kind, request.form.get("place_name", "").strip(),
                  request.form.get("airport_code", "").strip().upper(), request.form.get("city", "").strip(),
                  request.form.get("phone", "").strip(), request.form.get("address", "").strip(),
                  _parse_coord(request.form.get("lat")), _parse_coord(request.form.get("lon")),
                  int(request.form.get("rating", 5)), _parse_safety(request.form.get("safety")),
                  tags, request.form.get("notes", "").strip(), anon)
        if USE_POSTGRES:
            cur = db.execute(
                "INSERT INTO reviews (user_id, kind, place_name, airport_code, city, phone, address, lat, lon, rating, safety, tags, notes, is_anonymous) "
                "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?) RETURNING id", params)
            review_id = cur.fetchone()["id"]
        else:
            cur = db.execute(
                "INSERT INTO reviews (user_id, kind, place_name, airport_code, city, phone, address, lat, lon, rating, safety, tags, notes, is_anonymous) "
                "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)", params)
            review_id = cur.lastrowid
        _save_review_photos(db, review_id, request.files.getlist("photos"))
        db.commit()
        return redirect(_after_review_url(kind))
    kind = request.args.get("kind", "hotel")
    place = request.args.get("place", "")
    airport = request.args.get("airport", checkin["airport_code"] if checkin else "")
    city = request.args.get("city", checkin["city"] if checkin else "")
    phone = request.args.get("phone", "")
    address = request.args.get("address", "")
    lat = request.args.get("lat", "")
    lon = request.args.get("lon", "")
    tag_list = _tags_for_kind(kind) if kind in ("hotel", "restaurant", "fbo", "attraction") else HOTEL_TAGS
    boxes = "".join(
        f'<label><input type="checkbox" name="tag" value="{esc(t)}" style="width:auto"> {esc(t)}</label><br>' for t in tag_list)
    body = f"""<div class="card"><h2>Add a {_kind_label(kind)} review</h2>
      <form method="post" enctype="multipart/form-data"><input type="hidden" name="kind" value="{esc(kind)}">
      <label>Place name</label><input name="place_name" value="{esc(place)}" required>
      <label>Airport code</label><input name="airport_code" value="{esc(airport)}">
      <label>City</label><input name="city" value="{esc(city)}">
      <label>Phone</label><input name="phone" value="{esc(phone)}" inputmode="tel">
      <label>Address</label><input name="address" value="{esc(address)}">
      <input type="hidden" name="lat" value="{esc(lat)}"><input type="hidden" name="lon" value="{esc(lon)}">
      <label>Star rating</label><select name="rating">
      <option value="5">5 stars</option><option value="4">4 stars</option><option value="3">3 stars</option>
      <option value="2">2 stars</option><option value="1">1 star</option></select>
      <label>Safety — how safe you felt here</label><select name="safety">{_safety_options()}</select>
      <label>Pilot tags</label><div>{boxes}</div>
      <label>Other tags (comma-separated)</label><input name="custom_tags">
      <label>Notes</label><textarea name="notes" rows="4"></textarea>
      <label>Photos (up to 5)</label><input type="file" name="photos" accept="image/*" multiple>
      <label><input type="checkbox" name="anonymous" value="1" style="width:auto"> Post anonymously</label>
      <button type="submit">Save review</button></form></div>"""
    return page("Add review", user, body)

def _edit_review_form(vals, kind, tag_list, photo_rows):
    existing_tags = [t.strip() for t in (vals.get("tags") or "").split(",") if t.strip()]
    boxes = "".join(
        f'<label><input type="checkbox" name="tag" value="{esc(t)}" style="width:auto"'
        f'{" checked" if t in existing_tags else ""}> {esc(t)}</label><br>'
        for t in tag_list)
    custom = ", ".join(t for t in existing_tags if t not in tag_list)
    try:
        rating = int(vals.get("rating", 5))
    except (TypeError, ValueError):
        rating = 5
    opts = "".join(
        f'<option value="{n}"{" selected" if rating == n else ""}>{n} star{"s" if n > 1 else ""}</option>'
        for n in (5, 4, 3, 2, 1))
    thumbs = ""
    if photo_rows:
        thumbs = "".join(
            f'<label style="display:inline-block;margin:4px;text-align:center;vertical-align:top">'
            f'<img src="{url_for("photo", photo_id=p["id"])}" alt="Review photo" '
            f'style="width:90px;height:90px;object-fit:cover;border-radius:8px;display:block">'
            f'<input type="checkbox" name="remove_photo" value="{p["id"]}" style="width:auto"> remove</label>'
            for p in photo_rows)
        thumbs = f"<div>{thumbs}</div>"
    remaining = 5 - len(photo_rows)
    return f"""<div class="card"><h2>Edit {_kind_label(kind)} review</h2>
      <form method="post" enctype="multipart/form-data">
      <label>Place name</label><input name="place_name" value="{esc(vals.get('place_name', ''))}" required>
      <label>Airport code</label><input name="airport_code" value="{esc(vals.get('airport_code', ''))}">
      <label>City</label><input name="city" value="{esc(vals.get('city', ''))}">
      <label>Phone</label><input name="phone" value="{esc(vals.get('phone', ''))}" inputmode="tel">
      <label>Address</label><input name="address" value="{esc(vals.get('address', ''))}">
      <input type="hidden" name="lat" value="{esc(str(vals.get('lat') or ''))}">
      <input type="hidden" name="lon" value="{esc(str(vals.get('lon') or ''))}">
      <label>Star rating</label><select name="rating">{opts}</select>
      <label>Safety — how safe you felt here</label><select name="safety">{_safety_options(_parse_safety(vals.get("safety")))}</select>
      <label>Pilot tags</label><div>{boxes}</div>
      <label>Other tags (comma-separated)</label><input name="custom_tags" value="{esc(custom)}">
      <label>Notes</label><textarea name="notes" rows="4">{esc(vals.get('notes', ''))}</textarea>
      <label>Photos (up to 5 total{f' — {remaining} more allowed' if remaining else ''})</label>{thumbs}
      <input type="file" name="photos" accept="image/*" multiple>
      <label><input type="checkbox" name="anonymous" value="1" style="width:auto"{' checked' if vals.get('is_anonymous') else ''}> Post anonymously</label>
      <button type="submit">Save changes</button></form></div>"""


@app.route("/reviews/<int:review_id>/edit", methods=["GET", "POST"])
@login_required
def edit_review(review_id):
    user = current_user()
    db = get_db()
    r = db.execute("SELECT * FROM reviews WHERE id=?", (review_id,)).fetchone()
    if not r or r["user_id"] != user["id"]:
        return "Not found", 404
    kind = r["kind"] if r["kind"] in ("hotel", "restaurant", "fbo") else "hotel"
    tag_list = _tags_for_kind(kind)
    photo_rows = db.execute("SELECT id FROM photos WHERE review_id=? ORDER BY id", (review_id,)).fetchall()
    if request.method == "POST":
        vals = {
            "place_name": request.form.get("place_name", "").strip(),
            "airport_code": request.form.get("airport_code", "").strip().upper(),
            "city": request.form.get("city", "").strip(),
            "phone": request.form.get("phone", "").strip(),
            "address": request.form.get("address", "").strip(),
            "lat": _parse_coord(request.form.get("lat")),
            "lon": _parse_coord(request.form.get("lon")),
            "rating": request.form.get("rating", 5),
            "safety": _parse_safety(request.form.get("safety")),
            "notes": request.form.get("notes", "").strip(),
        }
        chosen = request.form.getlist("tag")
        custom = request.form.get("custom_tags", "").strip()
        vals["tags"] = ", ".join([t for t in chosen] + ([custom] if custom else []))
        vals["is_anonymous"] = 1 if request.form.get("anonymous") else 0
        if _contains_objectionable(vals["notes"]) or _contains_objectionable(vals["place_name"]):
            return page("Edit review", user,
                        _edit_review_form(vals, kind, tag_list, photo_rows),
                        error="That language isn't allowed on BtwnFlghts — please remove it and save again.")
        try:
            rating = int(vals["rating"])
        except (TypeError, ValueError):
            rating = 5
        rating = max(1, min(5, rating))
        vals["rating"] = rating
        # Photo budget: removals first, then new uploads, max 5 total.
        remove_ids = {int(x) for x in request.form.getlist("remove_photo") if x.isdigit()}
        kept = [p for p in photo_rows if p["id"] not in remove_ids]
        new_files = [f for f in request.files.getlist("photos") if f and f.filename]
        if len(kept) + len(new_files) > 5:
            return page("Edit review", user,
                        _edit_review_form(vals, kind, tag_list, photo_rows),
                        error=f"That would be {len(kept) + len(new_files)} photos — the limit is 5 per review.")
        db.execute(
            "UPDATE reviews SET place_name=?, airport_code=?, city=?, phone=?, address=?, lat=?, lon=?, rating=?, safety=?, tags=?, notes=?, is_anonymous=? "
            "WHERE id=? AND user_id=?",
            (vals["place_name"], vals["airport_code"], vals["city"], vals["phone"], vals["address"],
             vals["lat"], vals["lon"], rating, vals["safety"], vals["tags"], vals["notes"], vals["is_anonymous"], review_id, user["id"]))
        for pid in remove_ids:
            db.execute("DELETE FROM photos WHERE id=? AND review_id=?", (pid, review_id))
        _save_review_photos(db, review_id, new_files)
        db.commit()
        return redirect(_after_review_url(kind))
    vals = {"place_name": r["place_name"] or "", "airport_code": r["airport_code"] or "",
            "city": r["city"] or "", "phone": r["phone"] or "", "address": r["address"] or "",
            "lat": r["lat"], "lon": r["lon"], "is_anonymous": r["is_anonymous"],
            "rating": r["rating"], "safety": _safety_val(r), "tags": r["tags"] or "", "notes": r["notes"] or ""}
    return page("Edit review", user, _edit_review_form(vals, kind, tag_list, photo_rows))


@app.route("/reviews/<int:review_id>/report", methods=["GET", "POST"])
@login_required
def report_review(review_id):
    user = current_user()
    db = get_db()
    r = db.execute("SELECT r.*, u.name AS author FROM reviews r JOIN users u ON u.id = r.user_id WHERE r.id=?",
                   (review_id,)).fetchone()
    if not r:
        return "Not found", 404
    back = _after_review_url(r["kind"])
    if r["user_id"] == user["id"]:
        return redirect(back)
    if request.method == "POST":
        reason = request.form.get("reason", "").strip() or "Other"
        inserted = False
        try:
            db.execute("INSERT INTO reports (review_id, reporter_id, reason) VALUES (?,?,?)",
                       (review_id, user["id"], reason))
            db.commit()
            inserted = True
        except _INTEGRITY_ERRORS:
            db.rollback()
        if inserted:
            admin_email = os.environ.get("ADMIN_EMAIL", "").strip()
            if admin_email:
                send_email(admin_email, "BtwnFlghts: a review was reported",
                           f"{user['name']} reported a review of {r['place_name']} "
                           f"by {r['author']} (reason: {reason}).\n\n"
                           "Reviews flagged by 3 members are hidden automatically. "
                           "You can delete the review from the Admin dashboard "
                           "(Needs attention) — reports are acted on within 24 hours.")
        if hasattr(g, "_hidden"):
            delattr(g, "_hidden")
        return redirect(back)
    body = f"""<div class="card"><h2>Report review</h2>
      <p class="muted">Flag <strong>{esc(r['place_name'])}</strong> ({r['rating']}★ by {esc(_author_name(r))}). Reviews flagged by 3 pilots are hidden.</p>
      <form method="post"><label>Reason</label><select name="reason">
      <option>Spam</option><option>Inappropriate</option><option>Inaccurate</option><option>Other</option>
      </select><button type="submit">Send report</button></form></div>"""
    return page("Report review", user, body)


@app.route("/photo/<int:photo_id>")
@login_required
def photo(photo_id):
    row = get_db().execute("SELECT data FROM photos WHERE id=?", (photo_id,)).fetchone()
    if not row:
        return "Not found", 404
    return Response(base64.b64decode(row["data"]), mimetype="image/jpeg")

@app.route("/profile-photo/<int:user_id>")
@login_required
def profile_photo(user_id):
    row = get_db().execute("SELECT profile_photo FROM users WHERE id=?", (user_id,)).fetchone()
    if not row or not row["profile_photo"]:
        return "Not found", 404
    resp = Response(base64.b64decode(row["profile_photo"]), mimetype="image/jpeg")
    if request.args.get("v") is not None:
        # Versioned URL (see _photo_url): this exact photo never changes
        # under this URL, so the browser may keep it indefinitely instead
        # of re-downloading every avatar on every page change.
        resp.headers["Cache-Control"] = "private, max-age=31536000, immutable"
    return resp

@app.route("/reviews/<int:review_id>/delete", methods=["POST"])
@login_required
def delete_review(review_id):
    user = current_user()
    db = get_db()
    db.execute("DELETE FROM photos WHERE review_id IN (SELECT id FROM reviews WHERE id=? AND user_id=?)",
               (review_id, user["id"]))
    db.execute("DELETE FROM reports WHERE review_id IN (SELECT id FROM reviews WHERE id=? AND user_id=?)",
               (review_id, user["id"]))
    db.execute("DELETE FROM reviews WHERE id = ? AND user_id = ?", (review_id, user["id"]))
    db.commit()
    return redirect(url_for("index"))

# ---------------------------------------------------------------- hotels / restaurants
# Yelp's API terms cap storage of Yelp Content at 24 hours, so a saved
# search carrying any Yelp content may not be served once its row is
# older than that. The whole row expires (deleted on read — the same
# pattern as the area gate in _restore_last_search): field-level
# stripping is not safe, because on a card whose winning record IS the
# Yelp record the name/address/phone are Yelp's too and per-field
# provenance is not tracked — stripping only the photo and rating would
# leave Yelp listing data on display with no attribution. Rows with no
# Yelp fields at all (OSM/Google-only sets, and FBO rows — the FBO
# sources never return Yelp fields) hold no Yelp Content and keep the
# old any-age behaviour. Yelp is the only source of photos, ratings and
# review counts, so those fields (plus the stored Yelp page link) are
# the markers.
_YELP_CACHE_TTL = timedelta(hours=24)

def _results_have_yelp(results):
    for r in results or []:
        if r.get("image") or r.get("yelp_url") or r.get("rating") is not None or r.get("review_count"):
            return True
    return False

def _cache_created_utc(value):
    """A search_cache created_at as a naive UTC datetime, or None.
    Postgres hands back a tz-aware datetime; SQLite stores the
    datetime('now') text, which is UTC."""
    if value is None:
        return None
    if isinstance(value, datetime):
        dt = value
    else:
        try:
            dt = datetime.fromisoformat(str(value).strip().replace("Z", "+00:00"))
        except ValueError:
            return None
    if dt.tzinfo is not None:
        dt = dt.astimezone(timezone.utc).replace(tzinfo=None)
    return dt

def _yelp_cache_expired(created_at, results):
    """True when the row holds Yelp content past the 24-hour storage
    cap. An unreadable timestamp counts as expired when Yelp content is
    present — freshness cannot be proven."""
    if not _results_have_yelp(results):
        return False
    created = _cache_created_utc(created_at)
    if created is None:
        return True
    return datetime.now(timezone.utc).replace(tzinfo=None) - created > _YELP_CACHE_TTL

def _drop_search_cache(user_id, kind):
    db = get_db()
    db.execute("DELETE FROM search_cache WHERE user_id=? AND kind=?", (user_id, kind))
    db.commit()

def save_search_cache(user_id, kind, checkin, radius, centre, results):
    """Keep the last at-my-location search so it survives page switches."""
    db = get_db()
    centre_json = json.dumps(list(centre)) if centre else None
    results_json = json.dumps(results or [])
    if USE_POSTGRES:
        db.execute(
            """INSERT INTO search_cache (user_id, kind, airport_code, city, radius, centre, results)
               VALUES (?,?,?,?,?,?,?)
               ON CONFLICT (user_id, kind) DO UPDATE SET
                 airport_code=EXCLUDED.airport_code, city=EXCLUDED.city, radius=EXCLUDED.radius,
                 centre=EXCLUDED.centre, results=EXCLUDED.results, created_at=now()""",
            (user_id, kind, checkin["airport_code"], checkin["city"], radius, centre_json, results_json))
    else:
        db.execute(
            """INSERT OR REPLACE INTO search_cache (user_id, kind, airport_code, city, radius, centre, results)
               VALUES (?,?,?,?,?,?,?)""",
            (user_id, kind, checkin["airport_code"], checkin["city"], radius, centre_json, results_json))
    db.commit()

def load_search_cache(user_id, kind, checkin):
    """(radius, centre, results) from the last search, if it was for this check-in place."""
    row = get_db().execute(
        "SELECT radius, centre, results, airport_code, city, created_at FROM search_cache WHERE user_id=? AND kind=?",
        (user_id, kind)).fetchone()
    if not row:
        return None
    if (row["airport_code"] or "").upper() != (checkin["airport_code"] or "").upper() or \
       (row["city"] or "").strip().lower() != (checkin["city"] or "").strip().lower():
        return None
    centre = tuple(json.loads(row["centre"])) if row["centre"] else None
    results = json.loads(row["results"] or "[]")
    if _yelp_cache_expired(row["created_at"], results):
        _drop_search_cache(user_id, kind)
        return None
    return row["radius"], centre, results

SEARCH_RADIUS = {"hotel": 10, "restaurant": 10, "attraction": 10}
# Supplemental wide fetch (Bobby's fetch-25 / display-10 design,
# 2026-12-21): searches also run at this radius and the union is cut
# back to SEARCH_RADIUS before display — see places_at_coords_display.
FETCH_RADIUS = 25

def _gps_cache_lookup(user_id, kind, lat, lon, radius):
    """Cached results for a repeat Search at the same spot (rounded coords).
    The cache is only ever read after the user taps Search — never on page open."""
    row = get_db().execute(
        "SELECT radius, centre, results, created_at FROM search_cache WHERE user_id=? AND kind=?",
        (user_id, kind)).fetchone()
    if not row or not row["centre"]:
        return None
    try:
        if int(row["radius"]) != radius:
            return None
        clat, clon = json.loads(row["centre"])[:2]
    except (TypeError, ValueError):
        return None
    if round(float(clat), 4) == round(lat, 4) and round(float(clon), 4) == round(lon, 4):
        try:
            results = json.loads(row["results"] or "[]")
        except (TypeError, ValueError):
            return None
        if _yelp_cache_expired(row["created_at"], results):
            _drop_search_cache(user_id, kind)
            return None
        # Photo-less results are still served from cache: a result set
        # with no photos (e.g. Yelp unavailable, so only OSM/Google
        # answered) is a valid search, and the cards have a placeholder
        # hero for places without a photo. (2026-12-17: the old rule here
        # discarded every photo-less cache, which — with Yelp at its
        # access limit — made all hotel/restaurant results vanish.)
        return results
    return None

def _restore_last_search(user_id, kind):
    """The user's last search for this kind, re-shown on page open —
    but only while the user is still checked in at the area the search
    belongs to (Bobby's rule, 2026-12-18: once you leave an area, its
    search results clear). Every saved search carries its area
    (airport + city; a GPS search is saved under the airport nearest
    the phone when it ran), so the gate is the same airport+city match
    load_search_cache uses. Checked out, or checked in somewhere else,
    the saved search is discarded so it can't resurface later. The
    stored centre carries its own label ('your current location' or
    the airport), so restored results say where they are for; the stored
    airport/city keep the attach buttons pointing at the same place the
    search itself used. Photo-less results restore too — they are valid
    results (cards render with a placeholder hero), never discarded
    for lacking photos. A row carrying Yelp content is likewise
    discarded once it is more than 24 hours old — Yelp's storage cap
    (see _yelp_cache_expired)."""
    row = get_db().execute(
        "SELECT radius, centre, results, airport_code, city, created_at FROM search_cache WHERE user_id=? AND kind=?",
        (user_id, kind)).fetchone()
    if not row:
        return None
    checkin = current_checkin(user_id)
    if not checkin or \
       (row["airport_code"] or "").upper() != (checkin["airport_code"] or "").upper() or \
       (row["city"] or "").strip().lower() != (checkin["city"] or "").strip().lower():
        db = get_db()
        db.execute("DELETE FROM search_cache WHERE user_id=? AND kind=?", (user_id, kind))
        db.commit()
        return None
    if not row["centre"]:
        return None
    try:
        results = json.loads(row["results"] or "[]")
        centre = tuple(json.loads(row["centre"]))
    except (TypeError, ValueError):
        return None
    if not results:
        return None
    if _yelp_cache_expired(row["created_at"], results):
        _drop_search_cache(user_id, kind)
        return None
    place = {"airport_code": row["airport_code"] or "", "city": row["city"] or ""}
    return (centre, results, None, row["radius"], place)


# ---------------------------------------------------------------- destination search
# Bobby's destination-search spec (2027-01-02, from the approved
# rendition): a member can search hotels, restaurants or attractions
# around ANY destination — a city/state or an airport — with distances
# measured from that destination, at 5 / 10 / 25 / 50 miles. No stay
# (date / nights) inputs, and a manually picked destination is never
# overridden by GPS. Since the combined search card shipped, these
# radii are the pill row for every mode on all three pages.
DEST_RADII = (5, 10, 25, 50)

def _destination_suggestions(q, limit=8):
    """Autocomplete for the Hotels destination search: US cities from the
    bundled dataset plus airports from AIRPORT_COORDS, matched on the
    typed text. Each suggestion carries the coordinates the search will
    run from and the centre label the results header/badges will show."""
    q = (q or "").strip()
    if len(q) < 2:
        return []
    qu, ql = q.upper(), q.lower()
    out = []
    seen = set()

    def _emit(code, alat, alon, acity, aname):
        key = (round(alat, 4), round(alon, 4))
        if key in seen:
            return
        seen.add(key)
        out.append({"label": f"{aname} ({code})", "detail": f"Airport · {acity}",
                    "lat": alat, "lon": alon, "display": f"{code} · {acity}"})

    # An exact airport code (IATA or ICAO) is the strongest signal.
    if qu in AIRPORT_COORDS:
        lat, lon, city, name = AIRPORT_COORDS[qu]
        seen.add((round(lat, 4), round(lon, 4)))
        out.append({"label": f"{name} ({qu})", "detail": f"Airport · {city}",
                    "lat": lat, "lon": lon, "display": f"{qu} · {city}"})
    # Airports grouped by match strength: in the typed city first, then
    # code prefix, then name substring. IATA and ICAO keys describe the
    # same field (DFW / KDFW) — dedupe by location, keep the shorter code.
    ap_city, ap_code, ap_name = {}, {}, {}
    for code, vals in AIRPORT_COORDS.items():
        if code == qu:
            continue
        alat, alon, acity, aname = vals
        if acity.lower() == ql or acity.lower().startswith(ql):
            bucket = ap_city
        elif code.startswith(qu):
            bucket = ap_code
        elif ql in aname.lower():
            bucket = ap_name
        else:
            continue
        key = (round(alat, 4), round(alon, 4))
        cur = bucket.get(key)
        if cur is None or len(code) < len(cur[0]):
            bucket[key] = (code, alat, alon, acity, aname)

    def _ap_rows(bucket, cap):
        # 3-letter (IATA) codes first — those are the fields members mean.
        rows = sorted(bucket.values(), key=lambda v: (len(v[0]) != 3, v[4]))
        return rows[:cap]

    for code, alat, alon, acity, aname in _ap_rows(ap_city, 4):
        _emit(code, alat, alon, acity, aname)
    # Cities: "City, ST" narrows to one state; a bare city matches by
    # prefix. Same-name cities (the Dallases, the Springfields) are
    # ranked by how many same-named airports sit near them — for a crew
    # app, the one with the airports is the one being typed.
    cities = load_us_cities()
    city_part, state_code = ql, None
    if "," in q:
        cpart, _, spart = q.partition(",")
        city_part = cpart.strip().lower()
        sp = spart.strip().upper()
        if sp in cities:
            state_code = sp
        else:
            state_code = {v.upper(): k for k, v in US_STATES}.get(spart.strip().upper())
    by_city_name = {}
    for vals in AIRPORT_COORDS.values():
        by_city_name.setdefault(vals[2].lower(), []).append((vals[0], vals[1]))

    def _near_count(cname, coords):
        n = 0
        for alat, alon in by_city_name.get(cname.lower(), []):
            if haversine_miles(coords[0], coords[1], alat, alon) <= 25:
                n += 1
        return n

    city_hits = []
    for st, cmap in cities.items():
        if state_code and st != state_code:
            continue
        for cname, coords in cmap.items():
            if cname.lower() == city_part:
                city_hits.append((0, cname, st, coords))
            elif cname.lower().startswith(city_part):
                city_hits.append((1, cname, st, coords))
    city_hits.sort(key=lambda h: (h[0], h[1], h[2]))
    city_hits = city_hits[:12]
    city_hits.sort(key=lambda h: (h[0], -_near_count(h[1], h[3]), h[1], h[2]))
    for _rank, cname, st, coords in city_hits[:4]:
        out.append({"label": f"{cname}, {st}", "detail": "City",
                    "lat": coords[0], "lon": coords[1], "display": f"{cname}, {st}"})
    for bucket in (ap_code, ap_name):
        for code, alat, alon, acity, aname in _ap_rows(bucket, limit):
            _emit(code, alat, alon, acity, aname)
    return out[:limit]


def _resolve_destination(text):
    """Resolve a typed destination (no autocomplete pick) to
    (lat, lon, display, city_hint), or None. Tries an airport code, then
    the bundled city dataset, then the Nominatim geocoder the check-in
    flow already uses."""
    t = (text or "").strip()
    if not t:
        return None
    code = t.upper()
    if code in AIRPORT_COORDS:
        lat, lon, city, _name = AIRPORT_COORDS[code]
        return lat, lon, f"{code} · {city}", city
    cities = load_us_cities()
    city_part, state_code = t, None
    if "," in t:
        cpart, _, spart = t.partition(",")
        city_part = cpart.strip()
        sp = spart.strip().upper()
        if sp in cities:
            state_code = sp
        else:
            state_code = {v.upper(): k for k, v in US_STATES}.get(spart.strip().upper())
    matches = []
    for st, cmap in cities.items():
        if state_code and st != state_code:
            continue
        for cname, coords in cmap.items():
            if cname.lower() == city_part.lower():
                matches.append((cname, st, coords))
    if len(matches) == 1:
        cname, st, coords = matches[0]
        return coords[0], coords[1], f"{cname}, {st}", cname
    got = geocode_place(t)
    if got:
        glat, glon, _disp = got
        return glat, glon, t, city_part
    return None


@app.route("/destination-suggest")
@login_required
def destination_suggest():
    """Autocomplete JSON for the combined card's Anywhere mode. Nothing is stored."""
    return jsonify({"suggestions": _destination_suggestions(request.args.get("q", ""))})


# ---------------------------------------------------------------- combined search card
# Bobby's combined search card (2027-01-02, from the approved
# rendition): ONE card on each of Hotels / Restaurants / Attractions
# with a three-way mode switcher —
#   Anywhere   : the destination search (city/state or airport, with
#                distances measured from the picked destination and
#                the pick never overridden by GPS),
#   Near me    : the GPS search (coordinates used for that one search
#                only, never stored as a location, no tracking),
#   My check-in: the search around the member's checked-in airport.
# One radius pill row (5 / 10 / 25 / 50 mi) applies to every mode, and
# nothing beyond the chosen radius is ever displayed. No airport quick
# chips, no stay (date / nights) inputs.
# Cache semantics are unchanged from the separate cards: Near me and
# My check-in results are saved to search_cache and re-shown on page
# open while the member is still checked in at that search's area
# (Bobby's rule, 2026-12-18: leaving an area clears its results);
# Anywhere results render on the POST but are NOT written to
# search_cache — that single row per member+kind is gated to the
# check-in area by _restore_last_search, and saving a far-off
# destination there would evict the member's current-area results. A
# repeat Anywhere search at the exact same centre + radius still
# reuses the read-only _gps_cache_lookup, like the other modes.
_KIND_ENDPOINTS = {"hotel": "hotels", "restaurant": "restaurants", "attraction": "attractions"}


def combined_search_section(kind, user):
    """The combined search card + its POST handling for one page kind.
    Returns (card_html, data, searched), the shape the old
    at_location_section returned."""
    data = None
    searched = False
    mode = "nearme"
    radius = 25
    gps_error = None
    dest_error = None
    dest_text = ""
    dest_display = ""
    dest_lat = ""
    dest_lon = ""
    if request.method == "GET":
        data = _restore_last_search(user["id"], kind)
        if data is not None:
            if data[3] in DEST_RADII:
                radius = data[3]
            if data[0] and data[0][2] != "your current location":
                mode = "checkin"
    if request.method == "POST":
        mode = (request.form.get("search_mode") or "").strip().lower()
        if mode not in ("anywhere", "nearme", "checkin"):
            # Legacy markers from the pre-combination cards.
            if request.form.get("dest") == "1":
                mode = "anywhere"
            elif request.form.get("gps") == "1":
                mode = "nearme"
            elif request.form.get("airport") == "1":
                mode = "checkin"
            else:
                mode = "nearme"
        try:
            radius = int(request.form.get("radius") or request.form.get("dest_radius") or "25")
        except (TypeError, ValueError):
            radius = 25
        if radius not in DEST_RADII:
            radius = 25
        if mode == "anywhere":
            searched = True
            dest_text = (request.form.get("dest_q") or "").strip()
            lat = lon = None
            display = ""
            city_hint = ""
            try:
                plat = float(request.form.get("dest_lat", ""))
                plon = float(request.form.get("dest_lon", ""))
                if -90 <= plat <= 90 and -180 <= plon <= 180:
                    lat, lon = plat, plon
                    display = (request.form.get("dest_display") or "").strip() or dest_text
            except (TypeError, ValueError):
                lat = lon = None
            if lat is None:
                resolved = _resolve_destination(dest_text)
                if resolved:
                    lat, lon, display, city_hint = resolved
            if lat is None:
                dest_error = ("Could not find that destination — pick a suggestion "
                              "from the list, or check the spelling.")
            else:
                dest_display = display
                dest_lat, dest_lon = f"{lat}", f"{lon}"
                # Nearest airport to the destination gives the attach /
                # Add-review buttons their place context, like the GPS path.
                code, city, _name, _dist = nearest_airport_for(lat, lon)
                place = {"airport_code": code or "", "city": city or ""}
                if not city_hint:
                    city_hint = city or ""
                cached = _gps_cache_lookup(user["id"], kind, lat, lon, radius)
                if cached is not None:
                    data = ((lat, lon, display), cached, None, radius, place)
                else:
                    centre, results, error = places_at_coords_display(
                        lat, lon, radius, kind, display=display, city_hint=city_hint)
                    data = (centre, results, error, radius, place)
        elif mode == "nearme":
            searched = True
            try:
                lat = float(request.form.get("lat", ""))
                lon = float(request.form.get("lon", ""))
                if not (-90 <= lat <= 90 and -180 <= lon <= 180):
                    raise ValueError
            except (TypeError, ValueError):
                lat = lon = None
                gps_error = "Could not read your location. Try again."
            if lat is not None:
                # Nearest airport gives the Add review / attach buttons an airport + city.
                code, city, _name, _dist = nearest_airport_for(lat, lon)
                place = {"airport_code": code or "", "city": city or ""}
                cached = _gps_cache_lookup(user["id"], kind, lat, lon, radius)
                if cached is not None:
                    centre = (lat, lon, "your current location")
                    data = (centre, cached, None, radius, place)
                else:
                    centre, results, error = places_at_coords_display(
                        lat, lon, radius, kind, display="your current location", city_hint=city or "")
                    if results is not None:
                        save_search_cache(user["id"], kind, place, radius, centre, results)
                    data = (centre, results, error, radius, place)
        elif mode == "checkin":
            searched = True
            checkin = current_checkin(user["id"])
            if checkin:
                code = (checkin["airport_code"] or "").strip().upper()
                place = {"airport_code": code, "city": checkin["city"] or ""}
                display = f"{code} · {checkin['city']} airport"
                if code in AIRPORT_COORDS:
                    alat, alon, _acity, _aname = AIRPORT_COORDS[code]
                    cached = _gps_cache_lookup(user["id"], kind, alat, alon, radius)
                    if cached is not None:
                        data = ((alat, alon, display), cached, None, radius, place)
                    else:
                        centre, results, error = places_at_coords_display(
                            alat, alon, radius, kind, display=display, city_hint=checkin["city"] or "")
                        if results is not None:
                            save_search_cache(user["id"], kind, place, radius, centre, results)
                        data = (centre, results, error, radius, place)
                else:
                    centre, results, error = places_at_checkin(checkin, radius, kind)
                    if centre:
                        centre = (centre[0], centre[1], display)
                    data = (centre, results, error, radius, place)
    you_data = bool(data and data[0] and data[0][2] == "your current location")
    gps_btn_label = f"Search {kind}s near me"
    if (searched and mode in ("nearme", "checkin")) or you_data:
        gps_btn_label = "Search again"
    checkin = current_checkin(user["id"])
    checkin_code = (checkin["airport_code"] or "").strip().upper() if checkin else ""
    if checkin and checkin_code:
        checkin_inner = (f'<p><button type="button" id="airport_btn_{kind}">Search {kind}s near airport &middot; {esc(checkin_code)}</button> '
                         f'<span class="muted" id="airport_msg_{kind}"></span></p>'
                         f'<p class="muted">Searches around the airport you are checked in at &mdash; '
                         f'{esc(checkin_code)}, {esc(checkin["city"] or "")}.</p>')
        airport_js_msg = f"Searching near {checkin_code} — this can take a few seconds."
    else:
        checkin_inner = ('<p class="muted">You are not checked in anywhere right now. '
                         'Check in on Home first, then search around your airport here.</p>')
        airport_js_msg = ""
    anywhere_inner = f"""
      <p class="muted">Planning ahead? Search {kind}s around any destination — distances are measured from the destination you pick, never from your current location, and your pick is never overridden by GPS.</p>
      <input type="hidden" name="dest_lat" id="dest_lat" value="{esc(dest_lat)}">
      <input type="hidden" name="dest_lon" id="dest_lon" value="{esc(dest_lon)}">
      <input type="hidden" name="dest_display" id="dest_display" value="{esc(dest_display)}">
      <div class="dest-wrap">
      <input type="search" name="dest_q" id="dest_q" placeholder="City, state — or airport code (DFW, KMOB…)" autocomplete="off" value="{esc(dest_text)}" style="font-size:16px">
      <div class="dest-suggest" id="dest_suggest" style="display:none"></div>
      </div>
      <p><button type="submit" id="dest_btn">Search {kind}s</button>
      <span class="muted" id="dest_msg"></span></p>"""
    nearme_inner = f"""
      <p class="muted">Searches around your current location — one tap, used for this search only, never stored.</p>
      <p><button type="button" id="gps_btn_{kind}">{esc(gps_btn_label)}</button>
      <span class="muted" id="gps_msg_{kind}"></span></p>
      <input type="hidden" name="lat" id="gps_lat_{kind}">
      <input type="hidden" name="lon" id="gps_lon_{kind}">"""
    def _mode_btn(m, label):
        on = " on" if mode == m else ""
        return f'<button type="button" class="mode-btn{on}" data-mode="{m}">{label}</button>'
    def _panel(m, inner):
        hide = "" if mode == m else ' style="display:none"'
        return f'<div class="mode-panel" data-panel="{m}"{hide}>{inner}</div>'
    radii = ""
    for r in DEST_RADII:
        on = " on" if r == radius else ""
        chk = " checked" if r == radius else ""
        radii += (f'<label class="dest-radius{on}"><input type="radio" name="radius" '
                  f'value="{r}"{chk}>{r} mi</label>')
    err_html = f'<div class="error">{esc(dest_error)}</div>' if dest_error else ""
    bar_state = "" if data else "disabled"
    empty = "" if data else ('<div class="search-empty"><p><strong>Nothing loaded yet.</strong></p>'
                             '<p class="muted">Pick Anywhere, Near me or My check-in above and tap Search.</p></div>')
    manual_add = ""
    if kind in ("hotel", "restaurant"):
        manual_add = (f'<p><a href="{url_for("new_review")}?kind={kind}">Add {kind} review</a> '
                      f'<span class="muted">— don\u2019t see yours? add it by name.</span></p>')
    card = f"""<div class="card"><h2>Search {kind}s</h2>
      <div class="mode-toggle">{_mode_btn("anywhere", "Anywhere")}{_mode_btn("nearme", "Near me")}{_mode_btn("checkin", "My check-in")}</div>
      <form method="post" action="{url_for(_KIND_ENDPOINTS[kind])}" id="search_form_{kind}">
      <input type="hidden" name="search_mode" id="search_mode_{kind}" value="{mode}">
      {_panel("anywhere", anywhere_inner)}
      {_panel("nearme", nearme_inner)}
      {_panel("checkin", checkin_inner)}
      <div class="dest-radii" id="search_radii_{kind}">{radii}</div>
      </form>{err_html}
      <div style="margin:12px 0 4px"><input type="search" id="result_search" placeholder="Filter by name" autocomplete="off" {bar_state} style="width:100%;font-size:16px;padding:10px"></div>
      <p style="line-height:2.2;margin:2px 0"><button type="button" class="tag rs-mode" data-mode="contains" style="width:auto;cursor:pointer;min-height:40px">Name contains</button> <button type="button" class="tag rs-mode" data-mode="exact" style="width:auto;cursor:pointer;min-height:40px">Exact name</button></p>
      <p class="muted" id="result_count" style="margin:4px 0"></p>
      <p class="muted" id="result_none" style="display:none">No places match.</p>
      {empty}{manual_add}</div>
      <script>
      (function(){{
        var form = document.getElementById('search_form_{kind}');
        var modeEl = document.getElementById('search_mode_{kind}');
        if (!form || !modeEl) return;
        var modeBtns = form.parentElement.querySelectorAll('.mode-btn');
        var panels = form.querySelectorAll('.mode-panel');
        function setMode(m){{
          modeEl.value = m;
          modeBtns.forEach(function(b){{ b.classList.toggle('on', b.getAttribute('data-mode') === m); }});
          panels.forEach(function(p){{ p.style.display = p.getAttribute('data-panel') === m ? '' : 'none'; }});
        }}
        modeBtns.forEach(function(b){{
          b.addEventListener('click', function(){{ setMode(b.getAttribute('data-mode')); }});
        }});
        var radii = form.querySelectorAll('.dest-radius');
        radii.forEach(function(lab){{
          lab.addEventListener('click', function(){{
            radii.forEach(function(x){{ x.classList.remove('on'); }});
            lab.classList.add('on');
          }});
        }});
        // Anywhere: destination autocomplete (same suggest endpoint and
        // pick behaviour as the standalone destination card had).
        var q = document.getElementById('dest_q');
        var list = document.getElementById('dest_suggest');
        var latEl = document.getElementById('dest_lat');
        var lonEl = document.getElementById('dest_lon');
        var dispEl = document.getElementById('dest_display');
        var msg = document.getElementById('dest_msg');
        var btn = document.getElementById('dest_btn');
        var timer = null;
        function hide(){{ list.style.display = 'none'; list.innerHTML = ''; }}
        function pick(s){{
          q.value = s.label; latEl.value = s.lat; lonEl.value = s.lon; dispEl.value = s.display; hide();
        }}
        function show(items){{
          if (!items.length) {{ hide(); return; }}
          list.innerHTML = '';
          items.forEach(function(s){{
            var b = document.createElement('button');
            b.type = 'button'; b.className = 'ap-chip';
            var strong = document.createElement('strong'); strong.textContent = s.label;
            var det = document.createElement('span'); det.className = 'dest-detail'; det.textContent = ' · ' + s.detail;
            b.appendChild(strong); b.appendChild(det);
            b.addEventListener('click', function(){{ pick(s); }});
            list.appendChild(b);
          }});
          list.style.display = 'block';
        }}
        q.addEventListener('input', function(){{
          latEl.value = ''; lonEl.value = ''; dispEl.value = '';
          var v = q.value.trim();
          if (v.length < 2) {{ hide(); return; }}
          if (timer) clearTimeout(timer);
          timer = setTimeout(function(){{
            fetch('/destination-suggest?q=' + encodeURIComponent(v))
              .then(function(r){{ return r.json(); }})
              .then(function(d){{ if (q.value.trim() === v) show(d.suggestions || []); }})
              .catch(function(){{ hide(); }});
          }}, 250);
        }});
        document.addEventListener('click', function(e){{
          if (e.target !== q && !list.contains(e.target)) hide();
        }});
        form.addEventListener('submit', function(){{
          if (modeEl.value !== 'anywhere') return;
          if (btn.disabled) return;
          btn.disabled = true;
          btn.textContent = 'Searching…';
          msg.textContent = 'Searching near ' + (dispEl.value || q.value) + ' — this can take a few seconds.';
        }});
        // My check-in: paint the feedback first (same 80ms beat the old
        // airport form used — iOS WebView will not repaint mid-task),
        // then submit the combined form in check-in mode.
        var abtn = document.getElementById('airport_btn_{kind}');
        if (abtn) {{
          abtn.addEventListener('click', function(){{
            if (abtn.disabled) return;
            abtn.disabled = true;
            abtn.textContent = 'Searching…';
            var m = document.getElementById('airport_msg_{kind}');
            if (m) m.textContent = '{airport_js_msg}';
            setMode('checkin');
            setTimeout(function(){{ if (form.requestSubmit) form.requestSubmit(); else form.submit(); }}, 80);
          }});
        }}
        // Near me: GPS with the shipped two-step fix — a quick recent
        // fix first, then a fresh high-accuracy retry; a permission
        // denial (code 1) never retries, and the message names the
        // failure (off / timed out / no fix).
        var gbtn = document.getElementById('gps_btn_{kind}');
        var gmsg = document.getElementById('gps_msg_{kind}');
        gbtn.addEventListener('click', function(){{
          if (!navigator.geolocation) {{ gmsg.textContent = 'Location is not available on this device.'; return; }}
          if (gbtn.disabled) return;
          gbtn.disabled = true;
          gbtn.textContent = 'Searching…';
          gmsg.textContent = 'Getting your location…';
          setMode('nearme');
          // Paint the feedback first (same 80ms beat as the check-in
          // button): iOS WebView will not repaint mid-task before the
          // GPS wait.
          setTimeout(function(){{
          var onPos = function(pos){{
            gmsg.textContent = 'Searching near you — this can take a few seconds.';
            document.getElementById('gps_lat_{kind}').value = pos.coords.latitude;
            document.getElementById('gps_lon_{kind}').value = pos.coords.longitude;
            setTimeout(function(){{ form.submit(); }}, 80);
          }};
          var onErr = function(err){{
            gbtn.disabled = false;
            gbtn.textContent = '{esc(gps_btn_label)}';
            gmsg.textContent = (err && err.code === 1) ? 'Location is off for BtwnFlghts — allow location access for the app (or this site in your browser) and try again.'
              : (err && err.code === 3) ? 'Location took too long — tap again to retry.'
              : 'Your phone could not get a location fix — give it a moment and try again.';
          }};
          var triedFresh = false;
          var onFail = function(err){{
            if ((err && err.code === 1) || triedFresh) {{ onErr(err); return; }}
            triedFresh = true;
            gmsg.textContent = 'Still getting your location…';
            navigator.geolocation.getCurrentPosition(onPos, onErr, {{enableHighAccuracy: true, timeout: 20000, maximumAge: 0}});
          }};
          navigator.geolocation.getCurrentPosition(onPos, onFail, {{enableHighAccuracy: false, timeout: 8000, maximumAge: 300000}});
          }}, 80);
        }});
      }})();
      </script>"""
    if gps_error:
        card += f'<div class="error">{esc(gps_error)}</div>'
    return card, data, searched

def _attach_button(kind, place, name):
    """Attach a search-result place to the current check-in.
    Staying Here (hotels), Eating here (restaurants), Visiting here (attractions)."""
    _LABELS = {"hotel": ("Staying Here", "Staying here?"),
               "restaurant": ("Eating here", "Eating here?"),
               "attraction": ("Visiting here", "Visiting here?")}
    if kind not in _LABELS or not place["airport_code"]:
        return ""
    _label, _confirm = _LABELS[kind]
    return (f'<form method="post" action="{url_for("board")}" style="margin-top:8px" onsubmit="return confirm(\'{_confirm}\')">'
            f'<input type="hidden" name="action" value="checkin">'
            f'<input type="hidden" name="airport_code" value="{esc(place["airport_code"])}">'
            f'<input type="hidden" name="city" value="{esc(place["city"])}">'
            f'<input type="hidden" name="place_name" value="{esc(name)}">'
            f'<input type="hidden" name="kind" value="{kind}">'
            f'<button type="submit">{_label}</button></form>')

def _directions_url(lat, lon, name):
    """Link that opens the place in the device's own map service: Apple Maps on
    iPhone/iPad/Mac, Google Maps everywhere else (Android included)."""
    try:
        ua = request.user_agent.string or ""
    except RuntimeError:
        ua = ""
    if any(t in ua for t in ("iPhone", "iPad", "iPod", "Macintosh")):
        return ("https://maps.apple.com/?" + urllib.parse.urlencode(
            {"q": name, "ll": f"{lat},{lon}"}))
    return ("https://www.google.com/maps/search/?" + urllib.parse.urlencode(
        {"api": "1", "query": f"{lat},{lon}"}))


def _map_search_url(query):
    """Device map search by text query (no coordinates): Apple Maps on
    iPhone/iPad/Mac, Google Maps everywhere else."""
    try:
        ua = request.user_agent.string or ""
    except RuntimeError:
        ua = ""
    if any(t in ua for t in ("iPhone", "iPad", "iPod", "Macintosh")):
        return "https://maps.apple.com/?" + urllib.parse.urlencode({"q": query})
    return ("https://www.google.com/maps/search/?" + urllib.parse.urlencode(
        {"api": "1", "query": query}))


def _crew_for_places(kind, names, user):
    """Pilot-review aggregates for search-result places, keyed by normalized name.
    Crew score (avg stars + count), up to 3 tags, and the most recent review
    with text as a quote. Only visible (not 3+ flagged) reviews count."""
    if not names:
        return {}
    rows = get_db().execute(
        """SELECT r.*, u.name AS author FROM reviews r JOIN users u ON u.id = r.user_id
           WHERE r.kind = ? ORDER BY r.created_at DESC, r.id DESC""", (kind,)).fetchall()
    rows = visible_reviews(rows, user)
    wanted = {_normalize_place_name(n) for n in names}
    out = {}
    for r in rows:
        key = _normalize_place_name(r["place_name"] or "")
        if key not in wanted:
            continue
        a = out.setdefault(key, {"total": 0, "n": 0, "tags": [], "tags_all": [], "quote": None})
        try:
            a["total"] += int(r["rating"] or 0)
        except (TypeError, ValueError):
            pass
        a["n"] += 1
        for t in (r["tags"] or "").split(","):
            t = t.strip()
            if t and t not in a["tags_all"]:
                a["tags_all"].append(t)
            if t and t not in a["tags"] and len(a["tags"]) < 3:
                a["tags"].append(t)
        if a["quote"] is None and (r["notes"] or "").strip():
            a["quote"] = ((r["notes"] or "").strip(), _author_name(r))
    for a in out.values():
        a["avg"] = a["total"] / a["n"] if a["n"] else None
        a["tags_total"] = len(a["tags_all"])
    return out


def _fbo_results_html(kind, data, user, with_map=True):
    """FBO list in the Business Discovery row design (approved
    2027-01-02): square logo/photo thumbnail, name (device-map link),
    crew score/tags/quote, meta line (brand / address), View Details +
    Directions buttons, a bookmark toggle and an Add review link. Still
    no count header (Bobby, 2026-12-05: "just list the fbos"); a
    distance badge appears only on rows whose source carries real
    coordinates (the OSM fallback) — AirNav rows carry none."""
    centre, results, error, radius, place = data
    kind_label = _kind_label(kind)
    if error and not results:
        return f'<div class="error">{esc(error)}</div>'
    if centre:
        lat, lon, display = centre
    header = ""
    if not results:
        return '<p class="muted">No FBOs found.</p>'
    markers = []
    if centre:
        markers.append({"lat": lat, "lon": lon, "name": "You are here", "you": True})
    markers += [{"lat": r["lat"], "lon": r["lon"], "name": r["name"]} for r in results
               if r.get("lat") is not None and r.get("lon") is not None]
    map_html = (f'<div class="resultsmap" data-markers="{esc(json.dumps(markers))}"></div>'
                if markers and with_map else "")
    map_toggle = ""
    if markers and with_map:
        map_toggle = ('<div style="margin:4px 0"><button type="button" class="map-toggle" '
                      'id="map_toggle" onclick="pccToggleMap()">Hide map</button></div>')
    search_html = ('<div class="mini-search"><input type="search" id="result_search" '
                   'placeholder="Filter by name" autocomplete="off"></div>'
                   '<p style="line-height:2.2;margin:2px 0">'
                   '<button type="button" class="tag rs-mode" data-mode="contains" '
                   'style="width:auto;cursor:pointer;min-height:40px">Name contains</button> '
                   '<button type="button" class="tag rs-mode" data-mode="exact" '
                   'style="width:auto;cursor:pointer;min-height:40px">Exact name</button></p>'
                   '<p class="muted" id="result_count" style="margin:4px 0"></p>'
                   '<p class="muted" id="result_none" style="display:none">No places match.</p>')
    crew = _crew_for_places("fbo", [r["name"] for r in results], user)
    fav_flags = _place_fav_flags(user["id"], "fbo", results)
    # Distance sub-label mirrors the search tabs, for the rows whose
    # source carries real coordinates (OSM fallback). AirNav rows carry
    # no coordinates and no real distance, so they get no badge.
    if centre:
        _disp = centre[2]
        dist_sub = "FROM YOU" if _disp == "your current location" else "FROM " + _disp.split("·")[0].strip().upper()
    else:
        dist_sub = "FROM YOU"
    rows = ""
    for i, r in enumerate(results):
        # Tapping a result name opens the place in the device's own map app
        # (Apple Maps on Apple devices, Google Maps elsewhere) — at the exact
        # coordinates when known, by name + city search when not.
        has_coords = r.get("lat") is not None and r.get("lon") is not None
        if has_coords:
            name_url = _directions_url(r["lat"], r["lon"], r["name"])
        else:
            name_url = _map_search_url(f"{r['name']}, {place['city']}")
        name_html = (f'<a href="{esc(name_url)}" target="_blank" rel="noopener">'
                     f'{esc(r["name"])}</a>')
        if r.get("logo"):
            thumb_html = (f'<img class="xr-logo" src="{esc(r["logo"])}" alt="" loading="lazy">')
        elif r.get("image"):
            thumb_html = (f'<img class="xr-photo" src="{esc(_yelp_ms(r["image"]))}" alt="" loading="lazy">')
        else:
            initial = (r["name"] or "?").strip()[:1].upper() or "?"
            thumb_html = f'<div class="xr-photo-ph">{esc(initial)}</div>'
        badge_html = _dist_badge_html(r["distance"], dist_sub) if has_coords else ""
        side_html = f'<div class="xr-side">{thumb_html}{badge_html}</div>'
        meta_parts = []
        if r.get("brand") and r["brand"] != r["name"]:
            meta_parts.append(esc(r["brand"]))
        if r.get("address"):
            if has_coords:
                durl = _directions_url(r["lat"], r["lon"], r["name"])
                meta_parts.append(f'<a href="{esc(durl)}" target="_blank" '
                                  f'rel="noopener">{esc(r["address"])}</a>')
            else:
                meta_parts.append(esc(r["address"]))
        meta_html = (f'<div class="xc-meta">{" · ".join(meta_parts)}</div>'
                     if meta_parts else "")
        c = crew.get(_normalize_place_name(r["name"]))
        has_crew = bool(c and c["n"])
        crew_html = ""
        tags_html = ""
        if has_crew:
            crew_html = (f'<div class="xc-crew"><span class="xc-crew-badge">{c["avg"]:.1f}</span>'
                         f'Crew score <span class="xc-crew-n">· {c["n"]} pilot review{"s" if c["n"] != 1 else ""}</span></div>')
            if c["tags"]:
                pills = "".join(f'<span class="tag">{esc(t)}</span>' for t in c["tags"])
                more = (c.get("tags_total") or len(c["tags"])) - len(c["tags"])
                if more > 0:
                    pills += f'<span class="tag tag-more">+{more} more</span>'
                tags_html = f'<div class="xc-tags">{pills}</div>'
        quote_html = _quote_html(c)
        add = (url_for("new_review") + "?" + urllib.parse.urlencode(
            {"kind": "fbo", "place": r["name"], "airport": place["airport_code"], "city": place["city"],
             "phone": r["phone"] or "", "address": r["address"] or "",
             "lat": r.get("lat") or "", "lon": r.get("lon") or ""}))
        # Action buttons (approved design): View Details expands the
        # facts the record carries; Directions opens the device map.
        # (Contact FBO was removed at Bobby's direction.)
        facts = []
        if r.get("phone"):
            facts.append(f'Phone: <a href="tel:{esc(r["phone"])}">{esc(r["phone"])}</a>')
        if r.get("address"):
            facts.append(f'Address: {esc(r["address"])}')
        if r.get("website"):
            facts.append(f'<a href="{esc(r["website"])}" target="_blank" rel="noopener">Website</a>')
        details_html = (f'<div class="xr-details" style="display:none">'
                        + "<br>".join(facts) + '</div>') if facts else ""
        call_btn = ""
        if r.get("phone"):
            call_btn = (f'<a class="xc-icon" href="tel:{esc(r["phone"])}" '
                        f'aria-label="Call" title="Call">{_PHONE_SVG}</a>')
        btn_row = ('<div class="xr-btnrow">'
                   + ('<button type="button" class="xr-btn xr-details-btn">View Details</button>' if facts else "")
                   + f'<a class="xr-btn" href="{esc(name_url)}" target="_blank" rel="noopener">Directions</a>'
                   + call_btn + '</div>')
        saved = fav_flags[i]
        data_attrs = (f'data-name="{esc(r["name"].lower())}" data-idx="{i}" '
                      f'data-dist="{r.get("distance") if has_coords else ""}" '
                      f'data-rating="" data-reviews="0" data-price="" '
                      f'data-crew="{1 if has_crew else 0}" data-saved="{1 if saved else 0}"')
        rows += (f'<div class="card result-card xrow fbo-row" {data_attrs}><div class="xr-top">{side_html}'
                 f'<div class="xr-main"><div class="xr-namerow"><div class="xc-name">{name_html}</div>'
                 f'{_fav_btn_html("fbo", r, saved)}</div>'
                 f'{crew_html}{meta_html}{tags_html}{quote_html}{details_html}{btn_row}'
                 f'<a class="xc-addrev" href="{add}">+ Add review</a></div></div></div>')
    filter_row = _filter_row_html(False)
    return (header + map_toggle + map_html + search_html + filter_row
            + '<div id="result_list"><div class="fbo-list">' + rows + '</div></div>')


_PHONE_SVG = ('<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6.62 10.79c1.44 2.83 3.76 5.14 6.59 6.59l2.2-2.2c.27-.27.67-.36 1.02-.24 1.12.37 2.33.57 3.57.57.55 0 1 .45 1 1V20c0 .55-.45 1-1 1-9.39 0-17-7.61-17-17 0-.55.45-1 1-1h3.5c.55 0 1 .45 1 1 0 1.25.2 2.45.57 3.57.11.35.03.74-.25 1.02l-2.2 2.2z"/></svg>')
_NAV_SVG = ('<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M21.71 11.29l-9-9C12.53 2.11 12.28 2 12 2c-.28 0-.53.11-.71.29l-9 9C2.11 11.47 2 11.72 2 12c0 .28.11.53.29.71l9 9c.18.18.43.29.71.29.28 0 .53-.11.71-.29l9-9c.18-.18.29-.43.29-.71 0-.28-.11-.53-.29-.71zM14 14.5V12h-4v3H8v-4c0-.55.45-1 1-1h5V7.5l3.5 3.5-3.5 3.5z"/></svg>')


RESULT_CHUNK = 50        # cards rendered server-side / appended per scroll chunk
RESULT_MARKER_CAP = 100  # results map plots at most this many place markers


_YELP_STAR_TOKENS = {0.0: "0", 0.5: "0-half", 1.0: "1", 1.5: "1-half",
                     2.0: "2", 2.5: "2-half", 3.0: "3", 3.5: "3-half",
                     4.0: "4", 4.5: "4-half", 5.0: "5"}

def _yelp_stars_html(rating):
    """Yelp's official branded star ribbon for a rating value — the
    medium (20px) ribbon from Yelp's own ReviewRibbon asset pack, served
    at 2x. The API reports half steps; round to the nearest one and
    clamp to the asset range. Generic or unbranded stars are not
    permitted for a Yelp rating (Yelp Display Requirements)."""
    try:
        v = float(rating)
    except (TypeError, ValueError):
        return ""
    v = min(5.0, max(0.0, math.floor(v * 2 + 0.5) / 2.0))
    return (f'<img class="xc-yelp-stars" src="/static/yelp-stars/{_YELP_STAR_TOKENS[v]}.png" '
            f'width="108" height="20" alt="Rated {v:g} out of 5 on Yelp" loading="lazy">')

def _yelp_logo_html(r):
    """The official Yelp logo, linking to the business's Yelp page (the
    stored yelp_url; yelp.com for rows saved before the link was kept).
    Two official variants swap with the theme — the dark-background
    artwork on the navy cards, the light-background one on white cards —
    the same pattern as the brand wordmark."""
    href = r.get("yelp_url") or "https://www.yelp.com"
    return (f'<a class="xc-yelp-logo" href="{esc(href)}" target="_blank" rel="noopener" '
            f'aria-label="View on Yelp">'
            f'<img class="yelp-logo-dark" src="/static/yelp-logo-darkbg.svg" alt="Yelp">'
            f'<img class="yelp-logo-light" src="/static/yelp-logo.svg" alt="Yelp"></a>')

def _yelp_ms(url):
    """Yelp photo URLs end in a size variant (o.jpg = the original,
    750x1000 / 1000x666, ~85-223 KB each). Card heroes display at 158px
    tall, so serve Yelp's l.jpg variant instead: 600x400 landscape /
    300x400 portrait, ~21-47 KB — roughly 5x lighter than the originals
    while staying clear at card size. (The ms.jpg variant tried first
    turned out to be a 100x100 thumbnail, not 348px as assumed, which
    left the heroes blurry.) Non-Yelp URLs pass through untouched.
    Applied at render time so already-cached result sets benefit too;
    chunked rendering bounds how many heroes are in the DOM at once."""
    if url and "yelpcdn.com" in url:
        head, _, tail = url.partition("?")
        if head.endswith("/o.jpg"):
            return head[:-len("o.jpg")] + "l.jpg" + (("?" + tail) if tail else "")
    return url


_BOOKMARK_SVG = ('<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6 3h12a1 1 0 0 1 1 1v17l-7-4.2L5 21V4a1 1 0 0 1 1-1z"/></svg>')

def _gold_stars_html(rating):
    """Gold star strip for a public rating (approved Business Discovery
    design): five stars with the fill width set by the rating value,
    #F5B942 per the spec palette in both themes. The numeric rating is
    rendered beside it by the caller."""
    try:
        v = float(rating)
    except (TypeError, ValueError):
        return ""
    v = min(5.0, max(0.0, v))
    pct = v / 5.0 * 100.0
    return (f'<span class="xr-stars" role="img" aria-label="Rated {v:g} out of 5">'
            f'<span class="xr-stars-track">★★★★★</span>'
            f'<span class="xr-stars-fill" style="width:{pct:.0f}%">★★★★★</span></span>')

def _dist_badge_html(distance, dist_sub):
    """The app's white distance pill (fixed navy text in both themes),
    rendered inline in a result row instead of on a hero photo."""
    return (f'<div class="xc-dist xr-dist-inline"><span><span class="xc-dist-num">{distance}</span> '
            f'<span class="xc-dist-mi">mi</span></span>'
            f'<span class="xc-dist-sub">{dist_sub}</span></div>')

def _quote_html(c):
    """Crew review quote for a result row, with a Read More expansion
    when the member's text runs past the preview length. Only real
    member review text is ever passed in — nothing is generated."""
    if not c or not c.get("quote"):
        return ""
    qtext, qauthor = c["quote"]
    by = f' <span class="xc-quote-by">— {esc(qauthor)}</span>'
    if len(qtext) <= 140:
        return f'<div class="xc-quote">“{esc(qtext)}”{by}</div>'
    prev = qtext[:137].rstrip() + "…"
    return (f'<div class="xc-quote"><span class="xr-q-prev">“{esc(prev)}”</span>'
            f'<span class="xr-q-full" style="display:none">“{esc(qtext)}”</span>{by}'
            f'<button type="button" class="xr-more-btn">Read More</button></div>')

def _filter_row_html(has_price):
    """Sort + filter chip row above a results list (approved Business
    Discovery design). Chips are wired in RESULT_SEARCH_JS and act on
    the fields every row carries as data attributes: distance, rating,
    review_count, price (only when some result carries one), crew
    reviews and the member's saved places. No chip is offered for data
    no source carries (crew discounts, hotel shuttle)."""
    price = ""
    if has_price:
        price = ('<div class="rs-row"><span class="rs-lab">Price</span>'
                 '<button type="button" class="tag rs-price on" data-price="">Any</button>'
                 + "".join(f'<button type="button" class="tag rs-price" data-price="{p}">{p}</button>'
                           for p in ("$", "$$", "$$$", "$$$$"))
                 + '</div>')
    return ('<div class="rs-tools">'
            '<div class="rs-row"><span class="rs-lab">Sort</span>'
            '<button type="button" class="tag rs-sort on" data-sort="near">Nearest</button>'
            '<button type="button" class="tag rs-sort" data-sort="rated">Highest rated</button>'
            '<button type="button" class="tag rs-sort" data-sort="reviewed">Most reviewed</button></div>'
            + price +
            '<div class="rs-row">'
            '<button type="button" class="tag rs-chip" data-filter="crew">Crew recommended</button>'
            '<button type="button" class="tag rs-chip" data-filter="saved">Saved</button>'
            '</div></div>')

# ------------------------------------------------------- place favorites
_FAV_MATCH_MI = 0.15  # same-place proximity, as in _same_place_nearby

def _fav_matches(fav, name, lat, lon):
    """A stored favorite is the same place as a result when the kind's
    normalized name matches (the identity the review/attach flow uses)
    and the pins agree — within 0.15 mi when both sides carry
    coordinates, so a favorite survives source-to-source pin jitter
    without leaking onto a same-named place across town."""
    if (fav["norm_name"] or "") != _normalize_place_name(name or ""):
        return False
    flat, flon = fav["lat"], fav["lon"]
    if flat is None or flon is None or lat is None or lon is None:
        return True
    try:
        return haversine_miles(float(flat), float(flon), float(lat), float(lon)) <= _FAV_MATCH_MI
    except (TypeError, ValueError):
        return True

def _place_fav_flags(user_id, kind, results):
    """Saved-or-not for each result, parallel to `results`."""
    flags = [False] * len(results)
    if not user_id or not results:
        return flags
    favs = get_db().execute(
        "SELECT norm_name, lat, lon FROM place_favorites WHERE user_id=? AND kind=?",
        (user_id, kind)).fetchall()
    for i, r in enumerate(results):
        for fav in favs:
            if _fav_matches(fav, r.get("name"), r.get("lat"), r.get("lon")):
                flags[i] = True
                break
    return flags

def _fav_btn_html(kind, r, saved):
    lat, lon = r.get("lat"), r.get("lon")
    return (f'<button type="button" class="fav-btn{" on" if saved else ""}" '
            f'data-kind="{kind}" data-name="{esc(r["name"])}" '
            f'data-lat="{"" if lat is None else lat}" data-lon="{"" if lon is None else lon}" '
            f'aria-pressed="{"true" if saved else "false"}" '
            f'aria-label="Save this place" title="Save this place">{_BOOKMARK_SVG}</button>')

@app.route("/places/favorite", methods=["POST"])
@login_required
def place_favorite():
    """Toggle a saved place for the signed-in member. Returns the new
    state as JSON; the row's bookmark updates in place."""
    user = current_user()
    kind = request.form.get("kind", "")
    name = (request.form.get("name") or "").strip()
    if kind not in ("hotel", "restaurant", "fbo", "attraction") or not name:
        return jsonify({"error": "bad place"}), 400
    lat = _parse_coord(request.form.get("lat"))
    lon = _parse_coord(request.form.get("lon"))
    db = get_db()
    rows = db.execute(
        "SELECT id, norm_name, lat, lon FROM place_favorites WHERE user_id=? AND kind=?",
        (user["id"], kind)).fetchall()
    for fav in rows:
        if _fav_matches(fav, name, lat, lon):
            db.execute("DELETE FROM place_favorites WHERE id=?", (fav["id"],))
            db.commit()
            return jsonify({"saved": False})
    db.execute(
        "INSERT INTO place_favorites (user_id, kind, place_name, norm_name, lat, lon) "
        "VALUES (?,?,?,?,?,?)",
        (user["id"], kind, name, _normalize_place_name(name), lat, lon))
    db.commit()
    return jsonify({"saved": True})

def external_results_html(kind, data, user, with_map=True):
    if kind == "fbo":
        # FBO rendering (the /fbos list and the Home "FBOs in the area"
        # card) has its own renderer — AirNav data carries no ratings,
        # prices or photos — but the same Business Discovery row design.
        return _fbo_results_html(kind, data, user, with_map)
    centre, results, error, _radius, place = data
    kind_label = _kind_label(kind)
    if error and not results:
        return f'<div class="error">{esc(error)}</div>'
    if centre:
        lat, lon, display = centre
        header = f"<h2>{len(results)} {kind_label}s near {esc(display)}</h2>"
    else:
        header = f"<h2>{len(results)} {kind_label}s near you</h2>"
    is_you = bool(centre) and display == "your current location"
    dist_sub = "FROM " + esc(display.split("·")[0].strip().upper()) if (centre and not is_you) else "FROM YOU"
    if not results:
        return header + f'<p class="muted">No places found near {esc(display) if centre else "you"}.</p>'
    markers = []
    if centre:
        if is_you:
            markers.append({"lat": lat, "lon": lon, "name": "You are here", "you": True})
        else:
            markers.append({"lat": lat, "lon": lon, "name": display})
    # Cap the map markers: a big-metro search can hold 1,000+ results and
    # plotting every one as a marker floods the page with thousands of
    # marker images. The first RESULT_MARKER_CAP results (nearest first,
    # matching the card numbers) are plenty to orient by.
    markers += [{"lat": r["lat"], "lon": r["lon"], "name": r["name"], "num": i + 1}
                for i, r in enumerate(results[:RESULT_MARKER_CAP])
                if r.get("lat") is not None and r.get("lon") is not None]
    map_html = (f'<div class="resultsmap" data-markers="{esc(json.dumps(markers))}"></div>'
                if markers and with_map else "")
    map_toggle = ""
    if markers and with_map:
        map_toggle = ('<div style="margin:4px 0"><button type="button" class="map-toggle" '
                      'id="map_toggle" onclick="pccToggleMap()">Hide map</button></div>')
    crew = _crew_for_places(kind, [r["name"] for r in results], user)
    fav_flags = _place_fav_flags(user["id"], kind, results)
    card_list = []
    meta_list = []
    for i, r in enumerate(results):
        num = i + 1
        if r.get("lat") is not None and r.get("lon") is not None:
            durl = _directions_url(r["lat"], r["lon"], r["name"])
        else:
            durl = _map_search_url(f"{r['name']}, {place['city']}")
        c = crew.get(_normalize_place_name(r["name"]))
        has_crew = bool(c and c["n"])
        saved = fav_flags[i]
        meta_list.append({"d": r.get("distance"), "r": r.get("rating"),
                          "c": r.get("review_count") or 0,
                          "p": r.get("price") or "",
                          "w": 1 if has_crew else 0,
                          "s": 1 if saved else 0})
        # Square thumbnail (approved Business Discovery row): the place
        # photo (the l.jpg variant is 600x400 / 300x400 — plenty for a
        # 96px square), the source logo, or an initial placeholder. The
        # white distance badge sits under it in the side column.
        if r.get("image"):
            thumb_html = (f'<img class="xr-photo" src="{esc(_yelp_ms(r["image"]))}" alt="" loading="lazy">')
        elif r.get("logo"):
            thumb_html = (f'<img class="xr-logo" src="{esc(r["logo"])}" alt="" loading="lazy">')
        else:
            initial = (r["name"] or "?").strip()[:1].upper() or "?"
            thumb_html = f'<div class="xr-photo-ph">{esc(initial)}</div>'
        side_html = (f'<div class="xr-side">{thumb_html}'
                     f'{_dist_badge_html(r["distance"], dist_sub)}</div>')
        # Rating (approved design): gold stars + numeric value + public
        # review count. Yelp attribution (their Display Requirements):
        # Yelp is the only source of photos, ratings and review counts
        # in these results, so a row carrying any of those — or the
        # stored Yelp page link — shows the Yelp logo linking back to
        # that business's Yelp page.
        rating_html = ""
        logo_html = ""
        if r.get("rating") is not None or r.get("image") or r.get("review_count") or r.get("yelp_url"):
            logo_html = _yelp_logo_html(r)
        if r.get("rating") is not None:
            cnt = (f' <span class="xc-pub">· {r["review_count"]} public reviews</span>'
                   if r.get("review_count") else "")
            rating_html = (f'<div class="xr-rate">{_gold_stars_html(r["rating"])}'
                           f'<span class="xr-rate-num">{r["rating"]}</span>{cnt}{logo_html}</div>')
        elif logo_html:
            rating_html = f'<div class="xr-rate">{logo_html}</div>'
        # Crew score, tags and quote from pilot reviews of this place.
        crew_html = ""
        tags_html = ""
        if has_crew:
            crew_html = (f'<div class="xc-crew"><span class="xc-crew-badge">{c["avg"]:.1f}</span>'
                         f'Crew score <span class="xc-crew-n">· {c["n"]} pilot review{"s" if c["n"] != 1 else ""}</span></div>')
            if c["tags"]:
                pills = "".join(f'<span class="tag">{esc(t)}</span>' for t in c["tags"])
                more = (c.get("tags_total") or len(c["tags"])) - len(c["tags"])
                if more > 0:
                    pills += f'<span class="tag tag-more">+{more} more</span>'
                tags_html = f'<div class="xc-tags">{pills}</div>'
        quote_html = _quote_html(c)
        # Category tags: a restaurant's source category titles as pills.
        cats_html = ""
        if kind == "restaurant" and r.get("cuisine"):
            cats = [x.strip() for x in r["cuisine"].split(",") if x.strip()][:3]
            if cats:
                cats_html = ('<div class="xr-cats">'
                             + "".join(f'<span class="tag">{esc(x)}</span>' for x in cats)
                             + '</div>')
        # Meta line: the kind detail — brand / hours / type — plus the
        # price tier when a source carries one, plus the address.
        meta_parts = []
        if kind == "hotel":
            if r.get("brand") and r["brand"] != r["name"]:
                meta_parts.append(esc(r["brand"]))
        elif kind == "restaurant":
            if r.get("hours"):
                meta_parts.append(esc(r["hours"]))
        elif r.get("atype") and r["atype"] != kind:
            meta_parts.append(esc(r["atype"]))
        if r.get("price"):
            meta_parts.append(f'<span class="xr-price">{esc(r["price"])}</span>')
        if r.get("address"):
            meta_parts.append(f'<a href="{esc(durl)}" target="_blank" '
                              f'rel="noopener">{esc(r["address"])}</a>')
        meta_html = (f'<div class="xc-meta">{" · ".join(meta_parts)}</div>'
                     if meta_parts else "")
        # Tapping a result name opens the place in the device's own map app
        # (Apple Maps on Apple devices, Google Maps elsewhere) — at the exact
        # coordinates when known, by name + city search when not.
        name_html = (f'<a href="{esc(durl)}" target="_blank" rel="noopener">'
                     f'<span class="xc-num">{num}.</span> {esc(r["name"])}</a>')
        add = (url_for("new_review") + "?" + urllib.parse.urlencode(
            {"kind": kind, "place": r["name"], "airport": place["airport_code"], "city": place["city"],
             "phone": r["phone"] or "", "address": r["address"] or "",
             "lat": r.get("lat") or "", "lon": r.get("lon") or ""}))
        # Category action buttons (approved design), each wired to a real
        # target: the business's own website when a source provides one,
        # else its Yelp page. (Order / Book / Contact buttons were
        # removed at Bobby's direction — nothing here books or orders.
        # View Menu and View Rates were removed at Bobby's direction
        # too, 2027-01-02.)
        site_url = r.get("website") or r.get("yelp_url") or ""
        cat_btns = ""
        details_html = ""
        if kind == "restaurant":
            cat_btns += (f'<a class="xr-btn" href="{esc(durl)}" target="_blank" '
                         f'rel="noopener">Directions</a>')
        elif kind == "hotel":
            cat_btns += (f'<a class="xr-btn" href="{esc(durl)}" target="_blank" '
                         f'rel="noopener">Directions</a>')
        elif kind == "attraction":
            cat_btns += '<button type="button" class="xr-btn xr-details-btn">View Details</button>'
            if site_url:
                cat_btns += (f'<a class="xr-btn" href="{esc(site_url)}" target="_blank" '
                             f'rel="noopener">Visit Website</a>')
            facts = []
            if r.get("atype") and r["atype"] != kind:
                facts.append(f'Type: {esc(r["atype"])}')
            if r.get("address"):
                facts.append(f'Address: {esc(r["address"])}')
            if r.get("phone"):
                facts.append(f'Phone: <a href="tel:{esc(r["phone"])}">{esc(r["phone"])}</a>')
            if r.get("hours"):
                facts.append(f'Hours: {esc(r["hours"])}')
            if facts:
                details_html = ('<div class="xr-details" style="display:none">'
                                + "<br>".join(facts) + '</div>')
        btn_row = f'<div class="xr-btnrow">{cat_btns}</div>' if cat_btns else ""
        # Attach row: the attach CTA beside a 48px Call icon button
        # (only when a phone number exists). Add review stays as a
        # secondary outline button under the row — the live feature
        # must remain even though the rendition has no Add review.
        call_btn = ""
        if r.get("phone"):
            call_btn = (f'<a class="xc-icon" href="tel:{esc(r["phone"])}" '
                        f'aria-label="Call" title="Call">{_PHONE_SVG}</a>')
        attach_html = _attach_button(kind, place, r["name"])
        action_html = ""
        if attach_html or call_btn:
            action_html = f'<div class="xc-actions">{attach_html}{call_btn}</div>'
        action_html += f'<a class="xc-addrev" href="{add}">+ Add review</a>'
        data_attrs = (f'data-name="{esc(r["name"].lower())}" data-idx="{i}" '
                      f'data-dist="{r.get("distance") if r.get("distance") is not None else ""}" '
                      f'data-rating="{r.get("rating") if r.get("rating") is not None else ""}" '
                      f'data-reviews="{r.get("review_count") or 0}" '
                      f'data-price="{esc(r.get("price") or "")}" '
                      f'data-crew="{1 if has_crew else 0}" data-saved="{1 if saved else 0}"')
        card_list.append(f"""<div class="card result-card xrow" {data_attrs}><div class="xr-top">{side_html}<div class="xr-main"><div class="xr-namerow"><div class="xc-name">{name_html}</div>{_fav_btn_html(kind, r, saved)}</div>
          {rating_html}{cats_html}{crew_html}{meta_html}{tags_html}{quote_html}{details_html}{btn_row}{action_html}</div></div></div>""")
    # Chunked rendering: only the first RESULT_CHUNK cards are in the DOM.
    # Rendering a whole big-metro result set at once (1,273 cards, ~49k DOM
    # nodes for Wxbee's ATL search) drowned phone WebView renderers until
    # the app closed. The remaining cards ride along as inert JSON data;
    # RESULT_SEARCH_JS appends them in chunks as the user scrolls and
    # filters/sorts over the full set from the same data.
    first = "".join(card_list[:RESULT_CHUNK])
    store = ""
    if len(card_list) > RESULT_CHUNK:
        payload = {"names": [(r["name"] or "").lower() for r in results],
                   "cards": card_list, "meta": meta_list}
        store = ('<div id="result_more"></div>'
                 '<script type="application/json" id="result_data">'
                 + json.dumps(payload).replace("</", "<\\/") + "</script>")
    filter_row = _filter_row_html(any((r.get("price") or "") for r in results))
    return (header + map_toggle + map_html + filter_row
            + '<div id="result_list">' + first + '</div>' + store)

@app.route("/attractions", methods=["GET", "POST"])
@login_required
def attractions():
    user = current_user()
    card, data, _ = combined_search_section("attraction", user)
    ext = external_results_html("attraction", data, user) if data else ""
    body = card + ext
    return page("Attractions", user, body)


@app.route("/airport/<code>")
@login_required
def airport_hub(code):
    """One page per airport: top hotels/restaurants, recent reviews, friends here."""
    user = current_user()
    code = (code or "").strip().upper()
    db = get_db()
    city, aname = "", ""
    if code in AIRPORT_COORDS:
        _lat, _lon, city, aname = AIRPORT_COORDS[code]
    rows = db.execute(
        """SELECT r.*, u.name AS author FROM reviews r JOIN users u ON u.id = r.user_id
           WHERE upper(r.airport_code) = ? OR lower(r.city) = ?
           ORDER BY r.created_at DESC, r.id DESC""",
        (code, (city or "").strip().lower())).fetchall()
    if not city:
        for r in rows:
            if (r["airport_code"] or "").upper() == code and r["city"]:
                city = r["city"]
                break
        if not city:
            c = db.execute("SELECT city FROM checkins WHERE upper(airport_code)=? LIMIT 1", (code,)).fetchone()
            if c:
                city = c["city"]
    rows = visible_reviews(rows, user)
    hotels_agg = place_aggregates([r for r in rows if r["kind"] == "hotel"])[:5]
    rests_agg = place_aggregates([r for r in rows if r["kind"] == "restaurant"])[:5]
    def agg_chips(aggs, kind):
        if not aggs:
            return '<p class="muted">No reviews yet.</p>'
        dest = url_for("hotels") if kind == "hotel" else url_for("restaurants")
        return ("<p style='line-height:2.2'>" + "".join(
            f'<a class="tag" href="{dest}?q={urllib.parse.quote(a["name"])}&scope=all">'
            f'{esc(_agg_chip_text(a))}</a> ' for a in aggs) + "</p>")
    friend_rows = db.execute(
        "SELECT u.* FROM friends f JOIN users u ON u.id = f.friend_id WHERE f.user_id = ?",
        (user["id"],)).fetchall()
    buds = []
    for fr in friend_rows:
        fc = current_checkin(fr["id"])
        if fc and (fc["airport_code"].upper() == code
                   or (city and fc["city"].strip().lower() == city.strip().lower())):
            buds.append(f"<li>{esc(fr['name'])} — {checkin_label(fc)}</li>")
    buds_html = "".join(buds) or "<li class='muted'>No friends checked in here.</li>"
    cards = "".join(review_card(r, user) for r in rows[:10]) or '<p class="muted">No reviews here yet — be the first.</p>'
    title = f"{code} · {city}" if city else code
    body = f"""<div class="card"><h2>{esc(title)}</h2>
      {f'<p class="muted">{esc(aname)}</p>' if aname else ''}
      <p class="muted">{len(rows)} pilot reviews</p></div>
      <div class="card"><h2>Top hotels</h2>{agg_chips(hotels_agg, "hotel")}</div>
      <div class="card"><h2>Top restaurants</h2>{agg_chips(rests_agg, "restaurant")}</div>
      <div class="card"><h2>Friends here</h2><ul>{buds_html}</ul></div>
      <div class="card"><h2>Recent reviews</h2></div>{cards}"""
    return page(title, user, body)


@app.route("/hotels", methods=["GET", "POST"])
@login_required
def hotels():
    user = current_user()
    q = request.args.get("q", "")
    scope = request.args.get("scope", "in")
    sort = request.args.get("sort", "new")
    tag = request.args.get("tag", "")
    mode = request.args.get("mode", "contains")
    card, data, _ = combined_search_section("hotel", user)
    ext = external_results_html("hotel", data, user) if data else ""
    body = card + ext + saved_reviews_section("hotel", user, q, scope, sort, tag, mode=mode)
    return page("Hotels", user, body)

@app.route("/restaurants", methods=["GET", "POST"])
@login_required
def restaurants():
    user = current_user()
    q = request.args.get("q", "")
    scope = request.args.get("scope", "in")
    sort = request.args.get("sort", "new")
    tag = request.args.get("tag", "")
    mode = request.args.get("mode", "contains")
    card, data, _ = combined_search_section("restaurant", user)
    ext = external_results_html("restaurant", data, user) if data else ""
    body = card + ext + saved_reviews_section("restaurant", user, q, scope, sort, tag, mode=mode)
    return page("Restaurants", user, body)

# ---------------------------------------------------------------- friends
def _add_friendship(db, a, b):
    # Mutual friendship rows; safe to call twice.
    if USE_POSTGRES:
        db.execute("INSERT INTO friends (user_id, friend_id) VALUES (?,?) "
                   "ON CONFLICT (user_id, friend_id) DO NOTHING", (a, b))
        db.execute("INSERT INTO friends (user_id, friend_id) VALUES (?,?) "
                   "ON CONFLICT (user_id, friend_id) DO NOTHING", (b, a))
    else:
        db.execute("INSERT OR IGNORE INTO friends (user_id, friend_id) VALUES (?,?)", (a, b))
        db.execute("INSERT OR IGNORE INTO friends (user_id, friend_id) VALUES (?,?)", (b, a))
def send_email(to_addr, subject, body):
    """Send a plain-text email via SMTP if configured. Never raises.
    Configure with env vars: SMTP_HOST, SMTP_PORT (default 587), SMTP_USERNAME,
    SMTP_PASSWORD, SMTP_FROM."""
    host = os.environ.get("SMTP_HOST", "").strip()
    if not host or not to_addr:
        return False
    try:
        import smtplib
        from email.mime.text import MIMEText
        port = int(os.environ.get("SMTP_PORT", "587") or 587)
        username = os.environ.get("SMTP_USERNAME", "")
        password = os.environ.get("SMTP_PASSWORD", "")
        from_addr = os.environ.get("SMTP_FROM", "") or username
        msg = MIMEText(body)
        msg["Subject"] = subject
        msg["From"] = from_addr
        msg["To"] = to_addr
        with smtplib.SMTP(host, port, timeout=20) as s:
            s.starttls()
            if username:
                s.login(username, password)
            s.sendmail(from_addr, [to_addr], msg.as_string())
        return True
    except Exception:
        return False


def _request_friend(db, user, fid, friend_ids):
    """Send a friend request to fid (or approve the reverse one). Returns (flash, error)."""
    target = db.execute("SELECT id, name FROM users WHERE id=?", (fid,)).fetchone()
    if not target or fid == user["id"]:
        return None, "Pilot not found."
    if fid in friend_ids:
        return None, f"'{esc(target['name'])}' is already your friend."
    reverse = db.execute("SELECT id FROM friend_requests WHERE from_user_id=? AND to_user_id=?",
                         (fid, user["id"])).fetchone()
    outgoing = db.execute("SELECT id FROM friend_requests WHERE from_user_id=? AND to_user_id=?",
                          (user["id"], fid)).fetchone()
    if reverse:
        # They already asked you — adding them back approves it.
        _add_friendship(db, user["id"], fid)
        db.execute("DELETE FROM friend_requests WHERE id=?", (reverse["id"],))
        db.commit()
        friend_ids.add(fid)
        return f"You are now friends with {esc(target['name'])}.", None
    if outgoing:
        return None, f"You already sent {esc(target['name'])} a request."
    db.execute("INSERT INTO friend_requests (from_user_id, to_user_id) VALUES (?,?)",
               (user["id"], fid))
    db.commit()
    to_user = db.execute("SELECT email, name FROM users WHERE id=?", (fid,)).fetchone()
    if to_user:
        login_url = request.host_url.rstrip("/") + url_for("friends")
        send_email(to_user["email"],
                   "New friend request on BtwnFlghts",
                   f"Hi {to_user['name']},\n\n{user['name']} sent you a friend request "
                   f"on BtwnFlghts.\n\nLog in at {login_url} "
                   f"to approve or decline it.\n")
    return f"Friend request sent to {esc(target['name'])}. They need to approve it.", None


@app.route("/friends", methods=["GET", "POST"])
@login_required
def friends():
    user = current_user()
    db = get_db()
    flash = None
    error = None
    duplicates = []
    # Search box filters the friends list by name, company (airline), or plane (aircraft).
    # request.values covers the GET search form and POST actions that keep ?q= in the URL.
    fq = (request.values.get("q") or "").strip()
    friend_ids = {r["friend_id"] for r in db.execute(
        "SELECT friend_id FROM friends WHERE user_id=?", (user["id"],)).fetchall()}
    if request.method == "POST":
        remove_id = request.form.get("remove_id")
        if remove_id:
            rid = int(remove_id)
            db.execute("DELETE FROM friends WHERE (user_id=? AND friend_id=?) OR (user_id=? AND friend_id=?)",
                       (user["id"], rid, rid, user["id"]))
            db.commit()
            friend_ids.discard(rid)
            flash = "Friend removed."
        pilot_id = request.form.get("pilot_id", "").strip()
        pilot_name = request.form.get("pilot_name", "").strip()
        if pilot_id.isdigit():
            # Chosen from the duplicate-name list.
            flash, error = _request_friend(db, user, int(pilot_id), friend_ids)
        elif pilot_name:
            want = pilot_name.lower()
            named = [u for u in db.execute("SELECT * FROM users WHERE id != ?", (user["id"],)).fetchall()
                     if (u["name"] or "").strip().lower() == want]
            new = [u for u in named if u["id"] not in friend_ids]
            if len(new) == 1:
                flash, error = _request_friend(db, user, new[0]["id"], friend_ids)
            elif len(new) > 1:
                duplicates = new
            elif named:
                error = f"'{esc(pilot_name)}' is already your friend."
            else:
                error = f"No pilot named '{esc(pilot_name)}' found. Use the name on their account."
        req_action = request.form.get("req_action")
        req_id = request.form.get("request_id")
        if req_action in ("approve", "decline", "cancel") and req_id:
            fr = db.execute("SELECT * FROM friend_requests WHERE id=?", (int(req_id),)).fetchone()
            if fr and req_action in ("approve", "decline") and fr["to_user_id"] == user["id"]:
                if req_action == "approve":
                    _add_friendship(db, user["id"], fr["from_user_id"])
                    friend_ids.add(fr["from_user_id"])
                    other = db.execute("SELECT name FROM users WHERE id=?", (fr["from_user_id"],)).fetchone()
                    flash = f"You are now friends with {esc(other['name']) if other else 'them'}."
                else:
                    flash = "Request declined."
                db.execute("DELETE FROM friend_requests WHERE id=?", (fr["id"],))
                db.commit()
            elif fr and req_action == "cancel" and fr["from_user_id"] == user["id"]:
                db.execute("DELETE FROM friend_requests WHERE id=?", (fr["id"],))
                db.commit()
                flash = "Request cancelled."
    rows = db.execute(
        "SELECT u.* FROM friends f JOIN users u ON u.id = f.friend_id WHERE f.user_id = ?", (user["id"],)
    ).fetchall()
    if fq:
        fl = fq.lower()
        rows = [fr for fr in rows
                if ((fr["name"] or "").split() or [""])[0].lower().startswith(fl)]
    checkin = current_checkin(user["id"])
    items = ""
    for fr in rows:
        fc = current_checkin(fr["id"])
        if checkin and fc and area_matches(checkin, fc["airport_code"], fc["city"]):
            status = f' · <strong>Nearby: {checkin_label(fc)}</strong>'
        elif fc:
            status = f' · Checked in: {checkin_label(fc)}'
        else:
            status = ' · No active check-in'
        _search = esc(((fr["name"] or "").split() or [""])[0])
        _name_js = (fr["name"] or "").replace("\\", "\\\\").replace("'", "\\'").replace("\n", " ").replace("\r", " ")
        _meta = " · ".join(x for x in [esc(fr["airline"] or ""), esc(fr["base"] or ""),
                                       esc(fr["aircraft"] or "")] if x)
        items += (f'<li class="person-row" data-search="{_search}">'
                  f'<span class="p-ava">{_avatar_html(fr["id"], 46)}</span>'
                  f'<div class="p-main"><div class="p-name">{esc(fr["name"])}</div>'
                  f'<div class="p-meta">{esc(fr["role"] or "pilot").title()}'
                  f'{" · " + _meta if _meta else ""}{status}</div></div>'
                  f'<form method="post" class="p-act">'
                  f'<input type="hidden" name="remove_id" value="{fr["id"]}">'
                  f'<button type="submit" class="p-btn p-btn-danger" onclick="return confirm(\'Remove {_name_js} from your friends?\')">Remove</button>'
                  f'</form>'
                  f'<form method="post" class="p-act" action="{url_for("block_user", user_id=fr["id"])}">'
                  f'<button type="submit" class="p-btn" onclick="return confirm(\'Block {_name_js}? You will no longer see their reviews or messages.\')">Block</button>'
                  f"</form></li>")
    others = db.execute(
        "SELECT * FROM users WHERE id != ? AND id NOT IN (SELECT friend_id FROM friends WHERE user_id = ?)",
        (user["id"], user["id"])).fetchall()
    _hide = blocked_ids(user["id"]) | blocked_by_ids(user["id"])
    others = [o for o in others if o["id"] not in _hide]
    if others:
        add_card = (f'<div class="card mini"><h2>Add a friend</h2><form method="post">'
                    f"<label>Pilot's name (as on their account)</label>"
                    f'<div class="mini-search"><input id="add_friend_input" name="pilot_name" placeholder="Jane Doe" autocomplete="off" required>'
                    f'<span class="mini-count" id="add_friend_count"></span></div>'
                    f'<button type="submit">Add friend</button></form>')
        add_items = ""
        for o in others:
            _ometa = " · ".join(x for x in [esc(o["airline"] or ""), esc(o["base"] or ""),
                                            esc(o["aircraft"] or "")] if x)
            add_items += (
                f'<li class="person-row" data-search="{esc(((o["name"] or "").split() or [""])[0])}" '
                f'data-name="{esc(o["name"])}" style="cursor:pointer">'
                f'<span class="p-ava">{_avatar_html(o["id"], 46)}</span>'
                f'<div class="p-main"><div class="p-name">{esc(o["name"])}</div>'
                f'<div class="p-meta">{_ometa}</div></div>'
                f'<form method="post" class="p-act">'
                f'<input type="hidden" name="pilot_id" value="{o["id"]}">'
                f'<button type="submit" class="p-btn">Add</button></form></li>')
        add_card += (f'<p class="muted">Type a name to find pilots.</p>'
                     f'<ul id="add_friend_list" class="person-list">{add_items}</ul>'
                     f'<script>(function(){{var input=document.getElementById("add_friend_input"),'
                     f'items=document.querySelectorAll("#add_friend_list li"),'
                     f'count=document.getElementById("add_friend_count");'
                     f'function filter(){{var q=input.value.trim().toLowerCase(),n=0;'
                     f'items.forEach(function(li){{var hit=q&&li.getAttribute("data-search").toLowerCase().indexOf(q)===0;'
                     f'li.style.display=hit?"":"none";if(hit)n++;}});'
                     f'count.textContent=q?(n+(n===1?" match":" matches")):"";}}'
                     f'items.forEach(function(li){{li.addEventListener("click",function(){{'
                     f'input.value=li.getAttribute("data-name");'
                     f'items.forEach(function(x){{x.style.display="none";}});'
                     f'count.textContent="";input.focus();}});}});'
                     f'input.addEventListener("input",filter);filter();}})();</script>')
        if duplicates:
            dup_items = ""
            for m in duplicates:
                _dmeta = " · ".join(x for x in [esc(m["airline"] or ""), esc(m["base"] or ""),
                                                esc(m["aircraft"] or "")] if x)
                dup_items += (
                    f'<li class="person-row"><span class="p-ava">{_avatar_html(m["id"], 46)}</span>'
                    f'<div class="p-main"><div class="p-name">{esc(m["name"])}</div>'
                    f'<div class="p-meta">{esc(m["role"] or "pilot").title()}'
                    f'{" · " + _dmeta if _dmeta else ""}</div></div>'
                    f'<form method="post" class="p-act">'
                    f'<input type="hidden" name="pilot_id" value="{m["id"]}">'
                    f'<button type="submit" class="p-btn">Send request</button>'
                    f"</form></li>")
            add_card += (f'<p class="muted">More than one pilot has that name — pick the right one:</p>'
                         f'<ul class="person-list">{dup_items}</ul>')
        add_card += '</div>'
    else:
        add_card = ('<div class="card mini"><h2>Add a friend</h2>'
                    '<p class="muted">No more pilots to add — everyone here is already your friend.</p></div>')
    req_items = ""
    for q in db.execute(
            "SELECT r.id, r.from_user_id, u.name, u.airline, u.base, u.aircraft FROM friend_requests r "
            "JOIN users u ON u.id = r.from_user_id WHERE r.to_user_id=?", (user["id"],)).fetchall():
        _qmeta = " · ".join(x for x in [esc(q["airline"] or ""), esc(q["base"] or ""),
                                        esc(q["aircraft"] or "")] if x)
        req_items += (f'<li class="person-row"><span class="p-ava">{_avatar_html(q["from_user_id"], 46)}</span>'
                      f'<div class="p-main"><div class="p-name">{esc(q["name"])}</div>'
                      f'<div class="p-meta">{_qmeta}</div></div>'
                      f'<form method="post" class="p-act">'
                      f'<input type="hidden" name="request_id" value="{q["id"]}">'
                      f'<button type="submit" name="req_action" value="approve" class="p-btn">Approve</button>'
                      f'<button type="submit" name="req_action" value="decline" class="p-btn p-btn-danger">Decline</button>'
                      f"</form></li>")
    for q in db.execute(
            "SELECT r.id, r.to_user_id, u.name, u.airline, u.base, u.aircraft FROM friend_requests r "
            "JOIN users u ON u.id = r.to_user_id WHERE r.from_user_id=?", (user["id"],)).fetchall():
        req_items += (f'<li class="person-row"><span class="p-ava">{_avatar_html(q["to_user_id"], 46)}</span>'
                      f'<div class="p-main"><div class="p-name">{esc(q["name"])}</div>'
                      f'<div class="p-meta">Request sent — waiting for approval</div></div>'
                      f'<span class="p-btn p-btn-ghost">Requested</span>'
                      f'<form method="post" class="p-act">'
                      f'<input type="hidden" name="request_id" value="{q["id"]}">'
                      f'<button type="submit" name="req_action" value="cancel" class="p-btn p-btn-danger">Cancel</button>'
                      f"</form></li>")
    req_card = f'<div class="card mini"><h2>Friend requests</h2><ul class="person-list">{req_items}</ul></div>' if req_items else ""
    search_html = (f'<form method="get" class="mini-search">'
                   f'<input id="friend_search" name="q" placeholder="Search by first name" '
                   f'value="{esc(fq)}" autocomplete="off">'
                   f'<span class="mini-count" id="friend_count"></span></form>')
    if fq:
        search_html += (f'<p class="muted"><a href="{url_for("friends")}">Clear search</a></p>')
    list_html = items or ('<li class="muted p-empty">No friends match.</li>' if fq
                          else '<li class="muted p-empty">No friends yet.</li>')
    no_match = ('<li class="muted p-empty" id="friend_no_match" style="display:none">No friends match.</li>'
                if items else "")
    filter_js = (f'<script>(function(){{var input=document.getElementById("friend_search"),'
                 f'items=document.querySelectorAll("#friend_list li[data-search]"),'
                 f'count=document.getElementById("friend_count"),'
                 f'none=document.getElementById("friend_no_match");'
                 f'function filter(){{var q=input.value.trim().toLowerCase(),n=0;'
                 f'items.forEach(function(li){{var hit=!q||li.getAttribute("data-search").toLowerCase().indexOf(q)===0;'
                 f'li.style.display=hit?"":"none";if(hit)n++;}});'
                 f'if(none)none.style.display=(q&&n===0)?"":"none";'
                 f'if(count)count.textContent=q?(n+(n===1?" match":" matches")):"";}}'
                 f'input.addEventListener("input",filter);filter();}})();</script>')
    invite_text = ("Join me on BtwnFlghts — where pilots and crew share real layover intel: "
                   "crew-rated hotels, restaurants and FBOs, and who's in the area.")
    invite_url = "https://btwnflghts.com"
    invite_msg = urllib.parse.quote(f"{invite_text} {invite_url}", safe="")
    invite_subject = urllib.parse.quote("Join me on BtwnFlghts", safe="")
    invite_card = (
        '<div class="card mini"><h2>Invite a crew member</h2>'
        '<p class="muted">Know a pilot or crew member who\'d use this? Send them an invite.</p>'
        '<button type="button" id="invite_share_btn">Share invite</button>'
        '<div id="invite_links" style="display:none;margin-top:12px">'
        '<div style="display:flex;flex-wrap:wrap;gap:8px">'
        f'<a class="p-btn" href="sms:?&body={invite_msg}">Text message</a>'
        f'<a class="p-btn" href="https://wa.me/?text={invite_msg}">WhatsApp</a>'
        f'<a class="p-btn" href="mailto:?subject={invite_subject}&body={invite_msg}">Email</a>'
        '<button type="button" class="p-btn" id="invite_copy_btn">Copy link</button>'
        '</div>'
        '<p class="muted" id="invite_copied" style="display:none;margin:10px 0 0">Link copied</p>'
        '</div>'
        '<script>(function(){'
        'var btn=document.getElementById("invite_share_btn"),'
        'links=document.getElementById("invite_links"),'
        'data={title:"BtwnFlghts",text:' + json.dumps(invite_text) + ',url:"' + invite_url + '"};'
        'btn.addEventListener("click",function(){'
        'if(navigator.share){navigator.share(data).catch(function(){});}'
        'else{links.style.display=links.style.display==="none"?"":"none";}});'
        'var copy=document.getElementById("invite_copy_btn"),'
        'done=document.getElementById("invite_copied");'
        'copy.addEventListener("click",function(){'
        'function ok(){done.style.display="";'
        'setTimeout(function(){done.style.display="none";},2500);}'
        'if(navigator.clipboard&&navigator.clipboard.writeText){'
        'navigator.clipboard.writeText(data.url).then(ok,ok);}'
        'else{var ta=document.createElement("textarea");ta.value=data.url;'
        'document.body.appendChild(ta);ta.select();'
        'try{document.execCommand("copy");}catch(e){}'
        'document.body.removeChild(ta);ok();}});'
        '})();</script>'
        '</div>')
    body = f"""<div class="card mini"><h2>Friends</h2>
      <p class="muted">Friends show as nearby only when their check-in matches yours.</p>
      {search_html}
      <ul id="friend_list" class="person-list">{list_html}{no_match}</ul></div>
      {req_card}
      {add_card}{invite_card}{filter_js}"""
    return page("Friends", user, body, flash=flash, error=error)

# ---------------------------------------------------------------- messages
@app.route("/block/<int:user_id>", methods=["POST"])
@login_required
def block_user(user_id):
    """Block a member (Apple Guideline 1.2): their reviews and messages
    disappear from the blocker's view instantly, any friendship ends,
    messaging stops both ways, and the operator is notified."""
    user = current_user()
    db = get_db()
    other = db.execute("SELECT id, name, email FROM users WHERE id = ?", (user_id,)).fetchone()
    if not other or other["id"] == user["id"]:
        return redirect(url_for("index"))
    try:
        db.execute("INSERT INTO blocks (blocker_id, blocked_id) VALUES (?,?)",
                   (user["id"], other["id"]))
        db.commit()
    except _INTEGRITY_ERRORS:
        db.rollback()
    db.execute("DELETE FROM friends WHERE (user_id=? AND friend_id=?) OR (user_id=? AND friend_id=?)",
               (user["id"], other["id"], other["id"], user["id"]))
    db.execute("DELETE FROM friend_requests WHERE (from_user_id=? AND to_user_id=?) OR (from_user_id=? AND to_user_id=?)",
               (user["id"], other["id"], other["id"], user["id"]))
    db.commit()
    admin_email = os.environ.get("ADMIN_EMAIL", "").strip()
    if admin_email:
        send_email(admin_email, "BtwnFlghts: a member was blocked",
                   f"{user['name']} ({user['email']}) blocked {other['name']} ({other['email']}).\n\n"
                   "The blocked member's reviews and messages are now hidden from "
                   "the blocker, and any connection between them has been removed.")
    ref = request.referrer or ""
    if ref.startswith(request.host_url):
        return redirect(ref)
    return redirect(url_for("index"))


@app.route("/unblock/<int:user_id>", methods=["POST"])
@login_required
def unblock_user(user_id):
    user = current_user()
    db = get_db()
    db.execute("DELETE FROM blocks WHERE blocker_id=? AND blocked_id=?", (user["id"], user_id))
    db.commit()
    return redirect(url_for("profile"))


def _conversation_rows(user_id):
    """All messages involving the user, newest first, with the other party's name."""
    return get_db().execute(
        "SELECT m.*, u.name AS other_name FROM messages m "
        "JOIN users u ON u.id = CASE WHEN m.sender_id = ? THEN m.recipient_id ELSE m.sender_id END "
        "WHERE m.sender_id = ? OR m.recipient_id = ? "
        "ORDER BY m.created_at DESC, m.id DESC",
        (user_id, user_id, user_id)).fetchall()


def _conversation_summaries(user_id):
    """[{other_id, latest, unread}] per conversation partner, newest
    conversation first — exactly what the inbox renders. Two queries
    total; the old path fetched the user's entire message history (and
    _messages_html fetched it twice per page load)."""
    db = get_db()
    agg = db.execute(
        "SELECT CASE WHEN sender_id = ? THEN recipient_id ELSE sender_id END AS other_id, "
        "MAX(id) AS max_id, "
        "SUM(CASE WHEN recipient_id = ? AND is_read = 0 THEN 1 ELSE 0 END) AS unread "
        "FROM messages WHERE sender_id = ? OR recipient_id = ? GROUP BY other_id",
        (user_id, user_id, user_id, user_id)).fetchall()
    if not agg:
        return []
    unread = {a["other_id"]: a["unread"] or 0 for a in agg}
    ids = [a["max_id"] for a in agg]
    latest = {}
    rows = db.execute(
        "SELECT m.*, u.name AS other_name FROM messages m "
        "JOIN users u ON u.id = CASE WHEN m.sender_id = ? THEN m.recipient_id ELSE m.sender_id END "
        f"WHERE m.id IN ({','.join('?' * len(ids))})",
        (user_id, *ids)).fetchall()
    for r in rows:
        oid = r["recipient_id"] if r["sender_id"] == user_id else r["sender_id"]
        latest[oid] = r
    out = [{"other_id": a["other_id"], "latest": latest[a["other_id"]],
            "unread": unread[a["other_id"]]}
           for a in agg if a["other_id"] in latest]
    hides = {r["other_id"]: r["hidden_up_to_id"] for r in db.execute(
        "SELECT other_id, hidden_up_to_id FROM hidden_chats WHERE user_id = ?",
        (user_id,)).fetchall()}
    out = [sm for sm in out
           if sm["latest"]["id"] > hides.get(sm["other_id"], 0)]
    _hide = blocked_ids(user_id) | blocked_by_ids(user_id)
    out = [sm for sm in out if sm["other_id"] not in _hide]
    # Match the old inbox ordering exactly: newest conversation first by
    # its latest message's (created_at, id).
    out.sort(key=lambda s: (s["latest"]["created_at"], s["latest"]["id"]),
             reverse=True)
    return out


def _dm_unread_count(user_id):
    """Unread 1:1 messages for the global badges, excluding threads the
    user deleted (hid): messages at or below the hide marker don't count
    — a newer message from that person revives the thread and counts
    again, matching what the inbox shows."""
    return get_db().execute(
        "SELECT COUNT(*) AS n FROM messages m "
        "LEFT JOIN hidden_chats h ON h.user_id = ? AND h.other_id = m.sender_id "
        "WHERE m.recipient_id = ? AND m.is_read = 0 "
        "AND m.id > COALESCE(h.hidden_up_to_id, 0)",
        (user_id, user_id)).fetchone()["n"]


def _group_unread_count(user_id):
    """Unread group messages for a member across all their groups:
    messages from other members past the member's read marker."""
    return get_db().execute(
        "SELECT COUNT(*) AS n FROM group_messages gm "
        "JOIN group_members gmb ON gmb.group_id = gm.group_id AND gmb.user_id = ? "
        "LEFT JOIN group_reads gr ON gr.group_id = gm.group_id AND gr.user_id = ? "
        "WHERE gm.sender_id != ? AND gm.id > COALESCE(gr.last_read_id, 0)",
        (user_id, user_id, user_id)).fetchone()["n"]


def _group_title(db, group, viewer_id):
    """Display title for a group: its name when one was given, otherwise
    the first names of the other members ('Alex, Maya, Chris')."""
    name = (group["name"] or "").strip()
    if name:
        return name
    rows = db.execute(
        "SELECT u.name FROM group_members gm JOIN users u ON u.id = gm.user_id "
        "WHERE gm.group_id = ? AND gm.user_id != ? ORDER BY u.name",
        (group["id"], viewer_id)).fetchall()
    firsts = [(r["name"] or "").split()[0] for r in rows if (r["name"] or "").split()]
    if not firsts:
        return "Group message"
    if len(firsts) > 3:
        return ", ".join(firsts[:3]) + f" +{len(firsts) - 3}"
    return ", ".join(firsts)


def _group_summaries(user_id):
    """[{group, group_id, title, member_count, latest, unread}] for every
    group the user belongs to, newest activity first — the group half of
    the inbox, shaped to sit alongside _conversation_summaries."""
    db = get_db()
    grows = db.execute(
        "SELECT g.* FROM group_conversations g "
        "JOIN group_members gm ON gm.group_id = g.id AND gm.user_id = ?",
        (user_id,)).fetchall()
    out = []
    for g in grows:
        latest = db.execute(
            "SELECT gm.*, u.name AS sender_name FROM group_messages gm "
            "JOIN users u ON u.id = gm.sender_id WHERE gm.group_id = ? "
            "ORDER BY gm.id DESC LIMIT 1", (g["id"],)).fetchone()
        unread = db.execute(
            "SELECT COUNT(*) AS n FROM group_messages gm "
            "LEFT JOIN group_reads gr ON gr.group_id = gm.group_id AND gr.user_id = ? "
            "WHERE gm.group_id = ? AND gm.sender_id != ? "
            "AND gm.id > COALESCE(gr.last_read_id, 0)",
            (user_id, g["id"], user_id)).fetchone()["n"]
        count = db.execute(
            "SELECT COUNT(*) AS n FROM group_members WHERE group_id = ?",
            (g["id"],)).fetchone()["n"]
        out.append({"group": g, "group_id": g["id"],
                    "title": _group_title(db, g, user_id),
                    "member_count": count, "latest": latest, "unread": unread})
    out.sort(key=lambda s: ((s["latest"]["created_at"], s["latest"]["id"]) if s["latest"]
                            else (s["group"]["created_at"], 0)), reverse=True)
    return out


def _mark_group_read(db, user_id, group_id):
    """Advance the member's read marker to the group's newest message."""
    row = db.execute("SELECT MAX(id) AS mid FROM group_messages WHERE group_id = ?",
                     (group_id,)).fetchone()
    mid = (row["mid"] or 0) if row else 0
    existing = db.execute(
        "SELECT last_read_id FROM group_reads WHERE group_id = ? AND user_id = ?",
        (group_id, user_id)).fetchone()
    if existing:
        if mid > existing["last_read_id"]:
            db.execute("UPDATE group_reads SET last_read_id = ? "
                       "WHERE group_id = ? AND user_id = ?", (mid, group_id, user_id))
    else:
        db.execute("INSERT INTO group_reads (group_id, user_id, last_read_id) "
                   "VALUES (?,?,?)", (group_id, user_id, mid))
    db.commit()


def _current_checkins_map(user_ids):
    """{user_id: current checkin row or None} for many users in one
    query — same pick as current_checkin() per user (newest first, the
    first row that is_current)."""
    ids = list(dict.fromkeys(i for i in user_ids if i))
    out = {i: None for i in ids}
    if not ids:
        return out
    rows = get_db().execute(
        f"SELECT * FROM checkins WHERE user_id IN ({','.join('?' * len(ids))}) "
        "ORDER BY created_at DESC, id DESC", tuple(ids)).fetchall()
    for r in rows:
        if out[r["user_id"]] is None and is_current(r):
            out[r["user_id"]] = r
    return out


def _get_vapid_keys():
    """VAPID keypair for Web Push, generated once and kept in settings.
    Returns (private_key_b64url, public_key_b64url), or (None, None) if
    the keys cannot be generated or read. No secret ever leaves the server:
    only the public key is served to clients."""
    try:
        db = get_db()
        row = db.execute("SELECT value FROM settings WHERE key=?", ("vapid_private",)).fetchone()
        if row:
            pub = db.execute("SELECT value FROM settings WHERE key=?", ("vapid_public",)).fetchone()
            return row["value"], (pub["value"] if pub else None)
        from cryptography.hazmat.primitives.asymmetric import ec
        from cryptography.hazmat.primitives import serialization
        import base64
        key = ec.generate_private_key(ec.SECP256R1())
        priv = base64.urlsafe_b64encode(key.private_numbers().private_value.to_bytes(32, "big")).rstrip(b"=").decode()
        pub_raw = key.public_key().public_bytes(serialization.Encoding.X962,
                                                serialization.PublicFormat.UncompressedPoint)
        pub = base64.urlsafe_b64encode(pub_raw).rstrip(b"=").decode()
        try:
            db.execute("INSERT INTO settings (key, value) VALUES (?, ?)", ("vapid_private", priv))
            db.execute("INSERT INTO settings (key, value) VALUES (?, ?)", ("vapid_public", pub))
            db.commit()
        except Exception:
            db.rollback()
            row = db.execute("SELECT value FROM settings WHERE key=?", ("vapid_private",)).fetchone()
            if row:
                pub = db.execute("SELECT value FROM settings WHERE key=?", ("vapid_public",)).fetchone()
                return row["value"], (pub["value"] if pub else None)
            return None, None
        return priv, pub
    except Exception:
        return None, None


def _send_web_push(user_id, title, body, url="/"):
    """Send a Web Push notification to all of the user's subscribed devices.
    Never raises; prunes subscriptions the push service reports as gone."""
    try:
        priv, _pub = _get_vapid_keys()
        if not priv:
            return False
        try:
            from pywebpush import webpush, WebPushException
        except ImportError:
            return False
        db = get_db()
        subs = db.execute("SELECT endpoint, p256dh, auth FROM push_subscriptions WHERE user_id=?",
                          (user_id,)).fetchall()
        if not subs:
            return False
        import json as _json
        payload = _json.dumps({"title": title, "body": body, "url": url, "tag": "pcc"})
        sent = False
        for s in subs:
            try:
                webpush({"endpoint": s["endpoint"], "keys": {"p256dh": s["p256dh"], "auth": s["auth"]}},
                        data=payload,
                        vapid_private_key=priv,
                        vapid_claims={"sub": "https://btwnflghts.com"})
                sent = True
            except WebPushException as e:
                if e.response is not None and e.response.status_code in (404, 410):
                    try:
                        db.execute("DELETE FROM push_subscriptions WHERE endpoint=?", (s["endpoint"],))
                        db.commit()
                    except Exception:
                        db.rollback()
            except Exception:
                pass
        return sent
    except Exception:
        return False


def _send_push(user_id, title, body, url="/"):
    """Notify the user's devices: Web Push to browsers, native push (FCM /
    APNs) to app installs. Returns True if any channel accepted a send."""
    web = _send_web_push(user_id, title, body, url)
    native = _send_native_push(user_id, title, body, url)
    return bool(web or native)


# --- Native push (Capacitor app): FCM for Android, APNs for iOS ----------
# Config comes from the environment so no secrets live in the repo:
#   FCM_SA_FILE   path to the Firebase service-account JSON (Android sends)
#   APNS_KEY_FILE path to the APNs auth key .p8 (iOS sends)
#   APNS_KEY_ID   that key's ID from the Apple developer portal
#   APNS_TEAM_ID  Apple team ID (default SR59T7YGT5)
#   APNS_TOPIC    bundle ID (default com.btwnflghts.app)
#   APNS_HOST     api.push.apple.com (default) or api.sandbox.push.apple.com
# An unconfigured channel is skipped silently.

_fcm_token_cache = {"token": None, "exp": 0}
_apns_jwt_cache = {"jwt": None, "exp": 0}


def _prune_native_token(db, token):
    try:
        db.execute("DELETE FROM native_push_tokens WHERE token=?", (token,))
        db.commit()
    except Exception:
        db.rollback()


def _fcm_access_token(sa):
    """OAuth2 access token for the FCM HTTP v1 API, from the service
    account's private key. Cached in memory until shortly before expiry."""
    import time as _time, json as _json, base64 as _b64
    import urllib.request as _u
    now = int(_time.time())
    if _fcm_token_cache["token"] and _fcm_token_cache["exp"] > now + 60:
        return _fcm_token_cache["token"]
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import padding
    key = serialization.load_pem_private_key(sa["private_key"].encode(), password=None)

    def b64(b):
        return _b64.urlsafe_b64encode(b).rstrip(b"=").decode()

    header = b64(_json.dumps({"alg": "RS256", "typ": "JWT"}).encode())
    claim = b64(_json.dumps({"iss": sa["client_email"],
                             "scope": "https://www.googleapis.com/auth/firebase.messaging",
                             "aud": sa.get("token_uri", "https://oauth2.googleapis.com/token"),
                             "iat": now, "exp": now + 3600}).encode())
    sig = key.sign(f"{header}.{claim}".encode(), padding.PKCS1v15(), hashes.SHA256())
    assertion = f"{header}.{claim}.{b64(sig)}"
    data = ("grant_type=urn%3Aietf%3Aparams%3Aoauth%3Agrant-type%3Ajwt-bearer&assertion=" + assertion).encode()
    req = _u.Request(sa.get("token_uri", "https://oauth2.googleapis.com/token"), data=data,
                     headers={"Content-Type": "application/x-www-form-urlencoded"})
    with _u.urlopen(req, timeout=15) as resp:
        out = _json.loads(resp.read().decode())
    _fcm_token_cache["token"] = out["access_token"]
    _fcm_token_cache["exp"] = now + int(out.get("expires_in", 3600))
    return out["access_token"]


def _fcm_send(sa, access_token, token, title, body, url):
    """One FCM send. Returns 'ok', 'gone' (token dead, prune it) or 'err'."""
    import json as _json
    import urllib.request as _u, urllib.error as _ue
    payload = {"message": {"token": token,
                           "notification": {"title": title, "body": body},
                           "data": {"url": url or "/"},
                           "android": {"priority": "HIGH",
                                       "notification": {
                                           "channel_id": "btwnflghts_alerts",
                                           "notification_priority": "PRIORITY_HIGH",
                                           "visibility": "PUBLIC"}}}}
    req = _u.Request(f"https://fcm.googleapis.com/v1/projects/{sa['project_id']}/messages:send",
                     data=_json.dumps(payload).encode(),
                     headers={"Authorization": "Bearer " + access_token,
                              "Content-Type": "application/json"})
    try:
        with _u.urlopen(req, timeout=15) as resp:
            return "ok" if resp.status == 200 else "err"
    except _ue.HTTPError as ex:
        if ex.code == 404:
            return "gone"
        try:
            if "UNREGISTERED" in ex.read().decode():
                return "gone"
        except Exception:
            pass
        return "err"
    except Exception:
        return "err"


def _apns_jwt():
    """Signed APNs provider JWT (ES256), cached ~50 minutes. None when the
    APNs key is not configured."""
    import os as _os, time as _time, json as _json, base64 as _b64
    now = int(_time.time())
    if _apns_jwt_cache["jwt"] and _apns_jwt_cache["exp"] > now + 60:
        return _apns_jwt_cache["jwt"]
    key_file = _os.environ.get("APNS_KEY_FILE", "")
    key_id = _os.environ.get("APNS_KEY_ID", "")
    team_id = _os.environ.get("APNS_TEAM_ID", "SR59T7YGT5")
    if not key_file or not key_id:
        return None
    with open(key_file, "r") as f:
        pem = f.read()
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import ec, utils as asym_utils
    key = serialization.load_pem_private_key(pem.encode(), password=None)

    def b64(b):
        return _b64.urlsafe_b64encode(b).rstrip(b"=").decode()

    header = b64(_json.dumps({"alg": "ES256", "kid": key_id}).encode())
    claim = b64(_json.dumps({"iss": team_id, "iat": now}).encode())
    der = key.sign(f"{header}.{claim}".encode(), ec.ECDSA(hashes.SHA256()))
    r, s = asym_utils.decode_dss_signature(der)
    jwt = f"{header}.{claim}.{b64(r.to_bytes(32, 'big') + s.to_bytes(32, 'big'))}"
    _apns_jwt_cache["jwt"] = jwt
    _apns_jwt_cache["exp"] = now + 3000
    return jwt


def _apns_send(jwt, token, title, body, url):
    """One APNs send over HTTP/2. Returns 'ok', 'gone' or 'err'."""
    import os as _os, json as _json
    try:
        import httpx
    except ImportError:
        return "err"
    host = _os.environ.get("APNS_HOST", "api.push.apple.com")
    topic = _os.environ.get("APNS_TOPIC", "com.btwnflghts.app")
    payload = {"aps": {"alert": {"title": title, "body": body}, "sound": "default"},
               "url": url or "/"}
    try:
        with httpx.Client(http2=True, timeout=15) as client:
            resp = client.post(f"https://{host}/3/device/{token}",
                               headers={"authorization": "bearer " + jwt,
                                        "apns-topic": topic,
                                        "apns-push-type": "alert",
                                        "apns-priority": "10"},
                               content=_json.dumps(payload).encode())
    except Exception:
        return "err"
    if resp.status_code == 200:
        return "ok"
    if resp.status_code == 410:
        return "gone"
    if resp.status_code == 400:
        try:
            if resp.json().get("reason") in ("BadDeviceToken", "DeviceTokenNotForTopic"):
                return "gone"
        except Exception:
            pass
        return "err"
    if resp.status_code == 403:
        _apns_jwt_cache["jwt"] = None
        _apns_jwt_cache["exp"] = 0
    return "err"


def _send_native_push(user_id, title, body, url="/"):
    """Send a native push to the user's app installs (FCM for Android,
    APNs for iOS). Never raises; prunes tokens the services report dead."""
    try:
        import os as _os, json as _json
        db = get_db()
        rows = db.execute("SELECT platform, token FROM native_push_tokens WHERE user_id=?",
                          (user_id,)).fetchall()
        if not rows:
            return False
        sent = False
        android = [r["token"] for r in rows if r["platform"] == "android"]
        ios = [r["token"] for r in rows if r["platform"] == "ios"]
        if android:
            sa = None
            sa_file = _os.environ.get("FCM_SA_FILE", "")
            if sa_file:
                try:
                    with open(sa_file, "r") as f:
                        sa = _json.load(f)
                except Exception:
                    sa = None
            if sa:
                try:
                    at = _fcm_access_token(sa)
                except Exception:
                    at = None
                if at:
                    for tok in android:
                        res = _fcm_send(sa, at, tok, title, body, url)
                        if res == "ok":
                            sent = True
                        elif res == "gone":
                            _prune_native_token(db, tok)
        if ios:
            try:
                jwt = _apns_jwt()
            except Exception:
                jwt = None
            if jwt:
                for tok in ios:
                    res = _apns_send(jwt, tok, title, body, url)
                    if res == "ok":
                        sent = True
                    elif res == "gone":
                        _prune_native_token(db, tok)
        return sent
    except Exception:
        return False


def _has_push_route(db, user_id):
    """True when the user has any push destination (browser or app)."""
    n = db.execute("SELECT COUNT(*) AS n FROM push_subscriptions "
                   "WHERE user_id = ?", (user_id,)).fetchone()["n"]
    if n:
        return True
    n = db.execute("SELECT COUNT(*) AS n FROM native_push_tokens "
                   "WHERE user_id = ?", (user_id,)).fetchone()["n"]
    return bool(n)


def _stale_age_due(checkin):
    """Base staleness: not checked out, no end date set, started over two
    weeks ago."""
    if not checkin or checkin["checked_out"] or checkin["end_date"]:
        return False
    today = datetime.now(timezone.utc).date()
    start = (checkin["start_date"] or str(checkin["created_at"]))[:10]
    try:
        start_d = date.fromisoformat(start)
    except ValueError:
        return False
    return (today - start_d).days >= 14


def _stale_recent(checkin, field):
    """True when the given stale-check timestamp is within two weeks."""
    v = checkin[field]
    if not v:
        return False
    try:
        d = date.fromisoformat(str(v)[:10])
    except ValueError:
        return False
    return (datetime.now(timezone.utc).date() - d).days < 14


def _stale_due(checkin, has_push):
    """Sweep due: stale, not confirmed recently, and not push/email
    contacted within two weeks. A push timestamp only counts as contact
    when the user actually has a push route."""
    if not _stale_age_due(checkin):
        return False
    if _stale_recent(checkin, "stale_confirmed_at"):
        return False
    if has_push and _stale_recent(checkin, "stale_notified_at"):
        return False
    if _stale_recent(checkin, "stale_emailed_at"):
        return False
    return True


def stale_prompt_html(db, user, checkin):
    """Home-page 'still there?' card for a due stale check-in."""
    if not checkin:
        return ""
    if not _stale_age_due(checkin) or _stale_recent(checkin, "stale_confirmed_at"):
        return ""
    city = esc(checkin["city"] or checkin["airport_code"])
    return (f'<div class="card"><h2>\U0001F4CD Still in {city}?</h2>'
            f'<p>You\'ve been checked in there for over two weeks.</p>'
            f'<form method="post" action="{url_for("checkin_still_here")}" '
            f'style="display:inline"><button type="submit">Still here</button></form> '
            f'<a href="{url_for("edit_checkin")}" class="ghost-btn">Update check-in</a></div>')


def sweep_stale_checkins():
    """Daily CLI sweep (python app.py stale-checkin-sweep): anyone whose
    current check-in is over two weeks old, with no end date set, gets a
    'still there?' nudge - by push when they have push, otherwise by
    email. 'Still here' in the app resets the two-week clock."""
    with app.app_context():
        return _sweep_stale_checkins_once()


def _sweep_stale_checkins_once():
    db = get_db()
    user_ids = [r["user_id"] for r in db.execute(
        "SELECT DISTINCT user_id FROM checkins WHERE checked_out = 0").fetchall()]
    sent = 0
    for uid in user_ids:
        c = current_checkin(uid)
        if not c:
            continue
        has_push = _has_push_route(db, uid)
        if not _stale_due(c, has_push):
            continue
        city = c["city"] or c["airport_code"]
        if has_push and _send_push(uid, "BtwnFlghts",
                       "Still in %s? You've been checked in there for over two "
                       "weeks - tap to confirm you're still there or update "
                       "your check-in." % city, "/"):
            db.execute("UPDATE checkins SET stale_notified_at = CURRENT_TIMESTAMP "
                       "WHERE id = ?", (c["id"],))
        else:
            u = db.execute("SELECT email, name FROM users WHERE id = ?",
                           (uid,)).fetchone()
            if not u:
                continue
            first = (u["name"] or "").split()[0] if u["name"] else "there"
            ok = send_email(
                u["email"], "Still in %s?" % city,
                "Hi %s,\n\nYou've been checked in in %s for over two weeks. "
                "Still there?\n\nIf you've moved on, update your check-in so "
                "friends see where you are now:\nhttps://btwnflghts.com/\n\n"
                "- BtwnFlghts\nLife Happens Between Flights." % (first, city))
            if not ok:
                continue
            db.execute("UPDATE checkins SET stale_emailed_at = CURRENT_TIMESTAMP "
                       "WHERE id = ?", (c["id"],))
        db.commit()
        sent += 1
    print("stale-checkin sweep: %d notified" % sent)
    return sent


@app.route("/push/native-subscribe", methods=["POST"])
@login_required
def push_native_subscribe():
    user = current_user()
    try:
        data = request.get_json(force=True) or {}
    except Exception:
        return jsonify({"error": "bad json"}), 400
    platform = (data.get("platform") or "").strip().lower()
    token = (data.get("token") or "").strip()
    if platform not in ("android", "ios") or not (10 <= len(token) <= 4096):
        return jsonify({"error": "bad token"}), 400
    db = get_db()
    # Single atomic upsert: the old DELETE-then-INSERT raced when the app
    # fired two subscribes for the same token in the same second (page-load
    # auto-register + profile Enable) — both DELETEs landed, then the second
    # INSERT hit the UNIQUE constraint on token and returned a 500.
    db.execute("INSERT INTO native_push_tokens (user_id, platform, token) VALUES (?,?,?) "
               "ON CONFLICT(token) DO UPDATE SET user_id=excluded.user_id, "
               "platform=excluded.platform",
               (user["id"], platform, token))
    db.commit()
    return jsonify({"ok": True})


@app.route("/push/native-unsubscribe", methods=["POST"])
@login_required
def push_native_unsubscribe():
    user = current_user()
    try:
        data = request.get_json(force=True) or {}
    except Exception:
        data = {}
    token = (data.get("token") or "").strip()
    db = get_db()
    if token:
        db.execute("DELETE FROM native_push_tokens WHERE user_id=? AND token=?", (user["id"], token))
    else:
        db.execute("DELETE FROM native_push_tokens WHERE user_id=?", (user["id"],))
    db.commit()
    return jsonify({"ok": True})


@app.route("/push/vapid-public-key")
@login_required
def push_vapid_key():
    _priv, pub = _get_vapid_keys()
    if not pub:
        return jsonify({"error": "unavailable"}), 503
    return jsonify({"public_key": pub})


@app.route("/push/subscribe", methods=["POST"])
@login_required
def push_subscribe():
    user = current_user()
    try:
        data = request.get_json(force=True) or {}
    except Exception:
        return jsonify({"error": "bad json"}), 400
    endpoint = (data.get("endpoint") or "").strip()
    keys = data.get("keys") or {}
    p256dh = (keys.get("p256dh") or "").strip()
    auth = (keys.get("auth") or "").strip()
    if not endpoint.startswith("https://") or not p256dh or not auth:
        return jsonify({"error": "bad subscription"}), 400
    db = get_db()
    db.execute("DELETE FROM push_subscriptions WHERE endpoint=?", (endpoint,))
    db.execute("INSERT INTO push_subscriptions (user_id, endpoint, p256dh, auth) VALUES (?,?,?,?)",
               (user["id"], endpoint, p256dh, auth))
    db.commit()
    return jsonify({"ok": True})


@app.route("/push/unsubscribe", methods=["POST"])
@login_required
def push_unsubscribe():
    user = current_user()
    try:
        data = request.get_json(force=True) or {}
    except Exception:
        data = {}
    endpoint = (data.get("endpoint") or "").strip()
    db = get_db()
    if endpoint:
        db.execute("DELETE FROM push_subscriptions WHERE user_id=? AND endpoint=?", (user["id"], endpoint))
    else:
        db.execute("DELETE FROM push_subscriptions WHERE user_id=?", (user["id"],))
    db.commit()
    return jsonify({"ok": True})


def _notify_message(sender, to_id, body, thread_url=None):
    """Notify the recipient about a new message: push when they have a
    push route, otherwise email (silent no-op if email is off)."""
    db = get_db()
    to_user = db.execute("SELECT email, name FROM users WHERE id=?", (to_id,)).fetchone()
    if not to_user:
        return
    # The push itself carries no content: the message is only visible after login.
    if _send_push(to_id, "BtwnFlghts", "You have a new message. Log in to read it.",
               f"/messages/{sender['id']}"):
        return
    if thread_url is None:
        thread_url = request.host_url.rstrip("/") + url_for("conversation", user_id=sender["id"])
    send_email(to_user["email"],
               f"New message from {sender['name']} on BtwnFlghts",
               f"Hi {to_user['name']},\n\n{sender['name']} sent you a message "
               f"on BtwnFlghts:\n\n\"{body[:500]}\"\n\n"
               f"Log in at {thread_url} to reply.\n\n"
               f"Tip: turn on push notifications in the app (My Profile > Push "
               f"notifications) to get new messages instantly - and stop these "
               f"emails.\n")


def _notify_message_bg(sender, to_id, body, thread_url):
    """Run _notify_message off the request path (the SMTP send + push can
    take seconds; an AJAX send must not wait on them). Own app context,
    because the worker thread has no request/app context of its own."""
    def _run():
        with app.app_context():
            try:
                _notify_message(sender, to_id, body, thread_url=thread_url)
            except Exception:
                pass
    threading.Thread(target=_run, daemon=True).start()


def _notify_group_message(sender, group, body, thread_url):
    """Notify every other member of a group about a new message: push
    when they have a push route, otherwise the message email — the same
    rule as _notify_message, fanned out. The sender is never notified,
    and the push itself carries no content."""
    db = get_db()
    rows = db.execute(
        "SELECT u.id, u.name, u.email FROM group_members gm "
        "JOIN users u ON u.id = gm.user_id "
        "WHERE gm.group_id = ? AND gm.user_id != ?",
        (group["id"], sender["id"])).fetchall()
    path = f"/messages/group/{group['id']}"
    for to_user in rows:
        if _send_push(to_user["id"], "BtwnFlghts",
                   "You have a new message. Log in to read it.", path):
            continue
        title = _group_title(db, group, to_user["id"])
        send_email(to_user["email"],
                   f"New message from {sender['name']} in {title} on BtwnFlghts",
                   f"Hi {to_user['name']},\n\n{sender['name']} sent a message in "
                   f"the group \u201c{title}\u201d on BtwnFlghts:\n\n\"{body[:500]}\"\n\n"
                   f"Log in at {thread_url} to reply.\n\n"
                   f"Tip: turn on push notifications in the app (My Profile > Push "
                   f"notifications) to get new messages instantly - and stop these "
                   f"emails.\n")


def _notify_group_message_bg(sender, group, body, thread_url):
    """_notify_group_message off the request path (see _notify_message_bg)."""
    def _run():
        with app.app_context():
            try:
                _notify_group_message(sender, group, body, thread_url)
            except Exception:
                pass
    threading.Thread(target=_run, daemon=True).start()


def _notify_group_added(creator, group, added_ids, thread_url):
    """Tell each person the creator just added them to a group: push
    when they have a push route, otherwise the standard email — the
    same rule as _notify_group_message, minus a message body."""
    if not added_ids:
        return
    db = get_db()
    path = f"/messages/group/{group['id']}"
    for uid in added_ids:
        to_user = db.execute("SELECT id, name, email FROM users WHERE id = ?",
                             (uid,)).fetchone()
        if not to_user:
            continue
        if _send_push(to_user["id"], "BtwnFlghts",
                   "You've been added to a group on BtwnFlghts.", path):
            continue
        title = _group_title(db, group, to_user["id"])
        send_email(to_user["email"],
                   f"{creator['name']} added you to {title} on BtwnFlghts",
                   f"Hi {to_user['name']},\n\n{creator['name']} added you to "
                   f"the group \u201c{title}\u201d on BtwnFlghts.\n\n"
                   f"Log in at {thread_url} to see the conversation and say hello.\n\n"
                   f"Tip: turn on push notifications in the app (My Profile > Push "
                   f"notifications) to get new messages instantly - and stop these "
                   f"emails.\n")


def _notify_group_added_bg(creator, group, added_ids, thread_url):
    """_notify_group_added off the request path (see _notify_message_bg)."""
    def _run():
        with app.app_context():
            try:
                _notify_group_added(creator, group, added_ids, thread_url)
            except Exception:
                pass
    threading.Thread(target=_run, daemon=True).start()


@app.route("/messages", methods=["GET", "POST"])
@login_required
def messages():
    """Inbox: one row per conversation, plus every registered pilot to message."""
    user = current_user()
    db = get_db()
    if request.method == "POST":
        to_id = request.form.get("to_id", type=int)
        body = (request.form.get("body") or "").strip()
        error = None
        if not to_id or to_id == user["id"]:
            error = "Pick someone to message."
        elif not body:
            error = "Write something first."
        elif not db.execute("SELECT id FROM users WHERE id = ?", (to_id,)).fetchone():
            error = "That pilot no longer exists."
        elif blocked_either_way(user["id"], to_id):
            error = "Messaging isn't available with this member."
        elif _contains_objectionable(body):
            error = "That language isn't allowed on BtwnFlghts — please remove it and try again."
        if error:
            return page("Messages", user, _messages_html(user, db), error=error)
        db.execute("INSERT INTO messages (sender_id, recipient_id, body) VALUES (?,?,?)",
                   (user["id"], to_id, body[:2000]))
        db.commit()
        _notify_message(user, to_id, body)
        return redirect(url_for("conversation", user_id=to_id))
    return page("Messages", user, _messages_html(user, db))


_MC_SVG_SEARCH = ('<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M15.5 14h-.79l-.28-.27a6.5 6.5 0 1 0-.7.7l.27.28v.79l5 4.99L20.49 19l-4.99-5zm-6 0A4.5 4.5 0 1 1 14 9.5 4.5 4.5 0 0 1 9.5 14z"/></svg>')
_MC_SVG_PENCIL = ('<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 17.25V21h3.75L17.8 9.94l-3.75-3.75L3 17.25zM20.7 7.04a1 1 0 0 0 0-1.41l-2.34-2.34a1 1 0 0 0-1.41 0l-1.83 1.83 3.75 3.75 1.83-1.83z"/></svg>')
_MC_SVG_CHEV = ('<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M15.41 7.41L14 6l-6 6 6 6 1.41-1.41L10.83 12z"/></svg>')
_MC_SVG_PLANE = ('<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M2.01 21L23 12 2.01 3 2 10l15 2-15 2z"/></svg>')
_MC_SVG_PEOPLE = ('<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M16 11c1.66 0 2.99-1.34 2.99-3S17.66 5 16 5c-1.66 0-3 1.34-3 3s1.34 3 3 3zm-8 0c1.66 0 2.99-1.34 2.99-3S9.66 5 8 5 5 6.34 5 8s1.34 3 3 3zm0 2c-2.33 0-7 1.17-7 3.5V19h14v-2.5c0-2.33-4.67-3.5-7-3.5zm8 0c-.29 0-.62.02-.97.05 1.16.84 1.97 1.97 1.97 3.45V19h6v-2.5c0-2.33-4.67-3.5-7-3.5z"/></svg>')

MC_INBOX_JS = """
<script>(function(){
var input=document.getElementById("mc_conv_search");if(!input)return;
var rows=document.querySelectorAll("#mc_list .mc-conv"),meta=document.getElementById("mc_conv_meta"),
nomatch=document.getElementById("mc_nomatch"),clear=document.getElementById("mc_conv_clear");
function filter(){
var q=input.value.trim().toLowerCase(),n=0;
rows.forEach(function(r){
var hit=q&&r.getAttribute("data-name").indexOf(q)===0;
r.style.display=(!q||hit)?"":"none";
if(hit)n++;});
if(clear)clear.style.display=q?"":"none";
if(nomatch)nomatch.style.display=(q&&n===0)?"":"none";
if(!q){meta.textContent="";return;}
var Q=input.value.trim().toUpperCase();
if(n===0){meta.innerHTML='No conversations start with <b>\u201c'+Q+'\u201d</b>';}
else{meta.innerHTML=n+(n===1?' conversation starts with <b>\u201c':' conversations start with <b>\u201c')+Q+'\u201d</b>';}
}
input.addEventListener("input",filter);
if(clear)clear.addEventListener("click",function(){input.value="";filter();input.focus();});
filter();
})();</script>"""

MC_CHAT_MENU_HTML = """
<div class="mc-menu" id="mc_menu" hidden>
<button type="button" class="mc-menu-item mc-menu-danger" id="mc_menu_delete">🗑 Delete chat</button>
</div>
<div class="mc-dialog-back" id="mc_dlg_back" hidden>
<div class="mc-dialog" role="dialog" aria-modal="true" aria-labelledby="mc_dlg_title">
<div class="mc-dialog-title" id="mc_dlg_title"></div>
<p class="mc-dialog-body" id="mc_dlg_body"></p>
<p class="mc-dialog-body" id="mc_dlg_extra" style="display:none"></p>
<form method="post" id="mc_dlg_form">
<div class="mc-dialog-btns">
<button type="button" class="mc-dialog-cancel" id="mc_dlg_cancel">Cancel</button>
<button type="submit" class="mc-dialog-delete">Delete</button>
</div>
</form>
</div>
</div>
"""

MC_CHAT_MENU_JS = """
<script>(function(){
var menu=document.getElementById("mc_menu"),
delB=document.getElementById("mc_menu_delete"),
back=document.getElementById("mc_dlg_back"),form=document.getElementById("mc_dlg_form"),
title=document.getElementById("mc_dlg_title"),body=document.getElementById("mc_dlg_body"),
extra=document.getElementById("mc_dlg_extra"),cancel=document.getElementById("mc_dlg_cancel");
if(!menu||!back)return;
var cur=null,curBtn=null;
function closeMenu(){menu.hidden=true;if(curBtn)curBtn.classList.remove("open");curBtn=null;}
function closeDlg(){back.hidden=true;}
document.querySelectorAll(".mc-kebab").forEach(function(btn){
function open(e){
e.preventDefault();e.stopPropagation();
if(curBtn===btn&&!menu.hidden){closeMenu();return;}
closeMenu();
cur={kind:btn.getAttribute("data-kind"),url:btn.getAttribute("data-url"),
name:btn.getAttribute("data-title")||"",creator:btn.getAttribute("data-creator")==="1"};
curBtn=btn;btn.classList.add("open");
menu.hidden=false;
var r=btn.getBoundingClientRect();
menu.style.top=Math.max(8,Math.min(r.bottom+6,window.innerHeight-menu.offsetHeight-10))+"px";
menu.style.right=Math.max(8,window.innerWidth-r.right)+"px";
}
btn.addEventListener("click",open);
btn.addEventListener("keydown",function(e){if(e.key==="Enter"||e.key===" "){open(e);}});
});
delB.addEventListener("click",function(){
if(!cur)return;
closeMenu();
if(cur.kind==="group"){
title.textContent="Delete \\u201C"+cur.name+"\\u201D?";
body.textContent="You\\u2019ll leave this group and it will be removed from your list. The other members keep the group and its messages.";
if(cur.creator){extra.textContent="You\\u2019re the creator \\u2014 the group will continue for the other members without you.";extra.style.display="";}
else{extra.style.display="none";}
form.setAttribute("action",cur.url+"/leave");
}else{
title.textContent="Delete this chat?";
body.textContent="The conversation will be removed from your list. The other person keeps their copy.";
extra.style.display="none";
form.setAttribute("action",cur.url+"/delete");
}
back.hidden=false;
});
cancel.addEventListener("click",closeDlg);
back.addEventListener("click",function(e){if(e.target===back)closeDlg();});
document.addEventListener("click",function(e){if(!menu.hidden&&!menu.contains(e.target))closeMenu();});
document.addEventListener("keydown",function(e){if(e.key==="Escape"){closeMenu();closeDlg();}});
window.addEventListener("resize",closeMenu);
var lst=document.getElementById("mc_list");
if(lst)lst.addEventListener("scroll",closeMenu,{passive:true});
})();</script>"""

MC_THREAD_JS = """
<script>(function(){
var m=document.getElementById("mc_msgs");
function mcBottom(){if(m)m.scrollTop=m.scrollHeight;}
mcBottom();
if(window.requestAnimationFrame)requestAnimationFrame(function(){mcBottom();});
window.addEventListener("load",mcBottom);
if(document.fonts&&document.fonts.ready)document.fonts.ready.then(mcBottom);
setTimeout(mcBottom,350);
var ta=document.getElementById("mc_input"),send=document.getElementById("mc_send"),count=document.getElementById("mc_count"),form=document.getElementById("mc_form");
if(!ta||!m)return;
var otherId=m.getAttribute("data-other");
var lastId=parseInt(m.getAttribute("data-last-id")||"0",10)||0;
var tmpSeq=0;
function upd(){
ta.style.height="auto";ta.style.height=Math.min(ta.scrollHeight,120)+"px";
var n=ta.value.length;
send.disabled=!ta.value.trim()||n>2000;
if(n>1600){count.textContent=n.toLocaleString()+" / 2,000";}else{count.textContent="";}
count.classList.toggle("warn",n>1850&&n<=2000);
count.classList.toggle("over",n>2000);
}
ta.addEventListener("input",upd);
function clockNow(){var d=new Date(),h=d.getHours(),ap=h>=12?"PM":"AM";h=h%12||12;var mi=d.getMinutes();return h+":"+(mi<10?"0":"")+mi+" "+ap;}
function nearBottom(){return m.scrollHeight-m.scrollTop-m.clientHeight<90;}
function daySep(label){
var days=m.querySelectorAll(".mc-day span"),last=days.length?days[days.length-1].textContent:null;
if(last!==label){var dv=document.createElement("div");dv.className="mc-day";var sp=document.createElement("span");sp.textContent=label;dv.appendChild(sp);m.appendChild(dv);}
}
function stripReceipt(){
var metas=m.querySelectorAll(".mc-meta.mine"),lm=metas.length?metas[metas.length-1]:null;
if(lm){var r=lm.querySelector(".mc-read,.mc-sent,.mc-sending,.mc-failed");if(r)r.remove();}
}
function metaFor(mid){return m.querySelector('.mc-meta[data-mid="'+mid+'"]');}
function setState(row,state,clock){
var mt=metaFor(row.getAttribute("data-mid"));if(!mt)return;
var old=mt.querySelector(".mc-read,.mc-sent,.mc-sending,.mc-failed");if(old)old.remove();
row.classList.toggle("failed",state==="failed");
if(clock){var ck=mt.querySelector(".mc-clock");if(ck)ck.textContent=clock;}
if(state==="none")return;
var s=document.createElement("span");
if(state==="sending"){s.className="mc-sending";s.textContent="Sending\\u2026";}
else if(state==="sent"){s.className="mc-sent";s.textContent="Sent";}
else if(state==="read"){s.className="mc-read";s.textContent="\\u2713\\u2713 Read";}
else if(state==="failed"){s.className="mc-failed";s.textContent="Failed \\u00b7 Tap to retry";}
mt.appendChild(s);
}
function makeRow(mid,mine,body,ava,voice){
var row=document.createElement("div");
row.className="mc-row"+(mine?" mine":"")+" tail";
row.setAttribute("data-mid",mid);
if(!mine){var tv=document.createElement("span");tv.className="mc-tava";tv.innerHTML=ava||"";row.appendChild(tv);}
var bub;
if(voice&&window.mcVoiceBubble){bub=window.mcVoiceBubble(mine,voice);}
else{bub=document.createElement("div");bub.className="mc-bubble "+(mine?"mine":"theirs");bub.textContent=body;}
row.appendChild(bub);
return row;
}
function makeMeta(mid,mine,clock){
var mt=document.createElement("div");
mt.className="mc-meta"+(mine?" mine":" theirs");
mt.setAttribute("data-mid",mid);
var ck=document.createElement("span");ck.className="mc-clock";ck.textContent=clock;mt.appendChild(ck);
return mt;
}
function confirmRow(row,id,clock){
var old=row.getAttribute("data-mid");
row.setAttribute("data-mid",id);
var mt=metaFor(old);if(mt)mt.setAttribute("data-mid",id);
if(id>lastId)lastId=id;
setState(row,"sent",clock);
}
function postMessage(row,text){
var fd=new FormData();fd.append("body",text);
fetch(window.location.pathname,{method:"POST",headers:{"X-PCC-Ajax":"1"},body:fd})
.then(function(r){return r.json().then(function(d){return {ok:r.ok&&!!d.ok,d:d};});})
.then(function(res){if(!res.ok)throw new Error("send failed");confirmRow(row,res.d.id,res.d.clock);})
.catch(function(){if(row.getAttribute("data-mid").indexOf("tmp")===0)setState(row,"failed");});
}
function doSend(){
var text=ta.value.trim();
if(!text||ta.value.length>2000)return;
if(window.pccSendBlip)window.pccSendBlip();
var greet=m.querySelector(".mc-greet");if(greet)greet.remove();
daySep("Today");
stripReceipt();
tmpSeq+=1;var tmp="tmp"+tmpSeq;
var row=makeRow(tmp,true,text);
var mt=makeMeta(tmp,true,clockNow());
m.appendChild(row);m.appendChild(mt);
setState(row,"sending");
mcBottom();
ta.value="";upd();ta.focus();
postMessage(row,text);
}
if(form){form.addEventListener("submit",function(e){e.preventDefault();doSend();});}
ta.addEventListener("keydown",function(e){if(e.key==="Enter"&&!e.shiftKey){e.preventDefault();if(!send.disabled){if(form&&form.requestSubmit){form.requestSubmit();}else{doSend();}}}});
function appendFromServer(msg){
var greet=m.querySelector(".mc-greet");if(greet)greet.remove();
daySep(msg.day);
var rows=m.querySelectorAll(".mc-row"),lastRow=rows.length?rows[rows.length-1]:null;
var sameRun=!!lastRow&&lastRow.classList.contains("mine")===msg.mine;
if(sameRun){
var meta=metaFor(lastRow.getAttribute("data-mid"));
lastRow.classList.remove("tail");
if(!msg.mine){var av=lastRow.querySelector(".mc-tava");if(av){var gh=document.createElement("span");gh.className="mc-ghost";av.parentNode.replaceChild(gh,av);}}
var row=makeRow(msg.id,msg.mine,msg.body,msg.ava,msg.voice);
if(meta){meta.setAttribute("data-mid",msg.id);m.insertBefore(row,meta);}
else{m.appendChild(row);m.appendChild(makeMeta(msg.id,msg.mine,msg.clock));}
if(msg.mine)setState(row,msg.read?"read":"sent",msg.clock);
else{var ck=meta?meta.querySelector(".mc-clock"):null;if(ck)ck.textContent=msg.clock;}
return;
}
if(msg.mine)stripReceipt();
var row2=makeRow(msg.id,msg.mine,msg.body,msg.ava,msg.voice);
m.appendChild(row2);m.appendChild(makeMeta(msg.id,msg.mine,msg.clock));
if(msg.mine)setState(row2,msg.read?"read":"sent",msg.clock);
}
function merge(d){
if(!d)return;
var wasBottom=nearBottom(),changed=false;
(d.messages||[]).forEach(function(msg){
if(m.querySelector('.mc-row[data-mid="'+msg.id+'"]')){if(msg.id>lastId)lastId=msg.id;return;}
if(msg.mine){
var trows=m.querySelectorAll('.mc-row.mine[data-mid^="tmp"]'),adopted=false;
if(msg.voice){for(var i=0;i<trows.length;i++){if(trows[i].querySelector(".mc-voice")){confirmRow(trows[i],msg.id,msg.clock);adopted=true;break;}}}
if(!adopted)for(var i=0;i<trows.length;i++){var b=trows[i].querySelector(".mc-bubble");if(b&&!b.classList.contains("mc-voice")&&b.textContent===msg.body){confirmRow(trows[i],msg.id,msg.clock);adopted=true;break;}}
if(adopted){changed=true;return;}
}
appendFromServer(msg);changed=true;
if(msg.id>lastId)lastId=msg.id;
});
if(d.own_last_read){
var metas=m.querySelectorAll(".mc-meta.mine"),lm=metas.length?metas[metas.length-1]:null;
if(lm&&lm.getAttribute("data-mid").indexOf("tmp")!==0){var row=m.querySelector('.mc-row[data-mid="'+lm.getAttribute("data-mid")+'"]');if(row)setState(row,"read");}
}
if(changed&&wasBottom)mcBottom();
}
function pollOnce(cb){
fetch("/api/messages/"+otherId+"/updates?after="+lastId)
.then(function(r){return r.json();})
.then(function(d){merge(d);if(cb)cb();})
.catch(function(){if(cb)cb();});
}
setInterval(function(){if(document.visibilityState==="visible")pollOnce();},4000);
document.addEventListener("visibilitychange",function(){if(document.visibilityState==="visible")pollOnce();});
m.addEventListener("click",function(e){
var f=e.target&&e.target.closest?e.target.closest(".mc-failed"):null;
if(!f)return;
var mt=f.closest(".mc-meta");if(!mt)return;
var row=m.querySelector('.mc-row[data-mid="'+mt.getAttribute("data-mid")+'"]');
if(!row)return;
if(row.querySelector(".mc-voice"))return;
var text=row.querySelector(".mc-bubble").textContent;
setState(row,"sending");
pollOnce(function(){if(row.getAttribute("data-mid").indexOf("tmp")===0)postMessage(row,text);});
});
/* The page itself never scrolls on this screen — only this list does.
   When the on-screen keyboard opens or closes, the list region resizes;
   if the user was at the newest message, stay pinned to it so the
   composer and the latest bubble stay in view. If they are scrolled up
   reading history, leave their position alone. */
var stick=true;
m.addEventListener("scroll",function(){stick=nearBottom();},{passive:true});
if(window.visualViewport){window.visualViewport.addEventListener("resize",function(){if(stick)mcBottom();});}
ta.addEventListener("focus",function(){if(stick)setTimeout(mcBottom,300);});
upd();
})();</script>"""


def _msg_dt(ts):
    """Parse a message created_at (SQLite text or Postgres datetime) for
    display, converted to the device timezone (see _to_device_dt)."""
    return _to_device_dt(ts)


def _msg_clock(dt):
    return dt.strftime("%I:%M %p").lstrip("0") if dt else ""


def _msg_day_label(dt):
    if not dt:
        return ""
    today = _device_today()
    d = dt.date()
    if d == today:
        return "Today"
    if d == today - timedelta(days=1):
        return "Yesterday"
    if d.year == today.year:
        return dt.strftime("%a, %b ") + str(d.day)
    return dt.strftime("%a, %b ") + str(d.day) + dt.strftime(", %Y")


def _msg_list_time(dt):
    if not dt:
        return ""
    today = _device_today()
    d = dt.date()
    if d == today:
        return _msg_clock(dt)
    if d == today - timedelta(days=1):
        return "Yesterday"
    if d.year == today.year:
        return dt.strftime("%b ") + str(d.day)
    return dt.strftime("%b ") + str(d.day) + dt.strftime(", %Y")


VOICE_MESSAGE_BODY = "🎤 Voice message"
_VOICE_MAX_BYTES = 5 * 1024 * 1024
_VOICE_MAX_SECONDS = 120.0
_VOICE_MIMES = {"audio/webm", "audio/ogg", "audio/mp4", "audio/mpeg",
                "audio/wav", "audio/x-wav", "audio/aac", "audio/x-m4a",
                "audio/3gpp"}


def _fmt_dur(seconds):
    """Voice-note length as m:ss for the bubble."""
    try:
        s = int(round(float(seconds or 0)))
    except (TypeError, ValueError):
        s = 0
    return f"{s // 60}:{s % 60:02d}"


def _voice_bubble_html(thread, r, bcls):
    """Playable voice-note bubble: round play button, waveform bars and
    the duration — the approved rendition. The bars start as a pattern
    seeded by the message id; the thread JS swaps in the audio's real
    peaks the first time the note is played and fills them in as
    playback progresses. The audio itself is served by message_audio()
    to thread participants only."""
    src = url_for("message_audio", thread=thread, message_id=r["id"])
    seed = int(r["id"]) * 31
    bars = "".join(
        f'<i style="height:{28 + ((seed + i * 37) % 68)}%"></i>' for i in range(24))
    return (f'<div class="mc-bubble {bcls} mc-voice" data-src="{esc(src)}">'
            f'<button type="button" class="mc-vplay" aria-label="Play voice message">▶</button>'
            f'<span class="mc-vwave">{bars}</span>'
            f'<span class="mc-vdur">{_fmt_dur(r["duration"])}</span></div>')


def _voice_upload():
    """Validate a posted voice blob: (raw_bytes, mime, duration) or
    None. Size-capped server-side; the mime is whatever the browser's
    MediaRecorder produced (webm/ogg on Chrome/Android, mp4 on
    Safari/iOS), restricted to audio types browsers actually record."""
    f = request.files.get("audio")
    if f is None:
        return None
    raw = f.read()
    if not raw or len(raw) > _VOICE_MAX_BYTES:
        return None
    mime = ((f.mimetype or request.form.get("mime") or "")
            .split(";")[0].strip().lower())
    if mime not in _VOICE_MIMES:
        return None
    try:
        duration = float(request.form.get("duration") or 0)
    except (TypeError, ValueError):
        duration = 0.0
    duration = min(max(duration, 0.0), _VOICE_MAX_SECONDS + 10.0)
    if duration <= 0:
        return None
    return raw, mime, duration


def _msg_loc(user_id, other_id):
    """(same_area, other_checkin) from real current check-ins."""
    mine = current_checkin(user_id)
    theirs = current_checkin(other_id)
    same = bool(mine and theirs and area_matches(theirs, mine["airport_code"], mine["city"]))
    return same, theirs


def _loc_segments(same, theirs, meta_parts):
    """Green same-area (or muted elsewhere) location segment + meta parts."""
    segs = []
    if theirs:
        loc = esc(theirs["airport_code"]) + " · " + esc(theirs["city"])
        if same:
            segs.append('<span class="mc-loc">● Same area · ' + loc + "</span>")
        else:
            segs.append('<span class="mc-loc-away">' + loc + "</span>")
    segs += [esc(p) for p in meta_parts if p]
    return " · ".join(segs)


def _inbox_pane_html(user, db, active_id=None, summaries=None, active_group_id=None):
    """Left pane of the Messages shell: title + total unread, search, rows."""
    if summaries is None:
        summaries = _conversation_summaries(user["id"])
    groups = _group_summaries(user["id"])
    total_unread = (sum(s["unread"] for s in summaries)
                    + sum(g["unread"] for g in groups))
    people = {u["id"]: u for u in db.execute(
        "SELECT id, name, airline, base, aircraft FROM users").fetchall()}
    cmap = _current_checkins_map([user["id"]] + [s["other_id"] for s in summaries])
    mine_c = cmap.get(user["id"])
    entries = []
    for s in summaries:
        oid = s["other_id"]
        o = people.get(oid)
        name = (o["name"] if o else s["latest"]["other_name"]) or ""
        latest = s["latest"]
        dt = _msg_dt(latest["created_at"])
        snip = latest["body"] or ""
        if latest["sender_id"] == user["id"]:
            snip = "You: " + snip
        unread = s["unread"]
        ucls = " unread" if unread else ""
        badge = f'<span class="mc-badge">{unread}</span>' if unread else ""
        acls = " active" if active_id == oid else ""
        theirs = cmap.get(oid)
        same = bool(mine_c and theirs and
                    area_matches(theirs, mine_c["airport_code"], mine_c["city"]))
        dot = '<span class="mc-dot"></span>' if theirs else ""
        meta = _loc_segments(same, theirs, [o["airline"], o["base"], o["aircraft"]] if o else [])
        kebab = (f'<span class="mc-kebab" role="button" tabindex="0" '
                 f'aria-label="Chat options" data-kind="dm" data-target="{oid}" '
                 f'data-url="{url_for("conversation", user_id=oid)}" '
                 f'data-title="{esc(name)}" data-creator="0">⋯</span>')
        entries.append(((latest["created_at"], latest["id"]), (
            f'<a class="mc-conv{acls}" href="{url_for("conversation", user_id=oid)}" '
            f'data-name="{esc(name.lower())}">'
            f'<span class="mc-ava">{_avatar_html(oid, 50)}{dot}</span>'
            f'<span class="mc-main"><span class="mc-top"><span class="mc-name">{esc(name)}</span>'
            f'<span class="mc-time{ucls}">{esc(_msg_list_time(dt))}</span></span>'
            f'<span class="mc-sub">{meta}</span>'
            f'<span class="mc-sniprow"><span class="mc-snip{ucls}">{esc(snip)}</span>{badge}</span>'
            f'</span>{kebab}</a>')))
    for gs in groups:
        glatest = gs["latest"]
        if glatest:
            gdt = _msg_dt(glatest["created_at"])
            gtstr = _msg_list_time(gdt)
            if glatest["sender_id"] == user["id"]:
                gsnip = "You: " + (glatest["body"] or "")
            else:
                gsnip = f"{(glatest['sender_name'] or '').split()[0]}: {glatest['body'] or ''}"
            gkey = (glatest["created_at"], glatest["id"])
        else:
            gtstr = ""
            gsnip = "No messages yet"
            gkey = (gs["group"]["created_at"], 0)
        gunread = gs["unread"]
        gucls = " unread" if gunread else ""
        gbadge = f'<span class="mc-badge">{gunread}</span>' if gunread else ""
        gacls = " active" if active_group_id == gs["group_id"] else ""
        gmeta = f"👥 Group · {gs['member_count']} people"
        gkebab = (f'<span class="mc-kebab" role="button" tabindex="0" '
                  f'aria-label="Chat options" data-kind="group" data-target="{gs["group_id"]}" '
                  f'data-url="{url_for("group_conversation", group_id=gs["group_id"])}" '
                  f'data-title="{esc(gs["title"])}" '
                  f'data-creator="{1 if gs["group"]["creator_id"] == user["id"] else 0}">⋯</span>')
        entries.append((gkey, (
            f'<a class="mc-conv{gacls}" href="{url_for("group_conversation", group_id=gs["group_id"])}" '
            f'data-name="{esc(gs["title"].lower())}">'
            f'<span class="mc-ava"><span class="mc-ava-ph" style="width:50px;height:50px;font-size:22px">👥</span></span>'
            f'<span class="mc-main"><span class="mc-top"><span class="mc-name">{esc(gs["title"])}</span>'
            f'<span class="mc-time{gucls}">{esc(gtstr)}</span></span>'
            f'<span class="mc-sub">{esc(gmeta)}</span>'
            f'<span class="mc-sniprow"><span class="mc-snip{gucls}">{esc(gsnip)}</span>{gbadge}</span>'
            f'</span>{gkebab}</a>')))
    entries.sort(key=lambda e: e[0], reverse=True)
    items = "".join(h for _, h in entries)
    pill = f'<span class="mc-pill">{total_unread}</span>' if total_unread else ""
    new_group = (f'<a class="mc-new" href="{url_for("group_new")}">{_MC_SVG_PEOPLE}New group</a>'
                 if _can_create_groups(user) else "")
    head = (f'<div class="mc-inbox-head"><div class="mc-title-row"><h2>Messages {pill}</h2>'
            f'<span style="display:flex;gap:8px">'
            f'{new_group}'
            f'<a class="mc-new" href="{url_for("messages")}#message-new">{_MC_SVG_PENCIL}New</a></span></div>'
            f'<div class="mc-search">{_MC_SVG_SEARCH}'
            f'<input id="mc_conv_search" placeholder="Search connections" '
            f'aria-label="Search conversations by first letter" autocomplete="off">'
            f'<button type="button" class="mc-clear" id="mc_conv_clear" aria-label="Clear search" style="display:none">✕</button></div>'
            f'<p class="mc-search-meta" id="mc_conv_meta"></p></div>')
    if entries:
        lst = (f'<div class="mc-list" id="mc_list">{items}'
               f'<div class="mc-nomatch" id="mc_nomatch" style="display:none">'
               f'<p class="mc-nomatch-t">No matches</p><p class="muted">Nothing here starts with that yet. '
               f'Clear the search to see all your conversations.</p></div></div>')
    else:
        lst = '<div class="mc-list"><p class="muted" style="padding:12px 10px">No messages yet.</p></div>'
    return (f'<div class="mc-inbox">{head}{lst}</div>{MC_INBOX_JS}'
            f'{MC_CHAT_MENU_HTML}{MC_CHAT_MENU_JS}')


def _messages_html(user, db):
    empty = ('<div class="mc-thread"><div class="mc-thread-head">'
             '<span class="mc-ava mc-ava-ph">✉️</span>'
             '<div class="mc-who"><div class="mc-tname">Messages</div>'
             '<div class="mc-sub">Pick a conversation</div></div></div>'
             '<div class="mc-empty"><h3>Pick a conversation</h3>'
             '<p class="muted">Choose someone on the left, or tap New to message one of your connections.</p></div></div>')
    summaries = _conversation_summaries(user["id"])
    shell = f'<div class="mc-shell">{_inbox_pane_html(user, db, summaries=summaries)}{empty}</div>'
    convos = {s["other_id"] for s in summaries}
    others = db.execute(
        "SELECT id, name, airline, base FROM users WHERE id != ? ORDER BY name", (user["id"],)).fetchall()
    fresh = [o for o in others if o["id"] not in convos
             and o["id"] not in (blocked_ids(user["id"]) | blocked_by_ids(user["id"]))]
    if fresh:
        new_items = ""
        for o in fresh:
            _ometa = " · ".join(x for x in ["Your connection", esc(o["airline"] or ""),
                                            esc(o["base"] or "")] if x)
            new_items += (
                f'<li class="person-row" data-search="{esc(((o["name"] or "").split() or [""])[0])}">'
                f'<span class="p-ava">{_avatar_html(o["id"], 46, lazy=True)}</span>'
                f'<div class="p-main"><div class="p-name">'
                f'<a href="{url_for("conversation", user_id=o["id"])}">{esc(o["name"])}</a></div>'
                f'<div class="p-meta">{_ometa}</div></div>'
                f'<a class="p-btn" href="{url_for("conversation", user_id=o["id"])}">Message</a></li>')
        new_card = (f'<div class="card mini" id="message-new"><h2>Message someone new</h2>'
                    f'<p class="muted">Anyone registered — no need to be friends first.</p>'
                    f'<div class="mini-search"><input id="pilot_search" placeholder="Type a connection\u2019s name\u2026" autocomplete="off"></div>'
                    f'<p class="muted" id="pilot_count"></p>'
                    f'<ul id="pilot_list" class="person-list">{new_items}</ul></div>'
                    f'<script>(function(){{var input=document.getElementById("pilot_search"),'
                    f'items=document.querySelectorAll("#pilot_list li"),'
                    f'count=document.getElementById("pilot_count");'
                    f'function filter(){{var q=input.value.trim().toLowerCase(),n=0;'
                    f'items.forEach(function(li){{var hit=q&&li.getAttribute("data-search").toLowerCase().indexOf(q)===0;'
                    f'li.style.display=hit?"":"none";if(hit)n++;}});'
                    f'count.textContent=q?(n+(n===1?" match":" matches")):"Type a name to find connections.";}}'
                    f'input.addEventListener("input",filter);filter();}})();</script>')
    else:
        new_card = ""
    return shell + new_card


def _thread_pane_html(user, db, other):
    """Right pane of the Messages shell: header, grouped bubbles, composer."""
    oid = other["id"]
    same, theirs = _msg_loc(user["id"], oid)
    orow = db.execute("SELECT airline, base, aircraft FROM users WHERE id = ?", (oid,)).fetchone()
    meta_parts = [orow["airline"], orow["base"], orow["aircraft"]] if orow else []
    meta = _loc_segments(same, theirs, meta_parts)
    dot = '<span class="mc-dot"></span>' if theirs else ""
    _bname = (other["name"] or "").replace("\\", "\\\\").replace("'", "\\'").replace("\n", " ").replace("\r", " ")
    head = (f'<div class="mc-thread-head">'
            f'<a class="mc-back" href="{url_for("messages")}" aria-label="Back to conversations">{_MC_SVG_CHEV}</a>'
            f'<span class="mc-ava">{_avatar_html(oid, 46)}{dot}</span>'
            f'<div class="mc-who"><div class="mc-tname">{esc(other["name"])}</div>'
            f'<div class="mc-sub">{meta}</div></div>'
            f'<form method="post" action="{url_for("block_user", user_id=oid)}" style="margin-left:auto">'
            f'<button type="submit" style="width:auto;padding:6px 12px;background:#F87171;color:#071B2E" '
            f'onclick="return confirm(\'Block {_bname}? You will no longer see their reviews or messages, and they will not be able to message you.\')">Block</button></form></div>')
    rows = db.execute(
        "SELECT * FROM messages WHERE (sender_id = ? AND recipient_id = ?) "
        "OR (sender_id = ? AND recipient_id = ?) ORDER BY created_at ASC, id ASC",
        (user["id"], oid, oid, user["id"])).fetchall()
    if not rows:
        first = (other["name"] or "").split()[0] if other["name"] else "there"
        gmeta = " · ".join(x for x in ["Your connection"] + list(meta_parts) if x)
        msgs = (f'<div class="mc-greet">{_avatar_html(oid, 64)}'
                f'<h3>Say hello to {esc(first)}</h3>'
                f'<p class="muted">{esc(gmeta)}. First messages here usually start with '
                f'where you’re both headed.</p></div>')
    else:
        # Group into days, then into consecutive-sender runs.
        runs = []  # (day_label, mine, [(row, dt), ...])
        for r in rows:
            dt = _msg_dt(r["created_at"])
            label = _msg_day_label(dt)
            mine = r["sender_id"] == user["id"]
            if runs and runs[-1][0] == label and runs[-1][1] == mine:
                runs[-1][2].append((r, dt))
            else:
                runs.append((label, mine, [(r, dt)]))
        # The read/sent receipt goes under the viewer's latest own run.
        target_idx = None
        for idx in range(len(runs) - 1, -1, -1):
            if runs[idx][1]:
                target_idx = idx
                break
        parts = []
        cur_day = None
        for run_idx, (label, mine, run_rows) in enumerate(runs):
            if label != cur_day:
                parts.append(f'<div class="mc-day"><span>{esc(label)}</span></div>')
                cur_day = label
            for i, (r, dt) in enumerate(run_rows):
                tail = i == len(run_rows) - 1
                ava = ""
                if not mine:
                    ava = (f'<span class="mc-tava">{_avatar_html(oid, 28)}</span>' if tail
                           else '<span class="mc-ghost"></span>')
                cls = " mine" if mine else ""
                tcls = " tail" if tail else ""
                bcls = "mine" if mine else "theirs"
                bubble = (_voice_bubble_html("dm", r, bcls) if r["is_voice"]
                          else f'<div class="mc-bubble {bcls}">{esc(r["body"])}</div>')
                parts.append(f'<div class="mc-row{cls}{tcls}" data-mid="{r["id"]}">{ava}'
                             f'{bubble}</div>')
            receipt = ""
            if run_idx == target_idx:
                receipt = (' <span class="mc-read">✓✓ Read</span>' if run_rows[-1][0]["is_read"]
                           else ' <span class="mc-sent">Sent</span>')
            mcls = " mine" if mine else " theirs"
            parts.append(f'<div class="mc-meta{mcls}" data-mid="{run_rows[-1][0]["id"]}">'
                         f'<span class="mc-clock">{esc(_msg_clock(run_rows[-1][1]))}</span>{receipt}</div>')
        msgs = "".join(parts)
    composer = (f'<form method="post" class="mc-composer" id="mc_form">'
                f'<div class="mc-verr" id="mc_verr" hidden></div>'
                f'<div class="mc-composer-inner" id="mc_composer_inner">'
                f'<textarea name="body" id="mc_input" rows="1" maxlength="2000" '
                f'placeholder="Message…" aria-label="Message"></textarea>'
                f'<button type="button" class="mc-mic" id="mc_mic" aria-label="Record a voice message">🎤</button>'
                f'<button type="submit" class="mc-send" id="mc_send" aria-label="Send" disabled>{_MC_SVG_PLANE}</button></div>'
                f'<div class="mc-recbar" id="mc_recbar" hidden>'
                f'<span class="mc-recdot" id="mc_recdot"></span>'
                f'<span class="mc-rectime" id="mc_rectime">0:00</span>'
                f'<span class="mc-recwave" id="mc_recwave">{"<i></i>" * 18}</span>'
                f'<button type="button" class="mc-recbtn mc-rec-cancel" id="mc_rec_cancel" aria-label="Discard recording">✕</button>'
                f'<button type="button" class="mc-recbtn mc-rec-send" id="mc_rec_send" aria-label="Send voice message">➤</button></div>'
                f'<div class="mc-composer-foot"><span>Enter to send · Shift + Enter for a new line</span>'
                f'<span class="mc-count" id="mc_count"></span></div></form>')
    last_id = rows[-1]["id"] if rows else 0
    return (f'<div class="mc-thread">{head}'
            f'<div class="mc-msgs" id="mc_msgs" data-other="{oid}" data-last-id="{last_id}">{msgs}</div>{composer}</div>{MC_THREAD_JS}{MC_VOICE_JS}')


@app.route("/messages/<int:user_id>", methods=["GET", "POST"])
@login_required
def conversation(user_id):
    """Thread with one pilot; viewing marks their messages read."""
    user = current_user()
    db = get_db()
    other = db.execute("SELECT id, name FROM users WHERE id = ?", (user_id,)).fetchone()
    if not other or other["id"] == user["id"]:
        return redirect(url_for("messages"))
    if blocked_either_way(user["id"], other["id"]):
        if request.headers.get("X-PCC-Ajax") == "1":
            return jsonify({"ok": False}), 400
        return redirect(url_for("messages"))
    if request.method == "POST":
        body = (request.form.get("body") or "").strip()
        if body and not _contains_objectionable(body):
            if USE_POSTGRES:
                cur = db.execute("INSERT INTO messages (sender_id, recipient_id, body) VALUES (?,?,?) RETURNING id",
                                 (user["id"], other["id"], body[:2000]))
                new_msg_id = cur.fetchone()["id"]
            else:
                cur = db.execute("INSERT INTO messages (sender_id, recipient_id, body) VALUES (?,?,?)",
                                 (user["id"], other["id"], body[:2000]))
                new_msg_id = cur.lastrowid
            db.commit()
            if request.headers.get("X-PCC-Ajax") == "1":
                # In-page send: answer as soon as the message is stored and
                # let the email/push fan-out run in the background, so the
                # composer never waits on SMTP or the push service.
                row = db.execute("SELECT created_at FROM messages WHERE id = ?",
                                 (new_msg_id,)).fetchone()
                dt = _msg_dt(row["created_at"]) if row else None
                _notify_message_bg({"id": user["id"], "name": user["name"]}, other["id"], body,
                                   request.host_url.rstrip("/") + url_for("conversation", user_id=user["id"]))
                return jsonify({"ok": True, "id": new_msg_id,
                                "clock": _msg_clock(dt), "day": _msg_day_label(dt)})
            _notify_message(user, other["id"], body)
        if request.headers.get("X-PCC-Ajax") == "1":
            return jsonify({"ok": False}), 400
        return redirect(url_for("conversation", user_id=other["id"]))
    db.execute("UPDATE messages SET is_read = 1 WHERE sender_id = ? AND recipient_id = ? AND is_read = 0",
               (other["id"], user["id"]))
    db.commit()
    shell = (f'<div class="mc-shell mc-showthread">'
             f'{_inbox_pane_html(user, db, active_id=other["id"])}'
             f'{_thread_pane_html(user, db, other)}</div>')
    return page("Messages", user, shell, chat=True)


@app.route("/api/messages/<int:user_id>/updates")
@login_required
def conversation_updates(user_id):
    """JSON feed for an open thread: messages after ?after=<id>, oldest
    first. Fetching it counts as viewing the thread, so the other side's
    messages are marked read — the same thing a page load does today."""
    user = current_user()
    db = get_db()
    other = db.execute("SELECT id, name FROM users WHERE id = ?", (user_id,)).fetchone()
    if not other or other["id"] == user["id"]:
        return jsonify({"messages": [], "own_last_read": False})
    if blocked_either_way(user["id"], other["id"]):
        return jsonify({"messages": [], "own_last_read": False})
    after = request.args.get("after", 0, type=int) or 0
    rows = db.execute(
        "SELECT * FROM messages WHERE id > ? AND ((sender_id = ? AND recipient_id = ?) "
        "OR (sender_id = ? AND recipient_id = ?)) ORDER BY id ASC",
        (after, user["id"], other["id"], other["id"], user["id"])).fetchall()
    db.execute("UPDATE messages SET is_read = 1 WHERE sender_id = ? AND recipient_id = ? AND is_read = 0",
               (other["id"], user["id"]))
    db.commit()
    out = []
    for r in rows:
        dt = _msg_dt(r["created_at"])
        item = {"id": r["id"], "mine": r["sender_id"] == user["id"], "body": r["body"],
                "clock": _msg_clock(dt), "day": _msg_day_label(dt),
                "read": bool(r["is_read"])}
        if r["is_voice"]:
            item["voice"] = {"duration": r["duration"] or 0,
                             "src": url_for("message_audio", thread="dm",
                                            message_id=r["id"])}
        if not item["mine"]:
            item["ava"] = _avatar_html(other["id"], 28)
        out.append(item)
    last_own = db.execute(
        "SELECT is_read FROM messages WHERE sender_id = ? AND recipient_id = ? "
        "ORDER BY id DESC LIMIT 1", (user["id"], other["id"])).fetchone()
    return jsonify({"messages": out,
                    "own_last_read": bool(last_own and last_own["is_read"])})


@app.route("/messages/<int:user_id>/voice", methods=["POST"])
@login_required
def conversation_voice(user_id):
    """Send a voice note in a 1:1 thread. The browser records with
    MediaRecorder and posts the blob; it is stored as a message row
    (body = the 🎤 placeholder the inbox preview shows, is_voice set,
    duration kept on the row) plus its base64 audio in message_audio,
    served back to the two participants only by message_audio(). The
    fan-out is the same one a text send uses."""
    user = current_user()
    db = get_db()
    other = db.execute("SELECT id, name FROM users WHERE id = ?", (user_id,)).fetchone()
    if not other or other["id"] == user["id"] or blocked_either_way(user["id"], other["id"]):
        return jsonify({"ok": False}), 400
    parsed = _voice_upload()
    if parsed is None:
        return jsonify({"ok": False}), 400
    raw, mime, duration = parsed
    if USE_POSTGRES:
        cur = db.execute("INSERT INTO messages (sender_id, recipient_id, body, is_voice, duration) "
                         "VALUES (?,?,?,?,?) RETURNING id",
                         (user["id"], other["id"], VOICE_MESSAGE_BODY, 1, duration))
        new_msg_id = cur.fetchone()["id"]
    else:
        cur = db.execute("INSERT INTO messages (sender_id, recipient_id, body, is_voice, duration) "
                         "VALUES (?,?,?,?,?)",
                         (user["id"], other["id"], VOICE_MESSAGE_BODY, 1, duration))
        new_msg_id = cur.lastrowid
    db.execute("INSERT INTO message_audio (thread, message_id, data, mime) VALUES ('dm',?,?,?)",
               (new_msg_id, base64.b64encode(raw).decode(), mime))
    db.commit()
    row = db.execute("SELECT created_at FROM messages WHERE id = ?",
                     (new_msg_id,)).fetchone()
    dt = _msg_dt(row["created_at"]) if row else None
    _notify_message_bg({"id": user["id"], "name": user["name"]}, other["id"], VOICE_MESSAGE_BODY,
                       request.host_url.rstrip("/") + url_for("conversation", user_id=user["id"]))
    return jsonify({"ok": True, "id": new_msg_id,
                    "clock": _msg_clock(dt), "day": _msg_day_label(dt),
                    "duration": duration,
                    "src": url_for("message_audio", thread="dm", message_id=new_msg_id)})


@app.route("/messages/audio/<thread>/<int:message_id>")
@login_required
def message_audio(thread, message_id):
    """Serve a voice note's audio — only to people who can read the
    thread it belongs to: the two DM participants (with the same
    block rule the thread page applies), or members of the group.
    Anyone else gets a 404, as if the note didn't exist."""
    user = current_user()
    db = get_db()
    if thread == "dm":
        msg = db.execute("SELECT sender_id, recipient_id FROM messages "
                         "WHERE id = ? AND is_voice = 1", (message_id,)).fetchone()
        if (not msg or user["id"] not in (msg["sender_id"], msg["recipient_id"])
                or blocked_either_way(msg["sender_id"], msg["recipient_id"])):
            abort(404)
    elif thread == "group":
        msg = db.execute("SELECT group_id FROM group_messages "
                         "WHERE id = ? AND is_voice = 1", (message_id,)).fetchone()
        member = msg and db.execute(
            "SELECT user_id FROM group_members WHERE group_id = ? AND user_id = ?",
            (msg["group_id"], user["id"])).fetchone()
        if not msg or not member:
            abort(404)
    else:
        abort(404)
    row = db.execute("SELECT data, mime FROM message_audio "
                     "WHERE thread = ? AND message_id = ?",
                     (thread, message_id)).fetchone()
    if not row:
        abort(404)
    resp = send_file(io.BytesIO(base64.b64decode(row["data"])),
                     mimetype=row["mime"], conditional=True,
                     download_name=f"voice-{message_id}")
    resp.headers["Cache-Control"] = "private, max-age=86400"
    return resp

GROUP_THREAD_JS = """
<script>(function(){
var m=document.getElementById("mc_msgs");
function mcBottom(){if(m)m.scrollTop=m.scrollHeight;}
mcBottom();
if(window.requestAnimationFrame)requestAnimationFrame(function(){mcBottom();});
window.addEventListener("load",mcBottom);
if(document.fonts&&document.fonts.ready)document.fonts.ready.then(mcBottom);
setTimeout(mcBottom,350);
var ta=document.getElementById("mc_input"),send=document.getElementById("mc_send"),count=document.getElementById("mc_count"),form=document.getElementById("mc_form");
if(!ta||!m)return;
var gid=m.getAttribute("data-group");
var myId=m.getAttribute("data-me");
var lastId=parseInt(m.getAttribute("data-last-id")||"0",10)||0;
var tmpSeq=0;
function upd(){
ta.style.height="auto";ta.style.height=Math.min(ta.scrollHeight,120)+"px";
var n=ta.value.length;
send.disabled=!ta.value.trim()||n>2000;
if(n>1600){count.textContent=n.toLocaleString()+" / 2,000";}else{count.textContent="";}
count.classList.toggle("warn",n>1850&&n<=2000);
count.classList.toggle("over",n>2000);
}
ta.addEventListener("input",upd);
function clockNow(){var d=new Date(),h=d.getHours(),ap=h>=12?"PM":"AM";h=h%12||12;var mi=d.getMinutes();return h+":"+(mi<10?"0":"")+mi+" "+ap;}
function nearBottom(){return m.scrollHeight-m.scrollTop-m.clientHeight<90;}
function daySep(label){
var days=m.querySelectorAll(".mc-day span"),last=days.length?days[days.length-1].textContent:null;
if(last!==label){var dv=document.createElement("div");dv.className="mc-day";var sp=document.createElement("span");sp.textContent=label;dv.appendChild(sp);m.appendChild(dv);}
}
function stripReceipt(){
var metas=m.querySelectorAll(".mc-meta.mine"),lm=metas.length?metas[metas.length-1]:null;
if(lm){var r=lm.querySelector(".mc-sent,.mc-sending,.mc-failed");if(r)r.remove();}
}
function metaFor(mid){return m.querySelector('.mc-meta[data-mid="'+mid+'"]');}
function setState(row,state,clock){
var mt=metaFor(row.getAttribute("data-mid"));if(!mt)return;
var old=mt.querySelector(".mc-sent,.mc-sending,.mc-failed");if(old)old.remove();
row.classList.toggle("failed",state==="failed");
if(clock){var ck=mt.querySelector(".mc-clock");if(ck)ck.textContent=clock;}
if(state==="none")return;
var s=document.createElement("span");
if(state==="sending"){s.className="mc-sending";s.textContent="Sending\u2026";}
else if(state==="sent"){s.className="mc-sent";s.textContent="Sent";}
else if(state==="failed"){s.className="mc-failed";s.textContent="Failed \u00b7 Tap to retry";}
mt.appendChild(s);
}
function makeRow(mid,mine,body,ava,sender,voice){
var row=document.createElement("div");
row.className="mc-row"+(mine?" mine":"")+" tail";
row.setAttribute("data-mid",mid);
row.setAttribute("data-sender",sender||"");
if(!mine){var tv=document.createElement("span");tv.className="mc-tava";tv.innerHTML=ava||"";row.appendChild(tv);}
var bub;
if(voice&&window.mcVoiceBubble){bub=window.mcVoiceBubble(mine,voice);}
else{bub=document.createElement("div");bub.className="mc-bubble "+(mine?"mine":"theirs");bub.textContent=body;}
row.appendChild(bub);
return row;
}
function makeMeta(mid,mine,clock){
var mt=document.createElement("div");
mt.className="mc-meta"+(mine?" mine":" theirs");
mt.setAttribute("data-mid",mid);
var ck=document.createElement("span");ck.className="mc-clock";ck.textContent=clock;mt.appendChild(ck);
return mt;
}
function senderLabel(name){
var dv=document.createElement("div");dv.className="mc-sender";dv.textContent=name;return dv;
}
function confirmRow(row,id,clock){
var old=row.getAttribute("data-mid");
row.setAttribute("data-mid",id);
var mt=metaFor(old);if(mt)mt.setAttribute("data-mid",id);
if(id>lastId)lastId=id;
setState(row,"sent",clock);
}
function postMessage(row,text){
var fd=new FormData();fd.append("body",text);
fetch(window.location.pathname,{method:"POST",headers:{"X-PCC-Ajax":"1"},body:fd})
.then(function(r){return r.json().then(function(d){return {ok:r.ok&&!!d.ok,d:d};});})
.then(function(res){if(!res.ok)throw new Error("send failed");confirmRow(row,res.d.id,res.d.clock);})
.catch(function(){if(row.getAttribute("data-mid").indexOf("tmp")===0)setState(row,"failed");});
}
function doSend(){
var text=ta.value.trim();
if(!text||ta.value.length>2000)return;
if(window.pccSendBlip)window.pccSendBlip();
var greet=m.querySelector(".mc-greet");if(greet)greet.remove();
daySep("Today");
stripReceipt();
tmpSeq+=1;var tmp="tmp"+tmpSeq;
var row=makeRow(tmp,true,text,"",myId);
var mt=makeMeta(tmp,true,clockNow());
m.appendChild(row);m.appendChild(mt);
setState(row,"sending");
mcBottom();
ta.value="";upd();ta.focus();
postMessage(row,text);
}
if(form){form.addEventListener("submit",function(e){e.preventDefault();doSend();});}
ta.addEventListener("keydown",function(e){if(e.key==="Enter"&&!e.shiftKey){e.preventDefault();if(!send.disabled){if(form&&form.requestSubmit){form.requestSubmit();}else{doSend();}}}});
function appendFromServer(msg){
var greet=m.querySelector(".mc-greet");if(greet)greet.remove();
daySep(msg.day);
var rows=m.querySelectorAll(".mc-row"),lastRow=rows.length?rows[rows.length-1]:null;
var sameRun=!!lastRow&&lastRow.getAttribute("data-sender")===String(msg.sender_id);
if(sameRun){
var meta=metaFor(lastRow.getAttribute("data-mid"));
lastRow.classList.remove("tail");
if(!msg.mine){var av=lastRow.querySelector(".mc-tava");if(av){var gh=document.createElement("span");gh.className="mc-ghost";av.parentNode.replaceChild(gh,av);}}
var row=makeRow(msg.id,msg.mine,msg.body,msg.ava,msg.sender_id,msg.voice);
if(meta){meta.setAttribute("data-mid",msg.id);m.insertBefore(row,meta);}
else{m.appendChild(row);m.appendChild(makeMeta(msg.id,msg.mine,msg.clock));}
if(msg.mine)setState(row,"sent",msg.clock);
else{var ck=meta?meta.querySelector(".mc-clock"):null;if(ck)ck.textContent=msg.clock;}
return;
}
if(msg.mine)stripReceipt();
if(!msg.mine&&msg.name)m.appendChild(senderLabel(msg.name));
var row2=makeRow(msg.id,msg.mine,msg.body,msg.ava,msg.sender_id,msg.voice);
m.appendChild(row2);m.appendChild(makeMeta(msg.id,msg.mine,msg.clock));
if(msg.mine)setState(row2,"sent",msg.clock);
}
function merge(d){
if(!d)return;
var wasBottom=nearBottom(),changed=false;
(d.messages||[]).forEach(function(msg){
if(m.querySelector('.mc-row[data-mid="'+msg.id+'"]')){if(msg.id>lastId)lastId=msg.id;return;}
if(msg.mine){
var trows=m.querySelectorAll('.mc-row.mine[data-mid^="tmp"]'),adopted=false;
if(msg.voice){for(var i=0;i<trows.length;i++){if(trows[i].querySelector(".mc-voice")){confirmRow(trows[i],msg.id,msg.clock);adopted=true;break;}}}
if(!adopted)for(var i=0;i<trows.length;i++){var b=trows[i].querySelector(".mc-bubble");if(b&&!b.classList.contains("mc-voice")&&b.textContent===msg.body){confirmRow(trows[i],msg.id,msg.clock);adopted=true;break;}}
if(adopted){changed=true;return;}
}
appendFromServer(msg);changed=true;
if(msg.id>lastId)lastId=msg.id;
});
if(changed&&wasBottom)mcBottom();
}
function pollOnce(cb){
fetch("/api/messages/group/"+gid+"/updates?after="+lastId)
.then(function(r){return r.json();})
.then(function(d){merge(d);if(cb)cb();})
.catch(function(){if(cb)cb();});
}
setInterval(function(){if(document.visibilityState==="visible")pollOnce();},4000);
document.addEventListener("visibilitychange",function(){if(document.visibilityState==="visible")pollOnce();});
m.addEventListener("click",function(e){
var f=e.target&&e.target.closest?e.target.closest(".mc-failed"):null;
if(!f)return;
var mt=f.closest(".mc-meta");if(!mt)return;
var row=m.querySelector('.mc-row[data-mid="'+mt.getAttribute("data-mid")+'"]');
if(!row)return;
if(row.querySelector(".mc-voice"))return;
var text=row.querySelector(".mc-bubble").textContent;
setState(row,"sending");
pollOnce(function(){if(row.getAttribute("data-mid").indexOf("tmp")===0)postMessage(row,text);});
});
var stick=true;
m.addEventListener("scroll",function(){stick=nearBottom();},{passive:true});
if(window.visualViewport){window.visualViewport.addEventListener("resize",function(){if(stick)mcBottom();});}
ta.addEventListener("focus",function(){if(stick)setTimeout(mcBottom,300);});
upd();
})();</script>"""


MC_VOICE_JS = """
<script>(function(){
"use strict";
function fmtDur(s){s=Math.max(0,Math.round(s||0));return Math.floor(s/60)+":"+("0"+(s%60)).slice(-2);}
window.mcFmtDur=fmtDur;
var BARH=[42,68,90,55,76,34,88,60,95,48,72,38,84,58,92,44,66,80,36,70,52,86,62,46];
function buildBubble(mine,voice){
var bub=document.createElement("div");
bub.className="mc-bubble "+(mine?"mine":"theirs")+" mc-voice";
if(voice&&voice.src)bub.setAttribute("data-src",voice.src);
var btn=document.createElement("button");btn.type="button";btn.className="mc-vplay";btn.setAttribute("aria-label","Play voice message");btn.textContent="\\u25B6";
var wave=document.createElement("span");wave.className="mc-vwave";
for(var i=0;i<24;i++){var bar=document.createElement("i");bar.style.height=BARH[i%24]+"%";wave.appendChild(bar);}
var dur=document.createElement("span");dur.className="mc-vdur";dur.textContent=fmtDur(voice?voice.duration:0);
bub.appendChild(btn);bub.appendChild(wave);bub.appendChild(dur);
return bub;
}
window.mcVoiceBubble=buildBubble;
/* ---------------- playback ---------------- */
var curAudio=null,curBtn=null,actx=null;
function markProgress(bub,frac){
if(!bub)return;
var bars=bub.querySelectorAll(".mc-vwave i"),n=Math.floor(frac*bars.length);
for(var i=0;i<bars.length;i++)bars[i].classList.toggle("on",i<n);
}
function loadPeaks(bub,src){
if(bub._peaks)return;bub._peaks=1;
try{
fetch(src).then(function(r){return r.arrayBuffer();}).then(function(buf){
actx=actx||new (window.AudioContext||window.webkitAudioContext)();
return actx.decodeAudioData(buf);
}).then(function(audio){
var ch=audio.getChannelData(0),bars=bub.querySelectorAll(".mc-vwave i"),per=Math.max(1,Math.floor(ch.length/bars.length)),step=Math.max(1,Math.floor(per/24));
for(var i=0;i<bars.length;i++){var mx=0;for(var j=0;j<per;j+=step){var v=Math.abs(ch[i*per+j]||0);if(v>mx)mx=v;}bars[i].style.height=Math.max(14,Math.min(100,Math.round(mx*140)))+"%";}
}).catch(function(){});
}catch(err){}
}
document.addEventListener("click",function(e){
var btn=e.target&&e.target.closest?e.target.closest(".mc-vplay"):null;
if(!btn)return;
e.preventDefault();
var bub=btn.closest(".mc-voice");if(!bub)return;
var src=bub.getAttribute("data-src");if(!src)return;
if(curAudio&&curBtn===btn){
if(curAudio.paused){curAudio.play();btn.textContent="\\u275A\\u275A";btn.classList.add("pause");}
else{curAudio.pause();}
return;
}
if(curAudio){curAudio.pause();if(curBtn){curBtn.textContent="\\u25B6";curBtn.classList.remove("pause");}markProgress(curAudio._bub,0);}
var au=bub._audio;
if(!au){
au=new Audio();au.preload="auto";au.src=src;au._bub=bub;bub._audio=au;
au.addEventListener("timeupdate",function(){if(au.duration&&isFinite(au.duration))markProgress(bub,au.currentTime/au.duration);});
au.addEventListener("loadedmetadata",function(){if(isFinite(au.duration)){var d=bub.querySelector(".mc-vdur");if(d)d.textContent=fmtDur(au.duration);}});
au.addEventListener("ended",function(){btn.textContent="\\u25B6";btn.classList.remove("pause");markProgress(bub,0);if(curAudio===au){curAudio=null;curBtn=null;}});
au.addEventListener("pause",function(){if(curBtn===btn){btn.textContent="\\u25B6";btn.classList.remove("pause");}});
loadPeaks(bub,src);
}
curAudio=au;curBtn=btn;
var p=au.play();
if(p&&p.catch)p.catch(function(){btn.textContent="\\u25B6";btn.classList.remove("pause");});
btn.textContent="\\u275A\\u275A";btn.classList.add("pause");
});
/* ---------------- recording + sending ---------------- */
var mic=document.getElementById("mc_mic"),msgs=document.getElementById("mc_msgs");
if(!mic||!msgs)return;
var inner=document.getElementById("mc_composer_inner"),recbar=document.getElementById("mc_recbar"),
foot=document.querySelector(".mc-composer-foot"),rtime=document.getElementById("mc_rectime"),
rdot=document.getElementById("mc_recdot"),rwave=document.getElementById("mc_recwave"),
rcancel=document.getElementById("mc_rec_cancel"),rsend=document.getElementById("mc_rec_send"),
verr=document.getElementById("mc_verr");
var otherId=msgs.getAttribute("data-other"),gid=msgs.getAttribute("data-group"),myId=msgs.getAttribute("data-me");
var voiceUrl=gid?("/messages/group/"+gid+"/voice"):("/messages/"+otherId+"/voice");
var MAXSEC=120;
var state="idle",mr=null,chunks=[],stream=null,startT=0,tickInt=null,recCtx=null,analyser=null,
pendingMime="",pendingBlob=null,pendingDur=0,stopMode="discard";
function showErr(msg){if(verr){verr.textContent=msg;verr.hidden=false;}}
function hideErr(){if(verr){verr.hidden=true;verr.textContent="";}}
function setRecUI(on){
recbar.hidden=!on;
inner.style.display=on?"none":"";
if(foot)foot.style.display=on?"none":"";
}
function cleanupStream(){
if(stream){stream.getTracks().forEach(function(t){t.stop();});stream=null;}
if(recCtx){try{recCtx.close();}catch(e){}recCtx=null;analyser=null;}
}
function stopTick(){if(tickInt){clearInterval(tickInt);tickInt=null;}}
function startRec(){
hideErr();
if(!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia||!window.MediaRecorder){
showErr("Voice messages aren\\u2019t available in this browser or app.");return;
}
navigator.mediaDevices.getUserMedia({audio:true}).then(function(st){
stream=st;chunks=[];
var mimes=["audio/webm;codecs=opus","audio/webm","audio/mp4","audio/ogg;codecs=opus","audio/ogg","audio/mpeg"],mt="";
for(var i=0;i<mimes.length;i++){if(window.MediaRecorder.isTypeSupported&&MediaRecorder.isTypeSupported(mimes[i])){mt=mimes[i];break;}}
try{mr=mt?new MediaRecorder(st,{mimeType:mt}):new MediaRecorder(st);}
catch(e){try{mr=new MediaRecorder(st);}catch(e2){cleanupStream();showErr("Voice recording isn\\u2019t available here.");return;}}
pendingMime=(mr.mimeType||mt||"audio/webm").split(";")[0];
mr.ondataavailable=function(ev){if(ev.data&&ev.data.size)chunks.push(ev.data);};
mr.onstop=onStopped;
state="recording";stopMode="discard";
mr.start(250);
startT=Date.now();rtime.textContent="0:00";
if(rdot)rdot.classList.remove("ready");
setRecUI(true);
try{
recCtx=new (window.AudioContext||window.webkitAudioContext)();
var srcNode=recCtx.createMediaStreamSource(st);
analyser=recCtx.createAnalyser();analyser.fftSize=64;srcNode.connect(analyser);
}catch(e){analyser=null;}
tickInt=setInterval(tick,120);
}).catch(function(err){
cleanupStream();
if(err&&(err.name==="NotAllowedError"||err.name==="SecurityError"))showErr("Microphone access was blocked \\u2014 allow the mic for this site to send a voice message.");
else showErr("Couldn\\u2019t reach the microphone. Check it\\u2019s available and try again.");
});
}
var waveData=new Uint8Array(32);
function tick(){
var elapsed=(Date.now()-startT)/1000;
rtime.textContent=fmtDur(elapsed);
var bars=rwave?rwave.querySelectorAll("i"):[],level=0.3;
if(analyser){analyser.getByteFrequencyData(waveData);var sum=0;for(var i=0;i<waveData.length;i++)sum+=waveData[i];level=Math.min(1,(sum/waveData.length)/110);}
for(var j=0;j<bars.length;j++){
var h=analyser?(12+Math.abs(Math.sin(j*1.7+elapsed*7))*(18+level*68)):(16+Math.random()*46);
bars[j].style.height=Math.min(100,h)+"%";
}
if(elapsed>=MAXSEC)finishRec("ready");
}
function finishRec(mode){
if(state!=="recording"||!mr)return;
stopMode=mode;
try{mr.stop();}catch(e){onStopped();}
}
function onStopped(){
if(state!=="recording")return;
var dur=Math.min((Date.now()-startT)/1000,MAXSEC);
stopTick();cleanupStream();
var blob=new Blob(chunks,{type:pendingMime});chunks=[];mr=null;
if(stopMode==="send"&&blob.size){
state="idle";setRecUI(false);
uploadVoice(blob,pendingMime,dur);
}else if(stopMode==="ready"&&blob.size){
state="ready";pendingBlob=blob;pendingDur=dur;
if(rdot)rdot.classList.add("ready");
}else{
state="idle";pendingBlob=null;setRecUI(false);
}
}
mic.addEventListener("click",function(){if(state==="idle")startRec();});
rcancel.addEventListener("click",function(){
if(state==="recording")finishRec("discard");
else if(state==="ready"){state="idle";pendingBlob=null;setRecUI(false);}
});
rsend.addEventListener("click",function(){
if(state==="recording")finishRec("send");
else if(state==="ready"&&pendingBlob){var b=pendingBlob,d=pendingDur;state="idle";pendingBlob=null;setRecUI(false);uploadVoice(b,pendingMime,d);}
});
window.addEventListener("pagehide",function(){if(state==="recording"){stopTick();cleanupStream();}});
/* Optimistic own bubble + upload, mirroring the text send flow. */
var tmpSeqV=0,pendingUploads={};
function clockNow(){var d=new Date(),h=d.getHours(),ap=h>=12?"PM":"AM";h=h%12||12;var mi=d.getMinutes();return h+":"+(mi<10?"0":"")+mi+" "+ap;}
function daySepToday(){
var days=msgs.querySelectorAll(".mc-day span"),last=days.length?days[days.length-1].textContent:null;
if(last!=="Today"){var dv=document.createElement("div");dv.className="mc-day";var sp=document.createElement("span");sp.textContent="Today";dv.appendChild(sp);msgs.appendChild(dv);}
}
function stripReceiptV(){
var metas=msgs.querySelectorAll(".mc-meta.mine"),lm=metas.length?metas[metas.length-1]:null;
if(lm){var r=lm.querySelector(".mc-read,.mc-sent,.mc-sending,.mc-failed");if(r)r.remove();}
}
function setMetaV(meta,st,clock){
var old=meta.querySelector(".mc-read,.mc-sent,.mc-sending,.mc-failed");if(old)old.remove();
if(clock){var ck=meta.querySelector(".mc-clock");if(ck)ck.textContent=clock;}
if(st==="none")return;
var s=document.createElement("span");
if(st==="sending"){s.className="mc-sending";s.textContent="Sending\\u2026";}
else if(st==="sent"){s.className="mc-sent";s.textContent="Sent";}
else if(st==="failed"){s.className="mc-failed";s.textContent="Failed \\u00b7 Tap to retry";}
meta.appendChild(s);
}
function uploadVoice(blob,mime,dur){
daySepToday();stripReceiptV();
tmpSeqV+=1;var tmp="tmpv"+tmpSeqV;
var row=document.createElement("div");row.className="mc-row mine tail";row.setAttribute("data-mid",tmp);
if(myId)row.setAttribute("data-sender",myId);
row.appendChild(buildBubble(true,{duration:dur,src:URL.createObjectURL(blob)}));
var meta=document.createElement("div");meta.className="mc-meta mine";meta.setAttribute("data-mid",tmp);
var ck=document.createElement("span");ck.className="mc-clock";ck.textContent=clockNow();meta.appendChild(ck);
msgs.appendChild(row);msgs.appendChild(meta);
setMetaV(meta,"sending");
msgs.scrollTop=msgs.scrollHeight;
pendingUploads[tmp]={blob:blob,mime:mime,dur:dur,row:row,meta:meta};
doUpload(tmp);
}
function doUpload(tmp){
var p=pendingUploads[tmp];if(!p)return;
var fd=new FormData();
var ext=((p.mime.split("/")[1]||"webm").replace("x-","")||"webm");
fd.append("audio",p.blob,"voice."+ext);fd.append("duration",String(p.dur));fd.append("mime",p.mime);
fetch(voiceUrl,{method:"POST",headers:{"X-PCC-Ajax":"1"},body:fd})
.then(function(r){return r.json().then(function(d){return {ok:r.ok&&!!d.ok,d:d};});})
.then(function(res){
if(!res.ok)throw new Error("upload failed");
p.row.setAttribute("data-mid",res.d.id);p.meta.setAttribute("data-mid",res.d.id);
var bub=p.row.querySelector(".mc-voice");if(bub)bub.setAttribute("data-src",res.d.src);
setMetaV(p.meta,"sent",res.d.clock);
delete pendingUploads[tmp];
})
.catch(function(){p.row.classList.add("failed");setMetaV(p.meta,"failed");});
}
msgs.addEventListener("click",function(e){
var f=e.target&&e.target.closest?e.target.closest(".mc-failed"):null;if(!f)return;
var meta=f.closest(".mc-meta");if(!meta)return;
var p=pendingUploads[meta.getAttribute("data-mid")];if(!p)return;
p.row.classList.remove("failed");setMetaV(p.meta,"sending");doUpload(meta.getAttribute("data-mid"));
});
})();</script>
"""


def _group_thread_pane_html(user, db, group):
    """Right pane for a group thread: header with the group title and a
    participants line, bubbles labelled with each sender's name (a group
    needs them; 1:1 doesn't), and the shared composer. Mirrors
    _thread_pane_html."""
    gid = group["id"]
    members = db.execute(
        "SELECT u.id, u.name FROM group_members gm JOIN users u ON u.id = gm.user_id "
        "WHERE gm.group_id = ? ORDER BY u.name", (gid,)).fetchall()
    title = _group_title(db, group, user["id"])
    others = [mb for mb in members if mb["id"] != user["id"]]
    names = ", ".join((mb["name"] or "") for mb in others)
    sub = f"{len(members)} people · {names}" if names else f"{len(members)} people"
    # Only the group's creator manages members; the entry lives on the
    # thread header next to the participants line and is rendered for
    # no one else (the manage routes re-check creatorship server-side).
    manage = (f'<a class="mc-members" href="{url_for("group_members_manage", group_id=gid)}">Members</a>'
              if group["creator_id"] == user["id"] else "")
    head = (f'<div class="mc-thread-head">'
            f'<a class="mc-back" href="{url_for("messages")}" aria-label="Back to conversations">{_MC_SVG_CHEV}</a>'
            f'<span class="mc-ava"><span class="mc-ava-ph">👥</span></span>'
            f'<div class="mc-who"><div class="mc-tname">{esc(title)}</div>'
            f'<div class="mc-sub">{esc(sub)}</div></div>{manage}</div>')
    rows = db.execute(
        "SELECT gm.*, u.name AS sender_name FROM group_messages gm "
        "JOIN users u ON u.id = gm.sender_id WHERE gm.group_id = ? "
        "ORDER BY gm.created_at ASC, gm.id ASC", (gid,)).fetchall()
    if not rows:
        msgs = (f'<div class="mc-greet"><span class="mc-ava-ph" style="width:64px;height:64px;font-size:30px">👥</span>'
                f'<h3>{esc(title)}</h3>'
                f'<p class="muted">{len(members)} people in this group. '
                f'Say hello to get the conversation started.</p></div>')
    else:
        # Group into days, then into consecutive-sender runs.
        runs = []  # (day_label, sender_id, [(row, dt), ...])
        for r in rows:
            dt = _msg_dt(r["created_at"])
            label = _msg_day_label(dt)
            if runs and runs[-1][0] == label and runs[-1][1] == r["sender_id"]:
                runs[-1][2].append((r, dt))
            else:
                runs.append((label, r["sender_id"], [(r, dt)]))
        parts = []
        cur_day = None
        for label, sender_id, run_rows in runs:
            if label != cur_day:
                parts.append(f'<div class="mc-day"><span>{esc(label)}</span></div>')
                cur_day = label
            mine = sender_id == user["id"]
            if not mine:
                parts.append(f'<div class="mc-sender">{esc(run_rows[0][0]["sender_name"] or "")}</div>')
            for i, (r, dt) in enumerate(run_rows):
                tail = i == len(run_rows) - 1
                ava = ""
                if not mine:
                    ava = (f'<span class="mc-tava">{_avatar_html(sender_id, 28)}</span>' if tail
                           else '<span class="mc-ghost"></span>')
                cls = " mine" if mine else ""
                tcls = " tail" if tail else ""
                bcls = "mine" if mine else "theirs"
                bubble = (_voice_bubble_html("group", r, bcls) if r["is_voice"]
                          else f'<div class="mc-bubble {bcls}">{esc(r["body"])}</div>')
                parts.append(f'<div class="mc-row{cls}{tcls}" data-mid="{r["id"]}" data-sender="{sender_id}">{ava}'
                             f'{bubble}</div>')
            receipt = ' <span class="mc-sent">Sent</span>' if mine else ""
            mcls = " mine" if mine else " theirs"
            parts.append(f'<div class="mc-meta{mcls}" data-mid="{run_rows[-1][0]["id"]}">'
                         f'<span class="mc-clock">{esc(_msg_clock(run_rows[-1][1]))}</span>{receipt}</div>')
        msgs = "".join(parts)
    composer = (f'<form method="post" class="mc-composer" id="mc_form">'
                f'<div class="mc-verr" id="mc_verr" hidden></div>'
                f'<div class="mc-composer-inner" id="mc_composer_inner">'
                f'<textarea name="body" id="mc_input" rows="1" maxlength="2000" '
                f'placeholder="Message…" aria-label="Message"></textarea>'
                f'<button type="button" class="mc-mic" id="mc_mic" aria-label="Record a voice message">🎤</button>'
                f'<button type="submit" class="mc-send" id="mc_send" aria-label="Send" disabled>{_MC_SVG_PLANE}</button></div>'
                f'<div class="mc-recbar" id="mc_recbar" hidden>'
                f'<span class="mc-recdot" id="mc_recdot"></span>'
                f'<span class="mc-rectime" id="mc_rectime">0:00</span>'
                f'<span class="mc-recwave" id="mc_recwave">{"<i></i>" * 18}</span>'
                f'<button type="button" class="mc-recbtn mc-rec-cancel" id="mc_rec_cancel" aria-label="Discard recording">✕</button>'
                f'<button type="button" class="mc-recbtn mc-rec-send" id="mc_rec_send" aria-label="Send voice message">➤</button></div>'
                f'<div class="mc-composer-foot"><span>Enter to send · Shift + Enter for a new line</span>'
                f'<span class="mc-count" id="mc_count"></span></div></form>')
    last_id = rows[-1]["id"] if rows else 0
    return (f'<div class="mc-thread">{head}'
            f'<div class="mc-msgs" id="mc_msgs" data-group="{gid}" data-me="{user["id"]}" data-last-id="{last_id}">{msgs}</div>{composer}</div>{GROUP_THREAD_JS}{MC_VOICE_JS}')


GROUP_NEW_JS = """
<script>(function(){
var input=document.getElementById("grp_search"),list=document.getElementById("grp_list"),
count=document.getElementById("grp_count"),btn=document.getElementById("grp_create");
if(!list||!btn)return;
var rows=list.querySelectorAll(".person-row"),boxes=list.querySelectorAll("input[type=checkbox]");
function refresh(){
var q=input?input.value.trim().toLowerCase():"",n=0;
rows.forEach(function(li){var hit=!q||(li.getAttribute("data-search")||"").toLowerCase().indexOf(q)===0;li.style.display=hit?"":"none";});
boxes.forEach(function(b){if(b.checked)n++;});
btn.disabled=n<2;
count.textContent=!n?"Pick at least 2 people to start a group.":(n===1?"Pick at least 1 more person.":n+" people selected — tap Create group.");
}
if(input)input.addEventListener("input",refresh);
boxes.forEach(function(b){b.addEventListener("change",refresh);});
refresh();
})();</script>"""


def _group_new_html(user, db, selected=None, name_val=""):
    """Create-group form: an optional name plus a checkbox picker over
    the same pool the 1:1 composer offers — every registered member,
    with blocked members excluded both ways."""
    selected = selected or set()
    hide = blocked_ids(user["id"]) | blocked_by_ids(user["id"])
    others = db.execute(
        "SELECT id, name, airline, base FROM users WHERE id != ? ORDER BY name",
        (user["id"],)).fetchall()
    items = ""
    for o in others:
        if o["id"] in hide:
            continue
        meta = " · ".join(x for x in ["Your connection", esc(o["airline"] or ""),
                                     esc(o["base"] or "")] if x)
        chk = " checked" if o["id"] in selected else ""
        items += (
            f'<label class="person-row" data-search="{esc(((o["name"] or "").split() or [""])[0])}">'
            f'<input type="checkbox" name="member_ids" value="{o["id"]}"{chk} '
            f'style="width:22px;height:22px;flex:0 0 auto;accent-color:#2196F3">'
            f'<span class="p-ava">{_avatar_html(o["id"], 46, lazy=True)}</span>'
            f'<span class="p-main"><span class="p-name" style="display:block">{esc(o["name"])}</span>'
            f'<span class="p-meta" style="display:block">{meta}</span></span></label>')
    return (f'<div class="card"><h2>👥 New group message</h2>'
            f'<p class="muted">Pick 2 or more people — everyone in the group can read and post. '
            f'Name the group if you like; leave it blank and it is titled with their names.</p>'
            f'<form method="post" action="{url_for("group_new")}">'
            f'<label>Group name (optional)</label>'
            f'<input name="name" maxlength="80" value="{esc(name_val)}" '
            f'placeholder="e.g. ORD layover crew" autocomplete="off">'
            f'<div class="mini-search"><input id="grp_search" placeholder="Type a name to find people…" autocomplete="off"></div>'
            f'<p class="muted" id="grp_count"></p>'
            f'<ul id="grp_list" class="person-list">{items}</ul>'
            f'<button type="submit" id="grp_create" disabled>Create group</button>'
            f'</form></div>' + GROUP_NEW_JS)


@app.route("/messages/group/new", methods=["GET", "POST"])
@login_required
def group_new():
    """Create a group conversation: the creator plus 2 or more picked
    members. Creating opens the new group thread. Premium accounts only:
    creating groups is the one gated action (members need no flag)."""
    user = current_user()
    if not _can_create_groups(user):
        return page("Messages", user,
                    '<div class="card"><h2>👥 New group message</h2>'
                    '<p class="muted">Group messaging is a Premium feature, and it is '
                    'not turned on for your account yet.</p></div>')
    db = get_db()
    if request.method == "POST":
        name = (request.form.get("name") or "").strip()[:80]
        ids = []
        for v in request.form.getlist("member_ids"):
            try:
                i = int(v)
            except (TypeError, ValueError):
                continue
            if i != user["id"] and i not in ids:
                ids.append(i)
        hide = blocked_ids(user["id"]) | blocked_by_ids(user["id"])
        valid = [i for i in ids if i not in hide
                 and db.execute("SELECT id FROM users WHERE id = ?", (i,)).fetchone()]
        error = None
        if len(valid) < 2:
            error = "Pick at least 2 people for a group message."
        elif name and _contains_objectionable(name):
            error = "That group name isn't allowed — please pick another."
        if error:
            return page("Messages", user,
                        _group_new_html(user, db, selected=set(valid), name_val=name),
                        error=error)
        if USE_POSTGRES:
            cur = db.execute("INSERT INTO group_conversations (name, creator_id) "
                             "VALUES (?,?) RETURNING id", (name or None, user["id"]))
            gid = cur.fetchone()["id"]
        else:
            cur = db.execute("INSERT INTO group_conversations (name, creator_id) "
                             "VALUES (?,?)", (name or None, user["id"]))
            gid = cur.lastrowid
        for mid in [user["id"]] + valid:
            db.execute("INSERT INTO group_members (group_id, user_id) VALUES (?,?)",
                       (gid, mid))
        db.commit()
        return redirect(url_for("group_conversation", group_id=gid))
    return page("Messages", user, _group_new_html(user, db))


@app.route("/messages/group/<int:group_id>", methods=["GET", "POST"])
@login_required
def group_conversation(group_id):
    """Group thread; members only. Viewing marks the group read."""
    user = current_user()
    db = get_db()
    group = db.execute("SELECT * FROM group_conversations WHERE id = ?",
                       (group_id,)).fetchone()
    member = group and db.execute(
        "SELECT user_id FROM group_members WHERE group_id = ? AND user_id = ?",
        (group_id, user["id"])).fetchone()
    if not group or not member:
        return redirect(url_for("messages"))
    if request.method == "POST":
        body = (request.form.get("body") or "").strip()
        if body and not _contains_objectionable(body):
            if USE_POSTGRES:
                cur = db.execute("INSERT INTO group_messages (group_id, sender_id, body) "
                                 "VALUES (?,?,?) RETURNING id",
                                 (group_id, user["id"], body[:2000]))
                new_msg_id = cur.fetchone()["id"]
            else:
                cur = db.execute("INSERT INTO group_messages (group_id, sender_id, body) "
                                 "VALUES (?,?,?)",
                                 (group_id, user["id"], body[:2000]))
                new_msg_id = cur.lastrowid
            db.commit()
            thread_url = (request.host_url.rstrip("/")
                          + url_for("group_conversation", group_id=group_id))
            if request.headers.get("X-PCC-Ajax") == "1":
                # Same pattern as 1:1: store first, fan out in the background.
                row = db.execute("SELECT created_at FROM group_messages WHERE id = ?",
                                 (new_msg_id,)).fetchone()
                dt = _msg_dt(row["created_at"]) if row else None
                _notify_group_message_bg({"id": user["id"], "name": user["name"]},
                                         group, body, thread_url)
                return jsonify({"ok": True, "id": new_msg_id,
                                "clock": _msg_clock(dt), "day": _msg_day_label(dt)})
            _notify_group_message(user, group, body, thread_url)
        if request.headers.get("X-PCC-Ajax") == "1":
            return jsonify({"ok": False}), 400
        return redirect(url_for("group_conversation", group_id=group_id))
    _mark_group_read(db, user["id"], group_id)
    shell = (f'<div class="mc-shell mc-showthread">'
             f'{_inbox_pane_html(user, db, active_group_id=group_id)}'
             f'{_group_thread_pane_html(user, db, group)}</div>')
    return page("Messages", user, shell, chat=True)


GROUP_MEMBERS_JS = """
<script>(function(){
var input=document.getElementById("gma_search"),list=document.getElementById("gma_list"),
count=document.getElementById("gma_count"),btn=document.getElementById("gma_add");
if(!list||!btn)return;
var rows=list.querySelectorAll(".person-row"),boxes=list.querySelectorAll("input[type=checkbox]");
function refresh(){
var q=input?input.value.trim().toLowerCase():"",n=0;
rows.forEach(function(li){var hit=!q||(li.getAttribute("data-search")||"").toLowerCase().indexOf(q)===0;li.style.display=hit?"":"none";});
boxes.forEach(function(b){if(b.checked)n++;});
btn.disabled=n<1;
count.textContent=!n?"Pick at least 1 person to add.":n+" selected — tap Add to group.";
}
if(input)input.addEventListener("input",refresh);
boxes.forEach(function(b){b.addEventListener("change",refresh);});
refresh();
})();</script>"""


def _group_members_html(user, db, group):
    """Creator-only member management for a group: the current members
    with a Remove control next to each (never next to the creator), and
    an add picker over the same pool group creation offers, minus the
    people already in the group."""
    gid = group["id"]
    title = _group_title(db, group, user["id"])
    members = db.execute(
        "SELECT u.id, u.name, u.airline, u.base FROM group_members gm "
        "JOIN users u ON u.id = gm.user_id WHERE gm.group_id = ? ORDER BY u.name",
        (gid,)).fetchall()
    rows = ""
    for mb in members:
        meta = " · ".join(x for x in [esc(mb["airline"] or ""),
                                     esc(mb["base"] or "")] if x)
        if mb["id"] == group["creator_id"]:
            act = '<span class="p-act"><span class="muted">Group creator</span></span>'
        else:
            cname = (mb["name"] or "this person").replace("'", "")
            act = (f'<form method="post" class="p-act" '
                   f'action="{url_for("group_member_remove", group_id=gid)}">'
                   f'<input type="hidden" name="user_id" value="{mb["id"]}">'
                   f'<button type="submit" class="p-btn p-btn-danger" '
                   f'onclick="return confirm(\'Remove {esc(cname)} from this group?\')">Remove</button></form>')
        rows += (f'<li class="person-row"><span class="p-ava">{_avatar_html(mb["id"], 46, lazy=True)}</span>'
                 f'<span class="p-main"><span class="p-name" style="display:block">{esc(mb["name"])}</span>'
                 f'<span class="p-meta" style="display:block">{meta}</span></span>{act}</li>')
    member_ids = {mb["id"] for mb in members}
    hide = blocked_ids(user["id"]) | blocked_by_ids(user["id"])
    others = db.execute(
        "SELECT id, name, airline, base FROM users WHERE id != ? ORDER BY name",
        (user["id"],)).fetchall()
    items = ""
    for o in others:
        if o["id"] in hide or o["id"] in member_ids:
            continue
        meta = " · ".join(x for x in ["Your connection", esc(o["airline"] or ""),
                                     esc(o["base"] or "")] if x)
        items += (
            f'<label class="person-row" data-search="{esc(((o["name"] or "").split() or [""])[0])}">'
            f'<input type="checkbox" name="member_ids" value="{o["id"]}" '
            f'style="width:22px;height:22px;flex:0 0 auto;accent-color:#2196F3">'
            f'<span class="p-ava">{_avatar_html(o["id"], 46, lazy=True)}</span>'
            f'<span class="p-main"><span class="p-name" style="display:block">{esc(o["name"])}</span>'
            f'<span class="p-meta" style="display:block">{meta}</span></span></label>')
    if items:
        add_card = (f'<div class="card"><h2>Add people</h2>'
                    f'<form method="post" action="{url_for("group_member_add", group_id=gid)}">'
                    f'<div class="mini-search"><input id="gma_search" placeholder="Type a name to find people…" autocomplete="off"></div>'
                    f'<p class="muted" id="gma_count"></p>'
                    f'<ul id="gma_list" class="person-list">{items}</ul>'
                    f'<button type="submit" id="gma_add" disabled>Add to group</button>'
                    f'</form></div>' + GROUP_MEMBERS_JS)
    else:
        add_card = ('<div class="card"><h2>Add people</h2>'
                    '<p class="muted">Everyone you can add is already in this group.</p></div>')
    return (f'<p><a href="{url_for("group_conversation", group_id=gid)}">← Back to the conversation</a></p>'
            f'<div class="card"><h2>👥 Members — {esc(title)}</h2>'
            f'<p class="muted">{len(members)} people in this group. Only you, the '
            f'group\u2019s creator, can add or remove people.</p>'
            f'<ul class="person-list">{rows}</ul></div>'
            + add_card)


def _creator_group(db, group_id, user_id):
    """The group row when user_id created the group, else None. Member
    management follows creatorship alone — Premium gates creating a
    group, never managing one you created, so a creator whose Premium
    is later switched off keeps managing their groups."""
    group = db.execute("SELECT * FROM group_conversations WHERE id = ?",
                       (group_id,)).fetchone()
    if not group or group["creator_id"] != user_id:
        return None
    return group


@app.route("/messages/group/<int:group_id>/members")
@login_required
def group_members_manage(group_id):
    """Member management page — the group's creator only. A member who
    didn't create the group is sent back to the thread; anyone else is
    sent back to the inbox."""
    user = current_user()
    db = get_db()
    group = db.execute("SELECT * FROM group_conversations WHERE id = ?",
                       (group_id,)).fetchone()
    if not group:
        return redirect(url_for("messages"))
    if group["creator_id"] != user["id"]:
        member = db.execute(
            "SELECT user_id FROM group_members WHERE group_id = ? AND user_id = ?",
            (group_id, user["id"])).fetchone()
        if member:
            return redirect(url_for("group_conversation", group_id=group_id))
        return redirect(url_for("messages"))
    return page("Group members", user, _group_members_html(user, db, group))


@app.route("/messages/group/<int:group_id>/members/add", methods=["POST"])
@login_required
def group_member_add(group_id):
    """Creator-only: add people to the group. New members see the full
    thread history and start caught up — their read marker begins at
    the group's newest message, so joining doesn't light up the badge
    for the whole backlog. Each added member gets the added-to-group
    notification. Adding someone already in the group is a no-op."""
    user = current_user()
    db = get_db()
    group = _creator_group(db, group_id, user["id"])
    if not group:
        return redirect(url_for("messages"))
    ids = []
    for v in request.form.getlist("member_ids"):
        try:
            i = int(v)
        except (TypeError, ValueError):
            continue
        if i != user["id"] and i not in ids:
            ids.append(i)
    hide = blocked_ids(user["id"]) | blocked_by_ids(user["id"])
    existing = {r["user_id"] for r in db.execute(
        "SELECT user_id FROM group_members WHERE group_id = ?",
        (group_id,)).fetchall()}
    valid = [i for i in ids if i not in hide and i not in existing
             and db.execute("SELECT id FROM users WHERE id = ?", (i,)).fetchone()]
    if valid:
        row = db.execute("SELECT MAX(id) AS mid FROM group_messages WHERE group_id = ?",
                         (group_id,)).fetchone()
        mid = (row["mid"] or 0) if row else 0
        for uid in valid:
            db.execute("INSERT INTO group_members (group_id, user_id) VALUES (?,?)",
                       (group_id, uid))
            db.execute("INSERT INTO group_reads (group_id, user_id, last_read_id) "
                       "VALUES (?,?,?)", (group_id, uid, mid))
        db.commit()
        thread_url = (request.host_url.rstrip("/")
                      + url_for("group_conversation", group_id=group_id))
        _notify_group_added_bg({"id": user["id"], "name": user["name"]},
                               group, valid, thread_url)
    return redirect(url_for("group_members_manage", group_id=group_id))


@app.route("/messages/group/<int:group_id>/members/remove", methods=["POST"])
@login_required
def group_member_remove(group_id):
    """Creator-only: remove a member from the group. Their messages
    stay in the thread under their name; their membership and read
    marker go, so the group leaves their inbox and the thread URL
    shuts to them at once. The creator can never be removed — not even
    by themself."""
    user = current_user()
    db = get_db()
    group = _creator_group(db, group_id, user["id"])
    if not group:
        return redirect(url_for("messages"))
    target = request.form.get("user_id", type=int)
    if target and target != group["creator_id"]:
        db.execute("DELETE FROM group_members WHERE group_id = ? AND user_id = ?",
                   (group_id, target))
        db.execute("DELETE FROM group_reads WHERE group_id = ? AND user_id = ?",
                   (group_id, target))
        db.commit()
    return redirect(url_for("group_members_manage", group_id=group_id))


@app.route("/messages/<int:user_id>/delete", methods=["POST"])
@login_required
def delete_chat(user_id):
    """Delete a 1:1 chat — for the requester only. The thread leaves
    their inbox via a hide marker at the pair's newest message; no
    message is erased and the other person's inbox is untouched. A
    newer message from that person (either direction) passes the
    marker, so the thread reappears with its full history."""
    user = current_user()
    db = get_db()
    if user_id != user["id"]:
        row = db.execute(
            "SELECT MAX(id) AS mid FROM messages WHERE "
            "(sender_id = ? AND recipient_id = ?) OR (sender_id = ? AND recipient_id = ?)",
            (user["id"], user_id, user_id, user["id"])).fetchone()
        mid = (row["mid"] or 0) if row else 0
        if mid:
            existing = db.execute(
                "SELECT id FROM hidden_chats WHERE user_id = ? AND other_id = ?",
                (user["id"], user_id)).fetchone()
            if existing:
                db.execute("UPDATE hidden_chats SET hidden_up_to_id = ? "
                           "WHERE user_id = ? AND other_id = ?",
                           (mid, user["id"], user_id))
            else:
                db.execute("INSERT INTO hidden_chats (user_id, other_id, hidden_up_to_id) "
                           "VALUES (?,?,?)", (user["id"], user_id, mid))
            db.commit()
    return redirect(url_for("messages"))


@app.route("/messages/group/<int:group_id>/leave", methods=["POST"])
@login_required
def group_leave(group_id):
    """Delete a group chat = leave the group. The leaver's membership
    and read marker go — the same end-state as the creator removing
    them — while their past messages stay in the thread under their
    name. If the creator leaves, the group carries on unchanged
    (nobody inherits manage rights). If the last member leaves, the
    empty group and its messages are deleted outright."""
    user = current_user()
    db = get_db()
    member = db.execute(
        "SELECT user_id FROM group_members WHERE group_id = ? AND user_id = ?",
        (group_id, user["id"])).fetchone()
    if not member:
        return redirect(url_for("messages"))
    db.execute("DELETE FROM group_members WHERE group_id = ? AND user_id = ?",
               (group_id, user["id"]))
    db.execute("DELETE FROM group_reads WHERE group_id = ? AND user_id = ?",
               (group_id, user["id"]))
    remaining = db.execute(
        "SELECT COUNT(*) AS n FROM group_members WHERE group_id = ?",
        (group_id,)).fetchone()["n"]
    if remaining == 0:
        db.execute("DELETE FROM group_messages WHERE group_id = ?", (group_id,))
        db.execute("DELETE FROM group_reads WHERE group_id = ?", (group_id,))
        db.execute("DELETE FROM group_conversations WHERE id = ?", (group_id,))
    db.commit()
    return redirect(url_for("messages"))


@app.route("/api/messages/group/<int:group_id>/updates")
@login_required
def group_conversation_updates(group_id):
    """JSON feed for an open group thread: messages after ?after=<id>,
    oldest first, each with its sender. Fetching counts as viewing, so
    the group is marked read for the viewer — same as the 1:1 feed."""
    user = current_user()
    db = get_db()
    member = db.execute(
        "SELECT user_id FROM group_members WHERE group_id = ? AND user_id = ?",
        (group_id, user["id"])).fetchone()
    if not member:
        return jsonify({"messages": [], "own_last_read": False})
    after = request.args.get("after", 0, type=int) or 0
    rows = db.execute(
        "SELECT gm.*, u.name AS sender_name FROM group_messages gm "
        "JOIN users u ON u.id = gm.sender_id "
        "WHERE gm.group_id = ? AND gm.id > ? ORDER BY gm.id ASC",
        (group_id, after)).fetchall()
    _mark_group_read(db, user["id"], group_id)
    out = []
    for r in rows:
        dt = _msg_dt(r["created_at"])
        item = {"id": r["id"], "mine": r["sender_id"] == user["id"], "body": r["body"],
                "clock": _msg_clock(dt), "day": _msg_day_label(dt),
                "sender_id": r["sender_id"], "name": r["sender_name"] or ""}
        if r["is_voice"]:
            item["voice"] = {"duration": r["duration"] or 0,
                             "src": url_for("message_audio", thread="group",
                                            message_id=r["id"])}
        if not item["mine"]:
            item["ava"] = _avatar_html(r["sender_id"], 28)
        out.append(item)
    return jsonify({"messages": out, "own_last_read": False})


@app.route("/messages/group/<int:group_id>/voice", methods=["POST"])
@login_required
def group_conversation_voice(group_id):
    """Send a voice note in a group thread — members only; storage and
    fan-out mirror conversation_voice / the group text send."""
    user = current_user()
    db = get_db()
    group = db.execute("SELECT * FROM group_conversations WHERE id = ?",
                       (group_id,)).fetchone()
    member = group and db.execute(
        "SELECT user_id FROM group_members WHERE group_id = ? AND user_id = ?",
        (group_id, user["id"])).fetchone()
    if not group or not member:
        return jsonify({"ok": False}), 400
    parsed = _voice_upload()
    if parsed is None:
        return jsonify({"ok": False}), 400
    raw, mime, duration = parsed
    if USE_POSTGRES:
        cur = db.execute("INSERT INTO group_messages (group_id, sender_id, body, is_voice, duration) "
                         "VALUES (?,?,?,?,?) RETURNING id",
                         (group_id, user["id"], VOICE_MESSAGE_BODY, 1, duration))
        new_msg_id = cur.fetchone()["id"]
    else:
        cur = db.execute("INSERT INTO group_messages (group_id, sender_id, body, is_voice, duration) "
                         "VALUES (?,?,?,?,?)",
                         (group_id, user["id"], VOICE_MESSAGE_BODY, 1, duration))
        new_msg_id = cur.lastrowid
    db.execute("INSERT INTO message_audio (thread, message_id, data, mime) VALUES ('group',?,?,?)",
               (new_msg_id, base64.b64encode(raw).decode(), mime))
    db.commit()
    row = db.execute("SELECT created_at FROM group_messages WHERE id = ?",
                     (new_msg_id,)).fetchone()
    dt = _msg_dt(row["created_at"]) if row else None
    thread_url = (request.host_url.rstrip("/")
                  + url_for("group_conversation", group_id=group_id))
    _notify_group_message_bg({"id": user["id"], "name": user["name"]},
                             group, VOICE_MESSAGE_BODY, thread_url)
    return jsonify({"ok": True, "id": new_msg_id,
                    "clock": _msg_clock(dt), "day": _msg_day_label(dt),
                    "duration": duration,
                    "src": url_for("message_audio", thread="group", message_id=new_msg_id)})

# ---------------------------------------------------------------- PWA
PWA_ICON_SVG = (
    "data:image/svg+xml,"
    "%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 512 512'%3E"
    "%3Crect width='512' height='512' rx='112' fill='%230f172a'/%3E"
    "%3Ctext x='256' y='352' font-size='300' text-anchor='middle'%3E%E2%9C%88%EF%B8%8F%3C/text%3E%3C/svg%3E"
)

ICON_512_B64 = "iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAYAAAD0eNT6AAAUn0lEQVR4nO3dS5obx44G0JS/O7dn9hrs/S9FXoM8k1egHpTZYkkkKx/xQADnjLpHNxmMBH4iouRPGyH9+vuf32Y/A0AL//7z96fZz8DPfCmTaPAAbwSEOSz6AJo9wDFCQX8WuAMNH6AtgaA9C9qAhg8wlkBwnQU8SdMHiEEYOMeiHaDpA8QmDOxnoT6g6QOsSRh4zeI8ofED5CAIPGZR7mj6ALkJA99ZiE3jB6hGECgeADR+gNoqB4GSH1zjB+BexSBQ6gNr/AC8UikIlPigGj8AR1QIAr/MfoDeNH8AjqrQO9ImnApfHgD9ZZ0GpPtQGj8APWQLAqmOADR/AHrJ1mNSpJlsXwoAsWWYBiw/AdD8ARgtQ+9ZOgBk+AIAWNPqPWjJEcbqiw5ALiseCSw3AdD8AYhmxd60VABYcYEBqGG1HrXEyGK1RQWgthWOBMJPADR/AFazQu8KHQBWWEAAeCR6DwsbAKIvHAB8JHIvCxkAIi8YABwRtaeFCwBRFwoAzorY20IFgIgLBAAtROtxYQJAtIUBgNYi9boQASDSggBAT1F63vQAEGUhAGCUCL1vagCIsAAAMMPsHjgtAMz+4AAw28xeOCUAaP4A8GZWTxweADR/AHhvRm8cGgA0fwB4bHSPHBYANH8AeG1krxwSADR/ANhnVM+c/u8AAADjdQ8Afv0DwDEjemfXAKD5A8A5vXtotwCg+QPANT17qTsAAFBQlwDg1z8AtNGrpzYPAJo/ALTVo7c2DQCaPwD00brHugMAAAU1CwB+/QNAXy17bZMAoPnDmr5++Tz7EYCDWvVcRwAAUNDlAODXPwCM1aL3mgBAUbfxv2MAqOlSAPDrHwDmuNqDTwcAzR8A5rrSix0BAEBBpwKAX/+wth/P/d0DgHWd7ckmAABQ0OEA4Nc/AMRypjebAABAQYcCgF//ABDT0R5tAgDFPLvw5yIg1LI7APj1DwCxHenVJgAAUNCuAODXPwCsYW/PNgGAQj4653cPAOoQAACgoA8DgPE/AKxlT+82AQCAgl4GAL/+AWBNH/VwEwAoYu8FPxcBoQYBAAAKehoAjP8BYG2verkJAAAUJABAAUfP9d0DgPweBgDjfwDI4VlPNwEAgIIEAAAo6KcAYPwPuZw9z3cPAPJ41NtNAACgIAEAAAoSAACgoHcBwPk/AOT0Y483AYDErl7kcxEQ8hIAAKAgAQAACvr/AOD8HwByu+/1JgCQVKvze/cAICcBAAAKEgAAoCABAAAK+mXbXAAEgCpuPd8EABJqfXHPRUDIRwAAgIIEAAAoSAAAgIIEAEim13m9ewCQiwAAAAUJAABQ0C/+DQAAqOXX3//8ZgIAAAUJAJBI74t6LgJCHgIAABQkAABAQQIAABQkAEASo87n3QOAHAQAAChIAACAggQAAChIAACAggQASGD0xTwXAWF9AgAAFCQAAEBBAgAAFCQAwOJmnce7BwBrEwAAoCABAAAKEgAAoCABAAAKEgBgYbMv4s3+3wfOEwAAoCABAAAKEgAAoCABABYV5fw9ynMAxwgAAFCQAAAABQkAAFCQAAALinbuHu15gI8JAABQkAAAAAUJAABQkAAAAAUJALCYqBfuoj4X8JgAAAAFCQAAUJAAAAAFCQCwkOjn7NGfD/hOAACAggQAAChIAACAggQAAChIAIBFrHLBbpXnhOoEAAAoSAAAgIIEAAAoSACABax2rr7a80JFAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAAEBBAgAAFCQAQHBfv3ye/QinrPrcUIUAAIGt3kRXf37I7NOvv//5bfZDAO9lbJy//fHX7EcA7pgAQDAZm/+25f1csCoTAAiiUoM0DYD5TAAggErNf9vqfV6IyAQAJtIITQNgFhMAmETzf2MdYA4TABhMw3vONADGMQGAgTT/16wPjGMCAANobMeZBkBfAgB0pPFfJwhAH44AoBPNvw3rCH2YAEBjGlY/pgHQjgkANKT592V9oR0TAGhAYxrPNACuMQGAizT/Oaw7XGMCACdpQHGYBsBxJgBwguYfi+8DjjMBgAM0mvhMA2AfEwDYSfNfg+8J9jEBgA9oKOsyDYDnTADgBc1/bb4/eM4EAB7QOPIxDYD3BAC4o/HnJwjAG0cA8B/NvwbfM7wxAaA8DaEu0wAqMwGgNM2/Nt8/lZkAUJLCz49MA6jGBIByNH8esS+oxgSAMhR49jINoAITAErQ/DnCfqECEwBSU8i5yjSArEwASEvzpwX7iKxMAEhHwaYX0wAyEQBIQ+NnFEGADBwBkILmz0j2GxmYALA0hZjZTANYlQkAy9L8icA+ZFUmACxHwSUq0wBWYgLAUjR/IrM/WYkJAEtQWFmNaQDRmQAQnubPiuxbojMBICwFlCxMA4jIBICQNH8ysZ+JyASAUBRKsjMNIAoTAMLQ/KnAPicKEwCmUxCpyjSAmQQAptH44Y0gwAyOAJhC84fvvA/MYALAUAodvGYawCgmAAyj+cPHvCeMYgJAdwoanGMaQE8mAHSl+cN53h96MgGgC4UL2jINoDUTAJrT/KE97xWtmQDQjAIFY5gG0IIJAE1o/jCO940WTAC4RCGCuUwDOMsEgNM0f5jPe8hZJgAcpuBATKYBHCEAsJvGD2sQBNjDEQC7aP6wDu8re5gA8JJCAmszDeAZEwCe0vxhfd5jnjEB4CcKBuRkGsA9EwDe0fwhL+8390wA2LZNYYBqTAMwAUDzh4K895gAFKYAANtmGlCVCUBRmj9wox7UZAJQjBcdeMU0oA4TgEI0f+Aj6kQdJgAFeKGBM0wDchMAEtP4gRYEgZwcASSl+QOtqCc5mQAk40UFejINyMMEIBHNH+hNncnDBCABLyQwg2nA2kwAFqf5A7OoP2szAViUFw+IxDRgPSYAC9L8gWjUpfWYACzECwaswDRgDSYAi9D8a/rtj7+WLaYrPzvXqFdr+N/sB+A1L1JNmRrn7bPYy7Xcvu9MezkbASAoxbKmzMVSEKhJEIhLAAhIgaylWmG8/7z2eh1fv3wut9ejEwACUQxrUQxNBaoxDYjFJcAgFMA6XI77mTWpRb2LwQRgMi9CDZrbPo4H6jANmM8EYCIFLj+/bM+zdjWog/OYAExgw+encbXjnkB+pgFzmAAMpojl5ldrP9Y2P/VxLBOAQWzsvDSlsdwTyM00YBwTgAEUqZz8Ip3Pd5CXutmfCUBHNnBOGk487gnkZBrQlwDQiUKUiwK0BscDOflXBPsQABpTdHJRdNZlKpCLaUB7AkAjikwuikwegkAugkA7LgE2oLDk4VJZXr7bXNTd60wALrABc9AUanFPIA/TgGtMAE5SONbnFyH2QA7q8TkmAAfZaOtT8PmRewLrMw04zgTgAMVhbX7t8RF7ZH3q9H4mADvYUOtSzDnDPYG1mQbsYwLwAS//mvySoxV7aV3q92smAE/YOGtSqOnFPYE1mQY8JwA84AVfixebkRwPrMk/J/wzAeCOl3ktXmZmMxVYi2nAe+4A/McLvA5nskRjT65FvX9TfgJgI6xDgSU6E4F1mAYIANtvf/zlZQ2s8svJutwTWEP1+uIIYLMJIjJSJQt7OSbfiQkAwXgpycrxANEIAP9xFDCPpk8ljgfmU3PeOAK4Y1OMZTRKdd6B8az3dwLAD2yO/hQ9eM87MYY1fk8AeMAm6UORg9e8I/1Y15+5A/CEOwFteOngOPcE2lKHHhMA6MILB2346wF6cQTwgiZ2nBEm9OHdOseaPWcC8AFHAR/zgsE4jgf2U5teMwHYwSZ6zC8SmMs7+Jx1+ZgAsJPN9J2iA7F4J9+zFvsIAAdU31SKDMTmHVWnj3AHgJe8TLAe9wTYwwTgoCoN0S8JyKHSu1zlc7YiAJyQeZNVKhZQSfZ3O/Nn68URwEmZ/jzQiwN1ZDweUMPOMQG4YPVNl/0XAfBahhqw+vPPZAJQkBcGuOefG67JBOCilZpphrQP9LNajVjpWSMyAWgg8n0ALwhw1Ar3BNS260wAGom2GVdL8kBMEWtJtOdZlQDQUIRNGfFlBdYXpbZEeIYsBIDGZm3OKC8nkNvMWqPGteUOwMK8DMAsK9wT4DUTgA56N2a/9oFIRtQkNa89AaCTHptV4wci61Wj1L0+HAF01OLPA218YDUtjwfUwH5MADo7u3n92gcyuFLL1MC+BIABjmxijR/I6GhtUwf7cwQQhM0OVOC/OxCHADDIo/sAmj5Q1at7AmrjGI4ABrptamN+gO/ua6LaOI4AMJjNDfCY+jiWAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABQkAAFCQAAAABX369fc/v81+COCxr18+z36Ey37746/ZjwA8IABAQBka/48EAYjFEQAEk7H5b1vezwWrMgGAICo1SNMAmM8EAAKo1Py3rd7nhYhMAGAijdA0AGYRAGACjf9nggCM5QgABtP8H7MuMJYJAAyiwe1nGgD9mQDAAJr/MdYL+jMBgI40sutMA6APAQA60PjbEwSgLUcA0Jjm34d1hbY+bdu2mQLAdRrUOKYBcM2///z96X+zHwJWp/GPd1tzQQDOcwQAF2j+c1l/OM8EAE7QeOIwDYBzTADgIM0/Jt8LHGMCADtpMPGZBsB+AgB8QONfjyAAH3MEAC9o/mvz/cFzn27/h38LAL7TOPIxDYA3//7z96dtMwGAn2j+Ofle4T13AOA/GkR+7gbAdwIA5Wn89QgC4AiA4jT/2nz/VPbp/v9xEZAqFH5+ZBpABbcLgNtmAkBBmj+P2BdU4w4AZSjwfMTdACoRAEhP4+coQYAK3h0B3J8NQAaaP1fYP2TyY483ASAlhZtWTAPIyiVA0tH86cG+IhsBgDS+fvmcskiv+stz1ed+Jeseo6aHZ/7+PQBWkrUg3zfQFT/j6s+/R8aQQ06P7viZALA0jWUN2T7PTdb9Rw0uAbKkrIU3a6Pctu+fLdt355Igq3o4AfDngESWrYFs21vzqNJAsn7WjPuSHJ71dBMAlpGxwGZshHtlnAiYBrASdwAIL+vNa03iTcZ1yLpnyeVpAHAMQAQZi2jWEfgVWdck4/5lLa96uSMAQspYODM2uNYcC8A4jgAIJevoVPE/JuN6Zd3brOtlAHAMwEgZi2PW0fYIWdcu4z4npo96uCMApstYEDM2rlkcC0AfHx4BmALQU6aifqOo95FxXTPuf2LY07tNAJgiY+HL2KCiMQ2AdgQAhspUuG8U7vEEAbhu118BOAaghUzF+kaxnivj+md8Txhrb8/e3dj9J4I5K2NBm9F4VlpH69NGxoBDf3sDwO5/B8AUgDOyFeWsf5qWQcbvJtv7Q39HevWhpm4KwF4ZC1eE5rLCulqnPiKsK/F1CwDbJgSwX5YiHK3wRl5Xa9VHtHUlpqOTegGArlYuwJGLbsR1tV59RF5XYjkaAA7/twDcBeCIVYtX9OeO9nzRnudH0Z/vmVWfm/HO9OZTzdwUgKNW+QW2YsGdubbWq58V15Z5hgWAbRMCOC5y4VVs67EfyeLsZN5/DpjyFNuafO9Ud+k83xSAoyL96tIAuLEvWdWVe3mXL/QJARw1u9gqsDxjb7KSq5fyBQCmmFFoFVf2sj9ZwdUAcPkOgD8L5IzRxU5x5Qj7k+ha9N4mzdsUgLN6/9JSWLnKHiWiMAFg24QAzutRYBVVWrNPiaLV5L3ZnwE6CuCs1kVQUaUH+5QIWvbapk3bFIArrv7CUlAZxV5llrABYNuEAK45U1gVU2axXxmp9aS9+b8E6CiAkRRTZrL/GKVHb+3WrE0COGvPryqFl2jsW3rp9cNaACCkZ8VUASU6e5fWegWAbv8xIEcBXPGoWCqgrMDepaWevbR7kzYJ4IqvXz4rnizL/uWK3j+kh/xKFwIAYL8RU/RuRwAAQFxDAoD7AACwz6ieOWwCIAQAwGsje+XQIwAhAAAeG90jh98BEAIA4L0ZvXHKJUAhAADezOqJ0/4KQAgAoLqZvXDqnwEKAQBUNbsHTv93AGYvAACMFqH3TQ8A2xZjIQBghCg9L0QA2LY4CwIAvUTqdWECwLbFWhgAaClajwsVALYt3gIBwFURe1u4ALBtMRcKAM6I2tNCBoBti7tgALBX5F4WNgBsW+yFA4BXovew0AFg2+IvIAD8aIXeFf4B7/36+5/fZj8DADyzQuO/CT8BuLfSwgJQy2o9aqkAsG3rLTAA+a3Ym5Z74HuOBACYacXGf7PcBODeygsPwNpW70FLB4BtW/8LAGA9GXrP8h/gniMBAHrK0Phvlp8A3Mv0xQAQS7Yek+rD3DMNAKCFbI3/JuWHuicIAHBG1sZ/k+oI4JHsXyAA7VXoHek/4D3TAABeqdD4b8p80HuCAAD3KjX+m3If+J4gAFBbxcZ/U/aD3xMEAGqp3Phvyi/APUEAIDeN/zsL8YQwAJCDpv+YRfmAIACwJo3/NYtzgDAAEJumv5+FOkkYAIhB0z/HojUgDACMpelfZwE7EAgA2tLw27OgAwgEAMdo+P1Z4EmEAoA3mv0cFj0oAQHIQoOP6f8AwcwqJAZocdMAAAAASUVORK5CYII="
ICON_192_B64 = "iVBORw0KGgoAAAANSUhEUgAAAMAAAADACAYAAABS3GwHAAAGsklEQVR4nO3dTVrbSBSF4WuensMM1gD7XwpZA5mRFZAB7cQxQpZUVfenzveOujOwZdU5dUsQwsmSuX98/oi+Bozz6+ePU/Q1XAq9GMIOs9hSuL8xocca7zK4vRnBxx5eRRj+JgQfLUYXYdiLE3z0NKoI3V+U4GOk3kW46/lihB+j9c5YlzYRfEToMQ2aJwDhR5Qe2WsqAOFHtNYMHi4A4UcWLVk8VADCj2yOZnJ3AQg/sjqSzV0FIPzIbm9GNxeA8KOKPVndVADCj2q2ZvZmAQg/qtqS3a5/FQKoZrUA7P7jvb+9Rl/C1G5l+NsCEH7MYi3LHIEgbbEA7P4+zscfjkHjfZdpJgCkfSkAuz9mtZRtJgCk/VMAdn8/1+d+ngN8XGecCQBpfwrA7g8Vl1lnAkAaBQjAeT+POzOOP1lQDD/nzDMBII0CQBoFcMYxJxcKAGl3PADnwoTwc//4/MEEgDQK4IjdPR8KAGkUICEmhR8KAGkUwAm7ek4UANIoAKRRgKQ4MvmgAA4Ic14UANIoAKRRAEijAIO1nP95dhiPAkAaBYA0CgBpFGCgHmd4ngPGogCQRgEgjQJAGgWANAoAaRQA0igApFEASKMAkEYBII0CQBoFgDQKAGkUANIoAKRRAEijAJBGASCNAkAaBYA0CgBpFADSKACkUYBBev57PvzbQOOc7h+fP6IvYiajw/rw9DL09dUwATry2KmZBn0xATqICiXToB0ToFHkjsw0aMcEOChb+JgGxzABDsgWfrOc11QBE2CHKiFjGmzHBNioSvjNal1rNCbADdXDxDRYxwRYUT38ZnN8hpGYAAtmDQ3T4CsmwJVZw28292c7ignwP7VwMA0+UQDTC/8l9SJIF0A5+JeUSyBbAML/lWIR5ApA8NeplUCqAIR/O5UiSBSA4B+jUILpC0D4281chGkLQPD7mrUEUxaA8I8zWxGmKgDB9zFTCaYpAOH3N0MRyheA4MeqXoLSBSD8eVQtQskCEPy8qhWh3M8DEP7cqq1PmQlQ7caixjQoMQEIf00V1i31BKhwA7FN1mmQdgJUDv/D00vXBe/9ehGyrud/0RdwLeuN2mJ0SM+vX/Uena87U5lTTYCqC+u9Q1efCJnWOcUEyHRD9ogOYeWJkGUahBeg2uJFL9iSy2uqdj/f315D72lYAaotVMbgL6k4FSKnQcgzQKXFqXrernjdEblwnQBVgl8tOGuqHY+8p4HbBKhw8yvumntU+nxeeRk+AaoEX0mV5wSPaTC8AA9PLylvtFrol1Q4Ho1eJ5cjUKawVToGeMp4XzyuJ/z7AF6yLW5WWY5H0z0ERwUw485Wgcp9c50AXs8DCgvnJeI5wXP93L8RNvLDqexaUTzur/f6TfEMQOh9jXpOiFjHkAL0OAoR+ng9j0dR6xn28wBHPzDHnJxa1iVyPUN/IGbPByf4NVRbp/TPAJVuJv7a+pwQvb7hBVh6Hoi+Kehn7Tkhwzqn+Jng842oNj6xz+X6ZlnnFAUwy3NDMF6mtU5TACACBYA0CgBpFADSKACkUQBIowCQRgEgjQJAGgWANAoAaRQA0igApFEASKMAkEYBCoj+ZwpnlvoXZVc1MrCZfphkBkyAzkbv1kyDvpgAnUQEk2nQjgI0it6RKUEbCtAgOvyXKMIxFOCATMG/RhH2OZmZUYJtMgf/EiXY5tfPHye+CrRRlfCbfV5rpeuNRAFuqBymqtftiQKsmCFAlQvsgQIsmDE0s32eXk7n/+BBWCckPCR/PgCbMQH+yPz7rnoHdsYJd1T47weIljn4S6/b83rf317lp8Hp8n+UjkEjdsDrMPV6j6WQViluRufjj5noEWhEeLwD1Ps9VY9Ep+s/mHkKeO+aIyfAiPfZ+n6VXe7+ZkIToGdIsv0qJ6bBcV8mgNlcUyB6d4z4BdK9yz6L693fTKAAZn0C0RqEvdfQI3hVf3v7KJsLYEYJzqqHQPVzX1sKv5nQM8CRBZ0hBEeeD2b43Ft9OwHM5psCZtt2xJkDoPj5v9v9zW4UwEyrBLMt/BqVe7AWfjOhI9ClpUWebeFv4R58ujkBzOacAmb8XZizWe/Drd3fbGMBzOYtAea0JfxmO45AW18QiLYnq7ueASgBstub0d0PwZQAWR3J5qGvAlECZHM0k4e/DEoJkEVLFpu+D0AJEK01g83fCKMEiNIje13Dy/cK4KHnptv1r0IwDTBa74wNCyzTAD2N2lyH79gUAS1GnyrcjiwUAXt4Hafdz+wUAWu8nyNDH1opA8xiv3iS7qs2lGJu2b5S+BvOBqp+PFI98QAAAABJRU5ErkJggg=="
ICON_APPLE_B64 = "iVBORw0KGgoAAAANSUhEUgAAALQAAAC0CAYAAAA9zQYyAAAGFElEQVR4nO3dQXrTShBF4Xa+N4cZrAH2v5RkDcksWQEMwEQvkeyWVNVVdfv8C4gl9aEoYidcWgJfvv34FX0NOO/t5ekSfQ0hF0DAc4gIfNgLEvHcRsXt+iJEjDWecbt8YUJGD4+wH6y/IDGjl0crZn9CCBlnWE1rkwlNzDjLqqFTfyoIGR7OTOvDE5qY4eVMW4eCJmZ4O9rY7qCJGaMcaW1X0MSM0fY21x00MSPKnva6giZmROtt8G7QxIwselo0f+sbiHQzaKYzsrnX5GbQxGzr9fkx+hJk3GqTlQNSVoNmOiO7rUY/BU3M9q7rBmuHrbVWWTkg5X9BM51RzcdmmdCQQtDO2JvH+hc068YYBG5v2S4TGlIIGlIeWmPd8MJ6Mc61YSY0pBB0ACa3H4KGlAf2Zx9M4fG+fPvxiwkNKQQNKQQdhJXEB0FDCkE7YPrGIWhIIehATHJ7BA0pBG2MqRuLoCGFoCGFoIOxotgiaEPEGY+gIYWgIYWgIYWgjZzZn9m97RA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBC0AYtfQ8CvMrBB0CdZhkjU5134n2SP8Y7v6/efrl9fFRP6gBGTlGl9DBN6h6jImNb9mNCdIicm07ofE/qObDExrW8j6A3ZQv6IsNexcqzIHnNrNa4xAhN6oWokTOt3TOi/qsbcWu1rtzb9hFaLYfZpPfWEVou5Nc172mPKCT3Loc84raeb0LPE3Npc93o1zYSe8XCXZpnW8kHPHvJH6mFLrxzE/Jn6M5Gc0OqHZkVxWstNaGLup/isZCa04uGMpDKtJSY0MZ+n8gxLT2iVQ8im8rQuGTQhj1Ex7HIrBzGPU/FZl5nQFR+ukirTusSEJuZ4Vc4g9YSu8hBnk3lap53QxJxX5rNJN6EzPyx8lm1apwq6WszLwzx77ZZfa7RMUf8XfQGtcYBbX7/Kc7leZ4awQ4OucmBXow+MsPcLC7rKIWWYOtXWkdfnx7DnNjzoCgfSWo6Q11SZ2lHTeui37bIfQmt/DiBrzEtVrnP0mQ+Z0NlDrhDGlgrryMhp7T6hsz7k1upMuV7Z72dEC24TOnvIyjLv2d7T2i3or99/pnqg6hGvybqOeJ6F68qRIaLsfw2PkuU5eF+D+w4d9RCzHGA2kc9lxOumeOvbEhH3ybxnnzEkaO99moiPG7VnjzqjYW+seNwQa4Utr+c58oyGvlNodWOE7Mvy+Y4+p+E79NH1g4DHO7uORJxZyI9g7blRpnEOe89hmk/b9SLinLJ/dyQs6LXVg4jruLWORJ5j6E99X2+ctaK25flFn2P4rzGIfgCwk+Esw4MGLBE0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBA0pBC0AYuf3sj6EyDVpPpPg6rxijDD54qrYkIf5DlRmdbHMaF3Gh0b03ofgu4UPTUJuw8rR4fomLNcQwVM6BuyRsS03saE3pA15tZyX1u0S2utMaXfVYuFaf3u7eXpkvZXgY1WLeSrDP8dcSasHK1uzEsK92Bh6gmtFgHT+u+Efnt5ukRfyGhqMS8p39uWa8PTrRyvz4/mB24xEa2nqsd9VjDNyuFxuNYRevzu5dnWkH8TWnnt8JjInoF4fH3lab1sV3rlyLpeRL3WDGuIbNDVpvLI11WO+tOaUf1dw8iJfPS1R7yGxWtn9HFVlgu6NZtDP3rQe1971OtYvnYmd4NujairHPQM93jL2jcyNr+zMWPUVQ95lvtc2vqunHTQrfUdtsIBtzbXve4OujX9qFUO9yP1+731nsnNb9upvNmydpAqh7tG+X7vNXk3WJUp3dqfyaVysL3U7vl00K1pRY26ejaGrncKVVYP1NXbYPdb30SNKHva2/VZDqLGaHub2/3hJKLGKEdaO/RpO6KGt6ONHf74KFHDy5m2TKLk23qwYDEkTT7gz7TGWVYNmYfItMYe1sPQ/EewmNbo5dGKa3xMa6zxHHrDpilxz23U39wh6wFxzyFi/Uyx7xK4hgz/fvoNWm2VA1VuY00AAAAASUVORK5CYII="

@app.route("/icon-192.png")
def icon_192():
    import base64
    return Response(base64.b64decode(ICON_192_B64), mimetype="image/png")

@app.route("/icon-512.png")
def icon_512():
    import base64
    return Response(base64.b64decode(ICON_512_B64), mimetype="image/png")

@app.route("/apple-touch-icon.png")
def apple_touch_icon():
    import base64
    return Response(base64.b64decode(ICON_APPLE_B64), mimetype="image/png")

@app.route("/manifest.json")
def manifest():
    return jsonify({
        "name": "BtwnFlghts",
        "short_name": "BtwnFlghts",
        "start_url": "/",
        "display": "standalone",
        "background_color": "#071B2E",
        "theme_color": "#071B2E",
        "icons": [{"src": "/icon-192.png", "sizes": "192x192", "type": "image/png"},
                  {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png"},
                  {"src": PWA_ICON_SVG, "sizes": "any", "type": "image/svg+xml"}],
    })

SW_JS = """const CACHE = "btwnflghts-v1";
const CORE = ["/static/airports.json", "/offline", "/manifest.json"];
self.addEventListener("install", (e) => {
  e.waitUntil(caches.open(CACHE).then((c) => c.addAll(CORE)).then(() => self.skipWaiting()));
});
self.addEventListener("activate", (e) => {
  e.waitUntil(caches.keys()
    .then((ks) => Promise.all(ks.filter((k) => k !== CACHE).map((k) => caches.delete(k))))
    .then(() => self.clients.claim()));
});
self.addEventListener("fetch", (e) => {
  const u = new URL(e.request.url);
  if (u.origin !== location.origin || e.request.method !== "GET") return;
  if (u.pathname.startsWith("/api/")) return; // live data only: never serve the poller a cached answer
  if (e.request.mode === "navigate") {
    e.respondWith(fetch(e.request).catch(() => caches.match("/offline")));
    return;
  }
  e.respondWith(
    caches.match(e.request).then((hit) => {
      const net = fetch(e.request).then((res) => {
        if (res.ok) {
          const cp = res.clone();
          caches.open(CACHE).then((c) => c.put(e.request, cp));
        }
        return res;
      }).catch(() => hit);
      return hit || net;
    })
  );
});
self.addEventListener("message", (e) => {
  const d = e.data || {};
  if (d.type !== "pcc-notify") return;
  const title = d.title || "BtwnFlghts";
  const options = { body: d.body || "", tag: "pcc", data: { url: d.url || "/" } };
  e.waitUntil(self.registration.showNotification(title, options));
});
self.addEventListener("push", (e) => {
  let data = {};
  try { data = e.data ? e.data.json() : {}; } catch (err) {}
  e.waitUntil(clients.matchAll({ type: "window", includeUncontrolled: true }).then((list) => {
    const open = list.find((c) => c.visibilityState === "visible");
    if (open) {
      // App is open: wake the page so it rings right away; no banner needed.
      open.postMessage({ type: "pcc-push", url: data.url || "/" });
      return;
    }
    const title = data.title || "BtwnFlghts";
    const options = { body: data.body || "", tag: data.tag || "pcc", data: { url: data.url || "/" } };
    return self.registration.showNotification(title, options);
  }));
});
self.addEventListener("notificationclick", (e) => {
  e.notification.close();
  const url = (e.notification.data && e.notification.data.url) || "/";
  e.waitUntil(clients.matchAll({ type: "window" }).then((list) => {
    for (const c of list) {
      if (c.url.indexOf(self.location.origin) === 0) {
        if ("navigate" in c) { return c.navigate(url).then(() => c.focus()).catch(() => c.focus()); }
        return c.focus();
      }
    }
    if (clients.openWindow) return clients.openWindow(url);
  }));
});
"""

@app.route("/sw.js")
def service_worker():
    return Response(SW_JS, mimetype="application/javascript")

@app.route("/offline")
def offline():
    return page("Offline", None,
                '<div class="card"><h2>You are offline</h2>'
                '<p class="muted">Check your connection and try again.</p>'
                '<p><a href="/">Retry</a></p></div>')


# ------------------------------------------------------------- Crew Lounge
# Redesign (Bobby, 2026-12-25): topic lounges any member can create about
# anything, plus airport lounges added by airport code. A discussion posted
# in a Crew Lounge with an airport code also appears in that airport's
# lounge whenever one exists. Open to all members (no premium gate) with a
# public logged-out preview. Navigation is the wordmark + the Menu tile
# only — no top pill nav, no bottom tab bar.

LOUNGE_CATEGORIES = ["Restaurants", "Hotels", "FBOs", "Transportation",
                     "Crew Meetups", "Things to Do", "Crew Discounts",
                     "Aviation Careers", "General Aviation",
                     "Questions and Advice"]
LOUNGE_ICON_CHOICES = ["💬", "🧭", "🍜", "🌅", "✈️", "🎓",
                       "💪", "🐾", "📚", "💼", "🎶", "☕"]
# A discussion or a comment can carry up to this many photos (Bobby,
# 2026-12-31: multiple pictures per discussion and comment).
LG_MAX_PHOTOS = 4
LOUNGE_PREF_DEFS = [("replies", "Replies to my topics", 1),
                    ("mentions", "When someone mentions me", 1),
                    ("followed", "Updates on followed discussions", 1),
                    ("lounges", "New posts in followed lounges", 0)]
LOUNGE_SORTS = [("latest", "Latest"), ("popular", "Most popular"),
                ("unanswered", "Unanswered"), ("following", "Following"),
                ("saved", "Saved")]


def _lg_get(row, key, default=None):
    try:
        v = row[key]
    except (KeyError, IndexError, TypeError):
        return default
    return default if v is None else v


def _lg_canon_airport(raw):
    """Canonical airport code for the lounge, or None when the code is not
    a real airport. Mirrors check-in: the code must be in the bundled
    dataset; a 4-letter ICAO spelling of a 3-letter airport (KDTW, CYYZ,
    EGLL) resolves to the 3-letter code when both spellings point at the
    same airport."""
    code = (raw or "").strip().upper()
    if not code or code not in AIRPORT_COORDS:
        return None
    if len(code) == 4 and code[1:] in AIRPORT_COORDS:
        a = AIRPORT_COORDS[code]
        b = AIRPORT_COORDS[code[1:]]
        if a[0] == b[0] and a[1] == b[1]:
            return code[1:]
    return code


def _lg_airport_display(code):
    """'DTW — Detroit Metropolitan Wayne County Airport · Detroit, MI'."""
    if not code or code not in AIRPORT_COORDS:
        return ""
    _lat, _lon, city, name = AIRPORT_COORDS[code]
    st = airport_state(code)
    place = f"{city}, {st}" if st else city
    return f"{code} — {name} · {place}"


def _lg_ts(ts):
    dt = _to_device_dt(ts)
    return dt.timestamp() if dt else 0.0


def _lg_ago(ts):
    dt = _to_device_dt(ts)
    if not dt:
        return ""
    now = datetime.now(_device_tz())
    secs = (now - dt).total_seconds()
    if secs < 60:
        return "just now"
    if secs < 3600:
        return f"{int(secs // 60)}m ago"
    if secs < 86400:
        return f"{int(secs // 3600)}h ago"
    if secs < 7 * 86400:
        return f"{int(secs // 86400)}d ago"
    return dt.strftime("%b ") + str(dt.day) + dt.strftime(", %Y")


def _lg_lounge(db, lounge_id):
    if not lounge_id:
        return None
    return db.execute("SELECT * FROM lounges WHERE id=?", (lounge_id,)).fetchone()


def _lg_lounge_title(lounge):
    if lounge["kind"] == "airport":
        return f"{lounge['airport_code']} — {lounge['name']}"
    return lounge["name"]


def _lg_lounge_subtitle(lounge):
    if lounge["kind"] == "airport":
        place = lounge["airport_city"] or ""
        if lounge["airport_state"]:
            place = f"{place}, {lounge['airport_state']}" if place else lounge["airport_state"]
        return f"{place} · An Airport Lounge — open to crew everywhere"
    return f"{lounge['description'] or ''} · A Crew Lounge — open to crew everywhere"


def _lg_badge_html(lounge, big=False):
    cls = "lg-badge lg-badge-big" if big else "lg-badge"
    if lounge["kind"] == "airport":
        return f'<span class="{cls} lg-badge-code">{esc(lounge["airport_code"])}</span>'
    if lounge["icon"]:
        return f'<span class="{cls}">{esc(lounge["icon"])}</span>'
    return ""


def _lg_set_where(lounge):
    """(WHERE fragment, params) over lounge_discussions aliased d for the
    discussions that appear in this lounge: its own, plus — for an airport
    lounge — every Crew Lounge discussion tagged with its airport code."""
    if lounge["kind"] == "airport":
        return ("(d.lounge_id = ? OR (d.airport_code = ? AND d.lounge_id IN "
                "(SELECT id FROM lounges WHERE kind = 'topic')))",
                (lounge["id"], lounge["airport_code"]))
    return ("d.lounge_id = ?", (lounge["id"],))


def _lg_stats(db, lounge):
    where, params = _lg_set_where(lounge)
    members = db.execute(
        "SELECT COUNT(*) AS n FROM lounge_follows WHERE lounge_id=?",
        (lounge["id"],)).fetchone()["n"]
    disc = db.execute(
        f"SELECT COUNT(*) AS n FROM lounge_discussions d "
        f"WHERE d.hidden = 0 AND {where}", params).fetchone()["n"]
    comm = db.execute(
        "SELECT COUNT(*) AS n FROM lounge_comments c "
        "JOIN lounge_discussions d ON d.id = c.discussion_id "
        f"WHERE c.hidden = 0 AND d.hidden = 0 AND {where}", params).fetchone()["n"]
    return {"members": members, "discussions": disc, "comments": comm}


def _lg_pref(db, user_id, key):
    row = db.execute(
        "SELECT enabled FROM lounge_notif_prefs WHERE user_id=? AND pref_key=?",
        (user_id, key)).fetchone()
    if row:
        return bool(row["enabled"])
    return {k: bool(d) for k, _label, d in LOUNGE_PREF_DEFS}.get(key, False)


def _lg_feed(db, lounge, viewer, sort, q):
    """Discussions visible in this lounge, filtered/sorted for the feed."""
    where, params = _lg_set_where(lounge)
    rows = db.execute(
        "SELECT d.id, d.lounge_id, d.user_id, d.title, d.body, d.category, "
        "d.airport_code, d.created_at, u.name AS author_name, "
        "u.position AS author_position, u.aircraft AS author_aircraft, "
        "u.base AS author_base, "
        "(SELECT COUNT(*) FROM lounge_comments c WHERE c.discussion_id = d.id "
        "AND c.hidden = 0) AS comment_count, "
        "(SELECT COUNT(*) FROM lounge_likes l WHERE l.target_type = 'discussion' "
        "AND l.target_id = d.id) AS like_count "
        "FROM lounge_discussions d JOIN users u ON u.id = d.user_id "
        f"WHERE d.hidden = 0 AND {where}", params).fetchall()
    items = [{k: r[k] for k in r.keys()} for r in rows]
    if items:
        marks = ",".join("?" * len(items))
        photos_by_disc = {}
        for r in db.execute(
                "SELECT id, discussion_id FROM lounge_photos "
                "WHERE comment_id IS NULL AND discussion_id IN "
                f"({marks}) ORDER BY id", [d["id"] for d in items]).fetchall():
            photos_by_disc.setdefault(r["discussion_id"], []).append(r["id"])
        for d in items:
            d["photo_ids"] = photos_by_disc.get(d["id"], [])[:LG_MAX_PHOTOS]
    if q:
        ql = q.casefold()
        items = [d for d in items
                 if ql in (d["title"] or "").casefold()
                 or ql in (d["body"] or "").casefold()
                 or ql in (d["author_name"] or "").casefold()]
    if viewer:
        liked = {r["target_id"] for r in db.execute(
            "SELECT target_id FROM lounge_likes WHERE user_id=? "
            "AND target_type = 'discussion'", (viewer["id"],)).fetchall()}
        saved = {r["discussion_id"] for r in db.execute(
            "SELECT discussion_id FROM lounge_bookmarks WHERE user_id=?",
            (viewer["id"],)).fetchall()}
        followed = {r["discussion_id"] for r in db.execute(
            "SELECT discussion_id FROM lounge_discussion_follows "
            "WHERE user_id=?", (viewer["id"],)).fetchall()}
    else:
        liked, saved, followed = set(), set(), set()
    for d in items:
        d["liked"] = d["id"] in liked
        d["saved"] = d["id"] in saved
        d["followed"] = d["id"] in followed
    newest = lambda d: (-_lg_ts(d["created_at"]), -d["id"])
    if sort == "popular":
        items.sort(key=lambda d: (-(d["like_count"] + d["comment_count"]),
                                  -_lg_ts(d["created_at"]), -d["id"]))
    elif sort == "unanswered":
        items = [d for d in items if d["comment_count"] == 0]
        items.sort(key=newest)
    elif sort == "following":
        items = [d for d in items if d["followed"]]
        items.sort(key=newest)
    elif sort == "saved":
        items = [d for d in items if d["saved"]]
        items.sort(key=newest)
    else:
        items.sort(key=newest)
    return items


def _lg_author_line(d):
    bits = [b for b in (_lg_get(d, "author_position"), _lg_get(d, "author_aircraft")) if b]
    line = " · ".join(bits)
    base = _lg_get(d, "author_base")
    if base:
        line = (line + " · " if line else "") + f"Based {base}"
    return line


def _lg_mentions(db, text):
    ids = []
    for uname in re.findall(r"@([A-Za-z0-9_.]{3,20})", text or ""):
        row = db.execute("SELECT id FROM users WHERE username = ?",
                         (uname.lower(),)).fetchone()
        if row and row["id"] not in ids:
            ids.append(row["id"])
    return ids


def _lg_notify_bg(items):
    """Lounge notifications, site rule: push first, email only when no
    push route accepts it — EXCEPT comment notifications, which are
    never emailed (Bobby, 2026-12-30): push or nothing. items are
    (user_id, push_body, url, email_subject, email_body, allow_email)
    with {name} filled in per recipient. Runs in a background thread
    like _notify_message_bg."""
    def _run():
        with app.app_context():
            for uid, push_body, url, subject, ebody, allow_email in items:
                try:
                    db = get_db()
                    u = db.execute("SELECT email, name FROM users WHERE id=?",
                                   (uid,)).fetchone()
                    if not u:
                        continue
                    if _send_push(uid, "BtwnFlghts", push_body, url):
                        continue
                    if not allow_email:
                        continue
                    send_email(u["email"], subject,
                               ebody.replace("{name}", u["name"] or ""))
                except Exception:
                    pass
    threading.Thread(target=_run, daemon=True).start()


def _lg_notify_new_discussion(db, disc, lounge, author_name):
    base = request.host_url.rstrip("/")
    url = f"/lounge/topic/{disc['id']}"
    recips = {}
    for r in db.execute("SELECT user_id FROM lounge_follows WHERE lounge_id=?",
                        (lounge["id"],)).fetchall():
        if _lg_pref(db, r["user_id"], "lounges"):
            recips[r["user_id"]] = True
    if disc["airport_code"]:
        al = db.execute("SELECT id FROM lounges WHERE kind = 'airport' "
                        "AND airport_code = ?", (disc["airport_code"],)).fetchone()
        if al and al["id"] != lounge["id"]:
            for r in db.execute("SELECT user_id FROM lounge_follows "
                                "WHERE lounge_id=?", (al["id"],)).fetchall():
                if _lg_pref(db, r["user_id"], "lounges"):
                    recips[r["user_id"]] = True
    for uid in _lg_mentions(db, (disc["title"] or "") + " " + (disc["body"] or "")):
        if _lg_pref(db, uid, "mentions"):
            recips[uid] = True
    recips.pop(disc["user_id"], None)
    lname = _lg_lounge_title(lounge)
    items = []
    for uid in recips:
        items.append((uid, f"New discussion in {lname}.", url,
                      f"New discussion in {lname} on BtwnFlghts",
                      f"Hi {{name}},\n\n{author_name} started a discussion in "
                      f"{lname} on BtwnFlghts:\n\n\"{disc['title']}\"\n\n"
                      f"Read it at {base}{url}\n\n"
                      "Tip: turn on push notifications in the app (My Profile "
                      "> Push notifications) to get Crew Lounge activity "
                      "instantly - and stop these emails.", True))
    if items:
        _lg_notify_bg(items)


def _lg_notify_new_comment(db, disc, comment_body, commenter_id, commenter_name):
    base = request.host_url.rstrip("/")
    url = f"/lounge/topic/{disc['id']}"
    recips = {}
    if _lg_pref(db, disc["user_id"], "replies"):
        recips[disc["user_id"]] = True
    for r in db.execute("SELECT user_id FROM lounge_discussion_follows "
                        "WHERE discussion_id=?", (disc["id"],)).fetchall():
        if _lg_pref(db, r["user_id"], "followed"):
            recips[r["user_id"]] = True
    for uid in _lg_mentions(db, comment_body):
        if _lg_pref(db, uid, "mentions"):
            recips[uid] = True
    recips.pop(commenter_id, None)
    items = []
    for uid in recips:
        items.append((uid, "New reply in a Crew Lounge discussion.", url,
                      "New reply in the Crew Lounge on BtwnFlghts",
                      f"Hi {{name}},\n\n{commenter_name} replied in the "
                      f"discussion \"{disc['title']}\" on BtwnFlghts:\n\n"
                      f"\"{comment_body[:300]}\"\n\n"
                      f"Read it at {base}{url}", False))
    if items:
        _lg_notify_bg(items)


def _lg_maybe_hide(db, target_type, target_id):
    """A discussion or comment hides at 3 reports, like reviews."""
    n = db.execute("SELECT COUNT(*) AS n FROM lounge_reports "
                   "WHERE target_type=? AND target_id=?",
                   (target_type, target_id)).fetchone()["n"]
    if n >= 3:
        tbl = ("lounge_discussions" if target_type == "discussion"
               else "lounge_comments")
        db.execute(f"UPDATE {tbl} SET hidden = 1 WHERE id = ?", (target_id,))
        db.commit()


def _lg_reported_items(db):
    rows = db.execute(
        "SELECT target_type, target_id, COUNT(*) AS n FROM lounge_reports "
        "GROUP BY target_type, target_id ORDER BY n DESC").fetchall()
    items = []
    for r in rows:
        if r["target_type"] == "discussion":
            t = db.execute(
                "SELECT d.title AS label, d.hidden, u.name AS author "
                "FROM lounge_discussions d JOIN users u ON u.id = d.user_id "
                "WHERE d.id = ?", (r["target_id"],)).fetchone()
        else:
            t = db.execute(
                "SELECT substr(c.body, 1, 80) AS label, c.hidden, "
                "u.name AS author FROM lounge_comments c "
                "JOIN users u ON u.id = c.user_id WHERE c.id = ?",
                (r["target_id"],)).fetchone()
        if not t:
            continue
        reasons = [x["reason"] for x in db.execute(
            "SELECT reason FROM lounge_reports WHERE target_type=? "
            "AND target_id=?", (r["target_type"], r["target_id"])).fetchall()]
        items.append({"target_type": r["target_type"],
                      "target_id": r["target_id"], "n": r["n"],
                      "label": t["label"], "hidden": t["hidden"],
                      "author": t["author"], "reasons": reasons})
    return items


def _lg_insert_id(db, sql, params):
    """INSERT and return the new row id on both backends (psycopg2 has no
    lastrowid, so Postgres uses RETURNING id). Commits."""
    if USE_POSTGRES:
        cur = db.execute(sql + " RETURNING id", params)
        row = cur.fetchone()
        db.commit()
        return row["id"]
    cur = db.execute(sql, params)
    db.commit()
    return cur.lastrowid


def _lg_image_ok(file):
    """True when an uploaded file is a readable image (checked before
    anything is saved, so a photo-only comment or edit never lands
    empty because the file was bad)."""
    if not _PIL_OK or not file or not file.filename:
        return False
    try:
        img = Image.open(file.stream)
        img.verify()
        file.stream.seek(0)
        return True
    except Exception:
        return False


def _lg_save_photo(db, discussion_id, file, comment_id=None):
    """Store one optional lounge photo (a discussion's own photo, or a
    comment's when comment_id is given), resized like review photos."""
    if not _PIL_OK or not file or not file.filename:
        return
    try:
        img = Image.open(file.stream)
        img.verify()
        file.stream.seek(0)
        img = ImageOps.exif_transpose(Image.open(file.stream)).convert("RGB")
        img.thumbnail((1200, 1200))
        buf = io.BytesIO()
        img.save(buf, "JPEG", quality=72)
        db.execute("INSERT INTO lounge_photos (discussion_id, comment_id, data) "
                   "VALUES (?,?,?)",
                   (discussion_id, comment_id,
                    base64.b64encode(buf.getvalue()).decode()))
    except Exception:
        pass


def _lg_save_photos(db, discussion_id, files, comment_id=None, room=None):
    """Save up to `room` (default LG_MAX_PHOTOS) of the uploaded files
    as lounge photos for one discussion or comment, skipping any file
    that is not a readable image. Returns how many were saved."""
    if room is None:
        room = LG_MAX_PHOTOS
    saved = 0
    for f in files or []:
        if saved >= room:
            break
        if _lg_image_ok(f):
            _lg_save_photo(db, discussion_id, f, comment_id=comment_id)
            saved += 1
    return saved


def _lg_photos_html(photo_ids, alt):
    """The thumbnail row for a discussion's or comment's photos: every
    photo is the usual .lg-photo thumbnail inside the wrapping
    .lg-photos row, and each still taps open to the full-size page."""
    if not photo_ids:
        return ""
    return ('<div class="lg-photos">' + "".join(
        f'<a href="/lounge-photo/{pid}" target="_blank" rel="noopener">'
        f'<img class="lg-photo" src="/lounge-photo/{pid}" '
        f'alt="{alt}" loading="lazy"></a>' for pid in photo_ids) + '</div>')


def _lg_topic_card(db, d, viewer, from_lounge_id, lounges_by_id, full=False):
    home = lounges_by_id.get(d["lounge_id"])
    chips = []
    if home:
        if home["kind"] == "airport":
            chips.append(f'<span class="lg-chip lg-chip-air">✈ {esc(home["airport_code"])}</span>')
        else:
            icon = f'{esc(home["icon"])} ' if home["icon"] else ""
            chips.append(f'<span class="lg-chip">{icon}{esc(home["name"])}</span>')
    chips.append(f'<span class="lg-chip">{esc(d["category"])}</span>')
    if d["airport_code"] and not (home and home["kind"] == "airport"
                                  and home["airport_code"] == d["airport_code"]):
        chips.append(f'<span class="lg-chip lg-chip-air">✈ {esc(d["airport_code"])}</span>')
    photo = _lg_photos_html(d.get("photo_ids") or [], "Discussion photo")
    topic_url = f'/lounge/topic/{d["id"]}?from={from_lounge_id}'
    back = f'/lounge/topic/{d["id"]}?from={from_lounge_id}' if full else f'/lounge/{from_lounge_id}'
    if viewer:
        like_cls = "lg-act on" if d["liked"] else "lg-act"
        save_cls = "lg-act on" if d["saved"] else "lg-act"
        actions = (
            f'<form method="post" action="/lounge/topic/{d["id"]}/like" class="lg-act-form">'
            f'<input type="hidden" name="back" value="{back}">'
            f'<button type="submit" class="{like_cls}" title="Like">♥ {d["like_count"]}</button></form>'
            f'<a class="lg-act" href="{topic_url}#lgComments">💬 {d["comment_count"]}</a>'
            f'<form method="post" action="/lounge/topic/{d["id"]}/bookmark" class="lg-act-form">'
            f'<input type="hidden" name="back" value="{back}">'
            f'<button type="submit" class="{save_cls}" title="Bookmark">🔖</button></form>')
        if full:
            fol_cls = "lg-act on" if d["followed"] else "lg-act"
            fol_label = "Following ✓" if d["followed"] else "Follow discussion"
            actions += (
                f'<form method="post" action="/lounge/topic/{d["id"]}/follow" class="lg-act-form">'
                f'<input type="hidden" name="back" value="{back}">'
                f'<button type="submit" class="{fol_cls}">{fol_label}</button></form>')
        if d["user_id"] == viewer["id"]:
            actions += (f'<a class="lg-act lg-act-edit" href="/lounge/topic/{d["id"]}/edit?'
                        f'from={from_lounge_id}">✎ Edit</a>')
        if d["user_id"] != viewer["id"]:
            actions += (f'<a class="lg-act lg-report-link" href="/lounge/report?'
                        f'target_type=discussion&target_id={d["id"]}&'
                        f'back={urllib.parse.quote(back, safe="")}">Report</a>')
        if _is_admin(viewer):
            # Pin Delete topic to the right edge on every card (Bobby,
            # 2026-12-28): Report carries the auto margin, but it only
            # renders on other members' topics — on the admin's own topic
            # the delete form takes the push itself.
            del_cls = "lg-act-form lg-push" if d["user_id"] == viewer["id"] else "lg-act-form"
            actions += (
                f'<form method="post" action="/lounge/topic/{d["id"]}/delete" '
                f'class="{del_cls}" onsubmit="return confirm(\'Delete this '
                f'topic and all of its comments permanently? The lounge and '
                f'its other discussions stay. This cannot be undone.\')">'
                f'<button type="submit" class="lg-act lg-act-danger">Delete topic</button></form>')
    else:
        actions = (
            f'<a class="lg-act" href="/register">♥ {d["like_count"]}</a>'
            f'<a class="lg-act" href="{topic_url}#lgComments">💬 {d["comment_count"]}</a>'
            f'<a class="lg-act" href="/register">🔖</a>')
    body_html = esc(d["body"])
    if not full and len(body_html) > 600:
        body_html = body_html[:600] + "…"
    title_html = (esc(d["title"]) if full else
                  f'<a href="{topic_url}">{esc(d["title"])}</a>')
    return (
        f'<div class="card lg-topic">'
        f'<div class="lg-topic-head">{_avatar_html(d["user_id"], 40)}'
        f'<div class="lg-topic-who"><div class="lg-topic-name">{esc(d["author_name"])}</div>'
        f'<div class="lg-topic-role">{esc(_lg_author_line(d))}</div></div>'
        f'<div class="lg-topic-time">{_lg_ago(d["created_at"])}</div></div>'
        f'<h3 class="lg-topic-title">{title_html}</h3>'
        f'<p class="lg-topic-body">{body_html}</p>'
        f'{photo}'
        f'<div class="lg-chips">{"".join(chips)}</div>'
        f'<div class="lg-actions">{actions}</div></div>')


def _lg_selector_html(db, viewer, selected_id):
    lounges = db.execute("SELECT * FROM lounges").fetchall()
    topics = sorted([l for l in lounges if l["kind"] == "topic"],
                    key=lambda l: l["id"])
    airports = sorted([l for l in lounges if l["kind"] == "airport"],
                      key=lambda l: (l["airport_code"] or ""))
    followed = set()
    if viewer:
        followed = {r["lounge_id"] for r in db.execute(
            "SELECT lounge_id FROM lounge_follows WHERE user_id=?",
            (viewer["id"],)).fetchall()}

    def row(l):
        st = _lg_stats(db, l)
        sel = " on" if selected_id and l["id"] == selected_id else ""
        if l["kind"] == "airport":
            place = l["airport_city"] or ""
            if l["airport_state"]:
                place = f"{place}, {l['airport_state']}" if place else l["airport_state"]
            name_line = f'{esc(l["airport_code"])} — {esc(l["name"])} · {esc(place)}'
        else:
            name_line = esc(l["name"])
        star = "★" if l["id"] in followed else "☆"
        if viewer:
            star_html = (f'<form method="post" action="/lounge/{l["id"]}/follow" '
                         f'class="lg-star-form"><input type="hidden" name="from" '
                         f'value="selector"><button type="submit" '
                         f'class="lg-star{" on" if l["id"] in followed else ""}" '
                         f'title="Follow this lounge">{star}</button></form>')
        else:
            star_html = f'<a class="lg-star" href="/register" title="Follow this lounge">{star}</a>'
        return (f'<div class="lg-lounge-row{sel}">'
                f'<a class="lg-lounge-link" href="/lounge/{l["id"]}">'
                f'{_lg_badge_html(l)}<span class="lg-lounge-meta">'
                f'<span class="lg-lounge-name">{name_line}</span>'
                f'<span class="lg-lounge-sub">{st["discussions"]} discussions · '
                f'{st["members"]} members</span></span></a>{star_html}</div>')

    if viewer:
        create_row = ('<a class="lg-add-row" href="#" '
                      'onclick="lgOpen(\'lgCreateLoungeOverlay\');return false;">+ Create lounge</a>')
        add_airport_row = ('<a class="lg-add-row" href="#" '
                           'onclick="lgOpen(\'lgAddAirportOverlay\');return false;">+ Add airport lounge</a>')
    else:
        create_row = '<a class="lg-add-row" href="/register">+ Create lounge</a>'
        add_airport_row = '<a class="lg-add-row" href="/register">+ Add airport lounge</a>'
    return (
        '<div class="card lg-selector">'
        '<h2 class="lg-group-title">CREW LOUNGES</h2>'
        + "".join(row(l) for l in topics)
        + create_row
        + '<h2 class="lg-group-title">AIRPORT LOUNGES</h2>'
        + "".join(row(l) for l in airports)
        + add_airport_row
        + '<p class="lg-help">Crew Lounges can be about anything — any member '
          'can add a new one here. Tap the star to follow a lounge; followed '
          'lounges surface new posts in your notifications.</p></div>')


def _lg_header_html(db, lounge, viewer, sort, q):
    st = _lg_stats(db, lounge)
    following = False
    if viewer:
        following = bool(db.execute(
            "SELECT 1 AS x FROM lounge_follows WHERE user_id=? AND lounge_id=?",
            (viewer["id"], lounge["id"])).fetchone())
    if viewer:
        start_btn = ('<button type="button" class="lg-primary" '
                     'onclick="lgOpen(\'lgCreateTopicOverlay\')">Start a discussion</button>')
        fol_label = "Following this lounge ✓" if following else "Follow this lounge"
        fol_btn = (f'<form method="post" action="/lounge/{lounge["id"]}/follow" '
                   f'class="lg-follow-form"><button type="submit" class="lg-ghost">'
                   f'{fol_label}</button></form>')
    else:
        start_btn = '<a class="lg-primary" href="/register">Start a discussion</a>'
        fol_btn = '<a class="lg-ghost" href="/register">Follow this lounge</a>'
    rm_row = ""
    can_edit_lounge = (viewer and lounge["kind"] == "topic"
                       and (lounge["created_by"] == viewer["id"]
                            or _is_admin(viewer)))
    if can_edit_lounge or (viewer and _is_admin(viewer)):
        parts = ""
        if can_edit_lounge:
            parts += (f'<a class="lg-act lg-act-edit" '
                      f'href="/lounge/{lounge["id"]}/edit">✎ Edit lounge</a>')
        if viewer and _is_admin(viewer):
            parts += (
                f'<form method="post" action="/lounge/{lounge["id"]}/remove" '
                f'class="lg-remove-form" style="margin:0" '
                f'onsubmit="return confirm(\'Remove this lounge and all of '
                f'its discussions permanently? This cannot be undone.\')">'
                f'<button type="submit" class="lg-remove-btn">Remove lounge</button>'
                f'</form>')
        rm_row = (f'<div class="lg-admin-row" style="display:flex;gap:8px;'
                  f'align-items:center;flex-wrap:wrap">{parts}</div>')
    tabs = []
    for key, label in LOUNGE_SORTS:
        if not viewer and key in ("following", "saved"):
            tabs.append(f'<a class="lg-tab" href="/register">{label}</a>')
        else:
            on = " on" if sort == key else ""
            href = f'/lounge/{lounge["id"]}?sort={key}'
            if q:
                href += f'&q={urllib.parse.quote(q)}'
            tabs.append(f'<a class="lg-tab{on}" href="{href}">{label}</a>')
    return (
        f'<div class="card lg-head">'
        f'<div class="lg-head-top">{_lg_badge_html(lounge, big=True)}'
        f'<div class="lg-head-titles"><h1>{esc(_lg_lounge_title(lounge))}</h1>'
        f'<div class="lg-head-sub">{esc(_lg_lounge_subtitle(lounge))}</div></div></div>'
        f'<div class="lg-stats">'
        f'<div class="lg-stat"><div class="lg-stat-n">{st["members"]}</div>'
        f'<div class="lg-stat-l">Members in this lounge</div></div>'
        f'<div class="lg-stat"><div class="lg-stat-n">{st["discussions"]}</div>'
        f'<div class="lg-stat-l">Discussions</div></div>'
        f'<div class="lg-stat"><div class="lg-stat-n">{st["comments"]}</div>'
        f'<div class="lg-stat-l">Comments</div></div></div>'
        f'<div class="lg-head-actions">{start_btn}{fol_btn}</div>'
        f'{rm_row}'
        f'<div class="lg-head-tools">'
        f'<form method="get" action="/lounge/{lounge["id"]}" class="lg-search">'
        f'<input type="hidden" name="sort" value="{esc(sort)}">'
        f'<input type="text" name="q" value="{esc(q)}" '
        f'placeholder="Search discussions in this lounge…"></form>'
        f'<div class="lg-tabs">{"".join(tabs)}</div>'
        f'</div></div>')


def _lg_rails_html(db, viewer):
    pref_rows = []
    for key, label, _default in LOUNGE_PREF_DEFS:
        on = _lg_pref(db, viewer["id"], key)
        pref_rows.append(
            f'<form method="post" action="/lounge/prefs" class="lg-pref-row">'
            f'<span>{label}</span>'
            f'<input type="hidden" name="pref_key" value="{key}">'
            f'<input type="checkbox" name="enabled" value="1" '
            f'{"checked" if on else ""} onchange="this.form.submit()"></form>')
    rails = (
        '<div class="card lg-rail-card"><h3>Notification preferences</h3>'
        + "".join(pref_rows) + '</div>')
    if _can_moderate_lounge(viewer):
        mod_items = _lg_reported_items(db)
        mod_open = len([i for i in mod_items if not i["hidden"]])
        rails += (
            '<div class="card lg-rail-card"><h3>Moderation</h3>'
            f'<div class="lg-mod-row"><span class="lg-mod-count">{mod_open}</span>'
            '<span>Reported content waiting for review</span></div>'
            '<a class="ghost-btn lg-mod-btn" href="/lounge/moderation">Open moderation queue</a></div>')
    return rails


def _lg_overlays_html(db, selected, form, err, overlay):
    """The three member overlays: Create topic, Create lounge, Add airport
    lounge. `form` repopulates values after a failed POST; `overlay` names
    the one to open on load."""
    form = form or {}
    lounges = db.execute("SELECT * FROM lounges").fetchall()
    topics = sorted([l for l in lounges if l["kind"] == "topic"], key=lambda l: l["id"])
    airports = sorted([l for l in lounges if l["kind"] == "airport"],
                       key=lambda l: (l["airport_code"] or ""))
    sel_id = form.get("lounge_id")
    sel_id = int(sel_id) if sel_id and str(sel_id).isdigit() else (selected["id"] if selected else None)
    opts = []
    for l in topics + airports:
        if l["kind"] == "airport":
            label = f'✈ {_lg_lounge_title(l)}'
        else:
            label = f'{l["icon"]} {l["name"]}' if l["icon"] else l["name"]
        s = " selected" if sel_id and l["id"] == sel_id else ""
        opts.append(f'<option value="{l["id"]}"{s}>{esc(label)}</option>')
    cur_cat = form.get("category", "")
    cat_opts = ['<option value="" disabled' + ("" if cur_cat else " selected") + '>Choose a category</option>']
    for c in LOUNGE_CATEGORIES:
        s = " selected" if c == cur_cat else ""
        cat_opts.append(f'<option value="{esc(c)}"{s}>{esc(c)}</option>')
    cur_icon = form.get("icon", "💬")
    icon_btns = ['<button type="button" class="lg-icon-btn lg-no-icon' +
                 (' on' if cur_icon == "" else "") +
                 '" data-icon="" aria-label="No icon for this lounge">No icon</button>']
    for ic in LOUNGE_ICON_CHOICES:
        icon_btns.append(f'<button type="button" class="lg-icon-btn{" on" if cur_icon == ic else ""}" '
                         f'data-icon="{ic}" aria-label="Use {ic} as the lounge icon">{ic}</button>')

    def err_line(which):
        if overlay == which and err:
            return f'<div class="error lg-form-err">{esc(err)}</div>'
        return ""

    def open_cls(which):
        return " open" if overlay == which else ""

    create_topic = (
        f'<div class="lg-overlay{open_cls("create_topic")}" id="lgCreateTopicOverlay">'
        '<div class="lg-sheet"><h2>Create topic</h2>'
        '<p class="lg-sheet-sub">Start a discussion in a lounge. It stays with that lounge.</p>'
        f'{err_line("create_topic")}'
        '<form method="post" action="/lounge/create-topic" enctype="multipart/form-data">'
        '<label>Lounge</label>'
        f'<select name="lounge_id" id="ctLounge">{"".join(opts)}</select>'
        '<label>Topic title</label>'
        f'<input type="text" name="title" maxlength="110" placeholder="e.g. Best coffee near the crew hotel" value="{esc(form.get("title", ""))}">'
        '<label>Category</label>'
        f'<select name="category">{"".join(cat_opts)}</select>'
        '<label>Airport code (optional)</label>'
        f'<input type="text" name="airport_code" id="ctAirport" maxlength="4" placeholder="e.g. DTW" value="{esc(form.get("airport_code", ""))}" style="text-transform:uppercase">'
        '<div class="lg-airport-suggest" id="ctAirportSuggest"></div>'
        '<div class="lg-airport-match" id="ctAirportMatch"></div>'
        '<div class="lg-airport-err" id="ctAirportErr">That airport code isn’t recognized — check the code and try again, or leave it blank.</div>'
        '<label>Description</label>'
        f'<textarea name="body" rows="4" placeholder="What should crew know? Times, prices, and how to find it help most.">{esc(form.get("body", ""))}</textarea>'
        '<label>Photos (optional)</label>'
        '<label class="lg-file-pick"><span id="ctPhotoLabel">Attach photos of the place</span>'
        '<input type="file" name="photo" accept="image/*" id="ctPhoto" class="lg-photo-input" multiple style="display:none"></label>'
        '<span class="lg-prevs" style="display:none"></span>'
        '<div class="lg-sheet-btns"><button type="button" class="lg-ghost" onclick="lgClose(this)">Cancel</button>'
        '<button type="submit" class="lg-primary">Publish topic</button></div>'
        '</form></div></div>')
    create_lounge = (
        f'<div class="lg-overlay{open_cls("create_lounge")}" id="lgCreateLoungeOverlay">'
        '<div class="lg-sheet"><h2>Create lounge</h2>'
        '<p class="lg-sheet-sub">Any member can add a Crew Lounge about anything. It appears in the selector for everyone right away.</p>'
        f'{err_line("create_lounge")}'
        '<form method="post" action="/lounge/create-lounge">'
        '<label>Lounge name</label>'
        f'<input type="text" name="name" maxlength="48" placeholder="e.g. Crew Pets, Sim & Checkride Talk" value="{esc(form.get("name", ""))}">'
        '<label>Short description</label>'
        f'<input type="text" name="description" maxlength="90" placeholder="What is this lounge for?" value="{esc(form.get("description", ""))}">'
        '<label>Icon (optional)</label>'
        f'<div class="lg-icon-pick" role="group" aria-label="Pick a lounge icon">{"".join(icon_btns)}</div>'
        f'<input type="hidden" name="icon" id="clIcon" value="{esc(cur_icon)}">'
        '<div class="lg-sheet-btns"><button type="button" class="lg-ghost" onclick="lgClose(this)">Cancel</button>'
        '<button type="submit" class="lg-primary">Create lounge</button></div>'
        '</form></div></div>')
    add_airport = (
        f'<div class="lg-overlay{open_cls("add_airport")}" id="lgAddAirportOverlay">'
        '<div class="lg-sheet"><h2>Add airport lounge</h2>'
        '<p class="lg-sheet-sub">Pick an airport — its lounge appears in the selector for everyone right away.</p>'
        f'{err_line("add_airport")}'
        '<form method="post" action="/lounge/add-airport-lounge">'
        '<label>Airport code</label>'
        f'<input type="text" name="airport_code" id="aaAirport" maxlength="4" placeholder="e.g. DTW" value="{esc(form.get("airport_code", ""))}" style="text-transform:uppercase">'
        '<div class="lg-airport-suggest" id="aaAirportSuggest"></div>'
        '<div class="lg-airport-match" id="aaAirportMatch"></div>'
        '<div class="lg-airport-err" id="aaAirportErr">That airport code isn’t recognized — check the code and try again.</div>'
        '<div class="lg-sheet-btns"><button type="button" class="lg-ghost" onclick="lgClose(this)">Cancel</button>'
        '<button type="submit" class="lg-primary">Add airport lounge</button></div>'
        '</form></div></div>')
    airport_data = {}
    for l in airports:
        airport_data[str(l["id"])] = l["airport_code"]
    js = LG_JS.replace("__AIRPORT_LOUNGES__", json.dumps(airport_data))
    return create_topic + create_lounge + add_airport + js


LG_JS = """
<script>
function lgOpen(id){var el=document.getElementById(id);if(el)el.classList.add('open');}
function lgClose(btn){var el=btn.closest('.lg-overlay');if(el)el.classList.remove('open');}
document.querySelectorAll('.lg-overlay').forEach(function(ov){
  ov.addEventListener('click',function(e){if(e.target===ov)ov.classList.remove('open');});
});
document.querySelectorAll('.lg-icon-btn').forEach(function(b){
  b.addEventListener('click',function(){
    document.querySelectorAll('.lg-icon-btn').forEach(function(x){x.classList.remove('on');});
    b.classList.add('on');
    document.getElementById('clIcon').value=b.getAttribute('data-icon');
  });
});
function lgPhotoPreview(input){
  var form=input.closest('form'); if(!form)return;
  var box=form.querySelector('.lg-prevs');
  var lab=input.closest('label');
  var span=lab?lab.querySelector('span'):null;
  var files=(input.files&&window.FileReader)?Array.prototype.slice.call(input.files,0,4):[];
  if(span&&files.length){
    span.textContent=files.length>1?files.length+' photos chosen':files[0].name;
  }
  if(box){
    box.innerHTML='';
    if(files.length){
      box.style.display='flex';
      files.forEach(function(f){
        var img=document.createElement('img');
        img.className='lg-photo';img.alt='Photo you picked';
        box.appendChild(img);
        var r=new FileReader();
        r.onload=function(){img.src=r.result;};
        r.readAsDataURL(f);
      });
    }else{box.style.display='none';}
  }
}
if(!window.__lgPrevBound){window.__lgPrevBound=1;
  document.addEventListener('change',function(e){
    if(e.target&&e.target.classList&&e.target.classList.contains('lg-photo-input')){lgPhotoPreview(e.target);}
  });
}
var LG_AIRPORT_LOUNGES=__AIRPORT_LOUNGES__;
function lgAirportWire(inputId,suggestId,matchId,errId){
  var input=document.getElementById(inputId),sug=document.getElementById(suggestId),
      match=document.getElementById(matchId),err=document.getElementById(errId),timer=null;
  if(!input)return;
  function clearAll(){sug.innerHTML='';match.textContent='';err.style.display='none';}
  input.addEventListener('input',function(){
    var v=input.value.trim().toUpperCase();
    if(v.length<2){clearAll();return;}
    clearTimeout(timer);
    timer=setTimeout(function(){
      fetch('/lounge/airport-lookup?q='+encodeURIComponent(v)).then(function(r){return r.json();}).then(function(d){
        sug.innerHTML='';
        (d.results||[]).forEach(function(a){
          var b=document.createElement('button');b.type='button';b.className='lg-suggest-row';
          b.textContent=a.code+' · '+a.name+' · '+a.city+(a.state?', '+a.state:'');
          b.addEventListener('click',function(){
            input.value=a.code;match.textContent=a.display;err.style.display='none';sug.innerHTML='';
          });
          sug.appendChild(b);
        });
        if(d.exact){match.textContent=d.exact.display;err.style.display='none';}
        else if(v.length>=3){match.textContent='';err.style.display='block';}
        else{match.textContent='';err.style.display='none';}
      }).catch(function(){});
    },200);
  });
}
lgAirportWire('ctAirport','ctAirportSuggest','ctAirportMatch','ctAirportErr');
lgAirportWire('aaAirport','aaAirportSuggest','aaAirportMatch','aaAirportErr');
var ctLounge=document.getElementById('ctLounge');
if(ctLounge){
  var prefillAirport=function(){
    var code=LG_AIRPORT_LOUNGES[ctLounge.value];
    var input=document.getElementById('ctAirport');
    if(code&&input&&!input.value){
      input.value=code;
      input.dispatchEvent(new Event('input'));
    }
  };
  ctLounge.addEventListener('change',prefillAirport);
  prefillAirport();
}
</script>"""

LG_PREVIEW_JS = """
<script>
function lgPhotoPreview(input){
  var form=input.closest('form'); if(!form)return;
  var box=form.querySelector('.lg-prevs');
  var lab=input.closest('label');
  var span=lab?lab.querySelector('span'):null;
  var files=(input.files&&window.FileReader)?Array.prototype.slice.call(input.files,0,4):[];
  if(span&&files.length){
    span.textContent=files.length>1?files.length+' photos chosen':files[0].name;
  }
  if(box){
    box.innerHTML='';
    if(files.length){
      box.style.display='flex';
      files.forEach(function(f){
        var img=document.createElement('img');
        img.className='lg-photo';img.alt='Photo you picked';
        box.appendChild(img);
        var r=new FileReader();
        r.onload=function(){img.src=r.result;};
        r.readAsDataURL(f);
      });
    }else{box.style.display='none';}
  }
}
if(!window.__lgPrevBound){window.__lgPrevBound=1;
  document.addEventListener('change',function(e){
    if(e.target&&e.target.classList&&e.target.classList.contains('lg-photo-input')){lgPhotoPreview(e.target);}
  });
}
</script>"""

LG_SWAP_JS = """
<script>
/* Lounge switching without a full page reload. Selecting a lounge used to
   load a whole new page, and on the phone (app WebView) the old and new
   pages painted over each other mid-load — the lounge header flickered and
   ghosted on every switch. Now the click fetches the target page and swaps
   only the .lg-main column (header card + feed) in a single DOM write, so
   the header changes in one clean paint; the selector, topbar and scroll
   position never repaint. Any failure falls back to a normal navigation. */
(function(){
  if(!window.fetch || !window.DOMParser || !(window.history && history.pushState)) return;
  var mainEl = document.querySelector('.lg-main');
  if(!mainEl) return;
  var currentPath = location.pathname;
  function syncCreateForm(id){
    var sel = document.getElementById('ctLounge');
    if(!sel) return;
    var ap = document.getElementById('ctAirport');
    if(ap){ ap.value = '';
      var m = document.getElementById('ctAirportMatch'); if(m) m.textContent = '';
      var s = document.getElementById('ctAirportSuggest'); if(s) s.innerHTML = '';
      var e = document.getElementById('ctAirportErr'); if(e) e.style.display = 'none'; }
    if(id){ sel.value = id; sel.dispatchEvent(new Event('change')); }
  }
  function swapTo(url, push){
    fetch(url, {credentials:'same-origin'})
      .then(function(r){ if(!r.ok) throw new Error('bad'); return r.text(); })
      .then(function(html){
        var doc = new DOMParser().parseFromString(html, 'text/html');
        var nm = doc.querySelector('.lg-main');
        if(!nm) throw new Error('bad');
        mainEl.innerHTML = nm.innerHTML;
        var path = url.split('?')[0];
        document.querySelectorAll('.lg-lounge-row').forEach(function(row){
          var a = row.querySelector('a.lg-lounge-link');
          row.classList.toggle('on', !!a && a.getAttribute('href') === path);
        });
        if(doc.title) document.title = doc.title;
        var m = path.match(/\\/lounge\\/(\\d+)/);
        syncCreateForm(m ? m[1] : null);
        currentPath = path;
        var layout = document.querySelector('.lg-layout');
        if(layout && m) layout.classList.add('lg-open');
        if(push) history.pushState({lounge:path}, '', url);
        if(m && window.matchMedia && window.matchMedia('(max-width:1020px)').matches)
          window.scrollTo(0, 0);
      })
      .catch(function(){ window.location.href = url; });
  }
  document.addEventListener('click', function(e){
    if(e.defaultPrevented || e.button || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
    var a = (e.target && e.target.closest) ? e.target.closest('a.lg-lounge-link') : null;
    if(!a) return;
    var href = a.getAttribute('href');
    if(!href) return;
    e.preventDefault();
    if(href !== currentPath) swapTo(href, true);
  });
  window.addEventListener('popstate', function(e){
    if(e.state && e.state.lounge) swapTo(e.state.lounge, false);
    else window.location.reload();
  });
})();
</script>"""

LG_SCROLL_JS = """
<script>
/* Lounge feed scroll memory: opening a discussion saves the feed scroll
   position for this exact lounge view; when the lounge page loads again
   (the topic's "Back to <lounge>" link does a fresh page load) the saved
   position is restored once instead of landing at the top. A manual
   scroll (wheel / touch) cancels the restore. */
(function(){
  if(!window.sessionStorage) return;
  function key(){ return 'lgfeed:' + location.pathname + location.search; }
  document.addEventListener('click', function(e){
    var a = (e.target && e.target.closest) ? e.target.closest('a[href*="/lounge/topic/"]') : null;
    if(a){ try{ sessionStorage.setItem(key(), String(window.scrollY || 0)); }catch(err){} }
  }, true);
  var y = null;
  try{ y = sessionStorage.getItem(key()); if(y !== null) sessionStorage.removeItem(key()); }catch(err){}
  if(y === null) return;
  var target = parseInt(y, 10) || 0, cancelled = false;
  function cancel(){ cancelled = true; }
  window.addEventListener('wheel', cancel, {once:true, passive:true});
  window.addEventListener('touchmove', cancel, {once:true, passive:true});
  function apply(){ if(!cancelled) window.scrollTo(0, target); }
  apply();
  window.addEventListener('load', apply);
})();
</script>"""

LG_STAR_JS = """
<script>
/* Selector star: tapping the star on a lounge row only toggles the
   follow — it must never open the lounge. The star's form is fetched
   in place and the star flips where it sits; the reader stays on the
   selector list. (The form also carries a from=selector marker, so
   if this script is unavailable the follow route returns to the
   plain selector view instead of landing inside the lounge.) */
(function(){
  /* A star tap never reaches the row's lounge-switch handler. */
  document.addEventListener('click', function(e){
    if(e.target && e.target.closest && e.target.closest('button.lg-star'))
      e.stopPropagation();
  }, true);
  if(!window.fetch) return;
  document.addEventListener('submit', function(e){
    var f = e.target;
    if(!f || !f.classList || !f.classList.contains('lg-star-form')) return;
    e.preventDefault();
    var btn = f.querySelector('button.lg-star');
    fetch(f.getAttribute('action'), {method:'POST', body:new FormData(f),
      credentials:'same-origin'})
      .then(function(r){ if(!r.ok) throw new Error('bad'); return r.text(); })
      .then(function(){
        if(!btn) return;
        var on = btn.classList.toggle('on');
        btn.textContent = on ? '★' : '☆';
        /* If this lounge is the one open in the main column, keep its
           header Follow button in step with the star. */
        var m = (f.getAttribute('action') || '').match(/\\/lounge\\/(\\d+)\\/follow/);
        var hf = document.querySelector('form.lg-follow-form');
        if(m && hf && hf.getAttribute('action') === '/lounge/' + m[1] + '/follow'){
          var hb = hf.querySelector('button');
          if(hb) hb.textContent = on ? 'Following this lounge ✓' : 'Follow this lounge';
        }
      })
      .catch(function(){ f.submit(); });
  });
})();
</script>"""


def _lounge_public_page(inner, flash=None):
    """Logged-out preview chrome: wordmark + Sign in / Create account (no
    bell, no avatar, no Log out) and the persistent visitor bar."""
    msg = f'<div class="flash">{flash}</div>' if flash else ""
    topbar = (
        '<div class="topbar">'
        '<a href="/" class="brand-logo"><img class="logo-dark-img" src="/static/logo-words.webp" alt="BtwnFlghts">'
        '<img class="logo-light-img" src="/static/logo-words-light.webp?v=4" alt="BtwnFlghts">'
        '<span class="brand-tag">&ldquo;Life Happens Between Flights.&rdquo;</span></a>'
        '<div class="topbar-right">'
        '<button id="theme_toggle" class="icon-btn" onclick="pccToggleTheme(this)" title="Switch light / dark">☀️</button>'
        '<a href="/login" class="logout_link topbar-logout">Sign in</a>'
        '<a href="/register" class="menu-btn" style="text-decoration:none">Create account</a>'
        '</div></div>')
    bar = ('<div class="lg-visitor-bar"><p><b>You\'re browsing as a visitor.</b> '
           'Read every public lounge — create an account to post, like, message, '
           'and connect.</p><a class="lg-primary" href="/register">Create account</a></div>')
    body = topbar + msg + inner + '<div style="height:96px"></div>' + bar + THEME_JS
    return page("Crew Lounge", None, body)


def _lounge_page(user, lounge_id=None, sort="latest", q="", overlay=None,
                 form=None, err=None, flash=None):
    db = get_db()
    if sort not in dict(LOUNGE_SORTS):
        sort = "latest"
    lounges = db.execute("SELECT * FROM lounges").fetchall()
    lounges_by_id = {l["id"]: l for l in lounges}
    selected = _lg_lounge(db, lounge_id) if lounge_id else None
    if selected is None and lounges:
        topics = [l for l in lounges if l["kind"] == "topic"]
        selected = topics[0] if topics else lounges[0]
    selector = _lg_selector_html(db, user, selected["id"] if selected else None)
    if selected:
        main = '<p class="lg-all-link"><a href="/lounge">← All lounges</a></p>'
        main += _lg_header_html(db, selected, user, sort, q)
        feed = _lg_feed(db, selected, user, sort, q)
        if feed:
            main += "".join(_lg_topic_card(db, d, user, selected["id"],
                                           lounges_by_id) for d in feed[:100])
        else:
            if q:
                empty = "No discussions match your search."
            elif sort == "following":
                empty = "Discussions you follow will show up here."
            elif sort == "saved":
                empty = "Discussions you bookmark will show up here."
            elif sort == "unanswered":
                empty = "Every discussion here has a reply."
            else:
                empty = "No discussions in this lounge yet — start the first one."
            main += f'<div class="card lg-empty">{empty}</div>'
    else:
        if user:
            empty = ("No lounges yet — be the first to add one with "
                     "+ Create lounge or + Add airport lounge.")
        else:
            empty = "No lounges yet — check back soon."
        main = f'<div class="card lg-empty">{empty}</div>'
    rails = _lg_rails_html(db, user) if user else ""
    open_cls = " lg-open" if lounge_id is not None else ""
    body = (f'<div class="lg-layout{open_cls}"><aside class="lg-rail-left">{selector}</aside>'
            f'<div class="lg-main">{main}</div>'
            f'<aside class="lg-rail-right">{rails}</aside></div>')
    body += LG_SWAP_JS
    body += LG_SCROLL_JS
    body += LG_STAR_JS
    if user:
        body += _lg_overlays_html(db, selected, form, err, overlay)
        return page("Crew Lounge", user, body, flash=flash)
    return _lounge_public_page(body, flash=flash)


@app.route("/lounge")
@app.route("/lounge/<int:lounge_id>")
def lounge_home(lounge_id=None):
    user = current_user()
    if user and not _terms_accepted(user):
        return redirect(url_for("accept_terms", next=request.path))
    return _lounge_page(user, lounge_id, request.args.get("sort", "latest"),
                        request.args.get("q", "").strip())


@app.route("/lounge/topic/<int:discussion_id>")
def lounge_topic(discussion_id):
    user = current_user()
    if user and not _terms_accepted(user):
        return redirect(url_for("accept_terms", next=request.path))
    db = get_db()
    d = db.execute(
        "SELECT d.*, u.name AS author_name, u.position AS author_position, "
        "u.aircraft AS author_aircraft, u.base AS author_base, "
        "(SELECT COUNT(*) FROM lounge_comments c WHERE c.discussion_id = d.id "
        "AND c.hidden = 0) AS comment_count, "
        "(SELECT COUNT(*) FROM lounge_likes l WHERE l.target_type = 'discussion' "
        "AND l.target_id = d.id) AS like_count "
        "FROM lounge_discussions d JOIN users u ON u.id = d.user_id "
        "WHERE d.id = ?", (discussion_id,)).fetchone()
    if not d:
        return redirect(url_for("lounge_home"))
    d = {k: d[k] for k in d.keys()}
    d["photo_ids"] = [r["id"] for r in db.execute(
        "SELECT id FROM lounge_photos WHERE discussion_id = ? "
        "AND comment_id IS NULL ORDER BY id LIMIT ?",
        (d["id"], LG_MAX_PHOTOS)).fetchall()]
    lounges = db.execute("SELECT * FROM lounges").fetchall()
    lounges_by_id = {l["id"]: l for l in lounges}
    home = lounges_by_id.get(d["lounge_id"])
    from_id = request.args.get("from", type=int)
    viewing = lounges_by_id.get(from_id) if from_id else None
    if viewing is not None:
        where, params = _lg_set_where(viewing)
        in_set = db.execute(
            f"SELECT 1 AS x FROM lounge_discussions d WHERE d.id = ? AND {where}",
            (discussion_id,) + params).fetchone()
        if not in_set:
            viewing = None
    if viewing is None:
        viewing = home
    if d.get("hidden") and (not user or user["id"] != d["user_id"]):
        body = ('<div class="card"><h2>Discussion unavailable</h2>'
                '<p class="muted">This discussion is no longer available.</p>'
                f'<p><a href="/lounge/{viewing["id"] if viewing else ""}">← Back to the Crew Lounge</a></p></div>')
        if user:
            return page("Crew Lounge", user, body)
        return _lounge_public_page(body)
    if user:
        d["liked"] = bool(db.execute(
            "SELECT 1 AS x FROM lounge_likes WHERE user_id=? "
            "AND target_type = 'discussion' AND target_id = ?",
            (user["id"], d["id"])).fetchone())
        d["saved"] = bool(db.execute(
            "SELECT 1 AS x FROM lounge_bookmarks WHERE user_id=? "
            "AND discussion_id = ?", (user["id"], d["id"])).fetchone())
        d["followed"] = bool(db.execute(
            "SELECT 1 AS x FROM lounge_discussion_follows WHERE user_id=? "
            "AND discussion_id = ?", (user["id"], d["id"])).fetchone())
    else:
        d["liked"] = d["saved"] = d["followed"] = False
    comments = db.execute(
        "SELECT c.*, u.name AS author_name, u.position AS author_position, "
        "u.aircraft AS author_aircraft, u.base AS author_base, "
        "(SELECT COUNT(*) FROM lounge_likes l WHERE l.target_type = 'comment' "
        "AND l.target_id = c.id) AS like_count "
        "FROM lounge_comments c JOIN users u ON u.id = c.user_id "
        "WHERE c.discussion_id = ? AND c.hidden = 0 ORDER BY c.id",
        (d["id"],)).fetchall()
    photos_by_comment = {}
    if comments:
        marks = ",".join("?" * len(comments))
        for r in db.execute(
                "SELECT id, comment_id FROM lounge_photos "
                f"WHERE comment_id IN ({marks}) ORDER BY id",
                [c["id"] for c in comments]).fetchall():
            photos_by_comment.setdefault(r["comment_id"], []).append(r["id"])
    liked_comments = set()
    if user:
        liked_comments = {r["target_id"] for r in db.execute(
            "SELECT target_id FROM lounge_likes WHERE user_id=? "
            "AND target_type = 'comment'", (user["id"],)).fetchall()}
    back_url = f'/lounge/topic/{d["id"]}?from={viewing["id"] if viewing else ""}'
    comment_html = []
    for c in comments:
        cd = {k: c[k] for k in c.keys()}
        cd["photo_ids"] = photos_by_comment.get(cd["id"], [])[:LG_MAX_PHOTOS]
        if user:
            lc = "lg-act on" if cd["id"] in liked_comments else "lg-act"
            c_actions = (
                f'<form method="post" action="/lounge/comment/{cd["id"]}/like" class="lg-act-form">'
                f'<input type="hidden" name="back" value="{back_url}">'
                f'<button type="submit" class="{lc}" title="Like">♥ {cd["like_count"]}</button></form>')
            if cd["user_id"] == user["id"]:
                c_actions += (
                    f'<a class="lg-act lg-act-edit" href="/lounge/comment/{cd["id"]}/edit?'
                    f'from={viewing["id"] if viewing else ""}">✎ Edit</a>')
            if cd["user_id"] != user["id"]:
                c_actions += (
                    f'<a class="lg-act lg-report-link" href="/lounge/report?'
                    f'target_type=comment&target_id={cd["id"]}&'
                    f'back={urllib.parse.quote(back_url, safe="")}">Report</a>')
            if _is_admin(user):
                cdel_cls = "lg-act-form lg-push" if cd["user_id"] == user["id"] else "lg-act-form"
                c_actions += (
                    f'<form method="post" action="/lounge/comment/{cd["id"]}/delete" '
                    f'class="{cdel_cls}" onsubmit="return confirm(\'Delete this '
                    f'comment permanently? Only this comment is removed — the '
                    f'discussion and lounge stay. This cannot be undone.\')">'
                    f'<input type="hidden" name="back" value="{back_url}">'
                    f'<button type="submit" class="lg-act lg-act-danger">Delete</button></form>')
        else:
            c_actions = f'<a class="lg-act" href="/register">♥ {cd["like_count"]}</a>'
        c_body = (f'<p class="lg-topic-body">{esc(cd["body"])}</p>'
                  if cd["body"] else "")
        c_photo = _lg_photos_html(cd["photo_ids"], "Comment photo")
        comment_html.append(
            f'<div class="lg-comment"><div class="lg-topic-head">'
            f'{_avatar_html(cd["user_id"], 30)}'
            f'<div class="lg-topic-who"><div class="lg-topic-name">{esc(cd["author_name"])}</div>'
            f'<div class="lg-topic-role">{esc(_lg_author_line(cd))}</div></div>'
            f'<div class="lg-topic-time">{_lg_ago(cd["created_at"])}</div></div>'
            f'{c_body}{c_photo}'
            f'<div class="lg-actions">{c_actions}</div></div>')
    if user:
        composer = (
            f'<div class="card"><h3>Join the discussion</h3>'
            f'<form method="post" enctype="multipart/form-data" '
            f'action="/lounge/topic/{d["id"]}/comment">'
            f'<input type="hidden" name="from" value="{viewing["id"] if viewing else ""}">'
            '<textarea name="body" rows="3" placeholder="Write a reply…"></textarea>'
            '<label class="lg-file-pick"><span>📷 Add photos</span>'
            '<input type="file" name="photo" accept="image/*" class="lg-photo-input" multiple style="display:none"></label>'
            '<span class="lg-prevs" style="display:none"></span>'
            '<button type="submit">Post comment</button></form></div>')
    else:
        composer = ('<div class="card"><p class="muted">Create an account to '
                    'join the discussion.</p><p><a class="lg-primary" '
                    'href="/register">Create account</a></p></div>')
    back_label = esc(_lg_lounge_title(viewing)) if viewing else "Crew Lounge"
    back_href = f'/lounge/{viewing["id"]}' if viewing else "/lounge"
    body = (f'<p class="lg-back"><a href="{back_href}">← Back to {back_label}</a></p>'
            + _lg_topic_card(db, d, user, viewing["id"] if viewing else d["lounge_id"],
                             lounges_by_id, full=True)
            + '<div class="lg-comments" id="lgComments">'
            + ("".join(comment_html) if comment_html
               else '<p class="muted lg-comment-empty">No comments yet — be the first to reply.</p>')
            + '</div>' + composer)
    body += LG_PREVIEW_JS
    if user:
        return page("Crew Lounge", user, body)
    return _lounge_public_page(body)


@app.route("/lounge/create-lounge", methods=["POST"])
@login_required
def lounge_create_lounge():
    user = current_user()
    db = get_db()
    name = request.form.get("name", "").strip()[:48]
    desc = request.form.get("description", "").strip()[:90]
    icon = request.form.get("icon", "💬").strip()
    if icon not in LOUNGE_ICON_CHOICES:
        icon = "" if icon == "" else "💬"
    if not name:
        return _lounge_page(user, None, "latest", "", overlay="create_lounge",
                            form=request.form, err="Give the lounge a name first.")
    if not desc:
        desc = f"A crew lounge about {name}."
    new_id = _lg_insert_id(
        db,
        "INSERT INTO lounges (kind, name, description, icon, created_by) "
        "VALUES ('topic', ?, ?, ?, ?)", (name, desc, icon, user["id"]))
    db.execute("INSERT INTO lounge_follows (user_id, lounge_id) VALUES (?,?)",
               (user["id"], new_id))
    db.commit()
    return redirect(url_for("lounge_home", lounge_id=new_id))


@app.route("/lounge/add-airport-lounge", methods=["POST"])
@login_required
def lounge_add_airport():
    user = current_user()
    db = get_db()
    canon = _lg_canon_airport(request.form.get("airport_code", ""))
    if not canon:
        return _lounge_page(user, None, "latest", "", overlay="add_airport",
                            form=request.form,
                            err="That airport code isn’t recognized — check the code and try again.")
    dup = db.execute("SELECT id FROM lounges WHERE kind = 'airport' "
                     "AND airport_code = ?", (canon,)).fetchone()
    if dup:
        return redirect(url_for("lounge_home", lounge_id=dup["id"]))
    _lat, _lon, city, aname = AIRPORT_COORDS[canon]
    new_id = _lg_insert_id(
        db,
        "INSERT INTO lounges (kind, name, description, icon, airport_code, "
        "airport_name, airport_city, airport_state, created_by) "
        "VALUES ('airport', ?, '', '', ?, ?, ?, ?, ?)",
        (aname, canon, aname, city, airport_state(canon), user["id"]))
    db.execute("INSERT INTO lounge_follows (user_id, lounge_id) VALUES (?,?)",
               (user["id"], new_id))
    db.commit()
    return redirect(url_for("lounge_home", lounge_id=new_id))


@app.route("/lounge/create-topic", methods=["POST"])
@login_required
def lounge_create_topic():
    user = current_user()
    db = get_db()
    lounge = _lg_lounge(db, request.form.get("lounge_id", type=int))
    title = request.form.get("title", "").strip()[:110]
    category = request.form.get("category", "").strip()
    body_text = request.form.get("body", "").strip()
    airport_raw = request.form.get("airport_code", "").strip()
    if not lounge or not title or not body_text or category not in LOUNGE_CATEGORIES:
        return _lounge_page(user, lounge["id"] if lounge else None, "latest", "",
                            overlay="create_topic", form=request.form,
                            err="Give your topic a title, a category, and a short description first.")
    if lounge["kind"] == "airport":
        code = lounge["airport_code"]
    elif airport_raw:
        code = _lg_canon_airport(airport_raw)
        if not code:
            return _lounge_page(user, lounge["id"], "latest", "",
                                overlay="create_topic", form=request.form,
                                err="That airport code isn’t recognized — check the code and try again, or leave it blank.")
    else:
        code = None
    did = _lg_insert_id(
        db,
        "INSERT INTO lounge_discussions (lounge_id, user_id, title, body, "
        "category, airport_code) VALUES (?,?,?,?,?,?)",
        (lounge["id"], user["id"], title, body_text, category, code))
    _lg_save_photos(db, did, request.files.getlist("photo"))
    db.execute("INSERT INTO lounge_discussion_follows (user_id, discussion_id) "
               "VALUES (?,?)", (user["id"], did))
    db.commit()
    disc = {"id": did, "lounge_id": lounge["id"], "user_id": user["id"],
            "title": title, "body": body_text, "airport_code": code}
    _lg_notify_new_discussion(db, disc, lounge, user["name"])
    return redirect(url_for("lounge_home", lounge_id=lounge["id"]) + "?sort=latest")


@app.route("/lounge/topic/<int:discussion_id>/edit", methods=["GET", "POST"])
@login_required
def lounge_topic_edit(discussion_id):
    """Edit a discussion — only its author (Bobby, 2026-12-30). Mirrors
    create-topic validation: title, category and description required;
    an airport-lounge discussion keeps the lounge's code, any other
    discussion's airport tag must canonicalize or be blank. The home
    lounge does not change; photos (up to LG_MAX_PHOTOS) can be added
    or removed individually here (Bobby, 2026-12-30; multiple photos
    2026-12-31)."""
    user = current_user()
    db = get_db()
    disc = db.execute("SELECT * FROM lounge_discussions WHERE id = ?",
                      (discussion_id,)).fetchone()
    if not disc:
        return redirect(url_for("lounge_home"))
    if disc["user_id"] != user["id"]:
        abort(403)
    home = _lg_lounge(db, disc["lounge_id"])
    photo_rows = db.execute(
        "SELECT id FROM lounge_photos WHERE discussion_id = ? "
        "AND comment_id IS NULL ORDER BY id LIMIT ?",
        (discussion_id, LG_MAX_PHOTOS)).fetchall()
    from_id = request.values.get("from", type=int)
    back_topic = f"/lounge/topic/{discussion_id}"
    if from_id:
        back_topic += f"?from={from_id}"
    err = None
    form = {"title": disc["title"], "category": disc["category"],
            "airport_code": disc["airport_code"] or "",
            "body": disc["body"]}
    if request.method == "POST":
        title = request.form.get("title", "").strip()[:110]
        category = request.form.get("category", "").strip()
        body_text = request.form.get("body", "").strip()
        airport_raw = request.form.get("airport_code", "").strip()
        form = {"title": title, "category": category,
                "airport_code": airport_raw, "body": body_text}
        code = disc["airport_code"]
        if not title or not body_text or category not in LOUNGE_CATEGORIES:
            err = ("Give your topic a title, a category, and a short "
                   "description first.")
        elif home and home["kind"] == "airport":
            code = home["airport_code"]
        elif airport_raw:
            code = _lg_canon_airport(airport_raw)
            if not code:
                err = ("That airport code isn’t recognized — check the "
                       "code and try again, or leave it blank.")
        else:
            code = None
        if not err:
            db.execute("UPDATE lounge_discussions SET title = ?, "
                       "body = ?, category = ?, airport_code = ? "
                       "WHERE id = ?",
                       (title, body_text, category, code, discussion_id))
            # Photos (Bobby, 2026-12-31: multiple per discussion):
            # delete each photo whose own Remove box was checked
            # (scoped to this discussion), then append valid new
            # uploads up to a total of LG_MAX_PHOTOS.
            for raw_id in request.form.getlist("remove_photo"):
                try:
                    pid = int(raw_id)
                except (TypeError, ValueError):
                    continue
                db.execute("DELETE FROM lounge_photos WHERE id = ? "
                           "AND discussion_id = ? AND comment_id IS NULL",
                           (pid, discussion_id))
            kept = db.execute(
                "SELECT COUNT(*) AS n FROM lounge_photos "
                "WHERE discussion_id = ? AND comment_id IS NULL",
                (discussion_id,)).fetchone()["n"]
            _lg_save_photos(db, discussion_id,
                            request.files.getlist("photo"),
                            room=max(0, LG_MAX_PHOTOS - kept))
            db.commit()
            return redirect(back_topic)
    cat_opts = []
    for c in LOUNGE_CATEGORIES:
        s = " selected" if c == form["category"] else ""
        cat_opts.append(f'<option value="{esc(c)}"{s}>{esc(c)}</option>')
    if home and home["kind"] == "airport":
        airport_field = ('<label>Airport code</label>'
                         f'<p class="lg-topic-body">{esc(home["airport_code"])}'
                         ' — set by this lounge</p>')
    else:
        airport_field = (
            '<label>Airport code (optional)</label>'
            '<input type="text" name="airport_code" id="etAirport" '
            'maxlength="4" placeholder="e.g. DTW" '
            f'value="{esc(form["airport_code"])}" '
            'style="text-transform:uppercase">'
            '<div class="lg-airport-suggest" id="etAirportSuggest"></div>'
            '<div class="lg-airport-match" id="etAirportMatch"></div>'
            '<div class="lg-airport-err" id="etAirportErr">That airport '
            'code isn’t recognized — check the code and try again, or '
            'leave it blank.</div>')
    existing_html = "".join(
        '<div style="display:inline-block;margin:0 10px 6px 0;'
        'vertical-align:top">'
        f'<img class="lg-photo" src="/lounge-photo/{p["id"]}" '
        'alt="Discussion photo" style="display:block">'
        '<label style="display:flex;gap:8px;align-items:center;'
        'font-weight:400"><input type="checkbox" name="remove_photo" '
        f'value="{p["id"]}" style="width:auto"> Remove</label></div>'
        for p in photo_rows)
    photo_field = (
        '<label>Photos</label>'
        f'{existing_html}'
        '<label>Add photos</label>'
        '<label class="lg-file-pick"><span>📷 Add photos</span>'
        '<input type="file" name="photo" accept="image/*" '
        'class="lg-photo-input" multiple style="display:none"></label>'
        '<span class="lg-prevs" style="display:none"></span>')
    err_html = f'<div class="error lg-form-err">{esc(err)}</div>' if err else ""
    body = (
        f'<p class="lg-back"><a href="{back_topic}">← Back to the discussion</a></p>'
        '<div class="card"><h2>Edit discussion</h2>'
        f'{err_html}'
        f'<form method="post" enctype="multipart/form-data" '
        f'action="/lounge/topic/{discussion_id}/edit">'
        f'<input type="hidden" name="from" value="{from_id or ""}">'
        '<label>Topic title</label>'
        f'<input type="text" name="title" maxlength="110" '
        f'value="{esc(form["title"])}">'
        '<label>Category</label>'
        f'<select name="category">{"".join(cat_opts)}</select>'
        f'{airport_field}'
        '<label>Description</label>'
        f'<textarea name="body" rows="4">{esc(form["body"])}</textarea>'
        f'{photo_field}'
        '<div class="lg-sheet-btns">'
        f'<a class="lg-ghost" href="{back_topic}">Cancel</a>'
        '<button type="submit" class="lg-primary">Save changes</button>'
        '</div></form></div>')
    body += LG_JS.replace("__AIRPORT_LOUNGES__", "{}")
    body += ("<script>lgAirportWire('etAirport','etAirportSuggest',"
             "'etAirportMatch','etAirportErr');</script>")
    return page("Crew Lounge", user, body)


@app.route("/lounge/topic/<int:discussion_id>/comment", methods=["POST"])
@login_required
def lounge_comment(discussion_id):
    user = current_user()
    db = get_db()
    disc = db.execute("SELECT * FROM lounge_discussions WHERE id=?",
                      (discussion_id,)).fetchone()
    body_text = request.form.get("body", "").strip()
    photo_files = [f for f in request.files.getlist("photo")
                   if _lg_image_ok(f)]
    has_photo = bool(photo_files)
    if not disc:
        return redirect(url_for("lounge_home"))
    if not body_text and not has_photo:
        # A reply needs words or pictures (Bobby, 2026-12-30: pictures
        # in replies). An empty submit just returns to the discussion.
        from_id = request.form.get("from", "")
        suffix = f"?from={from_id}" if from_id.isdigit() else ""
        return redirect(f"/lounge/topic/{discussion_id}{suffix}#lgComments")
    comment_id = _lg_insert_id(
        db, "INSERT INTO lounge_comments (discussion_id, user_id, body) "
        "VALUES (?,?,?)", (discussion_id, user["id"], body_text[:4000]))
    if has_photo:
        _lg_save_photos(db, discussion_id, photo_files,
                        comment_id=comment_id)
    db.commit()
    try:
        db.execute("INSERT INTO lounge_discussion_follows (user_id, discussion_id) "
                   "VALUES (?,?)", (user["id"], discussion_id))
        db.commit()
    except _INTEGRITY_ERRORS:
        db.rollback()
    _lg_notify_new_comment(db, disc, body_text or "📷 Photo", user["id"], user["name"])
    from_id = request.form.get("from", "")
    suffix = f"?from={from_id}" if from_id.isdigit() else ""
    return redirect(f"/lounge/topic/{discussion_id}{suffix}")


@app.route("/lounge/topic/<int:discussion_id>/like", methods=["POST"])
@login_required
def lounge_like_discussion(discussion_id):
    user = current_user()
    db = get_db()
    row = db.execute("SELECT id FROM lounge_likes WHERE user_id=? "
                     "AND target_type = 'discussion' AND target_id = ?",
                     (user["id"], discussion_id)).fetchone()
    if row:
        db.execute("DELETE FROM lounge_likes WHERE id=?", (row["id"],))
    else:
        db.execute("INSERT INTO lounge_likes (user_id, target_type, target_id) "
                   "VALUES (?, 'discussion', ?)", (user["id"], discussion_id))
    db.commit()
    return redirect(request.form.get("back") or url_for("lounge_home"))


@app.route("/lounge/comment/<int:comment_id>/like", methods=["POST"])
@login_required
def lounge_like_comment(comment_id):
    user = current_user()
    db = get_db()
    row = db.execute("SELECT id FROM lounge_likes WHERE user_id=? "
                     "AND target_type = 'comment' AND target_id = ?",
                     (user["id"], comment_id)).fetchone()
    if row:
        db.execute("DELETE FROM lounge_likes WHERE id=?", (row["id"],))
    else:
        db.execute("INSERT INTO lounge_likes (user_id, target_type, target_id) "
                   "VALUES (?, 'comment', ?)", (user["id"], comment_id))
    db.commit()
    return redirect(request.form.get("back") or url_for("lounge_home"))


def _lg_delete_comment(db, comment_id):
    """Delete one comment and the rows that belong to it (its likes and
    the reports filed against it). The discussion, its other comments
    and the lounge are untouched. Lounge photos hang off discussions,
    not comments, so there are no comment photo rows to clean up."""
    db.execute("DELETE FROM lounge_likes WHERE target_type = 'comment' "
               "AND target_id = ?", (comment_id,))
    db.execute("DELETE FROM lounge_reports WHERE target_type = 'comment' "
               "AND target_id = ?", (comment_id,))
    db.execute("DELETE FROM lounge_photos WHERE comment_id = ?", (comment_id,))
    db.execute("DELETE FROM lounge_comments WHERE id = ?", (comment_id,))


def _lg_delete_discussion(db, discussion_id):
    """Delete one discussion and everything that belongs to it: its
    comments (and their likes and reports), its own likes, bookmarks,
    discussion-follows, reports and photos — the same per-discussion
    cleanup _lg_delete_lounge performs for a lounge's discussions. The
    lounge and its other discussions are untouched; a topic that
    cross-appeared in an airport lounge by tag simply disappears from
    there too, because the discussion itself is gone."""
    own_comments = ("(SELECT id FROM lounge_comments WHERE discussion_id = ?)")
    db.execute("DELETE FROM lounge_photos WHERE discussion_id = ?",
               (discussion_id,))
    db.execute(f"DELETE FROM lounge_likes WHERE target_type = 'comment' "
               f"AND target_id IN {own_comments}", (discussion_id,))
    db.execute("DELETE FROM lounge_likes WHERE target_type = 'discussion' "
               "AND target_id = ?", (discussion_id,))
    db.execute(f"DELETE FROM lounge_reports WHERE target_type = 'comment' "
               f"AND target_id IN {own_comments}", (discussion_id,))
    db.execute("DELETE FROM lounge_reports WHERE target_type = 'discussion' "
               "AND target_id = ?", (discussion_id,))
    db.execute("DELETE FROM lounge_bookmarks WHERE discussion_id = ?",
               (discussion_id,))
    db.execute("DELETE FROM lounge_discussion_follows "
               "WHERE discussion_id = ?", (discussion_id,))
    db.execute("DELETE FROM lounge_comments WHERE discussion_id = ?",
               (discussion_id,))
    db.execute("DELETE FROM lounge_discussions WHERE id = ?",
               (discussion_id,))


@app.route("/lounge/comment/<int:comment_id>/delete", methods=["POST"])
@login_required
def lounge_comment_delete(comment_id):
    user = current_user()
    if not _is_admin(user):
        abort(403)
    db = get_db()
    row = db.execute("SELECT discussion_id FROM lounge_comments WHERE id = ?",
                     (comment_id,)).fetchone()
    if not row:
        return redirect(url_for("lounge_home"))
    discussion_id = row["discussion_id"]
    _lg_delete_comment(db, comment_id)
    db.commit()
    back = request.form.get("back") or ""
    if back.startswith(f"/lounge/topic/{discussion_id}"):
        return redirect(back + "#lgComments")
    return redirect(f"/lounge/topic/{discussion_id}#lgComments")


@app.route("/lounge/comment/<int:comment_id>/edit", methods=["GET", "POST"])
@login_required
def lounge_comment_edit(comment_id):
    """Edit a comment — only its author (Bobby, 2026-12-30, alongside
    discussion editing). The comment must end up with words or a
    photo: photos (up to LG_MAX_PHOTOS) can be added or removed
    individually here (multiple photos 2026-12-31), and the body
    follows the posting cap of 4000 characters. Saving returns to
    the discussion at its comments."""
    user = current_user()
    db = get_db()
    row = db.execute("SELECT * FROM lounge_comments WHERE id = ?",
                     (comment_id,)).fetchone()
    if not row:
        return redirect(url_for("lounge_home"))
    if row["user_id"] != user["id"]:
        abort(403)
    discussion_id = row["discussion_id"]
    from_id = request.values.get("from", type=int)
    back_topic = f"/lounge/topic/{discussion_id}"
    if from_id:
        back_topic += f"?from={from_id}"
    back_comments = back_topic + "#lgComments"
    photo_rows = db.execute(
        "SELECT id FROM lounge_photos WHERE comment_id = ? "
        "ORDER BY id LIMIT ?", (comment_id, LG_MAX_PHOTOS)).fetchall()
    err = None
    text = row["body"]
    if request.method == "POST":
        text = request.form.get("body", "").strip()
        remove_ids = set()
        for raw_id in request.form.getlist("remove_photo"):
            try:
                remove_ids.add(int(raw_id))
            except (TypeError, ValueError):
                continue
        remove_ids &= {p["id"] for p in photo_rows}
        kept = len(photo_rows) - len(remove_ids)
        new_files = [f for f in request.files.getlist("photo")
                     if _lg_image_ok(f)]
        room = max(0, LG_MAX_PHOTOS - kept)
        will_have_photo = kept + min(len(new_files), room) > 0
        if not text and not will_have_photo:
            err = "Your comment can’t be empty — add text or a photo."
        else:
            db.execute("UPDATE lounge_comments SET body = ? WHERE id = ?",
                       (text[:4000], comment_id))
            for pid in remove_ids:
                db.execute("DELETE FROM lounge_photos WHERE id = ? "
                           "AND comment_id = ?", (pid, comment_id))
            _lg_save_photos(db, discussion_id, new_files,
                            comment_id=comment_id, room=room)
            db.commit()
            return redirect(back_comments)
    existing_html = "".join(
        '<div style="display:inline-block;margin:0 10px 6px 0;'
        'vertical-align:top">'
        f'<img class="lg-photo" src="/lounge-photo/{p["id"]}" '
        'alt="Comment photo" style="display:block">'
        '<label style="display:flex;gap:8px;align-items:center;'
        'font-weight:400"><input type="checkbox" name="remove_photo" '
        f'value="{p["id"]}" style="width:auto"> Remove</label></div>'
        for p in photo_rows)
    photo_field = (
        '<label>Photos</label>'
        f'{existing_html}'
        '<label>Add photos</label>'
        '<label class="lg-file-pick"><span>📷 Add photos</span>'
        '<input type="file" name="photo" accept="image/*" '
        'class="lg-photo-input" multiple style="display:none"></label>'
        '<span class="lg-prevs" style="display:none"></span>')
    err_html = f'<div class="error lg-form-err">{esc(err)}</div>' if err else ""
    body = (
        f'<p class="lg-back"><a href="{back_comments}">← Back to the discussion</a></p>'
        '<div class="card"><h2>Edit comment</h2>'
        f'{err_html}'
        f'<form method="post" enctype="multipart/form-data" '
        f'action="/lounge/comment/{comment_id}/edit">'
        f'<input type="hidden" name="from" value="{from_id or ""}">'
        '<label>Your comment</label>'
        f'<textarea name="body" rows="4">{esc(text)}</textarea>'
        f'{photo_field}'
        '<div class="lg-sheet-btns">'
        f'<a class="lg-ghost" href="{back_comments}">Cancel</a>'
        '<button type="submit" class="lg-primary">Save changes</button>'
        '</div></form></div>' + LG_PREVIEW_JS)
    return page("Crew Lounge", user, body)


@app.route("/lounge/topic/<int:discussion_id>/delete", methods=["POST"])
@login_required
def lounge_topic_delete(discussion_id):
    user = current_user()
    if not _is_admin(user):
        abort(403)
    db = get_db()
    row = db.execute("SELECT lounge_id FROM lounge_discussions WHERE id = ?",
                     (discussion_id,)).fetchone()
    if not row:
        return redirect(url_for("lounge_home"))
    lounge_id = row["lounge_id"]
    _lg_delete_discussion(db, discussion_id)
    db.commit()
    return redirect(f"/lounge/{lounge_id}")


@app.route("/lounge/topic/<int:discussion_id>/bookmark", methods=["POST"])
@login_required
def lounge_bookmark(discussion_id):
    user = current_user()
    db = get_db()
    row = db.execute("SELECT id FROM lounge_bookmarks WHERE user_id=? "
                     "AND discussion_id = ?", (user["id"], discussion_id)).fetchone()
    if row:
        db.execute("DELETE FROM lounge_bookmarks WHERE id=?", (row["id"],))
    else:
        db.execute("INSERT INTO lounge_bookmarks (user_id, discussion_id) "
                   "VALUES (?,?)", (user["id"], discussion_id))
    db.commit()
    return redirect(request.form.get("back") or url_for("lounge_home"))


@app.route("/lounge/topic/<int:discussion_id>/follow", methods=["POST"])
@login_required
def lounge_follow_discussion(discussion_id):
    user = current_user()
    db = get_db()
    row = db.execute("SELECT id FROM lounge_discussion_follows WHERE user_id=? "
                     "AND discussion_id = ?", (user["id"], discussion_id)).fetchone()
    if row:
        db.execute("DELETE FROM lounge_discussion_follows WHERE id=?", (row["id"],))
    else:
        db.execute("INSERT INTO lounge_discussion_follows (user_id, discussion_id) "
                   "VALUES (?,?)", (user["id"], discussion_id))
    db.commit()
    return redirect(request.form.get("back") or url_for("lounge_home"))


def _lg_delete_lounge(db, lounge_id):
    """Delete a lounge and everything that belongs to it. Only rows owned
    by this lounge (discussions with lounge_id = this lounge, and their
    comments, photos, likes, bookmarks, follows and reports) are touched:
    discussions from other lounges that merely cross-appear here through
    an airport tag belong to their own lounge and are left alone."""
    own = "(SELECT id FROM lounge_discussions WHERE lounge_id = ?)"
    own_comments = ("(SELECT id FROM lounge_comments WHERE discussion_id IN "
                    + own + ")")
    db.execute(f"DELETE FROM lounge_photos WHERE discussion_id IN {own}",
               (lounge_id,))
    db.execute(f"DELETE FROM lounge_likes WHERE target_type = 'comment' "
               f"AND target_id IN {own_comments}", (lounge_id,))
    db.execute(f"DELETE FROM lounge_likes WHERE target_type = 'discussion' "
               f"AND target_id IN {own}", (lounge_id,))
    db.execute(f"DELETE FROM lounge_reports WHERE target_type = 'comment' "
               f"AND target_id IN {own_comments}", (lounge_id,))
    db.execute(f"DELETE FROM lounge_reports WHERE target_type = 'discussion' "
               f"AND target_id IN {own}", (lounge_id,))
    db.execute(f"DELETE FROM lounge_bookmarks WHERE discussion_id IN {own}",
               (lounge_id,))
    db.execute(f"DELETE FROM lounge_discussion_follows "
               f"WHERE discussion_id IN {own}", (lounge_id,))
    db.execute(f"DELETE FROM lounge_comments WHERE discussion_id IN {own}",
               (lounge_id,))
    db.execute("DELETE FROM lounge_discussions WHERE lounge_id = ?",
               (lounge_id,))
    db.execute("DELETE FROM lounge_follows WHERE lounge_id = ?", (lounge_id,))
    db.execute("DELETE FROM lounges WHERE id = ?", (lounge_id,))


@app.route("/lounge/<int:lounge_id>/remove", methods=["POST"])
@login_required
def lounge_remove(lounge_id):
    user = current_user()
    if not _is_admin(user):
        abort(403)
    db = get_db()
    lounge = db.execute("SELECT id FROM lounges WHERE id = ?",
                        (lounge_id,)).fetchone()
    if lounge:
        _lg_delete_lounge(db, lounge_id)
        db.commit()
    return redirect(url_for("lounge_home"))


@app.route("/lounge/<int:lounge_id>/edit", methods=["GET", "POST"])
@login_required
def lounge_edit(lounge_id):
    """Edit a Crew Lounge's name, description and icon — its creator,
    or Bobby as admin (Bobby, 2026-12-30). Airport lounges are not
    editable: their name and details come from the airport. Field
    rules mirror lounge creation (name required, 48 chars; description
    90 chars, defaulting when empty; icon from the same choices)."""
    user = current_user()
    db = get_db()
    lounge = _lg_lounge(db, lounge_id)
    if not lounge:
        return redirect(url_for("lounge_home"))
    if lounge["kind"] != "topic":
        return redirect(f"/lounge/{lounge_id}")
    if lounge["created_by"] != user["id"] and not _is_admin(user):
        abort(403)
    back = f"/lounge/{lounge_id}"
    err = None
    form = {"name": lounge["name"] or "",
            "description": lounge["description"] or "",
            "icon": lounge["icon"] or ""}
    if request.method == "POST":
        form = {"name": request.form.get("name", "").strip()[:48],
                "description": request.form.get("description", "").strip()[:90],
                "icon": request.form.get("icon", "").strip()}
        if form["icon"] not in LOUNGE_ICON_CHOICES and form["icon"] != "":
            form["icon"] = "💬"
        if not form["name"]:
            err = "Give the lounge a name first."
        else:
            desc = form["description"] or f"A crew lounge about {form['name']}."
            db.execute("UPDATE lounges SET name = ?, description = ?, "
                       "icon = ? WHERE id = ?",
                       (form["name"], desc, form["icon"], lounge_id))
            db.commit()
            return redirect(back)
    cur_icon = form["icon"]
    icon_btns = ['<button type="button" class="lg-icon-btn lg-no-icon' +
                 (' on' if cur_icon == "" else "") +
                 '" data-icon="" aria-label="No icon for this lounge">No icon</button>']
    for ic in LOUNGE_ICON_CHOICES:
        icon_btns.append(f'<button type="button" class="lg-icon-btn{" on" if cur_icon == ic else ""}" '
                         f'data-icon="{ic}" aria-label="Use {ic} as the lounge icon">{ic}</button>')
    err_html = f'<div class="error lg-form-err">{esc(err)}</div>' if err else ""
    body = (
        f'<p class="lg-back"><a href="{back}">← Back to the lounge</a></p>'
        '<div class="card"><h2>Edit lounge</h2>'
        f'{err_html}'
        f'<form method="post" action="/lounge/{lounge_id}/edit">'
        '<label>Lounge name</label>'
        f'<input type="text" name="name" maxlength="48" value="{esc(form["name"])}">'
        '<label>Icon</label>'
        f'<div class="lg-icon-pick" role="group" aria-label="Pick a lounge icon">{"".join(icon_btns)}</div>'
        f'<input type="hidden" name="icon" id="elIcon" value="{esc(cur_icon)}">'
        '<label>Description</label>'
        f'<textarea name="description" rows="2" maxlength="90">{esc(form["description"])}</textarea>'
        '<div class="lg-sheet-btns">'
        f'<a class="lg-ghost" href="{back}">Cancel</a>'
        '<button type="submit" class="lg-primary">Save changes</button>'
        '</div></form></div>'
        "<script>document.querySelectorAll('.lg-icon-btn').forEach(function(b){"
        "b.addEventListener('click',function(){"
        "document.querySelectorAll('.lg-icon-btn').forEach(function(x){x.classList.remove('on');});"
        "b.classList.add('on');"
        "document.getElementById('elIcon').value=b.getAttribute('data-icon');});});</script>")
    return page("Crew Lounge", user, body)


@app.route("/lounge/<int:lounge_id>/follow", methods=["POST"])
@login_required
def lounge_follow_lounge(lounge_id):
    user = current_user()
    db = get_db()
    row = db.execute("SELECT id FROM lounge_follows WHERE user_id=? "
                     "AND lounge_id = ?", (user["id"], lounge_id)).fetchone()
    if row:
        db.execute("DELETE FROM lounge_follows WHERE id=?", (row["id"],))
    else:
        db.execute("INSERT INTO lounge_follows (user_id, lounge_id) VALUES (?,?)",
                   (user["id"], lounge_id))
    db.commit()
    if request.form.get("from") == "selector":
        # Star tap in the selector list: toggle only — go back to the
        # plain selector view, never into the lounge itself.
        return redirect(url_for("lounge_home"))
    return redirect(url_for("lounge_home", lounge_id=lounge_id))


@app.route("/lounge/prefs", methods=["POST"])
@login_required
def lounge_prefs():
    user = current_user()
    db = get_db()
    key = request.form.get("pref_key", "")
    if key in {k for k, _l, _d in LOUNGE_PREF_DEFS}:
        enabled = 1 if request.form.get("enabled") else 0
        db.execute("INSERT INTO lounge_notif_prefs (user_id, pref_key, enabled) "
                   "VALUES (?,?,?) ON CONFLICT(user_id, pref_key) "
                   "DO UPDATE SET enabled = excluded.enabled"
                   if USE_POSTGRES else
                   "INSERT OR REPLACE INTO lounge_notif_prefs "
                   "(user_id, pref_key, enabled) VALUES (?,?,?)",
                   (user["id"], key, enabled))
        db.commit()
    return redirect(url_for("lounge_home"))


@app.route("/lounge/report", methods=["GET", "POST"])
@login_required
def lounge_report():
    user = current_user()
    db = get_db()
    target_type = request.values.get("target_type", "")
    target_id = request.values.get("target_id", type=int)
    back = request.values.get("back", "") or url_for("lounge_home")
    if not back.startswith("/") or back.startswith("//"):
        back = url_for("lounge_home")
    if target_type not in ("discussion", "comment") or not target_id:
        return redirect(url_for("lounge_home"))
    if target_type == "discussion":
        t = db.execute("SELECT d.title AS label, d.user_id, u.name AS author "
                       "FROM lounge_discussions d JOIN users u ON u.id = d.user_id "
                       "WHERE d.id = ?", (target_id,)).fetchone()
    else:
        t = db.execute("SELECT substr(c.body, 1, 80) AS label, c.user_id, "
                       "u.name AS author FROM lounge_comments c "
                       "JOIN users u ON u.id = c.user_id WHERE c.id = ?",
                       (target_id,)).fetchone()
    if not t or t["user_id"] == user["id"]:
        return redirect(back)
    if request.method == "POST":
        reason = request.form.get("reason", "").strip() or "Other"
        inserted = False
        try:
            db.execute("INSERT INTO lounge_reports (target_type, target_id, "
                       "reporter_id, reason) VALUES (?,?,?,?)",
                       (target_type, target_id, user["id"], reason))
            db.commit()
            inserted = True
        except _INTEGRITY_ERRORS:
            db.rollback()
        if inserted:
            _lg_maybe_hide(db, target_type, target_id)
            admin_email = os.environ.get("ADMIN_EMAIL", "").strip()
            if admin_email:
                send_email(admin_email, "BtwnFlghts: Crew Lounge content was reported",
                           f"{user['name']} reported a {target_type} in the "
                           f"Crew Lounge by {t['author']} (reason: {reason}).\n\n"
                           "Content flagged by 3 members is hidden "
                           "automatically. You can review reported content in "
                           "the Crew Lounge moderation queue — reports are "
                           "acted on within 24 hours.")
        return redirect(back)
    body = f"""<div class="card"><h2>Report {target_type}</h2>
      <p class="muted">Flag <strong>{esc(t['label'])}</strong> by {esc(t['author'])}. Content flagged by 3 members is hidden.</p>
      <form method="post"><input type="hidden" name="target_type" value="{target_type}">
      <input type="hidden" name="target_id" value="{target_id}">
      <input type="hidden" name="back" value="{esc(back)}">
      <label>Reason</label><select name="reason">
      <option>Spam</option><option>Inappropriate</option><option>Inaccurate</option><option>Other</option>
      </select><button type="submit">Send report</button></form></div>"""
    return page("Crew Lounge", user, body)


@app.route("/lounge/moderation")
@login_required
def lounge_moderation():
    user = current_user()
    if not _can_moderate_lounge(user):
        abort(403)
    db = get_db()
    items = _lg_reported_items(db)
    if not items:
        listing = '<p class="muted">Nothing waiting for review.</p>'
    else:
        rows = []
        for i in items:
            status = "Hidden (3+ reports)" if i["hidden"] else "Visible"
            reasons = esc(", ".join(sorted(set(i["reasons"]))))
            remove_btn = ""
            if not i["hidden"]:
                remove_btn = (
                    f'<form method="post" action="/lounge/moderation/remove" class="lg-act-form">'
                    f'<input type="hidden" name="target_type" value="{i["target_type"]}">'
                    f'<input type="hidden" name="target_id" value="{i["target_id"]}">'
                    '<button type="submit" class="lg-act">Remove content</button></form>')
            rows.append(
                f'<div class="lg-mod-item"><div class="lg-mod-item-head">'
                f'<span class="lg-mod-count">{i["n"]}</span>'
                f'<strong>{esc(i["label"])}</strong></div>'
                f'<p class="muted">{esc(i["target_type"])} by {esc(i["author"])} · '
                f'{status}<br>Reasons: {reasons}</p>'
                f'<div class="lg-actions">{remove_btn}'
                f'<form method="post" action="/lounge/moderation/dismiss" class="lg-act-form">'
                f'<input type="hidden" name="target_type" value="{i["target_type"]}">'
                f'<input type="hidden" name="target_id" value="{i["target_id"]}">'
                '<button type="submit" class="lg-act">Dismiss report</button></form>'
                '</div></div>')
        listing = "".join(rows)
    body = ('<p class="lg-back"><a href="/lounge">← Back to the Crew Lounge</a></p>'
            '<div class="card"><h2>Moderation queue</h2>'
            '<p class="muted">Reported content, kept light: remove it, or '
            'dismiss the report.</p>' + listing + '</div>')
    return page("Crew Lounge", user, body)


@app.route("/lounge/moderation/remove", methods=["POST"])
@login_required
def lounge_moderation_remove():
    user = current_user()
    if not _can_moderate_lounge(user):
        abort(403)
    db = get_db()
    target_type = request.form.get("target_type", "")
    target_id = request.form.get("target_id", type=int)
    if target_type in ("discussion", "comment") and target_id:
        tbl = ("lounge_discussions" if target_type == "discussion"
               else "lounge_comments")
        db.execute(f"UPDATE {tbl} SET hidden = 1 WHERE id = ?", (target_id,))
        db.execute("DELETE FROM lounge_reports WHERE target_type=? AND target_id=?",
                   (target_type, target_id))
        db.commit()
    return redirect(url_for("lounge_moderation"))


@app.route("/lounge/moderation/dismiss", methods=["POST"])
@login_required
def lounge_moderation_dismiss():
    user = current_user()
    if not _can_moderate_lounge(user):
        abort(403)
    db = get_db()
    target_type = request.form.get("target_type", "")
    target_id = request.form.get("target_id", type=int)
    if target_type in ("discussion", "comment") and target_id:
        db.execute("DELETE FROM lounge_reports WHERE target_type=? AND target_id=?",
                   (target_type, target_id))
        db.commit()
    return redirect(url_for("lounge_moderation"))


@app.route("/lounge/airport-lookup")
@login_required
def lounge_airport_lookup():
    """Airport matches for the lounge airport fields — the same bundled
    dataset and K-prefix normalization as check-in."""
    q = (request.args.get("q", "") or "").strip().upper()
    exact = None
    canon = _lg_canon_airport(q) if len(q) >= 3 else None
    if canon:
        exact = {"code": canon, "display": _lg_airport_display(canon)}
    results = []
    if len(q) >= 2:
        seen = set()
        ql = q.lower()
        for code, (lat, lon, city, name) in AIRPORT_COORDS.items():
            c = _lg_canon_airport(code)
            if not c or c in seen:
                continue
            if (code.startswith(q) or c.startswith(q)
                    or ql in city.lower() or ql in name.lower()):
                seen.add(c)
                results.append({"code": c, "name": AIRPORT_COORDS[c][3],
                                "city": AIRPORT_COORDS[c][2],
                                "state": airport_state(c),
                                "display": _lg_airport_display(c)})
            if len(results) >= 8:
                break
    return jsonify({"exact": exact, "results": results})


@app.route("/lounge-photo/<int:photo_id>")
def lounge_photo(photo_id):
    row = get_db().execute("SELECT data FROM lounge_photos WHERE id=?",
                           (photo_id,)).fetchone()
    if not row:
        return "Not found", 404
    return Response(base64.b64decode(row["data"]), mimetype="image/jpeg")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "stale-checkin-sweep":
        init_db()
        sweep_stale_checkins()
        sys.exit(0)
    init_db()
    port = int(os.environ.get("PORT", "5000"))
    app.run(host="0.0.0.0", port=port)
else:
    init_db()
