import os
import re
import html
import hashlib
import json
import math
import time
import sqlite3
import threading
import feedparser
import requests
import random
import shutil
from collections import Counter, defaultdict
from urllib.parse import urljoin, urlparse, urlunparse
from xml.sax.saxutils import escape as xml_escape
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime, parsedate_to_datetime

# --- KONFIGURASI PATH, TIMEZONE & DOMAIN OTOMATIS ---
DB_PATH = "database.sqlite"
RSS_FILE = "rss_list.txt"
KEYWORDS_FILE = "keywords.txt"
OUTPUT_DIR = "."
ARTIKEL_DIR = "artikel"
ITEMS_PER_PAGE = 200
MAX_DB_ARTICLES = 10000
DEFAULT_BATCH_SIZE = int(os.environ.get("BATCH_SIZE", "500"))
MAX_RUNTIME_MINUTES = int(os.environ.get("MAX_RUNTIME_MINUTES", "320"))
SCRAPE_RESERVE_MINUTES = int(os.environ.get("SCRAPE_RESERVE_MINUTES", "20"))

# Timezone lokal (default WIB = UTC+7) & filter berita 1 jam terakhir hari ini
LOCAL_TZ_OFFSET_HOURS = int(os.environ.get("TZ_OFFSET_HOURS", "7"))
LOCAL_TZ = timezone(timedelta(hours=LOCAL_TZ_OFFSET_HOURS))
ONLY_TODAY = os.environ.get("ONLY_TODAY", "0").strip() == "1"
MIN_PUBLISH_DATE = os.environ.get("MIN_PUBLISH_DATE", "").strip()
MAX_ARTICLE_AGE_HOURS = float(os.environ.get("MAX_ARTICLE_AGE_HOURS", "0"))
DB_RETENTION_HOURS = float(os.environ.get("DB_RETENTION_HOURS", "0"))
NEWS_SITEMAP_HOURS = float(os.environ.get("NEWS_SITEMAP_HOURS", "48"))
EXPORT_BLOGSPOT = os.environ.get("EXPORT_BLOGSPOT", "1").strip() != "0"
BLOGSPOT_MAX_POSTS = int(os.environ.get("BLOGSPOT_MAX_POSTS", "500"))
BLOGSPOT_CHUNK_SIZE = int(os.environ.get("BLOGSPOT_CHUNK_SIZE", "250"))
BLOGSPOT_AUTHOR = os.environ.get("BLOGSPOT_AUTHOR", "Global News Desk Editor").strip()
BLOGSPOT_BLOG_TITLE = os.environ.get("BLOGSPOT_BLOG_TITLE", "Global News Desk").strip()
BLOGSPOT_OUTPUT_FILE = os.environ.get("BLOGSPOT_OUTPUT_FILE", "blogspot_import.xml").strip()
DEFAULT_PLACEHOLDER_IMG = "https://via.placeholder.com/350x180/2563eb/ffffff?text=Global+News+Desk"

DB_LOCK = threading.Lock()

SITE_URL = os.environ.get("SITE_URL", "").strip()
FIREBASE_PROJECT_ID = os.environ.get("FIREBASE_PROJECT_ID", "").strip()
GH_REPO = os.environ.get("GITHUB_REPOSITORY", "")
GL_PROJECT_URL = os.environ.get("CI_PROJECT_URL", "")
GL_PAGES_URL = os.environ.get("CI_PAGES_URL", "")
GL_NS = os.environ.get("CI_PROJECT_NAMESPACE", "")
GL_PROJ = os.environ.get("CI_PROJECT_NAME", "")

if SITE_URL:
    BASE_URL = SITE_URL.rstrip("/")
elif FIREBASE_PROJECT_ID:
    BASE_URL = f"https://{FIREBASE_PROJECT_ID}.web.app"
elif "/" in GH_REPO:
    gh_owner, gh_name = GH_REPO.split("/", 1)
    if gh_name.lower() == f"{gh_owner.lower()}.github.io":
        BASE_URL = f"https://{gh_name.lower()}"
    else:
        BASE_URL = f"https://{gh_owner.lower()}.github.io/{gh_name}"
elif GL_PAGES_URL:
    BASE_URL = GL_PAGES_URL.rstrip("/")
elif GL_NS and GL_PROJ:
    BASE_URL = f"https://{GL_NS.lower()}.gitlab.io/{GL_PROJ}"
else:
    BASE_URL = "https://artikelsemua45.web.app"

HEADERS = {
    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36'
}

EN_SYNONYMS = {
    r'\bannounced\b': ['unveiled', 'revealed', 'declared', 'confirmed'],
    r'\bannounces\b': ['unveils', 'reveals', 'introduces', 'confirms'],
    r'\bsaid\b': ['stated', 'noted', 'remarked', 'mentioned'],
    r'\bsays\b': ['states', 'notes', 'indicates', 'claims'],
    r'\bnew\b': ['latest', 'upcoming', 'newly introduced', 'fresh'],
    r'\bbig\b': ['major', 'significant', 'massive', 'substantial'],
    r'\bissue\b': ['problem', 'concern', 'glitch', 'matter'],
    r'\bissues\b': ['problems', 'concerns', 'complications', 'challenges'],
    r'\busers\b': ['customers', 'consumers', 'owners', 'people'],
    r'\bcompany\b': ['firm', 'tech giant', 'organization', 'manufacturer'],
    r'\blaunched\b': ['rolled out', 'introduced', 'released', 'debuted'],
    r'\blaunches\b': ['rolls out', 'introduces', 'releases', 'debuts'],
    r'\bplan\b': ['strategy', 'initiative', 'proposal', 'blueprint'],
    r'\bplans\b': ['aims', 'intends', 'prepares', 'looks'],
    r'\bshowed\b': ['demonstrated', 'indicated', 'highlighted', 'revealed'],
    r'\bshows\b': ['demonstrates', 'indicates', 'highlights', 'reveals'],
    r'\bupdate\b': ['upgrade', 'revision', 'enhancement', 'patch'],
    r'\bimportant\b': ['crucial', 'key', 'notable', 'vital'],
    r'\bquickly\b': ['rapidly', 'swiftly', 'promptly'],
    r'\bcurrently\b': ['presently', 'at the moment', 'right now']
}

CATEGORY_RULES = {
    "AI & Tech": ["ai", "openai", "claude", "gemini", "llm", "chatgpt", "robot", "software", "cloud", "google", "microsoft", "meta", "anthropic"],
    "Hardware & Chips": ["nvidia", "amd", "intel", "chip", "gpu", "cpu", "semiconductor", "tsmc", "processor", "laptop", "gaming"],
    "EV & Auto": ["ev", "electric", "tesla", "byd", "car", "suv", "vehicle", "battery", "autonomous", "waymo", "cybertruck", "motor"],
    "Gadgets": ["apple", "iphone", "android", "samsung", "pixel", "phone", "smartphone", "camera", "watch", "ipad", "macbook"],
    "Business & Policy": ["trump", "senate", "law", "investigation", "china", "tariff", "billion", "million", "ceo", "stock", "market", "sec", "trade"]
}

STOP_WORDS = {
    'the', 'and', 'for', 'with', 'that', 'this', 'from', 'its', 'are', 'was',
    'latest', 'update', 'report', 'news', 'breaking', 'new', 'how', 'why',
    'what', 'when', 'who', 'will', 'can', 'has', 'have', 'had', 'not', 'but',
    'out', 'about', 'into', 'over', 'after', 'more', 'your', 'you', 'all'
}

ENGLISH_DISTINCTIVE_STOPWORDS = {
    'the', 'and', 'of', 'to', 'is', 'that', 'for', 'with', 'are', 'was',
    'from', 'this', 'have', 'has', 'had', 'they', 'their', 'which', 'will',
    'would', 'been', 'were', 'said', 'about', 'into', 'could', 'than', 'other'
}

ADSTERRA_CODE = """
<div style="text-align:center; margin:20px 0;">
    <script type="text/javascript">
        atOptions = {
            'key' : 'f9e40eb3b3cd05f1038aac7b36b33ad2',
            'format' : 'iframe',
            'height' : 90,
            'width' : 728,
            'params' : {}
        };
    </script>
    <script type="text/javascript" src="https://upholdbrilliancerecast.com/f9e40eb3b3cd05f1038aac7b36b33ad2/invoke.js"></script>
</div>
"""


# --- HELPER TIMEZONE & WAKTU KONSISTEN (UTC & LOKAL) ---

def now_utc():
    return datetime.now(timezone.utc)


def now_local():
    return datetime.now(LOCAL_TZ)


def parse_to_utc(raw_dt):
    """Parse ISO-8601, RFC-2822, atau struct_time feedparser ke datetime UTC-aware."""
    if raw_dt is None:
        return None
    if isinstance(raw_dt, datetime):
        return raw_dt.replace(tzinfo=timezone.utc) if raw_dt.tzinfo is None else raw_dt.astimezone(timezone.utc)
    if isinstance(raw_dt, time.struct_time) or (isinstance(raw_dt, tuple) and len(raw_dt) >= 6):
        try:
            return datetime(*raw_dt[:6], tzinfo=timezone.utc)
        except Exception:
            return None

    raw = str(raw_dt).strip()
    if not raw:
        return None

    for parser in (
        lambda s: datetime.fromisoformat(s.replace("Z", "+00:00")),
        parsedate_to_datetime,
    ):
        try:
            dt = parser(raw)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            else:
                dt = dt.astimezone(timezone.utc)
            return dt
        except Exception:
            pass

    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d"):
        try:
            return datetime.strptime(raw[:19], fmt).replace(tzinfo=timezone.utc)
        except Exception:
            pass
    return None


def format_iso_local(dt_or_str=None):
    """Format datetime ke ISO-8601 dengan offset timezone lokal eksplisit (mis. +07:00)."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    if dt is None:
        dt = now_utc()
    return dt.astimezone(LOCAL_TZ).isoformat(timespec="seconds")


def format_iso_utc_z(dt_or_str=None):
    """Format datetime ke ISO-8601 UTC berakhiran Z."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    if dt is None:
        dt = now_utc()
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def format_relative_age(dt_or_str):
    """Menghasilkan label tanggal-jam lokal + usia relatif dalam bahasa Inggris."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return "-", "-", ""
    local_dt = dt.astimezone(LOCAL_TZ)
    diff_sec = max(0, int((now_utc() - dt).total_seconds()))
    if diff_sec < 60:
        rel = "Just now"
    elif diff_sec < 3600:
        mins = diff_sec // 60
        rel = f"{mins} min ago" if mins == 1 else f"{mins} mins ago"
    elif diff_sec < 86400:
        hrs = diff_sec // 3600
        rel = f"{hrs} hour ago" if hrs == 1 else f"{hrs} hours ago"
    else:
        days = diff_sec // 86400
        rel = f"{days} day ago" if days == 1 else f"{days} days ago"
    date_label = local_dt.strftime("%d %b %Y, %H:%M")
    return date_label, rel, local_dt.isoformat(timespec="seconds")


def create_slug(title, artikel_id):
    clean = re.sub(r'[^a-zA-Z0-9\s-]', '', str(title)).lower()
    slug = re.sub(r'[\s-]+', '-', clean).strip('-')
    if not slug:
        slug = "news-article"
    return f"{slug[:65]}-{artikel_id}.html"


def get_article_rel_url(title, artikel_id):
    return f"{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"


def get_article_abs_url(title, artikel_id):
    return f"{BASE_URL}/{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"


def get_category_filename(category_name):
    slug = re.sub(r'[^a-z0-9]+', '-', str(category_name).lower()).strip('-')
    return f"category-{slug or 'general'}.html"


def apply_synonym_spin(text):
    for pattern, replacements in EN_SYNONYMS.items():
        if re.search(pattern, text, flags=re.IGNORECASE):
            if random.random() < 0.6:
                rep = random.choice(replacements)

                def replace_match(match):
                    word = match.group(0)
                    if word.istitle():
                        return rep.capitalize()
                    elif word.isupper():
                        return rep.upper()
                    return rep

                text = re.sub(pattern, replace_match, text, count=1, flags=re.IGNORECASE)
    return text


def paraphrase_title(title):
    if not title or title in ('No Title', 'Untitled Article', 'Tanpa Judul'):
        return 'Untitled Article'
    spun_title = apply_synonym_spin(title.strip())
    prefixes = ["Latest Update: ", "Tech Report: ", "Industry News: ", "Breaking: "]
    if random.random() < 0.30 and not any(spun_title.startswith(p) for p in prefixes):
        spun_title = random.choice(prefixes) + spun_title
    return spun_title


def local_paraphrase(text_html):
    if not text_html:
        return text_html
    try:
        soup = BeautifulSoup(text_html, 'html.parser')
        paragraphs = soup.find_all('p')
        transition_phrases = [
            "According to recent reports, ",
            "Sources indicate that ",
            "In a recent development, ",
            "Industry observers note that ",
            "It has been revealed that ",
            "Recent findings suggest that "
        ]
        new_paragraphs = []
        for p in paragraphs:
            text = p.get_text().strip()
            if not text:
                continue
            text = apply_synonym_spin(text)
            sentences = [s.strip() for s in re.split(r'(?<=[.!?])\s+', text) if s.strip()]
            if sentences and len(sentences) > 1 and random.random() < 0.55:
                first_sent = sentences[0]
                if not first_sent.startswith(tuple(transition_phrases)):
                    if len(first_sent) > 1 and not first_sent[:2].isupper():
                        first_sent = first_sent[0].lower() + first_sent[1:]
                    sentences[0] = random.choice(transition_phrases) + first_sent
            modified_text = ' '.join(sentences)
            if not modified_text.endswith(('.', '!', '?')):
                modified_text += '.'
            new_paragraphs.append(f"<p>{modified_text}</p>")
        return "\n".join(new_paragraphs) if new_paragraphs else text_html
    except Exception:
        return text_html


def detect_category(title):
    title_lower = str(title).lower()
    for category, keywords in CATEGORY_RULES.items():
        if any(re.search(r'\b' + re.escape(kw) + r'\b', title_lower) for kw in keywords):
            return category
    return "General"


def detect_sentiment(title):
    title_lower = str(title).lower()
    positive_words = ['surge', 'jump', 'gain', 'growth', 'boost', 'success', 'win', 'positive', 'rise']
    warning_words = ['risk', 'threat', 'attack', 'crash', 'drop', 'warning', 'decline', 'vulnerability', 'lawsuit', 'issue']
    if any(w in title_lower for w in positive_words):
        return "📈 Bullish"
    elif any(w in title_lower for w in warning_words):
        return "⚠️ Warning"
    return "⚖️ Neutral"


def extract_source_domain(url):
    try:
        netloc = urlparse(str(url)).netloc.lower()
        netloc = re.sub(r'^www\.', '', netloc)
        parts = netloc.split('.')
        if len(parts) >= 2:
            name = parts[-2]
            special_names = {
                'theverge': 'The Verge',
                'techcrunch': 'TechCrunch',
                'arstechnica': 'Ars Technica',
                'engadget': 'Engadget',
                'wired': 'WIRED',
                'cnbc': 'CNBC',
                'bbc': 'BBC News',
                'cnn': 'CNN',
                'nytimes': 'NY Times',
                'reuters': 'Reuters',
                'bloomberg': 'Bloomberg',
                'huggingface': 'Hugging Face',
                'spring': 'PsyBlog',
                'delish': 'Delish'
            }
            return special_names.get(name, name.capitalize())
        return netloc or "News Source"
    except Exception:
        return "News Source"


def calculate_read_time(html_content):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        for script in soup(["script", "style"]):
            script.decompose()
        plain = soup.get_text(" ", strip=True)
        words = plain.split()
        word_count = len(words)
        sentence_count = max(1, len(re.findall(r'[.!?]+', plain)))
        minutes = max(1, round(word_count / 200))
        return minutes, word_count, sentence_count
    except Exception:
        return 1, 150, 8


def get_depth_tier(word_count):
    if word_count < 150:
        return "⚡ Quick Read"
    elif word_count < 500:
        return "📖 Standard"
    return "📚 Deep Dive"


def generate_tldr(html_content):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        body_div = soup.find('div', class_='article-body')
        paragraphs = body_div.find_all('p') if body_div else soup.find_all('p')
        valid_sents = []
        for p in paragraphs:
            txt = p.get_text().strip()
            if len(txt) > 50 and "read original article" not in txt.lower():
                sents = [s.strip() for s in re.split(r'(?<=[.!?])\s+', txt) if len(s.strip()) > 35]
                if sents:
                    valid_sents.append(sents[0])
            if len(valid_sents) >= 3:
                break
        if len(valid_sents) < 2:
            return ""
        bullets = "".join([f"<li style='margin-bottom:6px;'>{s}</li>" for s in valid_sents[:3]])
        return f"""
        <div class="tldr-box" style="background: rgba(37, 99, 235, 0.08); border-left: 4px solid #2563eb; padding: 14px 18px; border-radius: 8px; margin: 18px 0;">
            <div style="font-weight: 700; margin-bottom: 8px; color: #2563eb; font-size: 14px;">💡 Key Takeaways</div>
            <ul style="margin: 0; padding-left: 18px; font-size: 14px; line-height: 1.6;">{bullets}</ul>
        </div>
        """
    except Exception:
        return ""


def generate_table_of_contents(html_content, artikel_id, is_standalone=False):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        body_div = soup.find('div', class_='article-body')
        if not body_div:
            return html_content
        paragraphs = [p for p in body_div.find_all('p') if "read original article" not in p.get_text().lower()]
        if len(paragraphs) < 5:
            return html_content

        mid_idx = len(paragraphs) // 2
        paragraphs[0]['id'] = f"sec-start-{artikel_id}"
        paragraphs[mid_idx]['id'] = f"sec-mid-{artikel_id}"
        paragraphs[-1]['id'] = f"sec-end-{artikel_id}"

        onclick_attr = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-start-{artikel_id}\')"'
        onclick_mid = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-mid-{artikel_id}\')"'
        onclick_end = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-end-{artikel_id}\')"'

        toc_html = f"""
        <div style="display:flex; flex-wrap:wrap; align-items:center; gap:8px; margin:12px 0 18px 0; padding:10px 14px; border:1px solid var(--border, #e2e8f0); border-radius:8px; font-size:13px;">
            <strong style="color:var(--text-muted, #64748b);">📑 Quick Jump:</strong>
            <a href="#sec-start-{artikel_id}" {onclick_attr} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">1. Overview</a>
            <span style="color:var(--text-muted, #64748b);">•</span>
            <a href="#sec-mid-{artikel_id}" {onclick_mid} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">2. Key Details</a>
            <span style="color:var(--text-muted, #64748b);">•</span>
            <a href="#sec-end-{artikel_id}" {onclick_end} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">3. Closing Notes</a>
        </div>
        """
        return toc_html + str(soup)
    except Exception:
        return html_content


def extract_trending_topics(chunk, top_n=10):
    word_counts = Counter()
    for row in chunk:
        words = re.findall(r'\b[A-Za-z]{4,}\b', str(row[1]))
        for w in words:
            wl = w.lower()
            if wl not in STOP_WORDS:
                word_counts[w.capitalize()] += 1
    top_words = [word for word, count in word_counts.most_common(top_n) if count >= 2]
    if not top_words:
        return ""
    tags_html = "".join([
        f'<button class="trend-tag" onclick="searchTopic(\'{w.lower()}\')">🔥 #{w}</button>'
        for w in top_words
    ])
    return f"""
    <div class="trending-bar">
        <span style="font-size:12px; font-weight:700; color:var(--text-muted); margin-right:4px;">POPULAR TAGS:</span>
        {tags_html}
    </div>
    """


def generate_breaking_ticker(chunk, limit=6):
    latest = chunk[:limit]
    if not latest:
        return ""
    links = "".join([
        f'<a class="ticker-item" href="{get_article_rel_url(row[1], row[0])}" style="text-decoration:none;">⚡ #{row[0]} {row[1]}</a>'
        for row in latest
    ])
    return f"""
    <div class="ticker-wrap">
        <div class="ticker-label">BREAKING</div>
        <div class="ticker-scroll">
            <div class="ticker-track">{links}{links}</div>
        </div>
    </div>
    """


def build_related_index(rows):
    """Bangun inverted index kata satu kali agar pencarian artikel terkait berjalan O(1) kandidat."""
    row_titles = {}
    row_words = {}
    inverted = defaultdict(list)
    for row in rows:
        r_id, r_judul = row[0], row[1]
        words = {w for w in re.findall(r'\b[a-z]{3,}\b', str(r_judul).lower()) if w not in STOP_WORDS}
        row_titles[r_id] = r_judul
        row_words[r_id] = words
        for w in words:
            inverted[w].append(r_id)
    return row_titles, row_words, inverted


def get_related_articles_links(current_id, current_title, all_rows, limit=4, is_inside_subdir=True, related_index=None):
    if related_index is None:
        related_index = build_related_index(all_rows)
    row_titles, row_words, inverted = related_index

    current_words = row_words.get(current_id)
    if current_words is None:
        current_words = {w for w in re.findall(r'\b[a-z]{3,}\b', str(current_title).lower()) if w not in STOP_WORDS}

    overlap_counts = Counter()
    for w in current_words:
        for cand_id in inverted.get(w, ()):
            if cand_id != current_id:
                overlap_counts[cand_id] += 1

    if overlap_counts:
        top_ids = [
            cid for cid, _ in sorted(
                overlap_counts.items(),
                key=lambda x: (x[1], x[0]),
                reverse=True
            )[:limit]
        ]
    else:
        top_ids = [r[0] for r in all_rows if r[0] != current_id][:limit]

    if not top_ids:
        return ""

    items_html = ""
    for r_id in top_ids:
        r_judul = row_titles.get(r_id, "")
        slug_href = create_slug(r_judul, r_id) if is_inside_subdir else get_article_rel_url(r_judul, r_id)
        items_html += f"""
        <a href="{slug_href}" style="display:block; width:100%; box-sizing:border-box; text-align:left; text-decoration:none; background:transparent; border:1px solid var(--border, #e2e8f0); padding:10px 14px; border-radius:8px; margin-bottom:8px; color:var(--text-main, #1e293b); font-size:14px; font-weight:600; transition:0.2s;">
            📰 #{r_id}. {r_judul}
        </a>
        """
    return f"""
    <div style="margin-top: 28px; padding-top: 18px; border-top: 1px dashed var(--border, #e2e8f0);">
        <h3 style="font-size: 16px; margin: 0 0 12px 0; color: var(--text-main, #1e293b);">🔗 Related Articles</h3>
        {items_html}
    </div>
    """


def generate_news_schema(chunk, page_url, page_title="Global News Desk - Interactive News Portal (Latest Updates)"):
    now_iso = format_iso_local(now_local())
    latest_pub_iso = format_iso_local(chunk[0][4]) if chunk and chunk[0][4] else now_iso

    item_list = []
    for idx, item in enumerate(chunk[:20], 1):
        artikel_id, judul, _, gambar, tanggal_publish, tanggal_update, _ = item
        pub_iso = format_iso_local(tanggal_publish) if tanggal_publish else now_iso
        mod_iso = format_iso_local(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else now_iso
        entry = {
            "@type": "ListItem",
            "position": idx,
            "item": {
                "@type": "NewsArticle",
                "headline": judul[:110],
                "url": get_article_abs_url(judul, artikel_id),
                "datePublished": pub_iso,
                "dateModified": mod_iso,
                "inLanguage": "en",
                "author": {"@type": "Person", "name": "Global News Desk Editor"},
                "publisher": {
                    "@type": "NewsMediaOrganization",
                    "name": "Global News Desk",
                    "logo": {"@type": "ImageObject", "url": f"{BASE_URL}/favicon.ico"}
                },
                "image": validate_image_url(gambar)
            }
        }
        item_list.append(entry)

    collection_page_schema = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": page_title,
        "url": page_url,
        "datePublished": latest_pub_iso,
        "dateModified": now_iso,
        "inLanguage": "en",
        "isPartOf": {"@type": "WebSite", "url": f"{BASE_URL}/", "name": "Global News Desk"}
    }

    breadcrumb = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": "Catalog", "item": page_url}
        ]
    }

    item_list_schema = {
        "@context": "https://schema.org",
        "@type": "ItemList",
        "itemListElement": item_list
    }
    return (
        f'<script type="application/ld+json">{json.dumps(collection_page_schema, ensure_ascii=False)}</script>\n'
        f'<script type="application/ld+json">{json.dumps(item_list_schema, ensure_ascii=False)}</script>\n'
        f'<script type="application/ld+json">{json.dumps(breadcrumb, ensure_ascii=False)}</script>'
    )


def generate_json_api_export(rows):
    api_dir = os.path.join(OUTPUT_DIR, "api")
    os.makedirs(api_dir, exist_ok=True)
    api_data = []
    for row in rows:
        artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = row
        soup = BeautifulSoup(konten, 'html.parser')
        plain_text = soup.get_text(" ", strip=True)
        api_data.append({
            "id": artikel_id,
            "title": judul,
            "url": get_article_abs_url(judul, artikel_id),
            "source_link": link,
            "image": validate_image_url(gambar),
            "category": detect_category(judul),
            "sentiment": detect_sentiment(judul),
            "source": extract_source_domain(link),
            "published": format_iso_local(tanggal_publish) if tanggal_publish else format_iso_local(),
            "updated": format_iso_local(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else format_iso_local(),
            "language": "en",
            "snippet": plain_text[:200]
        })
    with open(os.path.join(api_dir, "articles.json"), "w", encoding="utf-8") as f:
        json.dump(api_data, f, indent=2, ensure_ascii=False)


def generate_rss_feeds_per_category(rows):
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_rfc = format_datetime(now_local())

    latest_rows = rows[:30]
    items_xml = []
    for row in latest_rows:
        artikel_id, judul, konten, _, tanggal_publish, _, _ = row
        soup = BeautifulSoup(konten, 'html.parser')
        desc = soup.get_text(" ", strip=True)[:280]
        safe_title = xml_escape(judul)
        safe_desc = xml_escape(desc)
        item_url = xml_escape(get_article_abs_url(judul, artikel_id))
        pub_dt = (parse_to_utc(tanggal_publish) or now_utc()).astimezone(LOCAL_TZ)
        pub_rfc = format_datetime(pub_dt)
        items_xml.append(f"""
        <item>
            <title>{safe_title}</title>
            <link>{item_url}</link>
            <guid>{item_url}</guid>
            <pubDate>{pub_rfc}</pubDate>
            <description>{safe_desc}...</description>
        </item>""")

    main_rss = f"""<?xml version="1.0" encoding="UTF-8" ?>
<rss version="2.0">
<channel>
    <title>Global News Desk - Latest English News Feed</title>
    <link>{BASE_URL}/</link>
    <description>Hourly curated English technology, automotive, and business news.</description>
    <language>en-us</language>
    <lastBuildDate>{now_rfc}</lastBuildDate>
    <pubDate>{now_rfc}</pubDate>
    {''.join(items_xml)}
</channel>
</rss>"""
    main_rss = inject_websub_hub_into_rss(main_rss)
    with open(os.path.join(OUTPUT_DIR, "feed.xml"), "w", encoding="utf-8") as f:
        f.write(main_rss)

    for cat in CATEGORY_RULES.keys():
        cat_rows = [r for r in rows if detect_category(r[1]) == cat][:15]
        if not cat_rows:
            continue
        cat_items = []
        for row in cat_rows:
            artikel_id, judul, konten, _, tanggal_publish, _, _ = row
            soup = BeautifulSoup(konten, 'html.parser')
            desc = soup.get_text(" ", strip=True)[:280]
            safe_title = xml_escape(judul)
            safe_desc = xml_escape(desc)
            item_url = xml_escape(get_article_abs_url(judul, artikel_id))
            pub_dt = (parse_to_utc(tanggal_publish) or now_utc()).astimezone(LOCAL_TZ)
            pub_rfc = format_datetime(pub_dt)
            cat_items.append(f"""
            <item>
                <title>{safe_title}</title>
                <link>{item_url}</link>
                <guid>{item_url}</guid>
                <pubDate>{pub_rfc}</pubDate>
                <description>{safe_desc}...</description>
            </item>""")

        cat_filename = f"feed-{cat.lower().replace(' & ', '-').replace(' ', '-')}.xml"
        cat_rss = f"""<?xml version="1.0" encoding="UTF-8" ?>
<rss version="2.0">
<channel>
    <title>Global News Desk - {cat}</title>
    <link>{BASE_URL}/</link>
    <description>Curated English news feed for {cat}.</description>
    <language>en-us</language>
    <lastBuildDate>{now_rfc}</lastBuildDate>
    <pubDate>{now_rfc}</pubDate>
    {''.join(cat_items)}
</channel>
</rss>"""
        with open(os.path.join(OUTPUT_DIR, cat_filename), "w", encoding="utf-8") as f:
            f.write(cat_rss)


def init_db():
    db_dir = os.path.dirname(DB_PATH)
    if db_dir:
        os.makedirs(db_dir, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("PRAGMA journal_mode=WAL;")
    cursor.execute("PRAGMA synchronous=NORMAL;")
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS artikel (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            link TEXT UNIQUE,
            judul TEXT,
            konten TEXT,
            gambar TEXT,
            tanggal_publish TEXT,
            tanggal_update TEXT
        )
    """)
    cursor.execute(f"DELETE FROM artikel WHERE id NOT IN (SELECT id FROM artikel ORDER BY id DESC LIMIT {MAX_DB_ARTICLES})")
    conn.commit()

    cursor.execute("PRAGMA table_info(artikel)")
    columns = [col[1] for col in cursor.fetchall()]
    if 'gambar' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN gambar TEXT")
    if 'tanggal_publish' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN tanggal_publish TEXT")
    if 'tanggal_update' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN tanggal_update TEXT")
    conn.commit()
    conn.close()


def enforce_sqlite_size_limit(db_path=DB_PATH, max_mb=45):
    """Memastikan ukuran file SQLite tetap di bawah max_mb (default 45 MB) agar aman untuk git push GitHub."""
    if not os.path.exists(db_path):
        return 0
    max_bytes = int(max_mb) * 1024 * 1024
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        conn.execute("PRAGMA wal_checkpoint(TRUNCATE);")
        conn.execute("PRAGMA journal_mode=DELETE;")
        conn.execute("VACUUM;")
        conn.close()

        while os.path.exists(db_path) and os.path.getsize(db_path) > max_bytes:
            conn = sqlite3.connect(db_path, timeout=30)
            cur = conn.cursor()
            cur.execute("SELECT COUNT(*) FROM artikel")
            total = int(cur.fetchone()[0])
            if total <= 200:
                conn.close()
                break
            delete_count = max(100, total // 6)
            cur.execute(
                "DELETE FROM artikel WHERE id IN (SELECT id FROM artikel ORDER BY id ASC LIMIT ?)",
                (delete_count,),
            )
            conn.commit()
            conn.execute("VACUUM;")
            conn.close()
        return os.path.getsize(db_path) if os.path.exists(db_path) else 0
    except Exception:
        return 0


def export_backend_reports(total_baru, total_duplikat):
    try:
        backup_path = os.path.join(OUTPUT_DIR, "database_backup.sqlite")
        if os.path.exists(backup_path):
            os.remove(backup_path)

        db_bytes = enforce_sqlite_size_limit(DB_PATH, max_mb=45)

        report = {
            "lastBuild": format_iso_local(now_local()),
            "totalNewArticles": total_baru,
            "totalDuplicates": total_duplikat,
            "totalDatabaseArticles": count_database_articles(DB_PATH),
            "databaseSizeMB": round(db_bytes / (1024 * 1024), 2) if db_bytes else 0,
            "status": "Success"
        }
        with open(os.path.join(OUTPUT_DIR, "scrape_report.json"), "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)

        manifest = {
            "name": "Global News Desk - Interactive News Portal",
            "short_name": "GlobalNews",
            "start_url": "index.html",
            "display": "standalone",
            "background_color": "#0f172a",
            "theme_color": "#2563eb",
            "icons": [{"src": "favicon.ico", "sizes": "64x64 32x32 24x24 16x16", "type": "image/x-icon"}]
        }
        with open(os.path.join(OUTPUT_DIR, "manifest.json"), "w", encoding="utf-8") as f:
            json.dump(manifest, f, indent=2)
    except Exception:
        pass


def fetch_feed_safely(feed_url, timeout=12):
    """Ambil RSS menggunakan requests+timeout agar server feed lambat tidak membuat worker hang."""
    try:
        resp = requests.get(feed_url, headers=HEADERS, timeout=timeout)
        if resp.status_code != 200 or not resp.content:
            return None
        return feedparser.parse(resp.content)
    except Exception:
        return None


def extract_publish_date_from_soup(soup):
    """Ekstrak tanggal & jam terbit akurat dari meta tag, JSON-LD, atau elemen <time>."""
    meta_props = [
        'article:published_time', 'og:published_time', 'article:modified_time',
        'og:updated_time', 'datePublished', 'publishdate', 'pubdate',
        'sailthru.date', 'DC.date.issued', 'date'
    ]
    for prop in meta_props:
        meta = (
            soup.find('meta', property=prop)
            or soup.find('meta', attrs={'name': prop})
            or soup.find('meta', attrs={'itemprop': prop})
        )
        if meta and meta.get('content'):
            val = meta['content'].strip()
            if parse_to_utc(val) is not None:
                return val

    for script in soup.find_all('script', type='application/ld+json'):
        try:
            raw_json = script.string or script.get_text()
            if not raw_json:
                continue
            data = json.loads(raw_json)
            stack = data if isinstance(data, list) else [data]
            for obj in stack:
                if not isinstance(obj, dict):
                    continue
                for key in ('datePublished', 'dateModified', 'dateCreated'):
                    if obj.get(key) and parse_to_utc(obj[key]) is not None:
                        return str(obj[key]).strip()
                graph = obj.get('@graph')
                if isinstance(graph, list):
                    for node in graph:
                        if isinstance(node, dict):
                            for key in ('datePublished', 'dateModified'):
                                if node.get(key) and parse_to_utc(node[key]) is not None:
                                    return str(node[key]).strip()
        except Exception:
            pass

    time_tag = soup.find('time', attrs={'datetime': True})
    if time_tag and time_tag.get('datetime'):
        val = time_tag['datetime'].strip()
        if parse_to_utc(val) is not None:
            return val
    return None


def extract_full_content(url):
    try:
        response = requests.get(url, headers=HEADERS, timeout=10)
        if response.status_code != 200:
            return None, None, None

        soup = BeautifulSoup(response.text, 'html.parser')

        image_url = None
        og_image = soup.find('meta', property='og:image') or soup.find('meta', attrs={'name': 'og:image'})
        if og_image and og_image.get('content'):
            image_url = og_image['content']
        image_url = validate_image_url(image_url)

        tanggal = extract_publish_date_from_soup(soup)

        for element in soup(["script", "style", "nav", "footer", "header", "aside"]):
            element.decompose()

        content_container = soup.find('article') or soup.find('div', class_=re.compile('content|post|article|body|entry', re.I))

        paragraphs = []
        if content_container:
            paragraphs = content_container.find_all(['p', 'h2', 'h3', 'li'])
        if not paragraphs:
            paragraphs = soup.find_all('p')

        full_text = []
        for p in paragraphs:
            text = p.get_text().strip()
            if len(text) > 30 and not any(x in text.lower() for x in ['cookie', 'privacy policy', 'subscribe', 'all rights reserved', 'terms of use', 'sign up', 'log in', 'copyright']):
                if p.name in ['h2', 'h3']:
                    full_text.append(f"<{p.name} style='margin-top:16px; margin-bottom:8px;'>{text}</{p.name}>")
                elif p.name == 'li':
                    full_text.append(f"<li>{text}</li>")
                else:
                    full_text.append(f"<p>{text}</p>")

        if not full_text:
            return None, image_url, tanggal

        resolved_html = resolve_relative_urls("\n".join(full_text), url)
        cleaned_html = sanitize_html_content(resolved_html)
        return cleaned_html, image_url, tanggal
    except Exception:
        return None, None, None


def load_keywords(file_path=KEYWORDS_FILE):
    """Memuat daftar keyword dari keywords.txt (satu keyword per baris) & compile regex cepat."""
    if not os.path.exists(file_path):
        return [], None
    seen = set()
    keywords = []
    with open(file_path, "r", encoding="utf-8-sig") as f:
        for line in f:
            kw = line.strip()
            if not kw or kw.startswith("#"):
                continue
            kl = kw.lower()
            if kl not in seen:
                seen.add(kl)
                keywords.append(kw)
    if not keywords:
        return [], None
    sorted_kws = sorted(keywords, key=lambda x: len(x), reverse=True)
    pattern = re.compile(r'\b(?:' + '|'.join(re.escape(k) for k in sorted_kws) + r')\b', re.IGNORECASE)
    kw_map = {k.lower(): k for k in keywords}
    return (keywords, (pattern, kw_map)), len(keywords)


def match_keyword(title, content_text, kw_bundle):
    """Mencocokkan artikel dengan 10.000+ keyword dalam sekali scan regex."""
    if not kw_bundle:
        return None
    pattern, kw_map = kw_bundle
    m = pattern.search(str(title or ""))
    if m:
        return kw_map.get(m.group(0).lower(), m.group(0))
    m = pattern.search(str(content_text or ""))
    if m:
        return kw_map.get(m.group(0).lower(), m.group(0))
    return None


def is_published_since(date_str=None, entry=None, min_date_str=MIN_PUBLISH_DATE, max_age_hours=MAX_ARTICLE_AGE_HOURS, require_date=False, only_today=ONLY_TODAY):
    """Memastikan artikel terbit dalam max_age_hours terakhir (default: 1 jam) dan hari ini (zona lokal)."""
    current_utc = now_utc()
    today_local = current_utc.astimezone(LOCAL_TZ).date()

    cutoff_utc = None
    if max_age_hours and max_age_hours > 0:
        cutoff_utc = current_utc - timedelta(hours=float(max_age_hours))
    elif min_date_str:
        try:
            cutoff_utc = datetime.fromisoformat(min_date_str[:10]).replace(tzinfo=LOCAL_TZ).astimezone(timezone.utc)
        except Exception:
            return True

    candidates = []
    if date_str:
        candidates.append(date_str)
    if entry is not None:
        for key in ("published_parsed", "updated_parsed"):
            if entry.get(key):
                candidates.append(entry.get(key))
        for key in ("published", "updated"):
            if entry.get(key):
                candidates.append(entry.get(key))

    parsed_dt = None
    for raw in candidates:
        dt = parse_to_utc(raw)
        if dt is not None:
            parsed_dt = dt
            break

    if parsed_dt is None:
        return False if require_date else True

    if parsed_dt > current_utc + timedelta(minutes=15):
        return False
    if cutoff_utc and parsed_dt < cutoff_utc:
        return False
    if only_today and parsed_dt.astimezone(LOCAL_TZ).date() != today_local:
        return False
    return True


def resolve_entry_publish_iso(date_str, entry):
    """Mengambil timestamp terbit yang tervalidasi dan mengubahnya ke ISO-8601 lokal ber-timezone."""
    candidates = [date_str]
    if entry is not None:
        candidates.extend([
            entry.get("published_parsed"),
            entry.get("updated_parsed"),
            entry.get("published"),
            entry.get("updated"),
        ])
    for raw in candidates:
        dt = parse_to_utc(raw)
        if dt is not None:
            return dt.astimezone(LOCAL_TZ).isoformat(timespec="seconds")
    return format_iso_local(now_local())


def process_single_feed(feed_url, kw_bundle=None, shared_titles=None, shared_hashes=None, shared_links=None, scrape_deadline=None):
    feed_url = feed_url.strip()
    if not feed_url or feed_url.startswith("#"):
        return 0, 0
    baru = 0
    duplikat = 0
    try:
        feed = fetch_feed_safely(feed_url)
        if not feed or not getattr(feed, "entries", None):
            return 0, 0

        for entry in filter_recent_feed_entries(feed.entries, max_entries_per_feed=15):
            if scrape_deadline and time.monotonic() >= scrape_deadline:
                break
            raw_link = entry.get('link', '')
            link = strip_tracking_params(raw_link)
            raw_judul = normalize_article_title(entry.get('title', 'No Title'))
            if not link or not is_valid_http_url(link):
                continue

            if shared_links is not None:
                with DB_LOCK:
                    exists = link in shared_links
            else:
                with DB_LOCK:
                    conn = sqlite3.connect(DB_PATH, timeout=30)
                    cursor = conn.cursor()
                    cursor.execute("SELECT id FROM artikel WHERE link = ?", (link,))
                    exists = cursor.fetchone() is not None
                    conn.close()

            if exists:
                duplikat += 1
                continue

            if not is_published_since(None, entry, require_date=False):
                continue

            full_text_html, image_url, tanggal = extract_full_content(link)
            if not full_text_html:
                continue
            if not is_published_since(tanggal, entry, require_date=True):
                continue
            full_text_html = build_rss_entry_summary_fallback_guard(full_text_html)
            if (
                is_thin_content(full_text_html, min_words=350)
                or not has_minimum_paragraph_structure(full_text_html, min_paragraphs=4)
                or not filter_non_english_gibberish(full_text_html)
            ):
                continue
            image_url = validate_image_url(image_url)

            matched_kw = None
            if kw_bundle:
                plain_body_check = BeautifulSoup(full_text_html, 'html.parser').get_text(" ", strip=True)
                matched_kw = match_keyword(raw_judul, plain_body_check, kw_bundle)
                if not matched_kw:
                    continue

            judul = normalize_article_title(paraphrase_title(raw_judul))
            if matched_kw and matched_kw.lower() not in judul.lower():
                judul = normalize_article_title(f"{matched_kw.title()}: {judul}")

            content_hash = compute_content_hash(full_text_html)
            with DB_LOCK:
                if shared_hashes is not None and is_duplicate_content_hash(content_hash, shared_hashes):
                    duplikat += 1
                    continue
                if shared_titles is not None and is_duplicate_by_title_similarity(judul, shared_titles):
                    duplikat += 1
                    continue

            print(f"[*] Paraphrasing (EN) [KW: {matched_kw or 'ALL'}]: {judul[:45]}...")
            full_text_html = sanitize_html_content(local_paraphrase(full_text_html))

            tanggal_iso = resolve_entry_publish_iso(tanggal, entry)
            tanggal_update = format_iso_local(now_local())
            img_tag = f'<div style="text-align:center; margin-bottom:20px;"><img src="{image_url}" alt="{escape_html_text(judul)}" style="max-width:100%; height:auto; border-radius:8px;" loading="lazy"></div>' if image_url else ""
            konten_lengkap = f"""
            {img_tag}
            {ADSTERRA_CODE}
            <div class="article-body" style="line-height: 1.8;">
                {full_text_html}
                <p style="margin-top: 25px;">
                    <a href="{link}" target="_blank" rel="nofollow noopener" style="color: #0d6efd; text-decoration: none; font-weight: bold;">
                        &rarr; Read original article
                    </a>
                </p>
            </div>
            {ADSTERRA_CODE}
            """
            with DB_LOCK:
                conn = sqlite3.connect(DB_PATH, timeout=30)
                cursor = conn.cursor()
                try:
                    cursor.execute(
                        "INSERT INTO artikel (link, judul, konten, gambar, tanggal_publish, tanggal_update) VALUES (?, ?, ?, ?, ?, ?)",
                        (link, judul, konten_lengkap, image_url, tanggal_iso, tanggal_update)
                    )
                    conn.commit()
                    baru += 1
                    if shared_links is not None:
                        shared_links.add(link)
                    if shared_titles is not None:
                        shared_titles.append(judul)
                    if shared_hashes is not None and content_hash:
                        shared_hashes.add(content_hash)
                except sqlite3.IntegrityError:
                    duplikat += 1
                except Exception:
                    pass
                finally:
                    conn.close()
    except Exception:
        pass
    return baru, duplikat


def generate_standalone_article_pages(rows, related_index=None):
    artikel_path_dir = os.path.join(OUTPUT_DIR, ARTIKEL_DIR)
    os.makedirs(artikel_path_dir, exist_ok=True)
    generated_urls = []
    if related_index is None:
        related_index = build_related_index(rows)

    fresh_widget_html = generate_fresh_links_widget(rows, limit=12, is_inside_subdir=True)
    for idx_row, item in enumerate(rows):
        artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = item
        slug_filename = create_slug(judul, artikel_id)
        file_path = os.path.join(artikel_path_dir, slug_filename)
        abs_url = get_article_abs_url(judul, artikel_id)
        generated_urls.append(abs_url)

        safe_title = str(judul).replace('"', '&quot;')
        soup_desc = BeautifulSoup(konten, 'html.parser')
        clean_desc = re.sub(r'\s+', ' ', soup_desc.get_text(" ", strip=True))[:155].replace('"', '&quot;')
        meta_keywords_tag = generate_meta_keywords_tag(judul)
        img_thumb = validate_image_url(gambar)
        category = detect_category(judul)
        sentiment = detect_sentiment(judul)
        source_name = extract_source_domain(link)
        read_mins, word_count, sentence_count = calculate_read_time(konten)
        depth_tier = get_depth_tier(word_count)
        difficulty_badge = estimate_reading_difficulty(word_count, sentence_count)
        tldr_box = generate_tldr(konten)
        konten_with_toc = generate_table_of_contents(konten, artikel_id, is_standalone=True)
        related_box = get_related_articles_links(
            artikel_id, judul, rows, limit=4, is_inside_subdir=True, related_index=related_index
        )
        prev_next_nav = build_prev_next_navigation_html(idx_row, rows, is_inside_subdir=True)

        pub_iso = format_iso_local(tanggal_publish) if tanggal_publish else format_iso_local()
        mod_iso = format_iso_local(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else pub_iso
        tgl_pub_label, rel_age, pub_dt_attr = format_relative_age(pub_iso)
        rel_badge = f" ({rel_age})" if rel_age else ""

        article_schema = {
            "@context": "https://schema.org",
            "@type": "NewsArticle",
            "headline": judul[:110],
            "image": [img_thumb],
            "datePublished": pub_iso,
            "dateModified": mod_iso,
            "inLanguage": "en",
            "author": {"@type": "Person", "name": "Global News Desk Editor"},
            "publisher": {
                "@type": "NewsMediaOrganization",
                "name": "Global News Desk",
                "logo": {"@type": "ImageObject", "url": f"{BASE_URL}/favicon.ico"}
            },
            "mainEntityOfPage": {"@type": "WebPage", "@id": abs_url}
        }

        breadcrumb_schema_tag = generate_article_breadcrumb_jsonld(judul, category, abs_url)
        faq_schema_tag = generate_faq_schema_jsonld(judul, konten)
        entity_meta_tags = generate_entity_and_topic_meta_tags(category, pub_iso, mod_iso)
        konten_with_toc = build_contextual_internal_anchors(
            konten_with_toc, artikel_id, judul, rows, related_index=related_index, max_links=2
        )
        konten_with_toc = strip_excessive_ads_from_short_articles(konten_with_toc, word_count, min_words_for_two_ads=500)

        html_single = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{safe_title}</title>
    <meta name="description" content="{clean_desc}">
    {meta_keywords_tag}
    <link rel="canonical" href="{abs_url}">
    <meta property="og:locale" content="en_US">
    <meta property="og:title" content="{safe_title}">
    <meta property="og:description" content="{clean_desc}">
    <meta property="og:image" content="{img_thumb}">
    <meta property="og:url" content="{abs_url}">
    <meta property="og:type" content="article">
    <meta property="og:updated_time" content="{mod_iso}">
    <meta name="pubdate" content="{pub_iso}">
    <script type="application/ld+json">{json.dumps(article_schema, ensure_ascii=False)}</script>
    {breadcrumb_schema_tag}
    {faq_schema_tag}
    {entity_meta_tags}
    <style>
        :root {{
            --primary: #2563eb;
            --bg-color: #f8fafc;
            --card-bg: #ffffff;
            --text-main: #1e293b;
            --text-muted: #64748b;
            --border: #e2e8f0;
            --badge-bg: #eff6ff;
            --badge-text: #1d4ed8;
        }}
        body.dark-mode {{
            --bg-color: #0f172a;
            --card-bg: #1e293b;
            --text-main: #f1f5f9;
            --text-muted: #94a3b8;
            --border: #334155;
            --badge-bg: #1e3a8a;
            --badge-text: #93c5fd;
        }}
        body {{
            font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            background-color: var(--bg-color);
            color: var(--text-main);
            margin: 0;
            padding: 20px;
            line-height: 1.8;
        }}
        .article-wrapper {{
            max-width: 840px;
            margin: 0 auto;
            background: var(--card-bg);
            padding: 32px;
            border-radius: 12px;
            box-shadow: 0 4px 12px rgba(0,0,0,0.06);
        }}
        .top-nav {{
            display: flex;
            justify-content: space-between;
            align-items: center;
            padding-bottom: 16px;
            margin-bottom: 20px;
            border-bottom: 1px solid var(--border);
            flex-wrap: wrap;
            gap: 10px;
        }}
        .back-link {{
            text-decoration: none;
            color: var(--primary);
            font-weight: 700;
            font-size: 14px;
        }}
        .cat-badge {{
            background: var(--badge-bg);
            color: var(--badge-text);
            font-size: 12px;
            font-weight: 700;
            padding: 4px 10px;
            border-radius: 6px;
            text-decoration: none;
        }}
        h1 {{
            font-size: 28px;
            line-height: 1.35;
            margin: 10px 0 14px 0;
        }}
        .meta-line {{
            font-size: 13px;
            color: var(--text-muted);
            margin-bottom: 20px;
        }}
        .ctrl-btn {{
            background: var(--bg-color);
            color: var(--text-main);
            border: 1px solid var(--border);
            padding: 6px 12px;
            border-radius: 8px;
            cursor: pointer;
            font-size: 12px;
            font-weight: 600;
        }}
        @media (max-width: 600px) {{
            body {{ padding: 0; }}
            .article-wrapper {{ border-radius: 0; padding: 20px; }}
            h1 {{ font-size: 22px; }}
        }}
    </style>
</head>
<body>
    <div class="article-wrapper">
        <div class="top-nav">
            <a href="../index.html" class="back-link">&larr; Back to Portal Home</a>
            <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
                <a href="../{get_category_filename(category)}" class="cat-badge">{category}</a>
                <span class="cat-badge" style="background:#fef3c7; color:#d97706;">{sentiment}</span>
                <button class="ctrl-btn" onclick="document.body.classList.toggle('dark-mode')">🌙 Dark Mode</button>
            </div>
        </div>
        <h1>{judul}</h1>
        <div class="meta-line">🌐 Source: <strong>{source_name}</strong> &bull; 📅 <time datetime="{pub_dt_attr or pub_iso}">{tgl_pub_label}{rel_badge}</time> &bull; ⏱️ {read_mins} min read ({word_count} words, {depth_tier}, {difficulty_badge})</div>
        <div style="display:flex; gap:8px; flex-wrap:wrap; margin-bottom:18px;">
            <a href="https://api.whatsapp.com/send?text={safe_title}%20{abs_url}" target="_blank" rel="noopener" style="background:#25d366; color:#fff; padding:6px 12px; border-radius:6px; font-size:12px; font-weight:700; text-decoration:none;">💬 WhatsApp</a>
            <a href="https://twitter.com/intent/tweet?text={safe_title}&url={abs_url}" target="_blank" rel="noopener" style="background:#0f172a; color:#fff; padding:6px 12px; border-radius:6px; font-size:12px; font-weight:700; text-decoration:none;">✖ Share on X</a>
            <button class="ctrl-btn" onclick="navigator.clipboard.writeText(window.location.href).then(() => {{ this.innerText='✅ Copied!'; setTimeout(() => this.innerText='🔗 Copy Link', 1800); }})">🔗 Copy Link</button>
        </div>
        {tldr_box}
        {konten_with_toc}
        {prev_next_nav}
        {related_box}
        {fresh_widget_html}
        <footer style="margin-top:28px; padding-top:16px; border-top:1px solid var(--border); font-size:13px; color:var(--text-muted); display:flex; flex-wrap:wrap; gap:14px; justify-content:space-between;">
            <span>&copy; Global News Desk</span>
            <span style="display:flex; gap:14px; flex-wrap:wrap;">
                <a href="../index.html" style="color:var(--primary); text-decoration:none;">Home</a>
                <a href="../about.html" style="color:var(--primary); text-decoration:none;">About</a>
                <a href="../editorial-policy.html" style="color:var(--primary); text-decoration:none;">Editorial Policy</a>
                <a href="../sitemap.html" style="color:var(--primary); text-decoration:none;">Sitemap</a>
                <a href="../feed.xml" style="color:var(--primary); text-decoration:none;">RSS</a>
            </span>
        </footer>
    </div>
    <script>
        (function() {{
            const saved = localStorage.getItem('themeMode');
            if (saved === 'dark' || saved === 'oled' || (!saved && new Date().getHours() >= 18)) {{
                document.body.classList.add('dark-mode');
            }}
            const btn = document.querySelector('.top-nav .ctrl-btn');
            if (btn) {{
                btn.onclick = function() {{
                    document.body.classList.toggle('dark-mode');
                    localStorage.setItem('themeMode', document.body.classList.contains('dark-mode') ? 'dark' : 'light');
                }};
            }}
        }})();
    </script>
</body>
</html>"""
        html_single = ensure_seo_index_meta_tags(html_single, abs_url)
        html_single = apply_noindex_for_thin_pages(html_single, word_count, min_words=250)
        html_single = add_image_dimensions_and_decoding(html_single)
        html_single = inject_pre_connect_hints(html_single)
        html_single = generate_security_headers_meta(html_single)
        html_single = generate_social_meta_twitter_cards(html_single, safe_title, clean_desc, img_thumb)

        with open(file_path, "w", encoding="utf-8") as f:
            f.write(html_single)

    print(f"✅ Halaman Artikel Tunggal: {len(generated_urls)} file HTML dibuat di folder /{ARTIKEL_DIR}/")
    return generated_urls


def generate_category_pages(rows):
    """Membuat halaman arsip statis per kategori untuk meningkatkan SEO & navigasi."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    grouped = defaultdict(list)
    for row in rows:
        grouped[detect_category(row[1])].append(row)

    category_urls = []
    now_iso = format_iso_local(now_local())
    for category, cat_rows in grouped.items():
        filename = get_category_filename(category)
        filepath = os.path.join(OUTPUT_DIR, filename)
        category_urls.append(f"{BASE_URL}/{filename}")

        cards_html = []
        for item in cat_rows[:200]:
            artikel_id, judul, _, gambar, tanggal_publish, _, link = item
            rel_url = get_article_rel_url(judul, artikel_id)
            source_name = extract_source_domain(link)
            tgl_pub_label, rel_age, _ = format_relative_age(tanggal_publish)
            rel_badge = f" ({rel_age})" if rel_age else ""
            cards_html.append(f"""
            <article style="background:var(--card-bg); border:1px solid var(--border); border-radius:10px; padding:16px;">
                <div style="font-size:12px; color:var(--text-muted); margin-bottom:6px;">🌐 {source_name} &bull; 📅 {tgl_pub_label}{rel_badge}</div>
                <h2 style="margin:0; font-size:17px; line-height:1.4;"><a href="{rel_url}" style="color:var(--text-main); text-decoration:none;">#{artikel_id}. {judul}</a></h2>
            </article>""")

        html_cat = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{category} - Interactive News Portal</title>
    <meta name="description" content="Latest curated English news in {category} ({len(cat_rows)} articles).">
    <meta property="og:updated_time" content="{now_iso}">
    <link rel="canonical" href="{BASE_URL}/{filename}">
    <style>
        :root {{ --bg-color:#f8fafc; --card-bg:#ffffff; --text-main:#1e293b; --text-muted:#64748b; --border:#e2e8f0; --primary:#2563eb; }}
        body {{ font-family:'Segoe UI',sans-serif; background:var(--bg-color); color:var(--text-main); margin:0; padding:24px; }}
        .wrap {{ max-width:1050px; margin:0 auto; }}
        .grid {{ display:grid; grid-template-columns:repeat(auto-fill, minmax(300px, 1fr)); gap:16px; margin-top:20px; }}
    </style>
</head>
<body>
    <div class="wrap">
        <a href="index.html" style="color:var(--primary); font-weight:700; text-decoration:none;">&larr; Back to Home</a>
        <h1 style="margin:12px 0 4px 0;">📂 {category}</h1>
        <p style="color:var(--text-muted); margin:0;">Showing up to 200 of {len(cat_rows)} articles in this category.</p>
        <div class="grid">{''.join(cards_html)}</div>
    </div>
</body>
</html>"""
        html_cat = apply_shared_page_theme_and_footer(html_cat)
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(html_cat)

    return category_urls


def generate_404_page():
    """Membuat halaman 404.html ramah pengguna untuk GitHub Pages."""
    filepath = os.path.join(OUTPUT_DIR, "404.html")
    html_404 = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>404 - Page Not Found | Global News Desk</title>
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#0f172a; color:#f1f5f9; display:flex; align-items:center; justify-content:center; min-height:100vh; margin:0; padding:20px; text-align:center; }}
        .box {{ max-width:460px; background:#1e293b; padding:36px; border-radius:14px; box-shadow:0 10px 25px rgba(0,0,0,0.3); }}
        a {{ display:inline-block; margin-top:18px; background:#2563eb; color:#fff; padding:10px 20px; border-radius:8px; text-decoration:none; font-weight:700; }}
    </style>
</head>
<body>
    <div class="box">
        <h1 style="margin:0 0 10px 0; font-size:44px;">404</h1>
        <p style="color:#94a3b8; line-height:1.6;">The article or page you are looking for may have moved or been archived.</p>
        <a href="{BASE_URL}/index.html">Back to Home</a>
    </div>
</body>
</html>"""
    with open(filepath, "w", encoding="utf-8") as f:
        f.write(html_404)
    return filepath


def sort_rows_by_newest_publish(rows):
    """Mengurutkan baris artikel berdasarkan waktu publish terbaru (UTC), lalu ID terbesar."""
    return sorted(
        rows,
        key=lambda r: (parse_to_utc(r[4]) or datetime.min.replace(tzinfo=timezone.utc), r[0]),
        reverse=True,
    )


def generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_article_urls, category_urls=None):
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    articles = sort_rows_by_newest_publish(cursor.fetchall())
    conn.close()

    now_iso = format_iso_local(now_local())
    sitemap_path = os.path.join(OUTPUT_DIR, "sitemap.xml")
    xml_parts = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">',
        f'  <url><loc>{BASE_URL}/</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>1.0</priority></url>',
        f'  <url><loc>{BASE_URL}/index.html</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.9</priority></url>',
        f'  <url><loc>{BASE_URL}/archive.html</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.8</priority></url>',
        f'  <url><loc>{BASE_URL}/feed.xml</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.8</priority></url>'
    ]

    for p in range(2, total_pages + 1):
        xml_parts.append(
            f'  <url><loc>{BASE_URL}/page{p}.html</loc><lastmod>{now_iso}</lastmod><changefreq>daily</changefreq><priority>0.8</priority></url>'
        )

    for cat_url in (category_urls or []):
        xml_parts.append(
            f'  <url><loc>{cat_url}</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.8</priority></url>'
        )

    for art_url in single_article_urls:
        xml_parts.append(
            f'  <url><loc>{art_url}</loc><lastmod>{now_iso}</lastmod><changefreq>daily</changefreq><priority>0.8</priority></url>'
        )

    xml_parts.append('</urlset>')

    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write("\n".join(xml_parts))

    robots_path = os.path.join(OUTPUT_DIR, "robots.txt")
    robots_content = (
        f"User-agent: *\n"
        f"Allow: /\n"
        f"Sitemap: {BASE_URL}/sitemapindex.xml\n"
        f"Sitemap: {BASE_URL}/sitemap.xml\n"
        f"Sitemap: {BASE_URL}/news-sitemap.xml\n"
        f"Sitemap: {BASE_URL}/image-sitemap.xml\n"
        f"Sitemap: {BASE_URL}/feed.xml\n"
    )
    with open(robots_path, "w", encoding="utf-8") as f:
        f.write(robots_content)

    generate_rss_feeds_per_category(articles)
    generate_json_feed(articles)
    generate_json_api_export(articles)
    build_search_index_json(articles)
    generate_humans_txt()
    write_cname_if_configured()
    export_backend_reports(total_baru, total_duplikat)
    total_urls = len(single_article_urls) + len(category_urls or []) + total_pages + 3
    print(f"✅ Sitemap XML diperbarui: Total {total_urls} URL siap diindeks GSC.")


def export_paginated_files():
    if not os.path.exists(DB_PATH):
        return 0, [], []

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    rows = sort_rows_by_newest_publish(cursor.fetchall())
    conn.close()

    if not rows:
        return 0, [], []

    related_index = build_related_index(rows)
    single_article_urls = generate_standalone_article_pages(rows, related_index=related_index)
    category_urls = generate_category_pages(rows)
    generate_archive_index_page(rows)
    generate_404_page()

    total_articles = len(rows)
    total_pages = max(1, math.ceil(total_articles / ITEMS_PER_PAGE))

    all_categories = ["All", "AI & Tech", "Hardware & Chips", "EV & Auto", "Gadgets", "Business & Policy", "General"]

    cat_counts = {"All": total_articles}
    for row in rows:
        c = detect_category(row[1])
        cat_counts[c] = cat_counts.get(c, 0) + 1

    now_dt_local = now_local()
    now_iso = format_iso_local(now_dt_local)
    now_display = now_dt_local.strftime("%d %b %Y, %H:%M")

    for page_idx in range(total_pages):
        page_num = page_idx + 1
        filename = "index.html" if page_num == 1 else f"page{page_num}.html"
        chunk = rows[page_idx * ITEMS_PER_PAGE : (page_idx + 1) * ITEMS_PER_PAGE]
        part_name = "Home Page (Latest Updates)" if page_num == 1 else f"Page {page_num} (News Archive)"
        next_page_file = f"page{page_num + 1}.html" if page_num < total_pages else "index.html"
        next_page_label = f"Page {page_num + 1}" if page_num < total_pages else "Home Page"

        output_file = os.path.join(OUTPUT_DIR, filename)
        page_url = f"{BASE_URL}/{filename}"
        sample_titles = ", ".join([row[1][:50] for row in chunk[:5]])
        meta_desc = f"Updated today ({now_display}): {sample_titles}. Hourly English breaking news & article catalog."[:160]
        latest_item_iso = format_iso_local(chunk[0][4]) if chunk and chunk[0][4] else now_iso

        schema_script = generate_news_schema(chunk, page_url, page_title=f"Global News Desk - {part_name}")
        if page_num == 1:
            schema_script += "\n    " + generate_website_searchaction_jsonld() + "\n    " + generate_organization_jsonld()
        ticker_html = generate_breaking_ticker(chunk, limit=6)
        trending_html = extract_trending_topics(chunk, top_n=10)

        cat_buttons_html = ""
        for cat in all_categories:
            active_cls = "active" if cat == "All" else ""
            cnt = cat_counts.get(cat, 0)
            cat_buttons_html += f'<button class="cat-btn {active_cls}" onclick="filterByCategory(\'{cat}\', this)">{cat} ({cnt})</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="savedTabBtn" onclick="filterByCategory(\'SAVED\', this)">🔖 Saved (<span id="savedCount">0</span>)</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="historyTabBtn" onclick="filterByCategory(\'HISTORY\', this)">🕒 History</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="popularTabBtn" onclick="filterByCategory(\'POPULAR\', this)">🔥 Popular</button>\n'

        pagination_links = []
        for p in range(1, total_pages + 1):
            p_file = "index.html" if p == 1 else f"page{p}.html"
            active_cls = "active" if p == page_num else ""
            pagination_links.append(f'<a href="{p_file}" class="{active_cls}">Page {p}</a>')

        html_parts = []
        html_parts.append(f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Interactive News Portal - {part_name}</title>
    <meta name="description" content="{escape_html_text(meta_desc)}">
    <meta property="og:locale" content="en_US">
    <meta property="og:type" content="website">
    <meta property="og:title" content="Interactive News Portal - {part_name}">
    <meta property="og:description" content="{escape_html_text(meta_desc)}">
    <meta property="og:url" content="{page_url}">
    <meta property="og:updated_time" content="{now_iso}">
    <meta property="article:published_time" content="{latest_item_iso}">
    <meta property="article:modified_time" content="{now_iso}">
    <meta name="pubdate" content="{latest_item_iso}">
    <meta name="lastmod" content="{now_iso}">
    <link rel="manifest" href="manifest.json">
    <link rel="alternate" type="application/rss+xml" title="RSS Feed" href="feed.xml">
    {schema_script}
    <script src="https://cdnjs.cloudflare.com/ajax/libs/html2pdf.js/0.10.1/html2pdf.bundle.min.js"></script>
    <script src="https://cdnjs.cloudflare.com/ajax/libs/qrcodejs/1.0.0/qrcode.min.js"></script>
    <style>
        :root {{
            --primary: #2563eb;
            --primary-dark: #1d4ed8;
            --bg-color: #f8fafc;
            --card-bg: #ffffff;
            --text-main: #1e293b;
            --text-muted: #64748b;
            --border: #e2e8f0;
            --badge-bg: #eff6ff;
            --badge-text: #1d4ed8;
            --font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            --line-height: 1.8;
        }}
        body.dark-mode {{
            --bg-color: #0f172a;
            --card-bg: #1e293b;
            --text-main: #f1f5f9;
            --text-muted: #94a3b8;
            --border: #334155;
            --badge-bg: #1e3a8a;
            --badge-text: #93c5fd;
        }}
        body.sepia-mode {{
            --bg-color: #f4ecd8;
            --card-bg: #fdfbf7;
            --text-main: #5c4033;
            --text-muted: #8c6d62;
            --border: #e0d0b8;
            --badge-bg: #faebd7;
            --badge-text: #8b4513;
        }}
        body.oled-mode {{
            --bg-color: #000000;
            --card-bg: #121212;
            --text-main: #e0e0e0;
            --text-muted: #aaaaaa;
            --border: #222222;
            --badge-bg: #1f1f1f;
            --badge-text: #bb86fc;
        }}
        body.font-serif {{ --font-family: Georgia, Cambria, 'Times New Roman', Times, serif; }}
        body.font-mono {{ --font-family: Consolas, Monaco, monospace; }}
        body.spacing-relaxed .article-body {{ line-height: 2.2 !important; }}
        body.spacing-compact .article-body {{ line-height: 1.4 !important; }}

        mark {{ background-color: #fef08a; color: inherit; padding: 2px 4px; border-radius: 4px; }}
        body.dark-mode mark {{ background-color: #854d0e; color: #fef9c3; }}

        body.zen-mode .header-box, body.zen-mode .ticker-wrap, body.zen-mode .card-actions, body.zen-mode .pagination, body.zen-mode .close-modal {{
            display: none !important;
        }}
        body.zen-mode .modal-content {{
            max-width: 950px !important;
            font-size: 19px !important;
        }}
        body {{
            font-family: var(--font-family);
            background-color: var(--bg-color);
            color: var(--text-main);
            margin: 0;
            padding: 20px;
            transition: background-color 0.25s, color 0.25s;
        }}
        .container {{ max-width: 1200px; margin: 0 auto; }}
        .ticker-wrap {{ display: flex; align-items: center; background: var(--card-bg); border: 1px solid var(--border); border-radius: 10px; overflow: hidden; margin-bottom: 18px; box-shadow: 0 2px 4px rgba(0,0,0,0.04); }}
        .ticker-label {{ background: #dc2626; color: #fff; font-weight: 800; font-size: 12px; padding: 10px 14px; letter-spacing: 0.6px; flex-shrink: 0; }}
        .ticker-scroll {{ overflow: hidden; white-space: nowrap; width: 100%; padding: 8px 0; }}
        .ticker-track {{ display: inline-block; animation: tickerMove 35s linear infinite; }}
        .ticker-track:hover {{ animation-play-state: paused; }}
        .ticker-item {{ display: inline-block; margin-right: 36px; font-size: 13px; font-weight: 600; color: var(--text-main); cursor: pointer; }}
        .ticker-item:hover {{ color: var(--primary); }}
        @keyframes tickerMove {{ 0% {{ transform: translateX(0); }} 100% {{ transform: translateX(-50%); }} }}
        .header-box {{ background: var(--card-bg); padding: 30px; border-radius: 12px; box-shadow: 0 4px 6px -1px rgba(0,0,0,0.1); text-align: center; margin-bottom: 30px; position: relative; }}
        .top-controls {{ display: flex; justify-content: flex-end; gap: 8px; margin-bottom: 12px; flex-wrap: wrap; align-items: center; }}
        .ctrl-btn {{ background: var(--bg-color); color: var(--text-main); border: 1px solid var(--border); padding: 7px 12px; border-radius: 8px; cursor: pointer; font-size: 13px; font-weight: 600; }}
        .ctrl-btn:hover {{ border-color: var(--primary); }}
        .header-box h1 {{ margin: 0 0 8px 0; font-size: 28px; color: var(--text-main); }}
        .search-row {{ display: flex; gap: 10px; max-width: 650px; margin: 18px auto 0 auto; flex-wrap: wrap; align-items: center; }}
        .search-row input {{ flex: 1; min-width: 220px; padding: 12px 18px; border: 2px solid var(--border); border-radius: 8px; font-size: 15px; background: var(--bg-color); color: var(--text-main); outline: none; }}
        .search-row input:focus {{ border-color: var(--primary); }}
        .search-row select {{ padding: 12px 14px; border: 2px solid var(--border); border-radius: 8px; font-size: 14px; background: var(--bg-color); color: var(--text-main); font-weight: 600; cursor: pointer; }}
        .mic-btn {{ background: var(--primary); color: white; border: none; padding: 12px 16px; border-radius: 8px; cursor: pointer; font-weight: bold; }}
        .trending-bar {{ display: flex; flex-wrap: wrap; justify-content: center; align-items: center; gap: 6px; margin-top: 14px; }}
        .trend-tag {{ background: transparent; border: 1px dashed var(--border); color: var(--text-muted); padding: 4px 10px; border-radius: 14px; font-size: 12px; font-weight: 600; cursor: pointer; }}
        .trend-tag:hover {{ color: var(--primary); border-color: var(--primary); }}
        .category-bar {{ display: flex; flex-wrap: wrap; justify-content: center; gap: 8px; margin-top: 16px; }}
        .cat-btn {{ background: var(--bg-color); color: var(--text-main); border: 1px solid var(--border); padding: 6px 14px; border-radius: 20px; font-size: 13px; font-weight: 600; cursor: pointer; transition: 0.2s; }}
        .cat-btn.active, .cat-btn:hover {{ background: var(--primary); color: #ffffff; border-color: var(--primary); }}
        .grid-container {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(350px, 1fr)); gap: 25px; margin-bottom: 40px; }}
        .article-card {{ background: var(--card-bg); border-radius: 12px; box-shadow: 0 4px 6px -1px rgba(0,0,0,0.05); padding: 20px; display: flex; flex-direction: column; justify-content: space-between; transition: transform 0.2s, box-shadow 0.2s; position: relative; }}
        .article-card:hover {{ transform: translateY(-4px); box-shadow: 0 10px 15px -3px rgba(0,0,0,0.12); }}
        .article-card img {{ width: 100%; height: 180px; object-fit: cover; border-radius: 8px; margin-bottom: 12px; }}
        .badge-row {{ display: flex; justify-content: space-between; align-items: center; margin-bottom: 8px; gap: 6px; }}
        .cat-badge {{ display: inline-block; background: var(--badge-bg); color: var(--badge-text); font-size: 11px; font-weight: 700; padding: 4px 10px; border-radius: 6px; text-transform: uppercase; letter-spacing: 0.4px; cursor: pointer; }}
        .source-badge {{ font-size: 11px; font-weight: 700; color: var(--text-muted); background: var(--bg-color); border: 1px solid var(--border); padding: 3px 8px; border-radius: 6px; }}
        .article-card h2 {{ font-size: 18px; margin: 0 0 10px 0; color: var(--text-main); line-height: 1.4; }}
        .article-card h2 a {{ color: inherit; text-decoration: none; }}
        .article-card h2 a:hover {{ color: var(--primary); }}
        .article-meta {{ font-size: 13px; color: var(--text-muted); margin-bottom: 15px; }}
        .card-actions {{ display: flex; justify-content: space-between; align-items: center; gap: 6px; border-top: 1px solid var(--border); padding-top: 15px; margin-top: auto; flex-wrap: wrap; }}
        .btn {{ background-color: var(--primary); color: white; border: none; padding: 8px 11px; border-radius: 6px; cursor: pointer; font-size: 12px; font-weight: 600; text-decoration: none; transition: background 0.2s; }}
        .btn:hover {{ background-color: var(--primary-dark); }}
        .btn-save {{ background-color: #f59e0b; }}
        .btn-save.saved {{ background-color: #7c3aed; }}
        .btn-share {{ background-color: #10b981; }}
        .btn-pdf {{ background-color: #ef4444; }}
        .pagination {{ text-align: center; margin: 40px 0; display: flex; justify-content: center; flex-wrap: wrap; gap: 8px; }}
        .pagination a {{ display: inline-block; padding: 10px 18px; background: var(--card-bg); border-radius: 6px; text-decoration: none; color: var(--text-main); font-weight: bold; box-shadow: 0 2px 4px rgba(0,0,0,0.05); }}
        .pagination a.active {{ background: var(--primary); color: white; }}
        .modal {{ display: none; position: fixed; z-index: 1000; left: 0; top: 0; width: 100%; height: 100%; background-color: rgba(0,0,0,0.65); justify-content: center; align-items: center; padding: 20px; box-sizing: border-box; }}
        .modal-content {{ background: var(--card-bg); color: var(--text-main); width: 100%; max-width: 820px; max-height: 88vh; border-radius: 12px; padding: 0 30px 30px 30px; overflow-y: auto; position: relative; font-size: 16px; }}
        .modal-sticky-bar {{ position: sticky; top: 0; background: var(--card-bg); z-index: 20; padding: 12px 0 10px 0; border-bottom: 1px solid var(--border); margin-bottom: 16px; }}
        .progress-track {{ width: 100%; height: 4px; background: var(--border); border-radius: 4px; overflow: hidden; margin-bottom: 10px; }}
        .progress-fill {{ height: 100%; width: 0%; background: var(--primary); transition: width 0.1s; }}
        .modal-toolbar {{ display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 10px; }}
        .close-modal {{ font-size: 26px; font-weight: bold; cursor: pointer; color: var(--text-muted); line-height: 1; }}
        .social-share-bar {{ display: flex; gap: 8px; margin: 15px 0; flex-wrap: wrap; }}
        .share-pill {{ padding: 6px 12px; border-radius: 6px; font-size: 12px; font-weight: 700; color: #fff; text-decoration: none; cursor: pointer; border: none; }}
        .back-to-top {{ position: fixed; bottom: 24px; right: 24px; background: var(--primary); color: #fff; border: none; width: 44px; height: 44px; border-radius: 50%; font-size: 18px; font-weight: bold; cursor: pointer; box-shadow: 0 4px 12px rgba(0,0,0,0.2); display: none; z-index: 900; }}
        #floatingNotePopup {{ display: none; position: absolute; z-index: 1500; background: #1e293b; color: #fff; padding: 6px 12px; border-radius: 6px; font-size: 12px; cursor: pointer; box-shadow: 0 4px 6px rgba(0,0,0,0.2); }}
    </style>
</head>
<body>
    <div id="floatingNotePopup" onclick="quickSaveHighlightToNotes()">📝 Save to Notes</div>
    <div class="container">
        {ticker_html}
        <div class="header-box">
            <div class="top-controls">
                <span id="streakBadge" style="font-size:12px; font-weight:700; color:var(--primary); background:var(--badge-bg); padding:6px 10px; border-radius:8px;">🔥 Streak: 1 Day</span>
                <button class="ctrl-btn" onclick="openAnalyticsModal()">📊 Analytics</button>
                <button class="ctrl-btn" onclick="openRandomArticle()">🎲 Surprise Me</button>
                <button class="ctrl-btn" onclick="exportHistoryJSON()">💾 Export History</button>
                <input type="color" id="customColorPicker" title="Pick Custom Theme Color" onchange="applyCustomColor(this.value)" style="width:32px; height:32px; border:none; cursor:pointer; background:none; vertical-align:middle;">
                <a href="feed.xml" target="_blank" class="ctrl-btn" style="text-decoration:none;">📡 RSS</a>
                <button class="ctrl-btn" id="themeBtn" onclick="cycleThemeMode()">🌙 Theme</button>
            </div>
            <h1>Interactive News &amp; Article Catalog - {part_name}</h1>
            <p style="color:var(--text-muted); margin:0;">
                <time datetime="{now_iso}">Updated today: {now_display}</time> • Page {page_num} of {total_pages} • Total {total_articles} English articles available in the daily news directory.
            </p>
            <div class="search-row">
                <input type="text" id="searchInput" placeholder="Search title, keyword, or source:name..." onkeyup="filterArticles()">
                <button class="mic-btn" onclick="startVoiceSearch()" title="Search by voice">🎙️</button>
                <select id="sortOrder" onchange="sortArticles()">
                    <option value="newest">⬇️ Newest</option>
                    <option value="oldest">⬆️ Oldest</option>
                </select>
            </div>
            {trending_html}
            <div class="category-bar">
                {cat_buttons_html}
            </div>
            <div style="margin-top: 15px; display:flex; justify-content:center; gap:16px; flex-wrap:wrap;">
                <a href="{next_page_file}" style="color: var(--primary); text-decoration: none; font-weight: bold;">📄 Switch to {next_page_label} →</a>
                <a href="sitemap.html" style="color: var(--primary); text-decoration: none; font-weight: bold;">🗺️ All Articles Sitemap</a>
                <a href="archive.html" style="color: var(--primary); text-decoration: none; font-weight: bold;">🗂️ Monthly Archive</a>
            </div>
        </div>

        <div class="grid-container" id="articleGrid">""")

        for item in chunk:
            artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = item
            safe_title = str(judul).replace('"', '').replace("'", '').replace('/', '_').replace('\\', '_')
            rel_article_url = get_article_rel_url(judul, artikel_id)
            img_thumb = validate_image_url(gambar)
            category = detect_category(judul)
            sentiment = detect_sentiment(judul)
            source_name = extract_source_domain(link)
            read_mins, word_count, sentence_count = calculate_read_time(konten)
            depth_tier = get_depth_tier(word_count)
            difficulty_badge = estimate_reading_difficulty(word_count, sentence_count)

            tgl_pub_label, rel_age, pub_dt_attr = format_relative_age(tanggal_publish)
            rel_badge = f" ({rel_age})" if rel_age else ""
            year_only = pub_dt_attr[:4] if pub_dt_attr else str(now_dt_local.year)

            html_parts.append(f"""
            <div class="article-card" id="artikel-{artikel_id}" data-id="{artikel_id}" data-url="{rel_article_url}" data-title="{escape_html_text(judul.lower())}" data-raw-title="{escape_html_text(safe_title)}" data-category="{category}" data-sentiment="{sentiment}" data-source="{source_name.lower()}" data-source-label="{source_name}" data-date="{year_only}" data-readmins="{read_mins}">
                <div>
                    <a href="{rel_article_url}" style="text-decoration:none;">
                        <img src="{img_thumb}" alt="{escape_html_text(safe_title)}" loading="lazy">
                    </a>
                    <div class="badge-row">
                        <div>
                            <span class="cat-badge" onclick="filterByCategory('{category}', null)">{category}</span>
                            <span class="cat-badge" style="background:#fef3c7; color:#d97706; margin-left:4px;">{sentiment}</span>
                        </div>
                        <span class="source-badge">🌐 {source_name}</span>
                    </div>
                    <h2><a href="{rel_article_url}">#{artikel_id}. {judul}</a></h2>
                    <div class="article-meta">📅 <time datetime="{pub_dt_attr or now_iso}">{tgl_pub_label}{rel_badge}</time> • ⏱️ {read_mins}m • {depth_tier} ({word_count} w, {difficulty_badge})</div>
                </div>
                <div class="card-actions">
                    <a class="btn" href="{rel_article_url}">📖 Read</a>
                    <button class="btn" style="background:#334155;" onclick="openModal({artikel_id})">👁️ Quick</button>
                    <button class="btn btn-save" id="save-btn-{artikel_id}" onclick="toggleBookmark({artikel_id})">🔖 Save</button>
                    <button class="btn btn-share" onclick="copyShareLink('{rel_article_url}', this)">🔗 Share</button>
                    <button class="btn btn-pdf" onclick="downloadPDF({artikel_id}, '{safe_title}')">📄 PDF</button>
                </div>
            </div>""")

        html_parts.append(f"""
        </div>
        <div class="pagination">
            {''.join(pagination_links)}
        </div>
        <footer style="text-align:center; padding:24px 12px; border-top:1px solid var(--border); color:var(--text-muted); font-size:13px; display:flex; justify-content:center; gap:18px; flex-wrap:wrap;">
            <span>&copy; Global News Desk</span>
            <a href="about.html" style="color:var(--primary); text-decoration:none;">About</a>
            <a href="editorial-policy.html" style="color:var(--primary); text-decoration:none;">Editorial Policy</a>
            <a href="sitemap.html" style="color:var(--primary); text-decoration:none;">HTML Sitemap</a>
            <a href="archive.html" style="color:var(--primary); text-decoration:none;">Archive</a>
            <a href="feed.xml" style="color:var(--primary); text-decoration:none;">RSS Feed</a>
        </footer>
    </div>

    <button class="back-to-top" id="backToTopBtn" onclick="window.scrollTo({{top: 0, behavior: 'smooth'}})">↑</button>

    <div id="articleModal" class="modal">
        <div class="modal-content" id="modalContainer" onscroll="onModalScroll()">
            <div class="modal-sticky-bar">
                <div class="progress-track"><div class="progress-fill" id="readingProgressBar"></div></div>
                <div class="modal-toolbar">
                    <div style="display:flex; gap:6px; align-items:center; flex-wrap:wrap;">
                        <span style="font-size:12px; color:var(--text-muted); font-weight:600;">Font:</span>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="changeModalFont(-1)">A-</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="changeModalFont(1)">A+</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleFontFamily()">🔤 Style</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleLineSpacing()">📏 Spacing</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleWpmSpeed()">⚡ WPM (<span id="wpmLabel">200</span>)</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="toggleZenMode()" id="zenBtn">🧘 Zen</button>
                    </div>
                    <span class="close-modal" onclick="closeModal()">&times;</span>
                </div>
            </div>
            <div id="modalBody" onmouseup="handleTextHighlight(event)"></div>
        </div>
    </div>

    <div id="analyticsModal" class="modal">
        <div class="modal-content" style="max-width: 480px; padding: 30px;">
            <h3>📊 Reading Analytics Dashboard</h3>
            <div id="analyticsContent" style="margin: 20px 0; font-size: 15px; line-height: 1.8;">
                <p><b>Total Articles Read:</b> <span id="statReadCount">0</span></p>
                <p><b>Total Saved Bookmarks:</b> <span id="statSavedCount">0</span></p>
                <p><b>Reading Streak:</b> <span id="statStreak">1 Day</span></p>
            </div>
            <button class="ctrl-btn" onclick="closeAnalyticsModal()" style="width:100%; padding: 10px;">Close</button>
        </div>
    </div>

    <script>
        let currentCategory = 'All';
        let modalFontSize = 16;
        let activeReadingId = null;
        let fontStyles = ['sans', 'serif', 'mono'];
        let currentFontIdx = 0;
        let spacingStyles = ['normal', 'relaxed', 'compact'];
        let currentSpacingIdx = 0;
        let wpmSpeeds = [150, 200, 300];
        let currentWpmIdx = 1;
        let autoScrollInterval = null;
        let selectedTextRange = null;

        function getSavedIds() {{
            try {{ return JSON.parse(localStorage.getItem('savedArticles') || '[]'); }} catch (e) {{ return []; }}
        }}
        function getHistoryIds() {{
            try {{ return JSON.parse(localStorage.getItem('readHistory') || '[]'); }} catch (e) {{ return []; }}
        }}
        function recordClick(id) {{
            let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
            pop[id] = (pop[id] || 0) + 1;
            localStorage.setItem('popularClicks', JSON.stringify(pop));
        }}
        function recordHistory(id) {{
            let hist = getHistoryIds().filter(x => x !== id);
            hist.unshift(id);
            if (hist.length > 50) hist.pop();
            localStorage.setItem('readHistory', JSON.stringify(hist));
        }}
        function exportHistoryJSON() {{
            let data = {{ saved: getSavedIds(), history: getHistoryIds(), exportedAt: new Date().toISOString() }};
            let blob = new Blob([JSON.stringify(data, null, 2)], {{type: 'application/json'}});
            let url = URL.createObjectURL(blob);
            let a = document.createElement('a');
            a.href = url;
            a.download = 'reader_history_backup.json';
            a.click();
        }}
        function openAnalyticsModal() {{
            let streak = parseInt(localStorage.getItem('readerStreak') || '1');
            document.getElementById('statReadCount').innerText = getHistoryIds().length;
            document.getElementById('statSavedCount').innerText = getSavedIds().length;
            document.getElementById('statStreak').innerText = `${{streak}} ${{streak === 1 ? 'Day' : 'Days'}}`;
            document.getElementById('analyticsModal').style.display = 'flex';
        }}
        function closeAnalyticsModal() {{ document.getElementById('analyticsModal').style.display = 'none'; }}
        function applyCustomColor(color) {{
            document.documentElement.style.setProperty('--primary', color);
            localStorage.setItem('customPrimaryColor', color);
        }}
        let savedColor = localStorage.getItem('customPrimaryColor');
        if (savedColor) {{
            document.documentElement.style.setProperty('--primary', savedColor);
            let picker = document.getElementById('customColorPicker');
            if (picker) picker.value = savedColor;
        }}
        function startVoiceSearch() {{
            if (!('webkitSpeechRecognition' in window) && !('SpeechRecognition' in window)) {{
                alert('Voice search is not supported in this browser.');
                return;
            }}
            let SpeechRecognition = window.SpeechRecognition || window.webkitSpeechRecognition;
            let recognition = new SpeechRecognition();
            recognition.lang = 'en-US';
            recognition.onresult = function(event) {{
                document.getElementById('searchInput').value = event.results[0][0].transcript;
                filterArticles();
            }};
            recognition.start();
        }}
        function checkStreak() {{
            let lastVisit = localStorage.getItem('lastVisitDate');
            let streak = parseInt(localStorage.getItem('readerStreak') || '1');
            let today = new Date().toISOString().slice(0, 10);
            if (lastVisit !== today) {{
                if (lastVisit) {{
                    let diffDays = Math.ceil(Math.abs(new Date(today) - new Date(lastVisit)) / (1000 * 60 * 60 * 24));
                    if (diffDays === 1) streak += 1;
                    else if (diffDays > 1) streak = 1;
                }}
                localStorage.setItem('lastVisitDate', today);
                localStorage.setItem('readerStreak', streak);
            }}
            let badge = document.getElementById('streakBadge');
            if (badge) badge.innerText = `🔥 Streak: ${{streak}} ${{streak === 1 ? 'Day' : 'Days'}}`;
        }}
        function syncBookmarkUI() {{
            let saved = getSavedIds();
            document.getElementById('savedCount').innerText = saved.length;
            document.querySelectorAll('.btn-save').forEach(btn => {{
                let id = parseInt(btn.id.replace('save-btn-', ''));
                if (saved.includes(id)) {{ btn.classList.add('saved'); btn.innerText = '✅ Saved'; }}
                else {{ btn.classList.remove('saved'); btn.innerText = '🔖 Save'; }}
            }});
        }}
        function toggleBookmark(id) {{
            let saved = getSavedIds();
            saved = saved.includes(id) ? saved.filter(item => item !== id) : [...saved, id];
            localStorage.setItem('savedArticles', JSON.stringify(saved));
            syncBookmarkUI();
            if (currentCategory === 'SAVED') filterArticles();
        }}
        function savePersonalNote(id) {{ localStorage.setItem('note_' + id, document.getElementById('notes-' + id).value); }}
        function getFullArticleUrl(relUrl) {{
            return window.location.href.substring(0, window.location.href.lastIndexOf('/') + 1) + relUrl;
        }}
        function showQRCode(id, relUrl) {{
            let qrDiv = document.getElementById('qrcode-' + id);
            if (qrDiv.innerHTML !== '') {{ qrDiv.style.display = qrDiv.style.display === 'none' ? 'block' : 'none'; return; }}
            qrDiv.style.display = 'block';
            new QRCode(qrDiv, {{ text: getFullArticleUrl(relUrl), width: 140, height: 140 }});
        }}
        function handleTextHighlight(event) {{
            let selection = window.getSelection();
            let popup = document.getElementById('floatingNotePopup');
            if (!selection.isCollapsed && selection.rangeCount > 0) {{
                selectedTextRange = selection.getRangeAt(0);
                popup.style.top = (event.pageY - 40) + 'px';
                popup.style.left = event.pageX + 'px';
                popup.style.display = 'block';
            }} else {{
                popup.style.display = 'none';
            }}
        }}
        function quickSaveHighlightToNotes() {{
            if (!selectedTextRange || !activeReadingId) return;
            let span = document.createElement('mark');
            span.appendChild(selectedTextRange.extractContents());
            selectedTextRange.insertNode(span);
            let textarea = document.getElementById('notes-' + activeReadingId);
            if (textarea) {{
                textarea.value = (textarea.value ? textarea.value + '\\n- ' : '- ') + span.innerText;
                savePersonalNote(activeReadingId);
            }}
            document.getElementById('floatingNotePopup').style.display = 'none';
            window.getSelection().removeAllRanges();
        }}
        function cycleThemeMode() {{
            let current = localStorage.getItem('themeMode') || 'light';
            let next = 'light';
            document.body.classList.remove('dark-mode', 'sepia-mode', 'oled-mode');
            if (current === 'light') {{ next = 'dark'; document.body.classList.add('dark-mode'); }}
            else if (current === 'dark') {{ next = 'sepia'; document.body.classList.add('sepia-mode'); }}
            else if (current === 'sepia') {{ next = 'oled'; document.body.classList.add('oled-mode'); }}
            localStorage.setItem('themeMode', next);
            updateThemeButtonText(next);
        }}
        function updateThemeButtonText(mode) {{
            let btn = document.getElementById('themeBtn');
            if (!btn) return;
            if (mode === 'dark') btn.innerText = '🌙 Dark';
            else if (mode === 'sepia') btn.innerText = '📜 Sepia';
            else if (mode === 'oled') btn.innerText = '⬛ OLED';
            else btn.innerText = '☀️ Light';
        }}
        let savedTheme = localStorage.getItem('themeMode') || (new Date().getHours() >= 18 ? 'dark' : 'light');
        if (savedTheme === 'dark') document.body.classList.add('dark-mode');
        else if (savedTheme === 'sepia') document.body.classList.add('sepia-mode');
        else if (savedTheme === 'oled') document.body.classList.add('oled-mode');
        updateThemeButtonText(savedTheme);
        function cycleFontFamily() {{
            currentFontIdx = (currentFontIdx + 1) % fontStyles.length;
            let st = fontStyles[currentFontIdx];
            document.body.classList.remove('font-serif', 'font-mono');
            if (st === 'serif') document.body.classList.add('font-serif');
            if (st === 'mono') document.body.classList.add('font-mono');
        }}
        function cycleLineSpacing() {{
            currentSpacingIdx = (currentSpacingIdx + 1) % spacingStyles.length;
            let sp = spacingStyles[currentSpacingIdx];
            document.body.classList.remove('spacing-relaxed', 'spacing-compact');
            if (sp === 'relaxed') document.body.classList.add('spacing-relaxed');
            if (sp === 'compact') document.body.classList.add('spacing-compact');
        }}
        function cycleWpmSpeed() {{
            currentWpmIdx = (currentWpmIdx + 1) % wpmSpeeds.length;
            document.getElementById('wpmLabel').innerText = wpmSpeeds[currentWpmIdx];
            if (activeReadingId) onModalScroll();
        }}
        function toggleZenMode() {{
            document.body.classList.toggle('zen-mode');
            document.getElementById('zenBtn').innerText = document.body.classList.contains('zen-mode') ? '⚡ Exit Zen' : '🧘 Zen';
        }}
        function toggleAutoScroll(btn) {{
            if (autoScrollInterval) {{
                clearInterval(autoScrollInterval); autoScrollInterval = null;
                btn.innerText = '📜 Auto-Scroll'; btn.style.background = '#7c3aed';
            }} else {{
                btn.innerText = '⏹️ Stop Scroll'; btn.style.background = '#dc2626';
                let container = document.getElementById('modalContainer');
                autoScrollInterval = setInterval(() => {{
                    if (container.scrollTop + container.clientHeight >= container.scrollHeight) {{
                        clearInterval(autoScrollInterval); autoScrollInterval = null;
                        btn.innerText = '📜 Auto-Scroll'; btn.style.background = '#7c3aed';
                    }} else {{ container.scrollTop += 1.5; }}
                }}, 30);
            }}
        }}
        function searchTopic(keyword) {{ document.getElementById('searchInput').value = keyword; filterArticles(); }}
        function filterByCategory(category, btnElement) {{
            currentCategory = category;
            if (btnElement) {{
                document.querySelectorAll('.cat-btn').forEach(b => b.classList.remove('active'));
                btnElement.classList.add('active');
            }}
            filterArticles();
        }}
        function filterArticles() {{
            let input = document.getElementById('searchInput').value.toLowerCase();
            let saved = getSavedIds();
            let hist = getHistoryIds();
            let cards = document.getElementsByClassName('article-card');
            for (let i = 0; i < cards.length; i++) {{
                let id = parseInt(cards[i].getAttribute('data-id'));
                let title = cards[i].getAttribute('data-title');
                let cat = cards[i].getAttribute('data-category');
                let source = cards[i].getAttribute('data-source');
                let matchText = input.startsWith('source:') ? source.includes(input.replace('source:', '').trim()) : title.includes(input);
                let matchCat = true;
                if (currentCategory === 'SAVED') matchCat = saved.includes(id);
                else if (currentCategory === 'HISTORY') matchCat = hist.includes(id);
                else if (currentCategory === 'POPULAR') {{
                    let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
                    matchCat = (pop[id] || 0) > 0;
                }}
                else if (currentCategory !== 'All') matchCat = (cat === currentCategory);
                cards[i].style.display = (matchText && matchCat) ? "" : "none";
            }}
        }}
        function sortArticles() {{
            let order = document.getElementById('sortOrder').value;
            let grid = document.getElementById('articleGrid');
            let cards = Array.from(grid.getElementsByClassName('article-card'));
            cards.sort((a, b) => {{
                let idA = parseInt(a.getAttribute('data-id'));
                let idB = parseInt(b.getAttribute('data-id'));
                if (currentCategory === 'POPULAR') {{
                    let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
                    let pA = pop[idA] || 0, pB = pop[idB] || 0;
                    if (pA !== pB) return pB - pA;
                }}
                return order === 'newest' ? (idB - idA) : (idA - idB);
            }});
            cards.forEach(c => grid.appendChild(c));
        }}
        function openRandomArticle() {{
            let cards = Array.from(document.getElementsByClassName('article-card')).filter(c => c.style.display !== 'none');
            if (!cards.length) return;
            openModal(parseInt(cards[Math.floor(Math.random() * cards.length)].getAttribute('data-id')));
        }}
        async function fetchArticleBodyHtml(relUrl) {{
            const resp = await fetch(relUrl);
            if (!resp.ok) throw new Error('Failed to load article');
            const text = await resp.text();
            const doc = new DOMParser().parseFromString(text, 'text/html');
            const wrapper = doc.querySelector('.article-wrapper');
            if (!wrapper) return '<p>Unable to load article preview.</p>';
            wrapper.querySelectorAll('.top-nav, script, footer').forEach(el => el.remove());
            wrapper.querySelectorAll('a[href]').forEach(a => {{
                const h = a.getAttribute('href');
                if (h && !h.startsWith('http') && !h.startsWith('#') && !h.startsWith('../')) {{
                    a.setAttribute('href', 'artikel/' + h);
                }} else if (h && h.startsWith('../')) {{
                    a.setAttribute('href', h.replace('../', ''));
                }}
            }});
            return wrapper.innerHTML;
        }}
        async function openModal(id) {{
            if ('speechSynthesis' in window) window.speechSynthesis.cancel();
            let card = document.getElementById('artikel-' + id);
            if (!card) return;
            let relUrl = card.getAttribute('data-url');
            let safeTitle = card.getAttribute('data-raw-title') || '';
            let cat = card.getAttribute('data-category') || 'General';
            let sent = card.getAttribute('data-sentiment') || '';
            let src = card.getAttribute('data-source-label') || 'News Source';
            let tgl = card.getAttribute('data-date') || '-';
            let readMins = parseInt(card.getAttribute('data-readmins') || '2');
            let minLabel = readMins === 1 ? 'min' : 'mins';

            activeReadingId = id;
            recordClick(id);
            recordHistory(id);

            let modalBody = document.getElementById('modalBody');
            modalBody.innerHTML = '<p style="padding:30px; text-align:center; color:var(--text-muted);">⏳ Loading full article...</p>';
            let container = document.getElementById('modalContainer');
            container.style.fontSize = modalFontSize + 'px';
            document.getElementById('articleModal').style.display = 'flex';
            document.getElementById('readingProgressBar').style.width = '0%';

            try {{
                let fetchedHtml = await fetchArticleBodyHtml(relUrl);
                let bodyId = 'modal-article-' + id;
                modalBody.innerHTML = `
                    <div id="${{bodyId}}">
                        <div class="badge-row" style="justify-content:flex-start;">
                            <span class="cat-badge" onclick="filterByCategory('${{cat}}', null); closeModal();">${{cat}}</span>
                            <span class="cat-badge" style="background:#fef3c7; color:#d97706; margin-left:4px;">${{sent}}</span>
                            <span class="source-badge">🌐 ${{src}}</span>
                            <a href="${{relUrl}}" class="cat-badge" style="background:#10b981; color:#fff; text-decoration:none;">↗ Open Full Page</a>
                        </div>
                        <div class="social-share-bar">
                            <button class="share-pill" style="background:#25d366;" onclick="shareToSocial('whatsapp', '${{safeTitle}}', '${{relUrl}}')">💬 WhatsApp</button>
                            <button class="share-pill" style="background:#000000;" onclick="shareToSocial('twitter', '${{safeTitle}}', '${{relUrl}}')">✖ X / Twitter</button>
                            <button class="share-pill" style="background:#1877f2;" onclick="shareToSocial('facebook', '${{safeTitle}}', '${{relUrl}}')">f Facebook</button>
                            <button class="share-pill" style="background:#229ed9;" onclick="shareToSocial('telegram', '${{safeTitle}}', '${{relUrl}}')">✈ Telegram</button>
                            <button class="share-pill" style="background:#64748b;" onclick="copyFullArticleText('${{bodyId}}', this)">📋 Copy Text</button>
                            <button class="share-pill" style="background:#0f172a;" onclick="copyMarkdownText('${{safeTitle}}', '${{bodyId}}', this)">📝 Markdown</button>
                            <button class="share-pill" style="background:#0d6efd;" onclick="speakArticle('${{bodyId}}', this)">🔊 Listen</button>
                            <button class="share-pill" style="background:#475569;" onclick="printArticle('${{bodyId}}')">🖨️ Print</button>
                            <button class="share-pill" style="background:#7c3aed;" onclick="toggleAutoScroll(this)">📜 Auto-Scroll</button>
                            <button class="share-pill" style="background:#d97706;" onclick="copyCitation('${{safeTitle}}', '${{src}}', '${{tgl}}', this)">📌 Cite</button>
                            <button class="share-pill" style="background:#0284c7;" onclick="showQRCode(${{id}}, '${{relUrl}}')">📱 QR Code</button>
                        </div>
                        <div id="qrcode-${{id}}" style="display:none; text-align:center; margin:15px 0; padding:10px; background:#fff; border-radius:8px; width:fit-content; margin-left:auto; margin-right:auto;"></div>
                        <div style="margin: 15px 0; padding: 10px; background: var(--bg-color); border: 1px solid var(--border); border-radius: 8px;">
                            <textarea id="notes-${{id}}" placeholder="Write personal notes or highlight article text here..." style="width: 100%; height: 60px; background: transparent; border: none; color: var(--text-main); resize: vertical; outline: none; font-family: inherit;" oninput="savePersonalNote(${{id}})"></textarea>
                        </div>
                        <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:10px;">
                            <div id="timeRemaining-${{id}}" style="font-size:12px; font-weight:600; color:var(--primary);">⏱️ ~${{readMins}} ${{minLabel}} left to finish</div>
                            <div id="readPct-${{id}}" style="font-size:12px; font-weight:700; color:var(--text-muted);">📖 0% read</div>
                        </div>
                        <hr style="border:0; border-top:1px solid var(--border); margin:15px 0;">
                        ${{fetchedHtml}}
                    </div>
                `;
                let savedNote = localStorage.getItem('note_' + id);
                if (savedNote) {{
                    let textarea = modalBody.querySelector('#notes-' + id);
                    if (textarea) textarea.value = savedNote;
                }}
                let savedScroll = localStorage.getItem('scrollPos_' + id);
                container.scrollTop = savedScroll ? parseInt(savedScroll) : 0;
            }} catch (e) {{
                window.location.href = relUrl;
            }}
        }}
        function closeModal() {{
            if (autoScrollInterval) {{ clearInterval(autoScrollInterval); autoScrollInterval = null; }}
            if (activeReadingId) localStorage.setItem('scrollPos_' + activeReadingId, document.getElementById('modalContainer').scrollTop);
            if ('speechSynthesis' in window) window.speechSynthesis.cancel();
            document.body.classList.remove('zen-mode');
            document.getElementById('zenBtn').innerText = '🧘 Zen';
            document.getElementById('articleModal').style.display = 'none';
        }}
        function changeModalFont(delta) {{
            modalFontSize = Math.min(22, Math.max(13, modalFontSize + delta));
            document.getElementById('modalContainer').style.fontSize = modalFontSize + 'px';
        }}
        function onModalScroll() {{
            let container = document.getElementById('modalContainer');
            let scrollTop = container.scrollTop;
            let scrollHeight = container.scrollHeight - container.clientHeight;
            let pct = scrollHeight > 0 ? Math.round((scrollTop / scrollHeight) * 100) : 0;
            document.getElementById('readingProgressBar').style.width = pct + '%';
            if (activeReadingId) {{
                let timeEl = document.getElementById('modalBody').querySelector('#timeRemaining-' + activeReadingId);
                let pctEl = document.getElementById('modalBody').querySelector('#readPct-' + activeReadingId);
                let currentWpm = wpmSpeeds[currentWpmIdx];
                if (timeEl) {{
                    let cardEl = document.getElementById('artikel-' + activeReadingId);
                    let wordsText = cardEl ? cardEl.querySelector('.article-meta').innerText : '200 w';
                    let matchW = wordsText.match(/\\((\\d+)\\s+w/);
                    let totalWords = matchW ? parseInt(matchW[1]) : 250;
                    let remainingWords = Math.max(10, Math.round(totalWords * (1 - (scrollTop / (scrollHeight || 1)))));
                    let remainingMin = Math.max(1, Math.ceil(remainingWords / currentWpm));
                    let minWord = remainingMin === 1 ? 'min' : 'mins';
                    timeEl.innerText = `⏱️ ~${{remainingMin}} ${{minWord}} left (${{currentWpm}} WPM)`;
                }}
                if (pctEl) pctEl.innerText = `📖 ${{pct}}% read`;
            }}
        }}
        function jumpToSection(event, targetId) {{
            event.preventDefault();
            let target = document.getElementById('modalBody').querySelector('#' + targetId);
            if (target) target.scrollIntoView({{ behavior: 'smooth', block: 'start' }});
        }}
        function copyShareLink(relUrl, btn) {{
            navigator.clipboard.writeText(getFullArticleUrl(relUrl)).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Copied!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function shareToSocial(platform, title, relUrl) {{
            let url = encodeURIComponent(getFullArticleUrl(relUrl));
            let text = encodeURIComponent(title);
            let links = {{
                whatsapp: `https://api.whatsapp.com/send?text=${{text}}%20${{url}}`,
                twitter: `https://twitter.com/intent/tweet?text=${{text}}&url=${{url}}`,
                facebook: `https://www.facebook.com/sharer/sharer.php?u=${{url}}`,
                telegram: `https://t.me/share/url?url=${{url}}&text=${{text}}`
            }};
            if (links[platform]) window.open(links[platform], '_blank');
        }}
        function copyCitation(title, source, date, btn) {{
            let citeText = `Global News Desk. (${{date.slice(-4)}}). ${{title}}. Retrieved from ${{window.location.href}}`;
            navigator.clipboard.writeText(citeText).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Cited!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function copyFullArticleText(elementId, btn) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            navigator.clipboard.writeText(el.innerText.replace(/Read original article.*/g, '').trim()).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Text Copied!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function copyMarkdownText(title, elementId, btn) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            let text = el.innerText.replace(/Read original article.*/g, '').trim();
            navigator.clipboard.writeText(`# ${{title}}\\n\\n${{text}}\\n\\n*Source: ${{window.location.href}}*`).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Markdown!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function printArticle(elementId) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            let w = window.open('', '_blank');
            w.document.write('<html><head><title>Print Article</title><' + '/head><body style="font-family:sans-serif; padding:20px; line-height:1.6;">' + el.innerHTML + '<' + '/body><' + '/html>');
            w.document.close(); w.print();
        }}
        function speakArticle(elementId, btn) {{
            if (!('speechSynthesis' in window)) {{ alert('Text-to-speech is not supported in this browser.'); return; }}
            let el = document.getElementById(elementId);
            if (!el) return;
            let text = el.innerText.replace(/Read original article.*/g, '').replace(/Quick Jump:.*/g, '').trim();
            if (window.speechSynthesis.speaking) {{ window.speechSynthesis.cancel(); btn.innerText = '🔊 Listen'; return; }}
            let utterance = new SpeechSynthesisUtterance(text);
            utterance.lang = 'en-US';
            utterance.onend = () => {{ btn.innerText = '🔊 Listen'; }};
            window.speechSynthesis.speak(utterance);
            btn.innerText = '⏹️ Stop Audio';
        }}
        window.addEventListener('scroll', () => {{
            document.getElementById('backToTopBtn').style.display = window.scrollY > 400 ? 'block' : 'none';
        }});
        window.addEventListener('DOMContentLoaded', () => {{
            checkStreak();
            syncBookmarkUI();
            let hash = window.location.hash;
            if (hash && hash.startsWith('#artikel-')) openModal(hash.replace('#artikel-', ''));
        }});
        window.onclick = function(event) {{
            if (event.target == document.getElementById('articleModal')) closeModal();
            if (event.target == document.getElementById('analyticsModal')) closeAnalyticsModal();
        }};
        async function downloadPDF(id, filename) {{
            let card = document.getElementById('artikel-' + id);
            if (!card || typeof html2pdf === 'undefined') return;
            let relUrl = card.getAttribute('data-url');
            try {{
                let htmlStr = await fetchArticleBodyHtml(relUrl);
                let wrapper = document.createElement('div');
                wrapper.style.padding = '20px';
                wrapper.style.fontFamily = 'sans-serif';
                wrapper.innerHTML = htmlStr;
                await html2pdf().set({{
                    margin: 10, filename: filename + '.pdf',
                    image: {{ type: 'jpeg', quality: 0.98 }},
                    html2canvas: {{ scale: 2, useCORS: true }},
                    jsPDF: {{ unit: 'mm', format: 'a4', orientation: 'portrait' }}
                }}).from(wrapper).save();
            }} catch (e) {{
                alert('Unable to generate PDF for this article.');
            }}
        }}
    </script>
</body>
</html>""")

        full_page_html = "\n".join(html_parts)
        full_page_html = inject_prev_next_pagination_links(full_page_html, page_num, total_pages)
        full_page_html = defer_non_critical_scripts(full_page_html)
        full_page_html = add_image_dimensions_and_decoding(full_page_html)
        full_page_html = inject_pre_connect_hints(full_page_html)
        full_page_html = generate_security_headers_meta(full_page_html)
        with open(output_file, "w", encoding="utf-8") as f:
            f.write(full_page_html)

        print(f"✅ Katalog Grid HTML: {output_file} ({len(chunk)} artikel) | Domain: {BASE_URL}")

    return total_pages, single_article_urls, category_urls


# --- CHECKPOINTING, BATCHING, QUALITY & SEO TOOLS ---

CHECKPOINT_FILE = "rss_checkpoint.json"


def load_checkpoint():
    """Membaca indeks RSS terakhir yang sudah diproses agar bisa lanjut tanpa ulang dari 0."""
    if os.path.exists(CHECKPOINT_FILE):
        try:
            with open(CHECKPOINT_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {"last_index": 0, "updated_at": None}


def save_checkpoint(last_index, total_feeds):
    """Menyimpan posisi indeks RSS terakhir ke file checkpoint."""
    data = {
        "last_index": last_index,
        "total_feeds": total_feeds,
        "updated_at": format_iso_local(now_local())
    }
    with open(CHECKPOINT_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)


def get_rss_batch(rss_urls, batch_size=300):
    """Mengambil potongan (batch) RSS sesuai checkpoint agar aman dari timeout GitHub Actions."""
    total = len(rss_urls)
    if total == 0:
        return [], 0, 0
    cp = load_checkpoint()
    start_idx = int(cp.get("last_index", 0))
    if start_idx >= total:
        start_idx = 0
    end_idx = min(start_idx + batch_size, total)
    return rss_urls[start_idx:end_idx], start_idx, end_idx


def clean_and_dedupe_rss_file(file_path=RSS_FILE):
    """Membersihkan baris kosong, spasi berlebih, dan menghapus URL RSS duplikat di rss_list.txt."""
    if not os.path.exists(file_path):
        return 0
    seen = set()
    cleaned = []
    with open(file_path, "r", encoding="utf-8") as f:
        for line in f:
            url = line.strip()
            if not url or url.startswith("#"):
                continue
            if url not in seen:
                seen.add(url)
                cleaned.append(url)
    with open(file_path, "w", encoding="utf-8") as f:
        f.write("\n".join(cleaned) + ("\n" if cleaned else ""))
    return len(cleaned)


def log_dead_feed(feed_url, reason="Empty or Error"):
    """Mencatat RSS feed yang mati/error ke dead_feeds.log agar mudah dievaluasi."""
    try:
        with open("dead_feeds.log", "a", encoding="utf-8") as f:
            f.write(f"[{format_iso_local(now_local())}] {feed_url} -> {reason}\n")
    except Exception:
        pass


def extract_seo_keywords(title, max_keywords=6):
    """Mengekstrak kata kunci relevan dari judul untuk tag meta keywords artikel."""
    words = re.findall(r'\b[a-zA-Z]{4,}\b', str(title).lower())
    filtered = [w for w in words if w not in STOP_WORDS]
    unique_kw = list(dict.fromkeys(filtered))[:max_keywords]
    return ", ".join(unique_kw) if unique_kw else "news, update, technology, global"


def sanitize_html_content(raw_html):
    """Membersihkan tag berbahaya (iframe asing, script liar, form, event inline) sebelum disimpan."""
    if not raw_html:
        return ""
    soup = BeautifulSoup(raw_html, "html.parser")
    for bad in soup(["script", "style", "iframe", "object", "embed", "form"]):
        bad.decompose()
    for tag in soup.find_all(True):
        for attr in list(tag.attrs):
            if attr.lower().startswith("on"):
                del tag.attrs[attr]
    return str(soup)


def cleanup_orphan_html_files(valid_ids):
    """Menghapus file HTML statis lama di folder /artikel/ yang ID-nya sudah terhapus dari database."""
    artikel_path_dir = os.path.join(OUTPUT_DIR, ARTIKEL_DIR)
    if not os.path.exists(artikel_path_dir):
        return 0
    valid_id_set = {str(i) for i in valid_ids}
    removed = 0
    for fname in os.listdir(artikel_path_dir):
        if fname.endswith(".html"):
            match = re.search(r'-(\d+)\.html$', fname)
            if match and match.group(1) not in valid_id_set:
                try:
                    os.remove(os.path.join(artikel_path_dir, fname))
                    removed += 1
                except Exception:
                    pass
    return removed


def generate_category_stats_summary(rows):
    """Menghitung statistik distribusi artikel per kategori dan sumber domain ke category_stats.json."""
    cat_counter = Counter()
    source_counter = Counter()
    for row in rows:
        cat_counter[detect_category(row[1])] += 1
        source_counter[extract_source_domain(row[6])] += 1
    stats = {
        "generated_at": format_iso_local(now_local()),
        "total_articles": len(rows),
        "by_category": dict(cat_counter),
        "top_sources": dict(source_counter.most_common(15))
    }
    with open(os.path.join(OUTPUT_DIR, "category_stats.json"), "w", encoding="utf-8") as f:
        json.dump(stats, f, indent=2, ensure_ascii=False)
    return stats


def verify_build_health():
    """Memvalidasi apakah file hasil build utama (index.html, sitemap.xml, feed.xml, robots.txt, 404.html) valid."""
    required_files = ["index.html", "sitemap.xml", "feed.xml", "robots.txt", "404.html"]
    health = {}
    for fname in required_files:
        fpath = os.path.join(OUTPUT_DIR, fname)
        exists = os.path.exists(fpath)
        size = os.path.getsize(fpath) if exists else 0
        health[fname] = {"ok": exists and size > 100, "bytes": size}
    return health


def estimate_reading_difficulty(word_count, sentence_count=1):
    """Menghitung tingkat kesulitan baca artikel berdasarkan rata-rata kata per kalimat."""
    safe_sentences = max(1, sentence_count)
    avg_words = word_count / safe_sentences
    if avg_words <= 14:
        return "🟢 Easy"
    elif avg_words <= 22:
        return "🟡 Moderate"
    return "🔴 Dense"


def normalize_article_title(title):
    """Membersihkan spasi ganda, karakter kontrol, dan tanda baca berlebih pada judul."""
    if not title:
        return "Untitled Article"
    cleaned = re.sub(r'[\r\n\t]+', ' ', str(title))
    cleaned = re.sub(r'\s{2,}', ' ', cleaned).strip()
    return cleaned[:220]


def is_duplicate_by_title_similarity(title, existing_titles, threshold=0.85):
    """Mendeteksi judul yang hampir identik (duplikat semu) meski URL tracking parameternya berbeda."""
    norm_a = set(re.findall(r'\b[a-z0-9]{3,}\b', str(title).lower()))
    if not norm_a:
        return False
    for ex in existing_titles:
        norm_b = set(re.findall(r'\b[a-z0-9]{3,}\b', str(ex).lower()))
        if not norm_b:
            continue
        jaccard = len(norm_a & norm_b) / len(norm_a | norm_b)
        if jaccard >= threshold:
            return True
    return False


def strip_tracking_params(url):
    """Menghapus parameter pelacakan umum (utm_*, fbclid, gclid, ref) dari URL artikel."""
    if not url:
        return ""
    cleaned = re.sub(r'([?&])(utm_[a-zA-Z0-9_-]+|fbclid|gclid|ref|igshid)=[^&]*', r'\1', str(url))
    cleaned = re.sub(r'[?&]+$', '', cleaned)
    cleaned = cleaned.replace('?&', '?')
    return cleaned


def validate_image_url(img_url):
    """Memastikan URL gambar valid (http/https) dan bukan data URI atau path rusak."""
    if not img_url or not isinstance(img_url, str):
        return DEFAULT_PLACEHOLDER_IMG
    img_url = img_url.strip()
    if img_url.startswith("https://") or img_url.startswith("http://"):
        return img_url
    return DEFAULT_PLACEHOLDER_IMG


def generate_meta_keywords_tag(title):
    """Menghasilkan tag HTML <meta name="keywords"> siap pakai dari fungsi ekstraksi keyword."""
    kw_str = extract_seo_keywords(title, max_keywords=6)
    safe_kw = kw_str.replace('"', '&quot;')
    return f'<meta name="keywords" content="{safe_kw}">'


def count_database_articles(db_path=DB_PATH):
    """Menghitung jumlah baris artikel aktif secara cepat di database SQLite."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*) FROM artikel")
        cnt = cur.fetchone()[0]
        conn.close()
        return int(cnt)
    except Exception:
        return 0


def write_github_step_summary(summary_text):
    """Menulis ringkasan eksekusi ke $GITHUB_STEP_SUMMARY jika berjalan di GitHub Actions."""
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary_path:
        return False
    try:
        with open(summary_path, "a", encoding="utf-8") as f:
            f.write(summary_text + "\n")
        return True
    except Exception:
        return False


def get_checkpoint_progress_percent(rss_urls):
    """Menghitung persentase progres antrean RSS berdasarkan file checkpoint saat ini."""
    total = len(rss_urls)
    if total == 0:
        return 100.0
    cp = load_checkpoint()
    idx = min(max(0, int(cp.get("last_index", 0))), total)
    return round((idx / total) * 100, 2)


def reset_checkpoint_if_completed(total_feeds):
    """Mereset checkpoint ke 0 jika indeks terakhir sudah mencapai atau melebihi total RSS."""
    cp = load_checkpoint()
    if total_feeds > 0 and int(cp.get("last_index", 0)) >= total_feeds:
        save_checkpoint(0, total_feeds)
        return True
    return False


def ping_indexnow(urls, indexnow_key=None):
    """Mengirim URL artikel terbaru & homepage ke IndexNow API jika INDEXNOW_KEY tersedia."""
    key = indexnow_key or os.environ.get("INDEXNOW_KEY", "").strip()
    if not key or not urls:
        return False
    try:
        host = urlparse(BASE_URL).netloc
        payload = {
            "host": host,
            "key": key,
            "urlList": deduplicate_urls_preserve_order(list(urls))[:1000],
        }
        resp = requests.post("https://api.indexnow.org/indexnow", json=payload, timeout=10)
        return resp.status_code in (200, 202)
    except Exception:
        return False


def escape_html_text(text):
    """1. Mengamankan karakter HTML khusus (&, <, >, kutip) untuk judul atau atribut meta."""
    return html.escape(str(text or ""), quote=True)


def compute_content_hash(text_html):
    """2. Membuat fingerprint SHA-256 isi artikel polos untuk mendeteksi konten duplikat."""
    plain = BeautifulSoup(str(text_html or ""), "html.parser").get_text(" ", strip=True).lower()
    normalized = re.sub(r'\s+', ' ', plain).strip()
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()


def filter_stale_articles(rows, max_age_hours=DB_RETENTION_HOURS):
    """3. Menyaring artikel agar hanya mempertahankan artikel dalam rentang `max_age_hours` jam terakhir (UTC-aware)."""
    if not max_age_hours or max_age_hours <= 0:
        return list(rows)
    cutoff = now_utc() - timedelta(hours=float(max_age_hours))
    kept = []
    for row in rows:
        raw_date = row[4] if len(row) > 4 else None
        dt = parse_to_utc(raw_date)
        if dt is None or dt >= cutoff:
            kept.append(row)
    return kept


def purge_stale_articles_by_age(db_path=DB_PATH, max_age_hours=DB_RETENTION_HOURS, min_keep=20):
    """Membersihkan artikel kedaluwarsa di SQLite sambil menjaga minimal `min_keep` artikel terbaru agar portal tidak kosong."""
    if not max_age_hours or max_age_hours <= 0 or not os.path.exists(db_path):
        return 0
    try:
        cutoff = now_utc() - timedelta(hours=float(max_age_hours))
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT id, tanggal_publish FROM artikel ORDER BY id DESC")
        all_items = cur.fetchall()
        stale_ids = []
        for idx, (aid, tgl_pub) in enumerate(all_items):
            if idx < min_keep:
                continue
            dt = parse_to_utc(tgl_pub)
            if dt is not None and dt < cutoff:
                stale_ids.append((aid,))
        if stale_ids:
            cur.executemany("DELETE FROM artikel WHERE id = ?", stale_ids)
            conn.commit()
        conn.close()
        return len(stale_ids)
    except Exception:
        return 0


def summarize_feed_domains(rss_urls, top_n=10):
    """4. Meringkas domain sumber RSS terbanyak dari daftar feed."""
    counter = Counter()
    for url in rss_urls:
        netloc = urlparse(str(url).strip()).netloc.lower()
        netloc = re.sub(r'^www\.', '', netloc)
        if netloc:
            counter[netloc] += 1
    return counter.most_common(top_n)


def prune_dead_feeds_log(log_path="dead_feeds.log", max_lines=500):
    """5. Membatasi ukuran dead_feeds.log agar hanya menyimpan `max_lines` baris terbaru."""
    if not os.path.exists(log_path):
        return 0
    try:
        with open(log_path, "r", encoding="utf-8") as f:
            lines = f.readlines()
        if len(lines) <= max_lines:
            return len(lines)
        trimmed = lines[-max_lines:]
        with open(log_path, "w", encoding="utf-8") as f:
            f.writelines(trimmed)
        return len(trimmed)
    except Exception:
        return 0


def build_search_index_json(rows, limit=1000):
    """6. Membuat api/search_index.json ringan berisi metadata pencarian cepat lintas halaman."""
    api_dir = os.path.join(OUTPUT_DIR, "api")
    os.makedirs(api_dir, exist_ok=True)
    index_items = []
    for row in list(rows)[:limit]:
        artikel_id, judul, _, _, tanggal_publish, _, link = row
        index_items.append({
            "id": artikel_id,
            "title": judul,
            "url": get_article_rel_url(judul, artikel_id),
            "category": detect_category(judul),
            "source": extract_source_domain(link),
            "published": format_iso_local(tanggal_publish) if tanggal_publish else "",
        })
    out_path = os.path.join(api_dir, "search_index.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(index_items, f, ensure_ascii=False, separators=(",", ":"))
    return out_path


def generate_json_feed(rows, limit=30):
    """7. Membuat feed.json berstandar JSON Feed 1.1 sebagai pelengkap feed.xml."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    items = []
    for row in list(rows)[:limit]:
        artikel_id, judul, konten, gambar, tanggal_publish, _, _ = row
        plain = BeautifulSoup(konten, "html.parser").get_text(" ", strip=True)
        items.append({
            "id": str(artikel_id),
            "url": get_article_abs_url(judul, artikel_id),
            "title": judul,
            "content_text": plain[:500],
            "image": validate_image_url(gambar),
            "date_published": format_iso_local(tanggal_publish) if tanggal_publish else format_iso_local(),
            "language": "en",
            "tags": [detect_category(judul)],
        })
    feed_payload = {
        "version": "https://jsonfeed.org/version/1.1",
        "title": "Global News Desk - English JSON Feed",
        "home_page_url": f"{BASE_URL}/",
        "feed_url": f"{BASE_URL}/feed.json",
        "items": items,
    }
    out_path = os.path.join(OUTPUT_DIR, "feed.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(feed_payload, f, indent=2, ensure_ascii=False)
    return out_path


def generate_archive_index_page(rows):
    """8. Membuat halaman archive.html yang mengelompokkan artikel per bulan (YYYY-MM)."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    grouped = defaultdict(list)
    for row in rows:
        dt = parse_to_utc(row[4])
        month_key = dt.astimezone(LOCAL_TZ).strftime("%Y-%m") if dt else "Undated"
        grouped[month_key].append(row)

    sections = []
    for month_key in sorted(grouped.keys(), reverse=True):
        links = []
        for row in grouped[month_key][:100]:
            aid, judul = row[0], escape_html_text(row[1])
            rel_url = get_article_rel_url(row[1], aid)
            links.append(f'<li style="margin-bottom:6px;"><a href="{rel_url}" style="color:var(--primary); text-decoration:none;">#{aid}. {judul}</a></li>')
        sections.append(f'<section style="margin-bottom:24px;"><h2>📅 {month_key} ({len(grouped[month_key])})</h2><ul style="padding-left:20px;">{"".join(links)}</ul></section>')

    html_archive = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>News Archive | Interactive News Portal</title>
    <link rel="canonical" href="{BASE_URL}/archive.html">
    <style>
        :root {{ --bg-color:#f8fafc; --text-main:#1e293b; --primary:#2563eb; }}
        body {{ font-family:'Segoe UI',sans-serif; background:var(--bg-color); color:var(--text-main); max-width:900px; margin:0 auto; padding:24px; line-height:1.6; }}
    </style>
</head>
<body>
    <a href="index.html" style="color:var(--primary); font-weight:700; text-decoration:none;">&larr; Back to Home</a>
    <h1>🗂️ Monthly News Archive</h1>
    {''.join(sections) if sections else '<p>No archived articles yet.</p>'}
</body>
</html>"""
    html_archive = apply_shared_page_theme_and_footer(html_archive)
    out_path = os.path.join(OUTPUT_DIR, "archive.html")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(html_archive)
    return out_path


def generate_humans_txt():
    """9. Membuat file humans.txt standar berisi info situs dan jadwal pembaruan."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    out_path = os.path.join(OUTPUT_DIR, "humans.txt")
    content = (
        "/* TEAM */\n"
        "Site: Global News Desk - Interactive News Portal\n"
        f"URL: {BASE_URL}\n"
        "\n/* SITE */\n"
        f"Last update: {format_iso_local(now_local())}\n"
        "Language: English\n"
        "Standards: HTML5, CSS3, RSS 2.0, JSON Feed 1.1\n"
        "Generator: Python RSS Static Portal Builder\n"
    )
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(content)
    return out_path


def write_cname_if_configured(custom_domain=None):
    """10. Menulis file CNAME untuk GitHub Pages jika CUSTOM_DOMAIN diset di environment."""
    domain = (custom_domain or os.environ.get("CUSTOM_DOMAIN", "")).strip()
    if not domain:
        return None
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    cname_path = os.path.join(OUTPUT_DIR, "CNAME")
    with open(cname_path, "w", encoding="utf-8") as f:
        f.write(domain + "\n")
    return cname_path


def normalize_feed_url(url):
    """1. Menormalkan URL RSS (memastikan skema http/https dan menghapus fragment #)."""
    if not url:
        return ""
    raw = str(url).strip()
    if raw.startswith("//"):
        raw = "https:" + raw
    parsed = urlparse(raw)
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
        return ""
    return urlunparse((parsed.scheme.lower(), parsed.netloc.lower(), parsed.path or "/", "", parsed.query, ""))


def is_valid_http_url(url):
    """2. Memeriksa apakah URL memiliki skema http/https serta host yang valid."""
    if not url:
        return False
    parsed = urlparse(str(url).strip())
    return parsed.scheme.lower() in ("http", "https") and bool(parsed.netloc)


def resolve_relative_urls(html_content, base_url):
    """3. Mengubah tautan/gambar relatif di dalam HTML artikel menjadi URL absolut."""
    if not html_content or not base_url:
        return html_content
    try:
        soup = BeautifulSoup(html_content, "html.parser")
        for tag, attr in [("a", "href"), ("img", "src")]:
            for el in soup.find_all(tag):
                val = el.get(attr)
                if val and not val.startswith(("#", "mailto:", "javascript:", "data:")):
                    el[attr] = urljoin(base_url, val.strip())
        return str(soup)
    except Exception:
        return html_content


def extract_top_keywords_from_text(text, top_n=8):
    """4. Mengambil kata kunci frekuensi tertinggi dari teks artikel di luar STOP_WORDS."""
    words = re.findall(r"\b[a-zA-Z]{4,}\b", str(text or "").lower())
    filtered = [w for w in words if w not in STOP_WORDS]
    counts = Counter(filtered)
    return [word for word, _ in counts.most_common(top_n)]


def calculate_word_density(text, keyword):
    """5. Menghitung persentase kepadatan keyword tertentu di dalam teks artikel."""
    words = re.findall(r"\b\w+\b", str(text or "").lower())
    if not words or not keyword:
        return 0.0
    kw_tokens = re.findall(r"\b\w+\b", str(keyword).lower())
    if not kw_tokens:
        return 0.0
    if len(kw_tokens) == 1:
        matches = sum(1 for w in words if w == kw_tokens[0])
    else:
        joined = " ".join(words)
        target = " ".join(kw_tokens)
        matches = len(re.findall(r"\b" + re.escape(target) + r"\b", joined))
    return round((matches / len(words)) * 100, 2)


def is_duplicate_content_hash(content_hash, seen_hashes):
    """6. Mengecek apakah hash konten artikel sudah pernah ada pada kumpulan hash sebelumnya."""
    if not content_hash or not seen_hashes:
        return False
    return content_hash in seen_hashes


def purge_old_articles_from_db(db_path=DB_PATH, keep_latest=MAX_DB_ARTICLES):
    """7. Menghapus artikel lama di SQLite sehingga jumlah baris tetap batas maksimum."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*) FROM artikel")
        before = cur.fetchone()[0]
        cur.execute(
            "DELETE FROM artikel WHERE id NOT IN (SELECT id FROM artikel ORDER BY id DESC LIMIT ?)",
            (int(keep_latest),),
        )
        conn.commit()
        cur.execute("SELECT COUNT(*) FROM artikel")
        after = cur.fetchone()[0]
        conn.close()
        return max(0, before - after)
    except Exception:
        return 0


def export_opml_subscriptions(rss_urls, output_path=None, max_items=5000):
    """8. Mengekspor daftar RSS aktif ke format OPML agar mudah diimpor ke RSS reader."""
    target = output_path or os.path.join(OUTPUT_DIR, "feeds.opml")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    outlines = []
    for url in list(rss_urls)[:max_items]:
        clean_url = normalize_feed_url(url)
        if not clean_url:
            continue
        title = xml_escape(extract_source_domain(clean_url))
        esc_url = xml_escape(clean_url)
        outlines.append(f'    <outline type="rss" text="{title}" title="{title}" xmlUrl="{esc_url}"/>')
    opml_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<opml version="2.0">\n'
        "  <head><title>Global News Desk RSS Feeds</title></head>\n"
        "  <body>\n"
        + "\n".join(outlines)
        + ("\n" if outlines else "")
        + "  </body>\n</opml>\n"
    )
    with open(target, "w", encoding="utf-8") as f:
        f.write(opml_xml)
    return target


def generate_sitemap_index(page_sitemaps, output_path=None):
    """9. Membuat sitemapindex.xml dengan lastmod timestamp lengkap agar Google langsung mengenali pembaruan per jam."""
    target = output_path or os.path.join(OUTPUT_DIR, "sitemapindex.xml")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    now_iso = format_iso_local(now_local())
    entries = []
    for sm in page_sitemaps:
        loc = sm if str(sm).startswith("http") else f"{BASE_URL}/{str(sm).lstrip('/')}"
        entries.append(f"  <sitemap><loc>{xml_escape(loc)}</loc><lastmod>{now_iso}</lastmod></sitemap>")
    xml_doc = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<sitemapindex xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</sitemapindex>\n"
    )
    with open(target, "w", encoding="utf-8") as f:
        f.write(xml_doc)
    return target


def append_build_history_log(metrics_dict, log_path=None):
    """10. Mencatat riwayat metrik tiap proses build dalam format JSON Lines (.jsonl)."""
    target = log_path or os.path.join(OUTPUT_DIR, "build_history.jsonl")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    record = {"timestamp": format_iso_local(now_local()), **(metrics_dict or {})}
    with open(target, "a", encoding="utf-8") as f:
        f.write(json.dumps(record, ensure_ascii=False) + "\n")
    return target


# --- 10 FAST-INDEXING & CRAWL ACCELERATION FUNCTIONS ---

def generate_google_news_sitemap(rows, hours=NEWS_SITEMAP_HOURS):
    """1. Membuat news-sitemap.xml khusus artikel terbaru (default 1 jam, fallback 48 jam) dengan skema Google News."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    current_utc = now_utc()
    cutoff = current_utc - timedelta(hours=float(hours))

    def _collect(cutoff_dt):
        collected = []
        for row in rows:
            artikel_id, judul, _, _, tanggal_publish, _, _ = row
            pub_dt = parse_to_utc(tanggal_publish)
            if pub_dt is not None and pub_dt >= cutoff_dt:
                pub_iso = pub_dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                loc = xml_escape(get_article_abs_url(judul, artikel_id))
                title_esc = xml_escape(str(judul)[:110])
                collected.append(
                    f"  <url>\n"
                    f"    <loc>{loc}</loc>\n"
                    f"    <news:news>\n"
                    f"      <news:publication>\n"
                    f"        <news:name>Global News Desk</news:name>\n"
                    f"        <news:language>en</news:language>\n"
                    f"      </news:publication>\n"
                    f"      <news:publication_date>{pub_iso}</news:publication_date>\n"
                    f"      <news:title>{title_esc}</news:title>\n"
                    f"    </news:news>\n"
                    f"  </url>"
                )
            if len(collected) >= 1000:
                break
        return collected

    recent_items = _collect(cutoff)
    if not recent_items:
        recent_items = _collect(current_utc - timedelta(hours=48))

    xml_out = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9" '
        'xmlns:news="http://www.google.com/schemas/sitemap-news/0.9">\n'
        + "\n".join(recent_items)
        + ("\n" if recent_items else "")
        + "</urlset>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "news-sitemap.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xml_out)
    return out_path


def generate_image_sitemap(rows, limit=2000):
    """2. Membuat image-sitemap.xml agar gambar artikel cepat terindeks di Google Images."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    entries = []
    for row in list(rows)[:limit]:
        artikel_id, judul, _, gambar, _, _, _ = row
        img_url = validate_image_url(gambar)
        if not img_url or img_url == DEFAULT_PLACEHOLDER_IMG:
            continue
        loc = xml_escape(get_article_abs_url(judul, artikel_id))
        img_loc = xml_escape(img_url)
        title_esc = xml_escape(str(judul)[:110])
        entries.append(
            f"  <url>\n"
            f"    <loc>{loc}</loc>\n"
            f"    <image:image>\n"
            f"      <image:loc>{img_loc}</image:loc>\n"
            f"      <image:title>{title_esc}</image:title>\n"
            f"    </image:image>\n"
            f"  </url>"
        )
    xml_out = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9" '
        'xmlns:image="http://www.google.com/schemas/sitemap-image/1.1">\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</urlset>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "image-sitemap.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xml_out)
    return out_path


def ping_websub_hub(feed_url=None, hub_url="https://pubsubhubbub.appspot.com/"):
    """3. Mengirim sinyal push instan ke Google PubSubHubbub / WebSub saat feed diperbarui."""
    target_feed = feed_url or f"{BASE_URL}/feed.xml"
    try:
        resp = requests.post(
            hub_url,
            data={"hub.mode": "publish", "hub.url": target_feed},
            timeout=10,
        )
        return resp.status_code in (200, 202, 204)
    except Exception:
        return False


def generate_html_sitemap_page(rows, limit=1500):
    """4. Membuat sitemap.html datar agar crawler menjangkau semua artikel dalam 1 klik dari beranda."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    links_html = []
    for row in list(rows)[:limit]:
        aid, judul, _, _, tgl, _, _ = row
        rel_url = get_article_rel_url(judul, aid)
        date_str, rel_age, _ = format_relative_age(tgl)
        rel_suffix = f" - {rel_age}" if rel_age else ""
        links_html.append(
            f'<li><span style="color:#64748b;font-size:12px;">[{escape_html_text(date_str + rel_suffix)}]</span> '
            f'<a href="{rel_url}">#{aid}. {escape_html_text(judul)}</a></li>'
        )
    html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>HTML Sitemap - All Articles | Interactive News Portal</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{BASE_URL}/sitemap.html">
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:980px; margin:0 auto; padding:24px; line-height:1.7; }}
        a {{ color:#2563eb; text-decoration:none; }}
        a:hover {{ text-decoration:underline; }}
        ul {{ columns: 2; column-gap: 28px; padding-left: 18px; }}
        @media (max-width: 700px) {{ ul {{ columns: 1; }} }}
    </style>
</head>
<body>
    <p><a href="index.html">&larr; Home</a> &bull; <a href="archive.html">Monthly Archive</a> &bull; <a href="sitemap.xml">XML Sitemap</a></p>
    <h1>🗺️ Complete Article Directory ({len(links_html)} Latest Links)</h1>
    <ul>{''.join(links_html)}</ul>
</body>
</html>"""
    out_path = os.path.join(OUTPUT_DIR, "sitemap.html")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(html_doc)
    return out_path


def build_prev_next_navigation_html(idx, rows, is_inside_subdir=True):
    """5. Membuat navigasi berantai Previous / Next agar bot crawler merayapi seluruh artikel tanpa dead-end."""
    prev_html = ""
    next_html = ""
    if idx > 0:
        n_id, n_title = rows[idx - 1][0], rows[idx - 1][1]
        n_href = create_slug(n_title, n_id) if is_inside_subdir else get_article_rel_url(n_title, n_id)
        next_html = f'<a href="{n_href}" style="color:var(--primary,#2563eb);text-decoration:none;font-weight:600;">&larr; Newer: #{n_id}. {escape_html_text(n_title[:55])}</a>'
    if idx + 1 < len(rows):
        p_id, p_title = rows[idx + 1][0], rows[idx + 1][1]
        p_href = create_slug(p_title, p_id) if is_inside_subdir else get_article_rel_url(p_title, p_id)
        prev_html = f'<a href="{p_href}" style="color:var(--primary,#2563eb);text-decoration:none;font-weight:600;">Older: #{p_id}. {escape_html_text(p_title[:55])} &rarr;</a>'
    if not prev_html and not next_html:
        return ""
    return f"""
    <nav aria-label="Article navigation" style="display:flex;justify-content:space-between;flex-wrap:wrap;gap:12px;margin-top:22px;padding:14px;background:var(--bg-color,#f8fafc);border:1px solid var(--border,#e2e8f0);border-radius:8px;font-size:13px;">
        <div>{next_html}</div>
        <div>{prev_html}</div>
    </nav>
    """


def generate_fresh_links_widget(rows, limit=15, is_inside_subdir=True):
    """6. Menghasilkan blok Freshly Published Posts untuk memberi internal link langsung ke artikel baru."""
    latest = list(rows)[:limit]
    if not latest:
        return ""
    items = []
    for r in latest:
        aid, judul = r[0], r[1]
        href = create_slug(judul, aid) if is_inside_subdir else get_article_rel_url(judul, aid)
        items.append(
            f'<li style="margin-bottom:5px;"><a href="{href}" style="color:var(--primary,#2563eb);text-decoration:none;">🆕 #{aid}. {escape_html_text(judul)}</a></li>'
        )
    return f"""
    <div style="margin-top:22px;padding:14px 16px;border:1px solid var(--border,#e2e8f0);border-radius:8px;font-size:13px;">
        <div style="font-weight:700;margin-bottom:8px;color:var(--text-main,#1e293b);">⚡ Freshly Published Articles</div>
        <ul style="margin:0;padding-left:18px;">{''.join(items)}</ul>
    </div>
    """


def generate_indexnow_key_file(indexnow_key=None):
    """7. Membuat file verifikasi <INDEXNOW_KEY>.txt di root situs agar ping IndexNow Bing/Yandex otomatis tervalidasi."""
    key = (indexnow_key or os.environ.get("INDEXNOW_KEY", "")).strip()
    if not key:
        return None
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    key_path = os.path.join(OUTPUT_DIR, f"{key}.txt")
    with open(key_path, "w", encoding="utf-8") as f:
        f.write(key)
    return key_path


def generate_llms_txt(rows, limit=200):
    """8. Membuat llms.txt standar di root situs untuk pengindeksan cepat oleh AI Search (Perplexity/ChatGPT/AI Overviews)."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    lines = [
        "# Global News Desk - Interactive News Portal",
        f"> Hourly curated English technology, hardware, EV, gadgets, and business news directory ({BASE_URL}).",
        "",
        "## Core Endpoints",
        f"- [Home Catalog]({BASE_URL}/index.html): Latest interactive news catalog",
        f"- [HTML Sitemap]({BASE_URL}/sitemap.html): Full flat directory of articles",
        f"- [XML Sitemap]({BASE_URL}/sitemapindex.xml): Master sitemap index",
        f"- [News Sitemap]({BASE_URL}/news-sitemap.xml): Last 1 hour / latest news feed",
        f"- [RSS Feed]({BASE_URL}/feed.xml): Main RSS 2.0 syndication",
        f"- [JSON Feed]({BASE_URL}/feed.json): JSON Feed 1.1 endpoint",
        "",
        "## Latest Articles",
    ]
    for row in list(rows)[:limit]:
        aid, judul, _, _, tgl, _, _ = row
        abs_url = get_article_abs_url(judul, aid)
        date_part = f" ({format_iso_local(tgl)})" if tgl else ""
        lines.append(f"- [{judul}]({abs_url}){date_part}")

    out_path = os.path.join(OUTPUT_DIR, "llms.txt")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return out_path


def ensure_seo_index_meta_tags(html_content, canonical_url):
    """9. Memastikan tag meta robots max-image-preview:large & canonical terpasang untuk mempercepat rich indexing."""
    if not html_content:
        return html_content
    robots_tag = '<meta name="robots" content="index, follow, max-image-preview:large, max-snippet:-1, max-video-preview:-1">'
    if 'name="robots"' not in html_content and "</head>" in html_content:
        html_content = html_content.replace("</head>", f"    {robots_tag}\n</head>", 1)
    if 'rel="canonical"' not in html_content and canonical_url and "</head>" in html_content:
        html_content = html_content.replace("</head>", f'    <link rel="canonical" href="{escape_html_text(canonical_url)}">\n</head>', 1)
    return html_content


def build_pillar_topic_hubs(rows, min_articles=5, max_hubs=25):
    """10. Membuat halaman Topic Hub (/topic-<slug>.html) untuk klaster kata kunci populer agar cepat meraih topical authority."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    kw_to_rows = defaultdict(list)
    for row in rows:
        words = set(re.findall(r'\b[a-z]{4,}\b', str(row[1]).lower()))
        for w in words:
            if w not in STOP_WORDS:
                kw_to_rows[w].append(row)

    eligible = sorted(
        [(kw, items) for kw, items in kw_to_rows.items() if len(items) >= min_articles],
        key=lambda x: len(x[1]),
        reverse=True,
    )[:max_hubs]

    hub_urls = []
    for kw, items in eligible:
        slug = re.sub(r'[^a-z0-9]+', '-', kw.lower()).strip('-')
        filename = f"topic-{slug}.html"
        filepath = os.path.join(OUTPUT_DIR, filename)
        hub_url = f"{BASE_URL}/{filename}"
        hub_urls.append(hub_url)

        list_items = []
        for r in items[:150]:
            aid, judul, _, _, tgl, _, link = r
            rel_url = get_article_rel_url(judul, aid)
            src_name = extract_source_domain(link)
            tgl_label, rel_age, _ = format_relative_age(tgl)
            rel_suffix = f" ({rel_age})" if rel_age else ""
            list_items.append(
                f'<li style="margin-bottom:8px;"><a href="{rel_url}" style="color:#2563eb;text-decoration:none;font-weight:600;">#{aid}. {escape_html_text(judul)}</a> '
                f'<span style="color:#64748b;font-size:12px;">({escape_html_text(src_name)} &bull; {escape_html_text(tgl_label + rel_suffix)})</span></li>'
            )

        hub_html = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Topic Hub: {escape_html_text(kw.title())} ({len(items)} Articles) | Global News Desk</title>
    <meta name="description" content="Complete coverage and latest English news updates about {escape_html_text(kw)}.">
    <meta name="robots" content="index, follow, max-image-preview:large">
    <link rel="canonical" href="{hub_url}">
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:920px; margin:0 auto; padding:24px; line-height:1.65; }}
    </style>
</head>
<body>
    <p><a href="index.html" style="color:#2563eb;font-weight:700;text-decoration:none;">&larr; Home</a> &bull; <a href="sitemap.html" style="color:#2563eb;text-decoration:none;">All Topics &amp; Links</a></p>
    <h1>🏷️ Topic Cluster: {escape_html_text(kw.title())}</h1>
    <p style="color:#64748b;">Showing {len(list_items)} curated English articles covering <strong>{escape_html_text(kw)}</strong>.</p>
    <ul style="padding-left:20px;">{''.join(list_items)}</ul>
</body>
</html>"""
        hub_html = apply_shared_page_theme_and_footer(hub_html)
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(hub_html)

    return hub_urls


# --- 10 FUNGSI TAMBAHAN UNTUK MEMPERCEPAT INDEXING GOOGLE ---

def is_thin_content(html_content, min_words=250):
    """1. Mendeteksi artikel terlalu pendek (<250 kata) agar tidak merusak reputasi domain."""
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    return len(plain.split()) < min_words


def apply_noindex_for_thin_pages(html_content, word_count, min_words=250):
    """2. Pasang 'noindex, follow' pada halaman tipis agar link tetap dirayapi tanpa menurunkan skor SEO."""
    if word_count >= min_words:
        return html_content
    if 'name="robots"' in html_content:
        return re.sub(
            r'<meta\s+name="robots"\s+content="[^"]*"\s*/?>',
            '<meta name="robots" content="noindex, follow">',
            html_content,
            count=1,
            flags=re.IGNORECASE,
        )
    return html_content.replace("</head>", '    <meta name="robots" content="noindex, follow">\n</head>', 1)


def inject_websub_hub_into_rss(rss_xml, feed_url=None, hub_url="https://pubsubhubbub.appspot.com/"):
    """3. Menyisipkan atom:link rel='hub' ke feed.xml agar ping WebSub Google valid secara spesifikasi."""
    target_feed = feed_url or f"{BASE_URL}/feed.xml"
    if 'xmlns:atom=' not in rss_xml:
        rss_xml = rss_xml.replace('<rss version="2.0">', '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom">', 1)
    hub_tags = (
        f'    <atom:link rel="hub" href="{xml_escape(hub_url)}"/>\n'
        f'    <atom:link rel="self" type="application/rss+xml" href="{xml_escape(target_feed)}"/>\n'
    )
    if 'rel="hub"' not in rss_xml and "<channel>" in rss_xml:
        rss_xml = rss_xml.replace("<channel>", f"<channel>\n{hub_tags}", 1)
    return rss_xml


def generate_article_breadcrumb_jsonld(title, category, abs_url):
    """4. Menambahkan JSON-LD BreadcrumbList khusus di setiap halaman artikel tunggal."""
    cat_url = f"{BASE_URL}/{get_category_filename(category)}"
    schema = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": category, "item": cat_url},
            {"@type": "ListItem", "position": 3, "name": str(title)[:110], "item": abs_url},
        ],
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_faq_schema_jsonld(title, html_content):
    """5. Membuat JSON-LD FAQPage dari 2-3 kalimat kunci artikel untuk memperkaya rich result."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    paras = [p.get_text(" ", strip=True) for p in soup.find_all("p") if len(p.get_text(strip=True)) > 60]
    if len(paras) < 2:
        return ""
    faq_schema = {
        "@context": "https://schema.org",
        "@type": "FAQPage",
        "mainEntity": [
            {
                "@type": "Question",
                "name": f"What is the main update regarding {str(title)[:80]}?",
                "acceptedAnswer": {"@type": "Answer", "text": paras[0][:300]},
            },
            {
                "@type": "Question",
                "name": f"What are the key details about {str(title)[:80]}?",
                "acceptedAnswer": {"@type": "Answer", "text": paras[1][:300]},
            },
        ],
    }
    return f'<script type="application/ld+json">{json.dumps(faq_schema, ensure_ascii=False)}</script>'


def generate_eeat_trust_pages():
    """6. Membuat about.html & editorial-policy.html sebagai sinyal kepercayaan (E-E-A-T) untuk Google."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    pages = {
        "about.html": (
            "About Global News Desk",
            "Global News Desk curates and summarizes hourly English technology, hardware, EV, and business updates from reputable public sources."
        ),
        "editorial-policy.html": (
            "Editorial Policy & Corrections",
            "Every summary links back to the original publisher. Contact our editorial team for attribution updates or content corrections."
        ),
    }
    created_urls = []
    for fname, (heading, body_text) in pages.items():
        url = f"{BASE_URL}/{fname}"
        created_urls.append(url)
        doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{heading} | Interactive News Portal</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{url}">
</head>
<body style="font-family:'Segoe UI',sans-serif;max-width:780px;margin:40px auto;padding:0 20px;line-height:1.7;">
    <a href="index.html">&larr; Back to Home</a>
    <h1>{heading}</h1>
    <p>{body_text}</p>
</body>
</html>"""
        with open(os.path.join(OUTPUT_DIR, fname), "w", encoding="utf-8") as f:
            f.write(doc)
    return created_urls


def append_extra_urls_to_sitemap(extra_urls, sitemap_filename="sitemap.xml"):
    """7. Memasukkan URL topic-*.html & halaman E-E-A-T ke sitemap.xml agar tidak terlewat."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not extra_urls or not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        xml_text = f.read()
    now_iso = format_iso_local(now_local())
    added = []
    for u in extra_urls:
        if u and u not in xml_text:
            added.append(f'  <url><loc>{xml_escape(u)}</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.7</priority></url>')
    if not added:
        return 0
    xml_text = xml_text.replace("</urlset>", "\n".join(added) + "\n</urlset>", 1)
    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write(xml_text)
    return len(added)


def generate_accurate_article_lastmod(tanggal_update, tanggal_publish):
    """8. Mengambil timestamp W3C Datetime penuh asli artikel (termasuk jam & timezone) untuk <lastmod> sitemap."""
    raw = tanggal_update or tanggal_publish
    dt = parse_to_utc(raw)
    if dt is not None:
        return dt.astimezone(LOCAL_TZ).isoformat(timespec="seconds")
    return format_iso_local(now_local())


def generate_firebase_headers_config(output_path="firebase_seo_headers_snippet.json"):
    """9. Membuat snippet header cache pendek (15 menit) & X-Robots-Tag untuk Firebase Hosting agar update per jam cepat terbaca."""
    config = {
        "hosting": {
            "cleanUrls": True,
            "trailingSlash": False,
            "headers": [
                {
                    "source": "**/*.html",
                    "headers": [
                        {"key": "Cache-Control", "value": "public, max-age=900, must-revalidate"},
                        {"key": "X-Robots-Tag", "value": "index, follow, max-image-preview:large"}
                    ]
                },
                {
                    "source": "**/{sitemap*.xml,feed.xml,atom.xml,robots.txt}",
                    "headers": [{"key": "Cache-Control", "value": "public, max-age=300"}]
                }
            ]
        }
    }
    out = os.path.join(OUTPUT_DIR, output_path)
    with open(out, "w", encoding="utf-8") as f:
        json.dump(config, f, indent=2)
    return out


def ping_google_indexing_api(urls, service_account_file=None):
    """10. Mengirim URL terbaru ke Google Indexing API v3 (butuh GOOGLE_INDEXING_SA_JSON atau file service account)."""
    sa_path = service_account_file or os.environ.get("GOOGLE_INDEXING_SA_JSON", "").strip()
    if not sa_path or not os.path.exists(sa_path) or not urls:
        return 0
    try:
        from google.oauth2 import service_account
        from google.auth.transport.requests import Request as GoogleAuthRequest

        creds = service_account.Credentials.from_service_account_file(
            sa_path, scopes=["https://www.googleapis.com/auth/indexing"]
        )
        creds.refresh(GoogleAuthRequest())
        headers = {"Authorization": f"Bearer {creds.token}", "Content-Type": "application/json"}
        sent = 0
        for u in deduplicate_urls_preserve_order(list(urls))[:100]:
            r = requests.post(
                "https://indexing.googleapis.com/v3/urlNotifications:publish",
                headers=headers,
                json={"url": u, "type": "URL_UPDATED"},
                timeout=8,
            )
            if r.status_code == 200:
                sent += 1
        return sent
    except Exception:
        return 0


# --- 10 FUNGSI TAMBAHAN CORE WEB VITALS, E-E-A-T & GOOGLE SEO ---

def defer_non_critical_scripts(html_content):
    """1. Menambahkan atribut defer pada script library eksternal berat agar tidak memblokir render awal (LCP)."""
    if not html_content:
        return html_content
    return re.sub(
        r'<script\s+src="(https://cdnjs\.cloudflare\.com/[^"]+)"(\s*)></script>',
        r'<script src="\1" defer></script>',
        html_content,
    )


def add_image_dimensions_and_decoding(html_content):
    """2. Menambahkan decoding='async' pada tag <img> untuk mengurangi blocking decode & meningkatkan skor PageSpeed."""
    if not html_content:
        return html_content
    return re.sub(
        r'<img(?![^>]*\bdecoding=)([^>]*)>',
        r'<img decoding="async"\1>',
        html_content,
    )


def generate_website_searchaction_jsonld():
    """3. Membuat JSON-LD WebSite + SearchAction di halaman utama agar Google memahami struktur pencarian situs."""
    schema = {
        "@context": "https://schema.org",
        "@type": "WebSite",
        "name": "Global News Desk - Interactive News Portal",
        "url": f"{BASE_URL}/",
        "inLanguage": "en",
        "potentialAction": {
            "@type": "SearchAction",
            "target": f"{BASE_URL}/index.html?q={{search_term_string}}",
            "query-input": "required name=search_term_string",
        },
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_organization_jsonld():
    """4. Membuat JSON-LD NewsMediaOrganization + publishingPrinciples untuk memperkuat sinyal E-E-A-T Google."""
    schema = {
        "@context": "https://schema.org",
        "@type": "NewsMediaOrganization",
        "name": "Global News Desk",
        "url": f"{BASE_URL}/",
        "logo": f"{BASE_URL}/favicon.ico",
        "publishingPrinciples": f"{BASE_URL}/editorial-policy.html",
        "about": f"{BASE_URL}/about.html",
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def inject_prev_next_pagination_links(html_content, page_num, total_pages):
    """5. Menambahkan canonical, rel=prev/next, dan index, follow pada semua halaman paginasi."""
    if not html_content or "</head>" not in html_content:
        return html_content
    curr_file = "index.html" if page_num == 1 else f"page{page_num}.html"
    tags = [f'<link rel="canonical" href="{BASE_URL}/{curr_file}">']
    if page_num > 1:
        prev_file = "index.html" if page_num == 2 else f"page{page_num - 1}.html"
        tags.append(f'<link rel="prev" href="{BASE_URL}/{prev_file}">')
    tags.append('<meta name="robots" content="index, follow, max-image-preview:large, max-snippet:-1, max-video-preview:-1">')
    if page_num < total_pages:
        tags.append(f'<link rel="next" href="{BASE_URL}/page{page_num + 1}.html">')
    return html_content.replace("</head>", "    " + "\n    ".join(tags) + "\n</head>", 1)


def strip_excessive_ads_from_short_articles(html_content, word_count, min_words_for_two_ads=500):
    """6. Menghapus blok iklan kedua pada artikel di bawah 500 kata agar rasio iklan vs konten tetap sehat."""
    if not html_content or word_count >= min_words_for_two_ads:
        return html_content
    marker = "upholdbrilliancerecast.com/f9e40eb3b3cd05f1038aac7b36b33ad2/invoke.js"
    if html_content.count(marker) <= 1:
        return html_content
    parts = html_content.rsplit(ADSTERRA_CODE, 1)
    return "".join(parts) if len(parts) == 2 else html_content


def generate_entity_and_topic_meta_tags(category, tanggal_publish, tanggal_update):
    """7. Menambahkan meta OpenGraph article:section & timestamp agar parser Google Discover lebih akurat."""
    pub = escape_html_text(format_iso_local(tanggal_publish) if tanggal_publish else format_iso_local())
    mod = escape_html_text(format_iso_local(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else format_iso_local())
    cat = escape_html_text(category or "General")
    return (
        f'<meta property="article:section" content="{cat}">\n'
        f'    <meta property="article:published_time" content="{pub}">\n'
        f'    <meta property="article:modified_time" content="{mod}">'
    )


def build_contextual_internal_anchors(html_content, current_id, current_title, all_rows, related_index=None, max_links=2):
    """8. Menyisipkan tautan internal kontekstual 'Read also' di dalam isi artikel untuk memperkuat relevansi topik."""
    if not html_content or "Read also:" in html_content:
        return html_content
    if related_index is None:
        related_index = build_related_index(all_rows)
    row_titles, row_words, inverted = related_index
    cur_words = row_words.get(current_id) or set()
    overlap = Counter()
    for w in cur_words:
        for cid in inverted.get(w, ()):
            if cid != current_id:
                overlap[cid] += 1
    top_ids = [cid for cid, _ in overlap.most_common(max_links)]
    if not top_ids:
        return html_content
    links_li = "".join(
        f'<li><a href="{create_slug(row_titles[cid], cid)}" style="color:var(--primary,#2563eb);font-weight:600;text-decoration:none;">'
        f'{escape_html_text(row_titles[cid])}</a></li>'
        for cid in top_ids if cid in row_titles
    )
    box = (
        '<div style="margin:16px 0;padding:12px 16px;background:rgba(37,99,235,0.05);border-left:3px solid #2563eb;border-radius:6px;font-size:14px;">'
        f'<strong>📌 Read also:</strong><ul style="margin:6px 0 0 0;padding-left:18px;">{links_li}</ul></div>'
    )
    target = '<p style="margin-top: 25px;">'
    if target in html_content:
        return html_content.replace(target, box + "\n" + target, 1)
    return html_content + box


def validate_sitemap_urls_limit(sitemap_filename="sitemap.xml", max_urls=45000):
    """9. Memastikan jumlah URL di sitemap.xml tidak melewati batas standar Google (50.000 URL)."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()
    urls = re.findall(r"<url>.*?</url>", content, flags=re.DOTALL)
    if len(urls) <= max_urls:
        return len(urls)
    trimmed = "\n".join(urls[:max_urls])
    new_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{trimmed}\n</urlset>\n"
    )
    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write(new_xml)
    return max_urls


def generate_security_and_ads_txt_files():
    """10. Membuat .well-known/security.txt dan ads.txt standar untuk kredibilitas teknis domain."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    well_known = os.path.join(OUTPUT_DIR, ".well-known")
    os.makedirs(well_known, exist_ok=True)
    expires = (now_utc() + timedelta(days=365)).strftime("%Y-%m-%dT00:00:00Z")
    sec_txt = (
        f"Contact: mailto:admin@{urlparse(BASE_URL).netloc or 'example.com'}\n"
        f"Expires: {expires}\n"
        f"Canonical: {BASE_URL}/.well-known/security.txt\n"
    )
    with open(os.path.join(well_known, "security.txt"), "w", encoding="utf-8") as f:
        f.write(sec_txt)
    ads_path = os.path.join(OUTPUT_DIR, "ads.txt")
    if not os.path.exists(ads_path):
        with open(ads_path, "w", encoding="utf-8") as f:
            f.write("# Authorized Digital Sellers\n")
    return ads_path


# --- 10 FUNGSI TAMBAHAN: PERFORMA, SITEMAP ACCURACY & GITHUB PAGES ---

def load_existing_links_set(db_path=DB_PATH):
    """1. Memuat seluruh URL artikel yang sudah ada di SQLite ke set() sekali di awal agar cek duplikat O(1)."""
    if not os.path.exists(db_path):
        return set()
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT link FROM artikel WHERE link IS NOT NULL")
        links = {row[0] for row in cur.fetchall() if row[0]}
        conn.close()
        return links
    except Exception:
        return set()


def filter_recent_feed_entries(entries, max_entries_per_feed=15):
    """2. Membatasi jumlah item yang diproses per RSS feed agar 1 feed raksasa tidak menahan thread worker."""
    return list(entries or [])[:max(1, int(max_entries_per_feed))]


def apply_shared_page_theme_and_footer(html_content):
    """3. Menambahkan dukungan Dark Mode (localStorage) & footer navigasi E-E-A-T ke halaman kategori/arsip/topik."""
    if not html_content or "</body>" not in html_content:
        return html_content
    footer_and_theme = """
    <footer style="margin-top:32px; padding-top:16px; border-top:1px solid #cbd5e1; font-size:13px; color:#64748b; display:flex; flex-wrap:wrap; gap:14px; justify-content:space-between;">
        <span>&copy; Global News Desk</span>
        <span style="display:flex; gap:14px; flex-wrap:wrap;">
            <a href="index.html" style="color:#2563eb; text-decoration:none;">Home</a>
            <a href="about.html" style="color:#2563eb; text-decoration:none;">About</a>
            <a href="editorial-policy.html" style="color:#2563eb; text-decoration:none;">Editorial Policy</a>
            <a href="sitemap.html" style="color:#2563eb; text-decoration:none;">Sitemap</a>
            <a href="feed.xml" style="color:#2563eb; text-decoration:none;">RSS</a>
        </span>
    </footer>
    <script>
        (function() {
            const saved = localStorage.getItem('themeMode');
            if (saved === 'dark' || saved === 'oled' || (!saved && new Date().getHours() >= 18)) {
                document.body.style.background = '#0f172a';
                document.body.style.color = '#f1f5f9';
            }
        })();
    </script>
</body>"""
    return footer_and_theme.join(html_content.rsplit("</body>", 1))


def generate_default_favicon_ico():
    """4. Membuat file favicon.ico 1x1 valid jika belum ada agar JSON-LD & manifest.json tidak menghasilkan 404."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    ico_path = os.path.join(OUTPUT_DIR, "favicon.ico")
    if os.path.exists(ico_path) and os.path.getsize(ico_path) > 0:
        return ico_path
    ico_bytes = (
        b"\x00\x00\x01\x00\x01\x00\x01\x01\x00\x00\x01\x00\x20\x00"
        b"\x30\x00\x00\x00\x16\x00\x00\x00\x28\x00\x00\x00\x01\x00"
        b"\x00\x00\x02\x00\x00\x00\x01\x00\x20\x00\x00\x00\x00\x00"
        b"\x04\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00"
        b"\x00\x00\x00\x00\x00\x00\xeb\x63\x25\xff\x00\x00\x00\x00"
    )
    with open(ico_path, "wb") as f:
        f.write(ico_bytes)
    return ico_path


def generate_nojekyll_and_cache_headers():
    """5. Membuat .nojekyll (agar GitHub Pages melayani .well-known/ & build lebih cepat) dan _headers standar."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    nojekyll_path = os.path.join(OUTPUT_DIR, ".nojekyll")
    if not os.path.exists(nojekyll_path):
        with open(nojekyll_path, "w", encoding="utf-8") as f:
            f.write("")
    headers_path = os.path.join(OUTPUT_DIR, "_headers")
    headers_content = (
        "/*.html\n"
        "  Cache-Control: public, max-age=900, must-revalidate\n"
        "  X-Robots-Tag: index, follow, max-image-preview:large\n"
        "/sitemap*.xml\n"
        "  Cache-Control: public, max-age=300\n"
    )
    with open(headers_path, "w", encoding="utf-8") as f:
        f.write(headers_content)
    return nojekyll_path


def estimate_article_uniqueness_score(original_text, spun_text):
    """6. Menghitung persentase perbedaan kata antara teks sumber dan hasil parafrase (0-100%)."""
    words_a = set(re.findall(r"\b[a-z0-9]{3,}\b", str(original_text or "").lower()))
    words_b = set(re.findall(r"\b[a-z0-9]{3,}\b", str(spun_text or "").lower()))
    if not words_a or not words_b:
        return 0.0
    jaccard = len(words_a & words_b) / len(words_a | words_b)
    return round((1.0 - jaccard) * 100, 2)


def build_rss_entry_summary_fallback_guard(html_content):
    """7. Membersihkan paragraf boilerplate newsletter/cookie/iklan sisa scraping sebelum disimpan."""
    if not html_content:
        return ""
    spam_markers = (
        "subscribe to our newsletter",
        "sign up for our",
        "accept all cookies",
        "advertisement",
        "continue reading below",
        "read more:",
    )
    soup = BeautifulSoup(str(html_content), "html.parser")
    for p in soup.find_all("p"):
        txt_lower = p.get_text(" ", strip=True).lower()
        if any(m in txt_lower for m in spam_markers) and len(txt_lower) < 180:
            p.decompose()
    return str(soup)


def generate_atom_feed(rows, limit=30):
    """8. Membuat atom.xml berstandar Atom 1.0 dengan timestamp UTC akurat sebagai pelengkap feed.xml dan feed.json."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_iso = format_iso_utc_z(now_utc())
    entries = []
    for row in list(rows)[:limit]:
        aid, judul, konten, _, tgl_pub, tgl_upd, _ = row
        abs_url = xml_escape(get_article_abs_url(judul, aid))
        summary = xml_escape(BeautifulSoup(konten, "html.parser").get_text(" ", strip=True)[:280])
        upd_iso = format_iso_utc_z(tgl_upd or tgl_pub)
        entries.append(
            f"  <entry>\n"
            f"    <title>{xml_escape(judul)}</title>\n"
            f"    <link href=\"{abs_url}\"/>\n"
            f"    <id>{abs_url}</id>\n"
            f"    <updated>{upd_iso}</updated>\n"
            f"    <summary>{summary}...</summary>\n"
            f"  </entry>"
        )
    atom_xml = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom" xml:lang="en">\n'
        '  <title>Global News Desk - Atom Feed</title>\n'
        f'  <link href="{xml_escape(BASE_URL)}/atom.xml" rel="self"/>\n'
        f'  <link href="{xml_escape(BASE_URL)}/"/>\n'
        f'  <updated>{now_iso}</updated>\n'
        f'  <id>{xml_escape(BASE_URL)}/</id>\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</feed>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "atom.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(atom_xml)
    return out_path


def remove_noindex_urls_from_sitemap(sitemap_filename="sitemap.xml"):
    """9. Menghapus URL page2.html, page3.html, dst. (yang berstatus noindex) dari sitemap.xml agar bebas warning GSC."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()
    cleaned, count = re.subn(r"\s*<url><loc>[^<]*/page\d+\.html</loc>.*?</url>", "", content)
    if count > 0:
        with open(sitemap_path, "w", encoding="utf-8") as f:
            f.write(cleaned)
    return count


def sync_lastmod_dates_in_sitemap(rows, sitemap_filename="sitemap.xml"):
    """10. Mengganti <lastmod> tiap artikel & homepage di sitemap.xml dengan timestamp lengkap agar sinyal freshness akurat."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not rows or not os.path.exists(sitemap_path):
        return 0
    now_iso = format_iso_local(now_local())
    url_to_date = {
        f"{BASE_URL}/": now_iso,
        f"{BASE_URL}/index.html": now_iso,
        f"{BASE_URL}/feed.xml": now_iso,
        f"{BASE_URL}/archive.html": now_iso,
    }
    for row in rows:
        aid, judul, _, _, tgl_pub, tgl_upd, _ = row
        url_to_date[get_article_abs_url(judul, aid)] = generate_accurate_article_lastmod(tgl_upd, tgl_pub)
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()

    updated_count = 0

    def _replace_lastmod(match):
        nonlocal updated_count
        loc = match.group(1)
        real_date = url_to_date.get(loc)
        if real_date:
            updated_count += 1
            return f"<url><loc>{loc}</loc><lastmod>{real_date}</lastmod>"
        return match.group(0)

    new_content = re.sub(r"<url><loc>([^<]+)</loc><lastmod>[^<]+</lastmod>", _replace_lastmod, content)
    if updated_count > 0:
        with open(sitemap_path, "w", encoding="utf-8") as f:
            f.write(new_content)
    return updated_count


# --- 10 FUNGSI TAMBAHAN: ARTIKEL PANJANG BERKUALITAS, SOCIAL SEO & REPO HEALTH ---

def has_minimum_paragraph_structure(html_content, min_paragraphs=4):
    """1. Memastikan artikel memiliki minimal N paragraf utuh agar bukan 1 blok teks padat."""
    if not html_content:
        return False
    soup = BeautifulSoup(str(html_content), "html.parser")
    valid_paras = [p for p in soup.find_all("p") if len(p.get_text(" ", strip=True)) >= 40]
    return len(valid_paras) >= int(min_paragraphs)


def filter_non_english_gibberish(html_content, min_ascii_ratio=0.80, min_en_stopword_ratio=0.06):
    """2. Memastikan teks bersih (ASCII >= 80%) dan benar-benar berbahasa Inggris (bukan Indonesia/Spanyol/Prancis/Jerman)."""
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    if len(plain) < 50:
        return False
    ascii_chars = sum(1 for ch in plain if 32 <= ord(ch) <= 126)
    if (ascii_chars / len(plain)) < min_ascii_ratio:
        return False
    words = re.findall(r"\b[a-z]+\b", plain.lower())
    if len(words) < 30:
        return False
    en_hits = sum(1 for w in words if w in ENGLISH_DISTINCTIVE_STOPWORDS)
    return (en_hits / len(words)) >= min_en_stopword_ratio


def calculate_reading_engagement_score(word_count, paragraph_count=4, has_image=True):
    """3. Menghitung skor kelayakan konten (0-100) untuk prioritas & evaluasi kualitas artikel."""
    score = min(50, int(word_count // 15))
    score += min(30, int(paragraph_count) * 5)
    if has_image:
        score += 20
    return min(100, score)


def deduplicate_urls_preserve_order(urls):
    """4. Menghapus duplikat URL sambil mempertahankan urutan asli."""
    seen = set()
    result = []
    for u in urls or []:
        if u and u not in seen:
            seen.add(u)
            result.append(u)
    return result


def generate_social_meta_twitter_cards(html_content, safe_title, clean_desc, img_thumb):
    """5. Menambahkan meta Twitter/X Card (summary_large_image) ke halaman artikel."""
    if not html_content or 'name="twitter:card"' in html_content or "</head>" not in html_content:
        return html_content
    tags = (
        '    <meta name="twitter:card" content="summary_large_image">\n'
        f'    <meta name="twitter:title" content="{safe_title}">\n'
        f'    <meta name="twitter:description" content="{clean_desc}">\n'
        f'    <meta name="twitter:image" content="{img_thumb}">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


def inject_pre_connect_hints(html_content):
    """6. Menambahkan preconnect & dns-prefetch untuk mempercepat resolusi domain eksternal di browser."""
    if not html_content or 'rel="preconnect"' in html_content or "</head>" not in html_content:
        return html_content
    hints = (
        '    <link rel="preconnect" href="https://cdnjs.cloudflare.com" crossorigin>\n'
        '    <link rel="dns-prefetch" href="https://cdnjs.cloudflare.com">\n'
    )
    return html_content.replace("</head>", hints + "</head>", 1)


def generate_security_headers_meta(html_content):
    """7. Menambahkan meta referrer & X-Content-Type-Options untuk meningkatkan skor Best Practices Lighthouse."""
    if not html_content or 'name="referrer"' in html_content or "</head>" not in html_content:
        return html_content
    sec_meta = (
        '    <meta name="referrer" content="strict-origin-when-cross-origin">\n'
        '    <meta http-equiv="X-Content-Type-Options" content="nosniff">\n'
    )
    return html_content.replace("</head>", sec_meta + "</head>", 1)


def enforce_repo_total_size_budget(max_total_mb=450):
    """8. Membersihkan file sementara (.tmp/.bak) dan menghitung total ukuran output agar repo tetap aman di GitHub."""
    total_bytes = 0
    for root, dirs, files in os.walk(OUTPUT_DIR):
        if ".git" in dirs:
            dirs.remove(".git")
        for fname in files:
            fpath = os.path.join(root, fname)
            if fname.endswith((".tmp", ".bak", ".pyc")):
                try:
                    os.remove(fpath)
                    continue
                except Exception:
                    pass
            try:
                total_bytes += os.path.getsize(fpath)
            except Exception:
                pass
    total_mb = round(total_bytes / (1024 * 1024), 2)
    if total_mb > max_total_mb:
        print(f"⚠️ Peringatan ukuran repo: {total_mb} MB (di atas target {max_total_mb} MB).")
    return total_mb


def build_rss_health_summary_json(total_feeds, new_articles, duplicates, dead_log_path="dead_feeds.log"):
    """9. Menyimpan ringkasan kesehatan RSS ke rss_health.json untuk pemantauan rutin."""
    dead_count = 0
    if os.path.exists(dead_log_path):
        try:
            with open(dead_log_path, "r", encoding="utf-8") as f:
                dead_count = sum(1 for _ in f)
        except Exception:
            dead_count = 0
    payload = {
        "updated_at": format_iso_local(now_local()),
        "total_feeds": int(total_feeds),
        "new_articles": int(new_articles),
        "duplicates": int(duplicates),
        "recent_dead_feed_entries": dead_count,
    }
    out_path = os.path.join(OUTPUT_DIR, "rss_health.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return out_path


def purge_duplicate_articles_in_db(db_path=DB_PATH):
    """10. Menghapus duplikat judul persis (case-insensitive) yang mungkin tersimpan di SQLite."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT id, LOWER(TRIM(judul)) FROM artikel ORDER BY id DESC")
        rows = cur.fetchall()
        seen = set()
        dup_ids = []
        for aid, norm_title in rows:
            if norm_title in seen:
                dup_ids.append(aid)
            else:
                seen.add(norm_title)
        if dup_ids:
            cur.executemany("DELETE FROM artikel WHERE id = ?", [(i,) for i in dup_ids])
            conn.commit()
        conn.close()
        return len(dup_ids)
    except Exception:
        return 0



# =====================================================================
# --- 100 FUNGSI TAMBAHAN (10 KATEGORI x 10 FUNGSI) ---
# =====================================================================

# --- Kategori 1: Text Cleaning & Formatting (1-10) ---

def txt_slugify_basic(text, max_len=80):
    """1. Mengubah teks bebas menjadi slug URL-friendly (huruf kecil + tanda hubung)."""
    clean = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", clean).strip("-")[:max_len]


def txt_strip_html_tags(raw_html):
    """2. Menghapus seluruh tag HTML dan mengembalikan teks polos."""
    return BeautifulSoup(str(raw_html or ""), "html.parser").get_text(" ", strip=True)


def txt_collapse_whitespace(text):
    """3. Merapikan spasi, tab, dan baris baru ganda menjadi satu spasi."""
    return re.sub(r"\s+", " ", str(text or "")).strip()


def txt_truncate_chars(text, limit=160, suffix="..."):
    """4. Memotong teks berdasarkan batas karakter tanpa memotong kata di tengah bila memungkinkan."""
    s = txt_collapse_whitespace(text)
    if len(s) <= limit:
        return s
    cut = s[: max(1, limit - len(suffix))]
    if " " in cut:
        cut = cut.rsplit(" ", 1)[0]
    return cut.rstrip(" ,.;:") + suffix


def txt_truncate_words(text, max_words=30, suffix="..."):
    """5. Memotong teks berdasarkan jumlah kata maksimum."""
    words = txt_collapse_whitespace(text).split()
    if len(words) <= max_words:
        return " ".join(words)
    return " ".join(words[:max_words]) + suffix


def txt_capitalize_headline(title):
    """6. Mengubah judul ke Title Case sambil menjaga kata hubung pendek tetap huruf kecil."""
    small = {"a", "an", "the", "and", "or", "but", "in", "on", "at", "to", "for", "of", "with", "by"}
    words = txt_collapse_whitespace(title).split()
    out = []
    for i, w in enumerate(words):
        if i > 0 and w.lower() in small:
            out.append(w.lower())
        elif w.isupper() and len(w) <= 4:
            out.append(w)
        else:
            out.append(w.capitalize())
    return " ".join(out)


def txt_split_sentences(text):
    """7. Memecah paragraf teks menjadi daftar kalimat."""
    clean = txt_collapse_whitespace(text)
    if not clean:
        return []
    return [s.strip() for s in re.split(r"(?<=[.!?])\s+", clean) if s.strip()]


def txt_normalize_smart_quotes(text):
    """8. Mengonversi tanda kutip dan dash tipografi ke ASCII standar."""
    s = str(text or "")
    for old, new in [("\u2018", "'"), ("\u2019", "'"), ("\u201c", '"'), ("\u201d", '"'), ("\u2013", "-"), ("\u2014", "-")]:
        s = s.replace(old, new)
    return s


def txt_escape_markdown(text):
    """9. Meng-escape karakter spesial Markdown agar aman ditampilkan sebagai teks."""
    return re.sub(r"([\\`*_{}\[\]()#+\-.!])", r"\\\1", str(text or ""))


def txt_remove_non_bmp_emojis(text):
    """10. Menghapus karakter emoji di luar rentang BMP (Basic Multilingual Plane)."""
    return "".join(ch for ch in str(text or "") if ord(ch) <= 0xFFFF)


# --- Kategori 2: Reading & Content Metrics (11-20) ---

def metric_count_syllables(word):
    """11. Estimasi jumlah suku kata dari satu kata bahasa Inggris."""
    w = re.sub(r"[^a-z]", "", str(word or "").lower())
    if not w:
        return 0
    if len(w) <= 3:
        return 1
    w = re.sub(r"(?:[^laeiouy]es|ed|[^laeiouy]e)$", "", w)
    w = re.sub(r"^y", "", w)
    groups = re.findall(r"[aeiouy]{1,2}", w)
    return max(1, len(groups))


def metric_flesch_reading_ease(text):
    """12. Menghitung skor Flesch Reading Ease (makin tinggi makin mudah dibaca)."""
    plain = txt_strip_html_tags(text)
    sentences = max(1, len(txt_split_sentences(plain)))
    words = re.findall(r"[a-zA-Z]+", plain)
    if not words:
        return 0.0
    syllables = sum(metric_count_syllables(w) for w in words)
    score = 206.835 - 1.015 * (len(words) / sentences) - 84.6 * (syllables / len(words))
    return round(max(0.0, min(100.0, score)), 2)


def metric_flesch_kincaid_grade(text):
    """13. Menghitung estimasi tingkat kelas (Flesch-Kincaid Grade Level)."""
    plain = txt_strip_html_tags(text)
    sentences = max(1, len(txt_split_sentences(plain)))
    words = re.findall(r"[a-zA-Z]+", plain)
    if not words:
        return 0.0
    syllables = sum(metric_count_syllables(w) for w in words)
    grade = 0.39 * (len(words) / sentences) + 11.8 * (syllables / len(words)) - 15.59
    return round(max(0.0, grade), 2)


def metric_paragraph_stats(html_content):
    """14. Mengembalikan jumlah paragraf dan rata-rata kata per paragraf."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    paras = [p.get_text(" ", strip=True) for p in soup.find_all("p") if p.get_text(strip=True)]
    if not paras:
        return {"count": 0, "avg_words": 0.0}
    total_words = sum(len(p.split()) for p in paras)
    return {"count": len(paras), "avg_words": round(total_words / len(paras), 2)}


def metric_avg_sentence_length(text):
    """15. Menghitung rata-rata jumlah kata per kalimat."""
    plain = txt_strip_html_tags(text)
    sents = txt_split_sentences(plain)
    if not sents:
        return 0.0
    words = plain.split()
    return round(len(words) / len(sents), 2)


def metric_lexical_diversity(text):
    """16. Menghitung rasio kata unik dibanding total kata (0.0 - 1.0)."""
    words = re.findall(r"\b[a-zA-Z0-9]+\b", txt_strip_html_tags(text).lower())
    if not words:
        return 0.0
    return round(len(set(words)) / len(words), 4)


def metric_unique_word_count(text):
    """17. Menghitung jumlah kata unik di dalam teks."""
    words = re.findall(r"\b[a-zA-Z0-9]+\b", txt_strip_html_tags(text).lower())
    return len(set(words))


def metric_count_headings(html_content):
    """18. Menghitung jumlah tag heading H1-H6 pada HTML."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    return {f"h{i}": len(soup.find_all(f"h{i}")) for i in range(1, 7)}


def metric_count_links(html_content):
    """19. Menghitung total tag <a> dengan atribut href pada HTML."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    return len([a for a in soup.find_all("a", href=True)])


def metric_count_images(html_content):
    """20. Menghitung total tag <img> pada HTML."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    return len(soup.find_all("img"))


# --- Kategori 3: SEO & Meta Helpers (21-30) ---

def seo_build_meta_description(content_html, max_len=155):
    """21. Menyusun meta description bersih dan aman atribut dari isi HTML."""
    return escape_html_text(txt_truncate_chars(txt_strip_html_tags(content_html), limit=max_len, suffix="..."))


def seo_check_title_length(title, min_len=30, max_len=65):
    """22. Mengevaluasi apakah panjang judul ideal untuk tampilan SERP Google."""
    ln = len(txt_collapse_whitespace(title))
    status = "ok" if min_len <= ln <= max_len else ("short" if ln < min_len else "long")
    return {"length": ln, "status": status}


def seo_keyword_density_map(text, keywords):
    """23. Menghitung kepadatan (%) beberapa keyword sekaligus dalam bentuk dict."""
    plain = txt_strip_html_tags(text)
    return {kw: calculate_word_density(plain, kw) for kw in (keywords or []) if kw}


def seo_is_valid_canonical(url):
    """24. Memvalidasi apakah URL canonical absolut, http/https, dan tanpa fragment."""
    u = str(url or "").strip()
    if "#" in u or not is_valid_http_url(u):
        return False
    return True


def seo_build_og_tags_html(title, description, url, image_url=None, og_type="article"):
    """25. Menghasilkan blok tag OpenGraph HTML siap sisip ke <head>."""
    lines = [
        f'<meta property="og:type" content="{escape_html_text(og_type)}">',
        f'<meta property="og:title" content="{escape_html_text(title)}">',
        f'<meta property="og:description" content="{escape_html_text(description)}">',
        f'<meta property="og:url" content="{escape_html_text(url)}">',
    ]
    if image_url:
        lines.append(f'<meta property="og:image" content="{escape_html_text(image_url)}">')
    return "\n    ".join(lines)


def seo_parse_robots_directives(html_content):
    """26. Membaca seluruh directive pada meta robots halaman HTML."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    meta = soup.find("meta", attrs={"name": re.compile("^robots$", re.I)})
    if not meta or not meta.get("content"):
        return []
    return [p.strip().lower() for p in meta["content"].split(",") if p.strip()]


def seo_extract_anchor_texts(html_content):
    """27. Mengambil daftar pasangan (anchor_text, href) dari konten HTML."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    return [(a.get_text(" ", strip=True), a.get("href", "")) for a in soup.find_all("a", href=True)]


def seo_count_internal_external_links(html_content, base_domain=None):
    """28. Memisahkan hitungan link internal dan eksternal berdasarkan domain dasar."""
    host = (base_domain or urlparse(BASE_URL).netloc).lower().replace("www.", "")
    internal = 0
    external = 0
    for _, href in seo_extract_anchor_texts(html_content):
        if not href or href.startswith(("#", "mailto:", "javascript:")):
            continue
        if href.startswith("http"):
            link_host = urlparse(href).netloc.lower().replace("www.", "")
            if link_host == host or link_host.endswith("." + host):
                internal += 1
            else:
                external += 1
        else:
            internal += 1
    return {"internal": internal, "external": external}


def seo_build_article_jsonld_dict(title, url, pub_iso, mod_iso=None, image_url=None, publisher_name="Global News Desk"):
    """29. Membuat dict JSON-LD NewsArticle standar."""
    return {
        "@context": "https://schema.org",
        "@type": "NewsArticle",
        "headline": str(title or "")[:110],
        "url": url,
        "datePublished": pub_iso,
        "dateModified": mod_iso or pub_iso,
        "image": [validate_image_url(image_url)],
        "publisher": {"@type": "Organization", "name": publisher_name},
    }


def seo_build_breadcrumb_dict(items):
    """30. Membuat dict JSON-LD BreadcrumbList dari list tuple (name, url)."""
    return {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": idx, "name": name, "item": url}
            for idx, (name, url) in enumerate(items or [], 1)
        ],
    }


# --- Kategori 4: URL & Domain Utilities (31-40) ---

def url_extract_root_domain(url):
    """31. Mengambil domain tanpa awalan www. dari URL."""
    netloc = urlparse(str(url or "")).netloc.lower()
    return re.sub(r"^www\.", "", netloc)


def url_parse_query_params(url):
    """32. Mengembalikan dict parameter query dari sebuah URL."""
    from urllib.parse import parse_qs
    return {k: v[0] if len(v) == 1 else v for k, v in parse_qs(urlparse(str(url or "")).query).items()}


def url_add_or_update_param(url, key, value):
    """33. Menambah atau memperbarui satu query parameter pada URL."""
    from urllib.parse import parse_qs, urlencode
    p = urlparse(str(url or ""))
    qs = parse_qs(p.query, keep_blank_values=True)
    qs[str(key)] = [str(value)]
    return urlunparse((p.scheme, p.netloc, p.path, p.params, urlencode(qs, doseq=True), p.fragment))


def url_remove_param(url, key):
    """34. Menghapus satu query parameter spesifik dari URL."""
    from urllib.parse import parse_qs, urlencode
    p = urlparse(str(url or ""))
    qs = parse_qs(p.query, keep_blank_values=True)
    qs.pop(str(key), None)
    return urlunparse((p.scheme, p.netloc, p.path, p.params, urlencode(qs, doseq=True), p.fragment))


def url_ensure_https(url):
    """35. Mengubah skema http:// menjadi https:// jika URL valid."""
    u = str(url or "").strip()
    if u.startswith("http://"):
        return "https://" + u[len("http://"):]
    return u


def url_is_same_domain(url_a, url_b):
    """36. Mengecek apakah dua URL berada di host domain yang sama."""
    da = url_extract_root_domain(url_a)
    db = url_extract_root_domain(url_b)
    return bool(da and db and da == db)


def url_path_depth(url):
    """37. Menghitung kedalaman segmen path pada sebuah URL."""
    path = urlparse(str(url or "")).path.strip("/")
    return len([seg for seg in path.split("/") if seg]) if path else 0


def url_extract_extension(url):
    """38. Mengambil ekstensi file lowercase (tanpa titik) dari path URL."""
    path = urlparse(str(url or "")).path
    _, ext = os.path.splitext(path)
    return ext.lstrip(".").lower()


def url_fingerprint_sha1(url):
    """39. Menghasilkan hash SHA-1 singkat untuk identifikasi unik URL."""
    norm = strip_tracking_params(str(url or "")).strip().lower()
    return hashlib.sha1(norm.encode("utf-8")).hexdigest()


def url_is_absolute(url):
    """40. Memeriksa apakah string URL bersifat absolut (memiliki scheme & netloc)."""
    p = urlparse(str(url or "").strip())
    return bool(p.scheme and p.netloc)


# --- Kategori 5: RSS & Feed Helpers (41-50) ---

def rss_pick_entry_summary(entry):
    """41. Mengambil teks ringkasan terbaik dari object entry feedparser."""
    if not entry:
        return ""
    for key in ("summary", "description"):
        val = entry.get(key)
        if val:
            return txt_strip_html_tags(val)
    content = entry.get("content")
    if isinstance(content, list) and content and isinstance(content[0], dict):
        return txt_strip_html_tags(content[0].get("value", ""))
    return ""


def rss_extract_entry_author(entry, default="Editorial Staff"):
    """42. Mengambil nama penulis dari entry RSS jika tersedia."""
    if not entry:
        return default
    author = entry.get("author")
    return txt_collapse_whitespace(author) if author else default


def rss_extract_entry_tags(entry, max_tags=5):
    """43. Mengambil daftar label/tag dari entry RSS."""
    if not entry:
        return []
    tags = entry.get("tags") or []
    result = []
    for t in tags:
        term = t.get("term") if isinstance(t, dict) else str(t)
        if term:
            result.append(txt_collapse_whitespace(term))
        if len(result) >= max_tags:
            break
    return result


def rss_extract_entry_image(entry):
    """44. Mencari URL gambar thumbnail dari media_content, media_thumbnail, atau enclosures."""
    if not entry:
        return None
    for key in ("media_content", "media_thumbnail", "enclosures"):
        items = entry.get(key) or []
        for it in items:
            if isinstance(it, dict):
                u = it.get("url") or it.get("href")
                if u and is_valid_http_url(u):
                    return u
    return None


def rss_is_valid_feed_url(url):
    """45. Memvalidasi format dasar URL RSS/Atom."""
    norm = normalize_feed_url(url)
    return bool(norm and is_valid_http_url(norm))


def rss_entry_to_dict(entry):
    """46. Mengubah satu entry feedparser menjadi dict sederhana siap serialisasi JSON."""
    return {
        "title": normalize_article_title(entry.get("title", "No Title")) if entry else "",
        "link": strip_tracking_params(entry.get("link", "")) if entry else "",
        "author": rss_extract_entry_author(entry),
        "summary": rss_pick_entry_summary(entry)[:300],
        "tags": rss_extract_entry_tags(entry),
        "image": rss_extract_entry_image(entry),
    }


def rss_compute_success_ratio(new_count, dup_count, dead_count):
    """47. Menghitung rasio keberhasilan pemrosesan feed dalam persen."""
    total = max(1, int(new_count) + int(dup_count) + int(dead_count))
    return round(((int(new_count) + int(dup_count)) / total) * 100, 2)


def rss_group_feeds_by_domain(rss_urls):
    """48. Mengelompokkan daftar URL RSS berdasarkan domain root-nya."""
    grouped = defaultdict(list)
    for u in rss_urls or []:
        dom = url_extract_root_domain(u)
        if dom:
            grouped[dom].append(u)
    return dict(grouped)


def rss_filter_feeds_by_domain(rss_urls, domain_substring):
    """49. Menyaring daftar RSS yang mengandung substring domain tertentu."""
    target = str(domain_substring or "").lower().strip()
    return [u for u in (rss_urls or []) if target in url_extract_root_domain(u)]


def rss_dedupe_entries_by_link(entries):
    """50. Menghapus duplikat entry feed berdasarkan link tanpa parameter tracking."""
    seen = set()
    out = []
    for e in entries or []:
        lnk = strip_tracking_params(e.get("link", "")) if isinstance(e, dict) else ""
        if lnk and lnk not in seen:
            seen.add(lnk)
            out.append(e)
    return out


# --- Kategori 6: Database & SQLite Helpers (51-60) ---

def db_get_table_row_count(table_name="artikel", db_path=DB_PATH):
    """51. Menghitung jumlah baris pada tabel SQLite tertentu."""
    if not os.path.exists(db_path):
        return 0
    safe_tbl = re.sub(r"[^a-zA-Z0-9_]", "", str(table_name))
    conn = sqlite3.connect(db_path, timeout=30)
    try:
        cur = conn.cursor()
        cur.execute(f"SELECT COUNT(*) FROM {safe_tbl}")
        return int(cur.fetchone()[0])
    except Exception:
        return 0
    finally:
        conn.close()


def db_get_table_columns(table_name="artikel", db_path=DB_PATH):
    """52. Mengembalikan daftar nama kolom dari tabel SQLite."""
    if not os.path.exists(db_path):
        return []
    safe_tbl = re.sub(r"[^a-zA-Z0-9_]", "", str(table_name))
    conn = sqlite3.connect(db_path, timeout=30)
    try:
        cur = conn.cursor()
        cur.execute(f"PRAGMA table_info({safe_tbl})")
        return [r[1] for r in cur.fetchall()]
    finally:
        conn.close()


def db_get_file_size_kb(db_path=DB_PATH):
    """53. Mengembalikan ukuran file SQLite dalam kilobyte (KB)."""
    return round(os.path.getsize(db_path) / 1024, 2) if os.path.exists(db_path) else 0.0


def db_vacuum_safely(db_path=DB_PATH):
    """54. Menjalankan VACUUM pada database SQLite dengan penanganan error aman."""
    if not os.path.exists(db_path):
        return False
    conn = sqlite3.connect(db_path, timeout=30)
    try:
        conn.execute("VACUUM;")
        return True
    except Exception:
        return False
    finally:
        conn.close()


def db_get_all_article_ids(db_path=DB_PATH):
    """55. Mengambil list seluruh ID artikel terurut dari terbaru ke terlama."""
    if not os.path.exists(db_path):
        return []
    conn = sqlite3.connect(db_path, timeout=30)
    try:
        cur = conn.cursor()
        cur.execute("SELECT id FROM artikel ORDER BY id DESC")
        return [int(r[0]) for r in cur.fetchall()]
    finally:
        conn.close()


def db_search_articles_by_keyword(keyword, limit=50, db_path=DB_PATH):
    """56. Mencari artikel di SQLite berdasarkan substring judul."""
    if not os.path.exists(db_path) or not keyword:
        return []
    conn = sqlite3.connect(db_path, timeout=30)
    try:
        cur = conn.cursor()
        cur.execute(
            "SELECT id, judul, link, tanggal_publish FROM artikel WHERE LOWER(judul) LIKE ? ORDER BY id DESC LIMIT ?",
            (f"%{str(keyword).lower()}%", int(limit)),
        )
        return cur.fetchall()
    finally:
        conn.close()


def db_get_articles_by_date_prefix(date_prefix, db_path=DB_PATH):
    """57. Mengambil artikel berdasarkan prefiks tanggal publish (misal '2026-12-25')."""
    if not os.path.exists(db_path) or not date_prefix:
        return []
    conn = sqlite3.connect(db_path, timeout=30)
    try:
        cur = conn.cursor()
        cur.execute(
            "SELECT id, judul, tanggal_publish FROM artikel WHERE tanggal_publish LIKE ? ORDER BY id DESC",
            (f"{date_prefix}%",),
        )
        return cur.fetchall()
    finally:
        conn.close()


def db_count_articles_per_day(db_path=DB_PATH):
    """58. Menghitung distribusi jumlah artikel per tanggal (YYYY-MM-DD)."""
    if not os.path.exists(db_path):
        return {}
    conn = sqlite3.connect(db_path, timeout=30)
    try:
        cur = conn.cursor()
        cur.execute("SELECT SUBSTR(tanggal_publish, 1, 10) AS d, COUNT(*) FROM artikel GROUP BY d ORDER BY d DESC")
        return {row[0] or "unknown": int(row[1]) for row in cur.fetchall()}
    finally:
        conn.close()


def db_export_metadata_jsonl(out_path="articles_meta.jsonl", db_path=DB_PATH):
    """59. Mengekspor metadata artikel (tanpa body HTML) ke file JSON Lines."""
    if not os.path.exists(db_path):
        return 0
    conn = sqlite3.connect(db_path, timeout=30)
    written = 0
    try:
        cur = conn.cursor()
        cur.execute("SELECT id, link, judul, gambar, tanggal_publish, tanggal_update FROM artikel ORDER BY id DESC")
        with open(out_path, "w", encoding="utf-8") as f:
            for row in cur.fetchall():
                rec = {
                    "id": row[0],
                    "link": row[1],
                    "title": row[2],
                    "image": row[3],
                    "published": row[4],
                    "updated": row[5],
                }
                f.write(json.dumps(rec, ensure_ascii=False) + "\n")
                written += 1
    finally:
        conn.close()
    return written


def db_check_integrity(db_path=DB_PATH):
    """60. Menjalankan PRAGMA integrity_check untuk memastikan file SQLite tidak korup."""
    if not os.path.exists(db_path):
        return "missing"
    conn = sqlite3.connect(db_path, timeout=30)
    try:
        cur = conn.cursor()
        cur.execute("PRAGMA integrity_check;")
        row = cur.fetchone()
        return row[0] if row else "unknown"
    except Exception as exc:
        return f"error: {exc}"
    finally:
        conn.close()


# --- Kategori 7: HTML & Accessibility Helpers (61-70) ---

def html_ensure_img_alt(html_content, fallback_alt="News article image"):
    """61. Menambahkan atribut alt ke semua tag <img> yang belum memilikinya."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    for img in soup.find_all("img"):
        if not img.get("alt"):
            img["alt"] = fallback_alt
    return str(soup)


def html_ensure_external_noopener(html_content):
    """62. Memastikan seluruh link target='_blank' memiliki rel='noopener noreferrer'."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    for a in soup.find_all("a", target="_blank"):
        rel = a.get("rel") or []
        if isinstance(rel, str):
            rel = rel.split()
        for needed in ("noopener", "noreferrer"):
            if needed not in rel:
                rel.append(needed)
        a["rel"] = rel
    return str(soup)


def html_add_lazy_loading_to_imgs(html_content):
    """63. Menambahkan loading='lazy' pada setiap gambar yang belum memiliki atribut loading."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    for img in soup.find_all("img"):
        if not img.get("loading"):
            img["loading"] = "lazy"
    return str(soup)


def html_wrap_tables_responsive(html_content):
    """64. Membungkus elemen <table> dengan container overflow-x:auto agar ramah layar HP."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    for tbl in soup.find_all("table"):
        wrapper = soup.new_tag("div", style="overflow-x:auto; width:100%;")
        tbl.wrap(wrapper)
    return str(soup)


def html_extract_headings_outline(html_content):
    """65. Mengekstrak kerangka heading H1-H3 sebagai list dict (tag, text)."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    return [{"tag": h.name, "text": h.get_text(" ", strip=True)} for h in soup.find_all(["h1", "h2", "h3"])]


def html_strip_inline_styles(html_content):
    """66. Menghapus atribut style inline dari semua elemen HTML."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    for el in soup.find_all(style=True):
        del el["style"]
    return str(soup)


def html_minify_whitespace(html_content):
    """67. Memadatkan spasi berlebih di antara tag HTML untuk menghemat ukuran file."""
    return re.sub(r">\s+<", "><", str(html_content or "")).strip()


def html_has_single_h1(html_content):
    """68. Mengecek apakah dokumen HTML memiliki tepat satu tag <h1>."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    return len(soup.find_all("h1")) == 1


def html_count_aria_attributes(html_content):
    """69. Menghitung jumlah atribut aksesibilitas aria-* pada dokumen HTML."""
    return len(re.findall(r"\baria-[a-z-]+\s*=", str(html_content or ""), flags=re.I))


def html_extract_script_srcs(html_content):
    """70. Mengambil seluruh URL src dari tag <script> eksternal."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    return [s.get("src") for s in soup.find_all("script", src=True)]


# --- Kategori 8: Date & Timezone Utilities (71-80) ---

def dt_is_weekend_utc(dt_or_str):
    """71. Mengecek apakah suatu waktu jatuh pada hari Sabtu/Minggu (UTC)."""
    dt = parse_to_utc(dt_or_str)
    return bool(dt and dt.weekday() >= 5)


def dt_start_of_day_utc(dt_or_str=None):
    """72. Mengembalikan datetime awal hari (00:00:00 UTC)."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    dt = dt or now_utc()
    return dt.replace(hour=0, minute=0, second=0, microsecond=0)


def dt_end_of_day_utc(dt_or_str=None):
    """73. Mengembalikan datetime akhir hari (23:59:59 UTC)."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    dt = dt or now_utc()
    return dt.replace(hour=23, minute=59, second=59, microsecond=0)


def dt_hours_since(dt_or_str):
    """74. Menghitung selisih jam dari waktu tersebut sampai sekarang."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return None
    return round((now_utc() - dt).total_seconds() / 3600.0, 2)


def dt_days_since(dt_or_str):
    """75. Menghitung selisih hari dari waktu tersebut sampai sekarang."""
    hrs = dt_hours_since(dt_or_str)
    return round(hrs / 24.0, 2) if hrs is not None else None


def dt_format_rfc2822(dt_or_str=None):
    """76. Mengubah timestamp ke format RFC-2822 (standar RSS pubDate)."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    return format_datetime((dt or now_utc()).astimezone(LOCAL_TZ))


def dt_format_yyyy_mm_dd(dt_or_str=None):
    """77. Mengubah timestamp ke format tanggal singkat YYYY-MM-DD (timezone lokal)."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    return (dt or now_utc()).astimezone(LOCAL_TZ).strftime("%Y-%m-%d")


def dt_format_human_date(dt_or_str=None):
    """78. Mengubah timestamp ke format tanggal ramah baca (misal '25 Dec 2026')."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    return (dt or now_utc()).astimezone(LOCAL_TZ).strftime("%d %b %Y")


def dt_is_within_last_n_days(dt_or_str, days=7):
    """79. Mengecek apakah timestamp berada dalam N hari terakhir."""
    d = dt_days_since(dt_or_str)
    return d is not None and 0 <= d <= float(days)


def dt_get_iso_week_number(dt_or_str=None):
    """80. Mengembalikan nomor minggu ISO (1-53) dari tanggal yang diberikan."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    return (dt or now_utc()).astimezone(LOCAL_TZ).isocalendar()[1]


# --- Kategori 9: Analytics & Reporting Helpers (81-90) ---

def stat_top_n_words(texts, top_n=10):
    """81. Menghitung N kata terpopuler (di luar STOP_WORDS) dari kumpulan teks."""
    cnt = Counter()
    for t in texts or []:
        for w in re.findall(r"\b[a-zA-Z]{4,}\b", str(t).lower()):
            if w not in STOP_WORDS:
                cnt[w] += 1
    return cnt.most_common(top_n)


def stat_category_percentage_share(rows):
    """82. Menghitung persentase kontribusi setiap kategori artikel."""
    if not rows:
        return {}
    cnt = Counter(detect_category(r[1]) for r in rows)
    total = len(rows)
    return {k: round((v / total) * 100, 2) for k, v in cnt.items()}


def stat_source_percentage_share(rows, top_n=10):
    """83. Menghitung persentase kontribusi top N domain sumber berita."""
    if not rows:
        return {}
    cnt = Counter(extract_source_domain(r[6]) for r in rows)
    total = len(rows)
    return {k: round((v / total) * 100, 2) for k, v in cnt.most_common(top_n)}


def stat_compute_median(values):
    """84. Menghitung nilai median dari sekumpulan angka."""
    nums = sorted(float(v) for v in (values or []))
    if not nums:
        return 0.0
    mid = len(nums) // 2
    if len(nums) % 2 == 1:
        return nums[mid]
    return round((nums[mid - 1] + nums[mid]) / 2.0, 2)


def stat_compute_percentile(values, percentile=90):
    """85. Menghitung nilai persentil ke-P dari sekumpulan angka."""
    nums = sorted(float(v) for v in (values or []))
    if not nums:
        return 0.0
    k = (len(nums) - 1) * (max(0.0, min(100.0, float(percentile))) / 100.0)
    f = math.floor(k)
    c = math.ceil(k)
    if f == c:
        return nums[int(k)]
    return round(nums[f] + (nums[c] - nums[f]) * (k - f), 2)


def stat_detect_word_count_outliers(word_counts, min_words=200, max_words=5000):
    """86. Mengembalikan indeks artikel yang jumlah katanya di luar rentang wajar."""
    return [i for i, wc in enumerate(word_counts or []) if wc < min_words or wc > max_words]


def stat_summarize_publish_hours(rows):
    """87. Menghitung distribusi artikel berdasarkan jam terbit lokal (0-23)."""
    cnt = Counter()
    for r in rows or []:
        dt = parse_to_utc(r[4])
        if dt is not None:
            cnt[dt.astimezone(LOCAL_TZ).hour] += 1
    return dict(sorted(cnt.items()))


def stat_build_daily_report_dict(rows):
    """88. Menyusun ringkasan laporan portal (total, kategori, sumber teratas)."""
    return {
        "generated_at": format_iso_local(now_local()),
        "total_articles": len(rows or []),
        "categories": stat_category_percentage_share(rows or []),
        "top_sources": stat_source_percentage_share(rows or [], top_n=5),
    }


def stat_build_markdown_kv_table(data_dict, col_a="Metric", col_b="Value"):
    """89. Mengonversi dict menjadi tabel Markdown 2 kolom."""
    lines = [f"| {col_a} | {col_b} |", "| --- | --- |"]
    for k, v in (data_dict or {}).items():
        lines.append(f"| {k} | {v} |")
    return "\n".join(lines)


def stat_format_bytes_human(num_bytes):
    """90. Memformat ukuran byte ke satuan mudah dibaca (B, KB, MB, GB)."""
    size = float(max(0, num_bytes))
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if size < 1024.0 or unit == "TB":
            return f"{size:.2f} {unit}"
        size /= 1024.0
    return f"{size:.2f} TB"


# --- Kategori 10: File, Security & Build Utilities (91-100) ---

def util_safe_filename(name, max_len=100):
    """91. Membersihkan nama file dari karakter terlarang lintas OS."""
    clean = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", str(name or "file")).strip(" .")
    return (clean or "file")[:max_len]


def util_write_json_atomic(path, payload, indent=2):
    """92. Menulis file JSON secara atomik melalui file sementara (.tmp) lalu os.replace."""
    util_ensure_dir(os.path.dirname(path) or ".")
    tmp_path = f"{path}.tmp"
    with open(tmp_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=indent, ensure_ascii=False)
    os.replace(tmp_path, path)
    return path


def util_read_json_safe(path, default=None):
    """93. Membaca file JSON dan mengembalikan nilai default jika gagal atau tidak ada."""
    if not os.path.exists(path):
        return default
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def util_ensure_dir(dir_path):
    """94. Membuat direktori secara rekursif jika belum ada."""
    if dir_path:
        os.makedirs(dir_path, exist_ok=True)
    return dir_path


def util_file_sha256(path):
    """95. Menghitung checksum SHA-256 dari sebuah file di disk."""
    if not os.path.exists(path):
        return ""
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(8192), b""):
            h.update(chunk)
    return h.hexdigest()


def util_list_html_files(dir_path=OUTPUT_DIR):
    """96. Mengembalikan daftar file .html (sorted) pada suatu direktori."""
    if not os.path.isdir(dir_path):
        return []
    return sorted(f for f in os.listdir(dir_path) if f.lower().endswith(".html"))


def util_count_files_in_dir(dir_path=OUTPUT_DIR, extension=None):
    """97. Menghitung jumlah file di direktori (opsional filter ekstensi)."""
    if not os.path.isdir(dir_path):
        return 0
    ext = extension.lower().lstrip(".") if extension else None
    count = 0
    for f in os.listdir(dir_path):
        full = os.path.join(dir_path, f)
        if os.path.isfile(full):
            if ext is None or f.lower().endswith("." + ext):
                count += 1
    return count


def util_get_dir_size_mb(dir_path=OUTPUT_DIR):
    """98. Menghitung total ukuran direktori dalam MB (mengabaikan folder .git)."""
    total = 0
    for root, dirs, files in os.walk(dir_path):
        if ".git" in dirs:
            dirs.remove(".git")
        for fn in files:
            fp = os.path.join(root, fn)
            if os.path.isfile(fp):
                total += os.path.getsize(fp)
    return round(total / (1024 * 1024), 2)


def util_strip_bom(text):
    """99. Menghapus karakter UTF-8 BOM di awal string jika ada."""
    return str(text or "").lstrip("\ufeff")


def util_mask_email_addresses(text):
    """100. Menyensor alamat email di dalam teks untuk mencegah kebocoran data/spam scraper."""
    return re.sub(
        r"([a-zA-Z0-9._%+-])[a-zA-Z0-9._%+-]*(@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,})",
        r"\1***\2",
        str(text or ""),
    )



# =====================================================================
# --- 100 FUNGSI TAMBAHAN BATCH 2 (101-200) ---
# =====================================================================

# --- Kategori 11: Keyword & NLP Helpers (101-110) ---

def nlp_tokenize_alpha(text):
    """101. Memecah teks menjadi token huruf lowercase saja."""
    return re.findall(r"[a-z]+", str(text or "").lower())


def nlp_filter_stopwords(tokens, extra_stopwords=None):
    """102. Menyaring STOP_WORDS (dan stopword tambahan) dari list token."""
    sw = set(STOP_WORDS)
    if extra_stopwords:
        sw.update(w.lower() for w in extra_stopwords)
    return [t for t in (tokens or []) if t.lower() not in sw]


def nlp_generate_ngrams(tokens, n=2):
    """103. Membuat daftar n-gram berurutan dari list token."""
    toks = list(tokens or [])
    n = max(1, int(n))
    if len(toks) < n:
        return []
    return [" ".join(toks[i : i + n]) for i in range(len(toks) - n + 1)]


def nlp_top_bigrams(text, top_n=10):
    """104. Mengambil N bigram (frasa 2 kata) paling sering muncul."""
    toks = nlp_filter_stopwords(nlp_tokenize_alpha(text))
    return Counter(nlp_generate_ngrams(toks, 2)).most_common(top_n)


def nlp_top_trigrams(text, top_n=10):
    """105. Mengambil N trigram (frasa 3 kata) paling sering muncul."""
    toks = nlp_filter_stopwords(nlp_tokenize_alpha(text))
    return Counter(nlp_generate_ngrams(toks, 3)).most_common(top_n)


def nlp_jaccard_similarity(text_a, text_b):
    """106. Menghitung kemiripan Jaccard (0.0-1.0) antara dua teks."""
    a = set(nlp_filter_stopwords(nlp_tokenize_alpha(text_a)))
    b = set(nlp_filter_stopwords(nlp_tokenize_alpha(text_b)))
    if not a and not b:
        return 0.0
    return round(len(a & b) / len(a | b), 4)


def nlp_cosine_similarity(text_a, text_b):
    """107. Menghitung kemiripan Cosine (0.0-1.0) berbasis frekuensi kata."""
    ca = Counter(nlp_tokenize_alpha(text_a))
    cb = Counter(nlp_tokenize_alpha(text_b))
    common = set(ca.keys()) & set(cb.keys())
    num = sum(ca[k] * cb[k] for k in common)
    den_a = math.sqrt(sum(v * v for v in ca.values()))
    den_b = math.sqrt(sum(v * v for v in cb.values()))
    if den_a == 0 or den_b == 0:
        return 0.0
    return round(num / (den_a * den_b), 4)


def nlp_contains_any_phrase(text, phrases):
    """108. Mengecek apakah teks mengandung salah satu frasa secara case-insensitive."""
    low = str(text or "").lower()
    return any(str(p).lower() in low for p in (phrases or []) if p)


def nlp_extract_acronyms(text):
    """109. Mengambil akronim huruf besar unik (2-6 huruf) seperti AI, GPU, EV."""
    return sorted(set(re.findall(r"\b[A-Z]{2,6}\b", str(text or ""))))


def nlp_extract_numbers(text):
    """110. Mengekstrak seluruh angka (integer/desimal) dari teks."""
    return re.findall(r"\b\d+(?:\.\d+)?\b", str(text or ""))


# --- Kategori 12: Article Quality & Filtering (111-120) ---

def qa_is_all_caps_title(title):
    """111. Mendeteksi judul yang hampir seluruhnya huruf kapital."""
    letters = [c for c in str(title or "") if c.isalpha()]
    if len(letters) < 6:
        return False
    return (sum(1 for c in letters if c.isupper()) / len(letters)) > 0.85


def qa_is_clickbait_title(title):
    """112. Mengecek apakah judul mengandung pola frasa clickbait umum."""
    markers = ("you won't believe", "shocking truth", "what happens next", "jaw-dropping", "doctors hate")
    low = str(title or "").lower()
    return any(m in low for m in markers)


def qa_meets_min_words(html_content, min_words=300):
    """113. Memastikan teks polos HTML memenuhi batas minimal kata."""
    return len(txt_strip_html_tags(html_content).split()) >= int(min_words)


def qa_link_density_ratio(html_content):
    """114. Menghitung rasio jumlah kata di dalam tag <a> dibanding total kata."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    total_words = len(soup.get_text(" ", strip=True).split())
    if total_words == 0:
        return 0.0
    link_words = sum(len(a.get_text(" ", strip=True).split()) for a in soup.find_all("a"))
    return round(link_words / total_words, 4)


def qa_count_exclamations(text):
    """115. Menghitung jumlah tanda seru pada judul atau artikel."""
    return str(text or "").count("!")


def qa_has_duplicate_paragraphs(html_content):
    """116. Mendeteksi apakah terdapat paragraf yang terduplikasi persis."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    seen = set()
    for p in soup.find_all("p"):
        t = txt_collapse_whitespace(p.get_text()).lower()
        if len(t) < 40:
            continue
        if t in seen:
            return True
        seen.add(t)
    return False


def qa_has_non_placeholder_image(img_url):
    """117. Memastikan URL gambar bukan placeholder default."""
    u = validate_image_url(img_url)
    return bool(u and u != DEFAULT_PLACEHOLDER_IMG)


def qa_text_to_html_ratio(html_content):
    """118. Menghitung rasio panjang teks polos terhadap panjang total HTML."""
    raw = str(html_content or "")
    if not raw:
        return 0.0
    plain = txt_strip_html_tags(raw)
    return round(len(plain) / len(raw), 4)


def qa_ends_with_boilerplate(text):
    """119. Mengecek apakah akhir teks mengandung penutup boilerplate umum."""
    low = str(text or "").strip().lower()[-160:]
    markers = ("all rights reserved", "read more on", "subscribe now", "follow us on")
    return any(m in low for m in markers)


def qa_score_title_clarity(title):
    """120. Memberi skor kejelasan judul (0-100) berdasarkan panjang & gaya penulisan."""
    clean = txt_collapse_whitespace(title)
    if not clean:
        return 0
    score = 100
    ln = len(clean)
    if ln < 25:
        score -= 25
    elif ln > 90:
        score -= 20
    if qa_is_all_caps_title(clean):
        score -= 30
    if qa_is_clickbait_title(clean):
        score -= 25
    if qa_count_exclamations(clean) > 2:
        score -= 10
    return max(0, score)


# --- Kategori 13: Structured Data & Schema Builders (121-130) ---

def schema_itemlist_dict(items):
    """121. Membuat dict JSON-LD ItemList dari list tuple (name, url)."""
    return {
        "@context": "https://schema.org",
        "@type": "ItemList",
        "itemListElement": [
            {"@type": "ListItem", "position": idx, "name": name, "url": url}
            for idx, (name, url) in enumerate(items or [], 1)
        ],
    }


def schema_faq_item_dict(question, answer):
    """122. Membuat satu objek Question/Answer untuk JSON-LD FAQPage."""
    return {
        "@type": "Question",
        "name": str(question or ""),
        "acceptedAnswer": {"@type": "Answer", "text": str(answer or "")},
    }


def schema_howto_step_dict(position, name, text):
    """123. Membuat satu objek HowToStep untuk JSON-LD HowTo."""
    return {
        "@type": "HowToStep",
        "position": int(position),
        "name": str(name or ""),
        "text": str(text or ""),
    }


def schema_person_dict(name, url=None):
    """124. Membuat objek Person JSON-LD."""
    data = {"@type": "Person", "name": str(name or "Editor")}
    if url:
        data["url"] = url
    return data


def schema_image_object_dict(url, width=None, height=None):
    """125. Membuat objek ImageObject JSON-LD."""
    data = {"@type": "ImageObject", "url": validate_image_url(url)}
    if width:
        data["width"] = int(width)
    if height:
        data["height"] = int(height)
    return data


def schema_webpage_dict(name, url, description=""):
    """126. Membuat dict JSON-LD WebPage standar."""
    return {
        "@context": "https://schema.org",
        "@type": "WebPage",
        "name": str(name or ""),
        "url": url,
        "description": str(description or ""),
    }


def schema_collection_page_dict(name, url, description=""):
    """127. Membuat dict JSON-LD CollectionPage untuk halaman arsip/kategori."""
    return {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": str(name or ""),
        "url": url,
        "description": str(description or ""),
    }


def schema_speakable_dict(css_selectors=None):
    """128. Membuat objek SpeakableSpecification untuk fitur baca berita suara."""
    return {
        "@type": "SpeakableSpecification",
        "cssSelector": list(css_selectors or ["h1", ".tldr-box"]),
    }


def schema_video_object_dict(name, description, thumbnail_url, upload_date):
    """129. Membuat dict JSON-LD VideoObject dasar."""
    return {
        "@context": "https://schema.org",
        "@type": "VideoObject",
        "name": str(name or ""),
        "description": str(description or ""),
        "thumbnailUrl": [validate_image_url(thumbnail_url)],
        "uploadDate": str(upload_date or format_iso_local()),
    }


def schema_wrap_script_tag(schema_dict):
    """130. Membungkus dict schema menjadi tag <script type='application/ld+json'>."""
    return f'<script type="application/ld+json">{json.dumps(schema_dict, ensure_ascii=False)}</script>'


# --- Kategori 14: Pagination & Navigation Helpers (131-140) ---

def nav_calc_total_pages(total_items, per_page=ITEMS_PER_PAGE):
    """131. Menghitung jumlah halaman dari total item dan ukuran per halaman."""
    pp = max(1, int(per_page))
    return max(1, math.ceil(max(0, int(total_items)) / pp))


def nav_get_slice_bounds(page_num, per_page=ITEMS_PER_PAGE):
    """132. Mengembalikan tuple (start_idx, end_idx) untuk halaman tertentu (1-indexed)."""
    p = max(1, int(page_num))
    pp = max(1, int(per_page))
    start = (p - 1) * pp
    return start, start + pp


def nav_page_filename(page_num):
    """133. Mengembalikan nama file HTML untuk nomor halaman tertentu."""
    return "index.html" if int(page_num) <= 1 else f"page{int(page_num)}.html"


def nav_prev_filename(page_num):
    """134. Mengembalikan nama file halaman sebelumnya atau None jika halaman 1."""
    p = int(page_num)
    if p <= 1:
        return None
    return nav_page_filename(p - 1)


def nav_next_filename(page_num, total_pages):
    """135. Mengembalikan nama file halaman berikutnya atau None jika halaman terakhir."""
    p = int(page_num)
    if p >= int(total_pages):
        return None
    return nav_page_filename(p + 1)


def nav_window_page_numbers(current_page, total_pages, radius=2):
    """136. Menghasilkan jendela nomor halaman di sekitar halaman aktif."""
    start = max(1, int(current_page) - int(radius))
    end = min(int(total_pages), int(current_page) + int(radius))
    return list(range(start, end + 1))


def nav_build_pagination_html(current_page, total_pages):
    """137. Menghasilkan HTML link paginasi sederhana."""
    links = []
    for p in range(1, int(total_pages) + 1):
        cls = ' class="active"' if p == int(current_page) else ""
        links.append(f'<a href="{nav_page_filename(p)}"{cls}>Page {p}</a>')
    return " ".join(links)


def nav_build_breadcrumb_html(items):
    """138. Membangun HTML navigasi breadcrumb dari list tuple (label, href)."""
    parts = []
    total = len(items or [])
    for idx, (label, href) in enumerate(items or [], 1):
        if idx == total or not href:
            parts.append(f"<span>{escape_html_text(label)}</span>")
        else:
            parts.append(f'<a href="{escape_html_text(href)}">{escape_html_text(label)}</a>')
    return " &rsaquo; ".join(parts)


def nav_build_jump_anchors(headings):
    """139. Membuat daftar link anchor daftar isi dari list tuple (id, label)."""
    return "".join(
        f'<li><a href="#{escape_html_text(hid)}">{escape_html_text(label)}</a></li>'
        for hid, label in (headings or [])
    )


def nav_is_valid_page_num(page_num, total_pages):
    """140. Memastikan nomor halaman berada dalam rentang valid."""
    return 1 <= int(page_num) <= max(1, int(total_pages))


# --- Kategori 15: Social & Sharing Utilities (141-150) ---

def soc_whatsapp_share_url(title, url):
    """141. Membuat URL berbagi ke WhatsApp."""
    from urllib.parse import quote
    return f"https://api.whatsapp.com/send?text={quote(str(title) + ' ' + str(url))}"


def soc_twitter_share_url(title, url):
    """142. Membuat URL berbagi ke X/Twitter."""
    from urllib.parse import quote
    return f"https://twitter.com/intent/tweet?text={quote(str(title))}&url={quote(str(url))}"


def soc_facebook_share_url(url):
    """143. Membuat URL berbagi ke Facebook."""
    from urllib.parse import quote
    return f"https://www.facebook.com/sharer/sharer.php?u={quote(str(url))}"


def soc_telegram_share_url(title, url):
    """144. Membuat URL berbagi ke Telegram."""
    from urllib.parse import quote
    return f"https://t.me/share/url?url={quote(str(url))}&text={quote(str(title))}"


def soc_linkedin_share_url(url):
    """145. Membuat URL berbagi ke LinkedIn."""
    from urllib.parse import quote
    return f"https://www.linkedin.com/sharing/share-offsite/?url={quote(str(url))}"


def soc_reddit_share_url(title, url):
    """146. Membuat URL berbagi ke Reddit."""
    from urllib.parse import quote
    return f"https://www.reddit.com/submit?url={quote(str(url))}&title={quote(str(title))}"


def soc_email_share_url(title, url):
    """147. Membuat URL mailto untuk berbagi artikel lewat email."""
    from urllib.parse import quote
    return f"mailto:?subject={quote(str(title))}&body={quote(str(url))}"


def soc_format_hashtag(word):
    """148. Mengubah satu frasa menjadi format hashtag alfanumerik."""
    clean = re.sub(r"[^a-zA-Z0-9]", "", str(word or ""))
    return f"#{clean}" if clean else ""


def soc_extract_hashtags(text):
    """149. Mengekstrak seluruh hashtag dari teks."""
    return re.findall(r"#[a-zA-Z0-9_]+", str(text or ""))


def soc_build_social_meta_block(title, desc, url, image_url):
    """150. Membangun blok gabungan OpenGraph + Twitter meta tags."""
    og = seo_build_og_tags_html(title, desc, url, image_url=image_url)
    tw = (
        '<meta name="twitter:card" content="summary_large_image">\n    '
        f'<meta name="twitter:title" content="{escape_html_text(title)}">\n    '
        f'<meta name="twitter:description" content="{escape_html_text(desc)}">\n    '
        f'<meta name="twitter:image" content="{escape_html_text(validate_image_url(image_url))}">'
    )
    return og + "\n    " + tw


# --- Kategori 16: Cache, Manifest & Config Helpers (151-160) ---

def cfg_get_env_int(name, default=0):
    """151. Membaca environment variable sebagai integer secara aman."""
    try:
        return int(os.environ.get(name, str(default)).strip())
    except Exception:
        return int(default)


def cfg_get_env_float(name, default=0.0):
    """152. Membaca environment variable sebagai float secara aman."""
    try:
        return float(os.environ.get(name, str(default)).strip())
    except Exception:
        return float(default)


def cfg_get_env_bool(name, default=False):
    """153. Membaca environment variable sebagai boolean."""
    raw = os.environ.get(name)
    if raw is None:
        return bool(default)
    return raw.strip().lower() in ("1", "true", "yes", "on")


def cfg_get_env_list(name, sep=","):
    """154. Memecah environment variable menjadi list string bersih."""
    raw = os.environ.get(name, "")
    return [x.strip() for x in raw.split(sep) if x.strip()]


def cfg_build_cache_control(max_age=900, must_revalidate=True):
    """155. Menyusun nilai header Cache-Control."""
    base = f"public, max-age={max(0, int(max_age))}"
    return base + (", must-revalidate" if must_revalidate else "")


def cfg_build_robots_txt(base_url=None, sitemaps=None):
    """156. Menyusun isi file robots.txt lengkap."""
    root = (base_url or BASE_URL).rstrip("/")
    sms = list(sitemaps or ["sitemapindex.xml", "sitemap.xml", "news-sitemap.xml", "image-sitemap.xml", "feed.xml"])
    lines = ["User-agent: *", "Allow: /"]
    for sm in sms:
        lines.append(f"Sitemap: {root}/{sm.lstrip('/')}")
    return "\n".join(lines) + "\n"


def cfg_build_ads_txt_line(domain, pub_id, relation="DIRECT", tag_id=""):
    """157. Membentuk satu baris standar ads.txt."""
    parts = [str(domain).strip(), str(pub_id).strip(), str(relation).strip().upper()]
    if tag_id:
        parts.append(str(tag_id).strip())
    return ", ".join(parts)


def cfg_build_manifest_dict(name, short_name, start_url="index.html", theme_color="#2563eb"):
    """158. Membuat dict manifest.json PWA standar."""
    return {
        "name": name,
        "short_name": short_name,
        "start_url": start_url,
        "display": "standalone",
        "background_color": "#0f172a",
        "theme_color": theme_color,
    }


def cfg_runtime_summary_dict():
    """159. Mengembalikan ringkasan konfigurasi runtime aktif."""
    return {
        "base_url": BASE_URL,
        "items_per_page": ITEMS_PER_PAGE,
        "max_article_age_hours": MAX_ARTICLE_AGE_HOURS,
        "only_today": ONLY_TODAY,
        "db_retention_hours": DB_RETENTION_HOURS,
        "news_sitemap_hours": NEWS_SITEMAP_HOURS,
    }


def cfg_format_kv_env(key, value):
    """160. Memformat pasangan key=value untuk file .env."""
    return f"{key}={value}"


# --- Kategori 17: XML & Sitemap Builders (161-170) ---

def xml_wrap_cdata(text):
    """161. Membungkus teks dalam blok CDATA yang aman."""
    safe = str(text or "").replace("]]>", "]]]]><![CDATA[>")
    return f"<![CDATA[{safe}]]>"


def xml_build_url_entry(loc, lastmod=None, changefreq=None, priority=None):
    """162. Membangun satu elemen <url> sitemap XML."""
    parts = [f"<loc>{xml_escape(str(loc))}</loc>"]
    if lastmod:
        parts.append(f"<lastmod>{xml_escape(str(lastmod))}</lastmod>")
    if changefreq:
        parts.append(f"<changefreq>{xml_escape(str(changefreq))}</changefreq>")
    if priority is not None:
        parts.append(f"<priority>{priority}</priority>")
    return "  <url>" + "".join(parts) + "</url>"


def xml_build_urlset(entries):
    """163. Membungkus list elemen <url> menjadi dokumen urlset XML lengkap."""
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(entries or [])
        + ("\n" if entries else "")
        + "</urlset>\n"
    )


def xml_build_sitemapindex(sitemap_urls, lastmod=None):
    """164. Membangun dokumen sitemapindex XML dari daftar URL sitemap."""
    lm = lastmod or format_iso_local()
    items = [
        f"  <sitemap><loc>{xml_escape(str(u))}</loc><lastmod>{xml_escape(lm)}</lastmod></sitemap>"
        for u in (sitemap_urls or [])
    ]
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<sitemapindex xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(items)
        + ("\n" if items else "")
        + "</sitemapindex>\n"
    )


def xml_build_rss_item(title, link, description, pub_date_rfc):
    """165. Membangun satu elemen <item> RSS 2.0."""
    return (
        "  <item>\n"
        f"    <title>{xml_escape(str(title))}</title>\n"
        f"    <link>{xml_escape(str(link))}</link>\n"
        f"    <guid>{xml_escape(str(link))}</guid>\n"
        f"    <pubDate>{xml_escape(str(pub_date_rfc))}</pubDate>\n"
        f"    <description>{xml_escape(str(description))}</description>\n"
        "  </item>"
    )


def xml_build_atom_entry(title, url, updated_iso, summary=""):
    """166. Membangun satu elemen <entry> Atom 1.0."""
    return (
        "  <entry>\n"
        f"    <title>{xml_escape(str(title))}</title>\n"
        f'    <link href="{xml_escape(str(url))}"/>\n'
        f"    <id>{xml_escape(str(url))}</id>\n"
        f"    <updated>{xml_escape(str(updated_iso))}</updated>\n"
        f"    <summary>{xml_escape(str(summary))}</summary>\n"
        "  </entry>"
    )


def xml_is_well_formed(xml_string):
    """167. Mengecek apakah string XML valid secara struktur."""
    import xml.etree.ElementTree as ET
    try:
        ET.fromstring(str(xml_string or ""))
        return True
    except Exception:
        return False


def xml_count_tag(xml_string, tag_name):
    """168. Menghitung jumlah kemunculan tag XML tertentu."""
    return len(re.findall(rf"<{re.escape(str(tag_name))}(\s|>)", str(xml_string or "")))


def xml_extract_locs(xml_string):
    """169. Mengekstrak seluruh nilai di dalam tag <loc>...</loc>."""
    return re.findall(r"<loc>(.*?)</loc>", str(xml_string or ""))


def xml_has_declaration(xml_string):
    """170. Mengecek apakah dokumen diawali deklarasi XML standar."""
    return str(xml_string or "").lstrip().startswith("<?xml")


# --- Kategori 18: Performance & Diagnostics (171-180) ---

def perf_measure_ms(func, *args, **kwargs):
    """171. Menjalankan fungsi dan mengembalikan (hasil, durasi_ms)."""
    t0 = time.perf_counter()
    res = func(*args, **kwargs)
    return res, round((time.perf_counter() - t0) * 1000, 2)


def perf_chunk_list(items, size=50):
    """172. Memecah list menjadi potongan-potongan berukuran `size`."""
    seq = list(items or [])
    step = max(1, int(size))
    return [seq[i : i + step] for i in range(0, len(seq), step)]


def perf_flatten_list(nested):
    """173. Meratakan list 2 dimensi menjadi 1 dimensi."""
    out = []
    for sub in nested or []:
        if isinstance(sub, (list, tuple)):
            out.extend(sub)
        else:
            out.append(sub)
    return out


def perf_safe_divide(numerator, denominator, default=0.0):
    """174. Pembagian aman dari ZeroDivisionError."""
    try:
        d = float(denominator)
        return default if d == 0 else float(numerator) / d
    except Exception:
        return default


def perf_clamp(value, low, high):
    """175. Membatasi nilai angka di antara low dan high."""
    return max(low, min(high, value))


def perf_moving_average(values, window=3):
    """176. Menghitung rata-rata bergerak sederhana dari list angka."""
    nums = [float(v) for v in (values or [])]
    w = max(1, int(window))
    if len(nums) < w:
        return []
    return [round(sum(nums[i : i + w]) / w, 2) for i in range(len(nums) - w + 1)]


def perf_rate_per_minute(count, elapsed_seconds):
    """177. Menghitung laju proses per menit."""
    mins = perf_safe_divide(elapsed_seconds, 60.0, 0.0)
    return round(perf_safe_divide(count, mins, 0.0), 2)


def perf_estimate_eta_seconds(done, total, elapsed_seconds):
    """178. Mengestimasi sisa waktu (detik) berdasarkan progres saat ini."""
    if done <= 0 or total <= done:
        return 0
    rate = float(done) / max(0.001, float(elapsed_seconds))
    return int(round((total - done) / rate))


def perf_format_duration_hms(seconds):
    """179. Memformat durasi detik menjadi HH:MM:SS."""
    sec = max(0, int(seconds))
    h, rem = divmod(sec, 3600)
    m, s = divmod(rem, 60)
    return f"{h:02d}:{m:02d}:{s:02d}"


def perf_percent(part, whole, decimals=2):
    """180. Menghitung persentase part / whole dengan pembulatan."""
    return round(perf_safe_divide(part, whole, 0.0) * 100.0, int(decimals))


# --- Kategori 19: Security & Validation Helpers (181-190) ---

def sec_is_safe_http_scheme(url):
    """181. Mengecek apakah URL hanya memakai skema http atau https."""
    return urlparse(str(url or "").strip()).scheme.lower() in ("http", "https")


def sec_strip_javascript_uris(html_content):
    """182. Menghapus atribut href/src yang mengandung skema javascript:."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    for tag in soup.find_all(True):
        for attr in ("href", "src"):
            val = tag.get(attr)
            if val and str(val).strip().lower().startswith("javascript:"):
                del tag[attr]
    return str(soup)


def sec_strip_data_uris(html_content):
    """183. Menghapus atribut src yang mengandung skema data:."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    for tag in soup.find_all(src=True):
        if str(tag["src"]).strip().lower().startswith("data:"):
            del tag["src"]
    return str(soup)


def sec_is_valid_hex_color(color):
    """184. Memvalidasi format kode warna hex (#RGB atau #RRGGBB)."""
    return bool(re.match(r"^#(?:[0-9a-fA-F]{3}|[0-9a-fA-F]{6})$", str(color or "").strip()))


def sec_sanitize_css_color(color, fallback="#2563eb"):
    """185. Mengembalikan warna hex valid atau fallback jika input tidak valid."""
    c = str(color or "").strip()
    return c if sec_is_valid_hex_color(c) else fallback


def sec_is_valid_domain(domain):
    """186. Memvalidasi format dasar nama domain."""
    d = str(domain or "").strip().lower()
    return bool(re.match(r"^(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z]{2,}$", d))


def sec_is_valid_email(email):
    """187. Memvalidasi format dasar alamat email."""
    return bool(re.match(r"^[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}$", str(email or "").strip()))


def sec_escape_csv_cell(value):
    """188. Mencegah formula injection pada sel CSV (Excel/Sheets)."""
    s = str(value or "")
    if s and s[0] in ("=", "+", "-", "@"):
        return "'" + s
    return s


def sec_redact_query_secrets(url):
    """189. Menyensor parameter sensitif (token/key/secret/password) pada URL log."""
    return re.sub(
        r"([?&](?:api_?key|token|secret|password|auth)=)[^&]*",
        r"\1***",
        str(url or ""),
        flags=re.IGNORECASE,
    )


def sec_constant_time_equals(val_a, val_b):
    """190. Perbandingan string waktu konstan (menggunakan hmac.compare_digest)."""
    import hmac
    return hmac.compare_digest(str(val_a or ""), str(val_b or ""))


# --- Kategori 20: Batch, Checkpoint & File Sync (191-200) ---

def sync_load_lines(path, skip_comments=True):
    """191. Membaca file teks per baris menjadi list string bersih."""
    if not os.path.exists(path):
        return []
    lines = []
    with open(path, "r", encoding="utf-8-sig") as f:
        for line in f:
            s = line.strip()
            if not s or (skip_comments and s.startswith("#")):
                continue
            lines.append(s)
    return lines


def sync_save_lines(path, lines):
    """192. Menyimpan list string ke file teks satu baris per elemen."""
    util_ensure_dir(os.path.dirname(path) or ".")
    clean = [str(x).rstrip("\r\n") for x in (lines or [])]
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(clean) + ("\n" if clean else ""))
    return len(clean)


def sync_dedupe_lines_preserve_order(lines):
    """193. Menghapus baris duplikat sambil menjaga urutan asli."""
    seen = set()
    out = []
    for item in lines or []:
        if item not in seen:
            seen.add(item)
            out.append(item)
    return out


def sync_append_line_safe(path, line):
    """194. Menambahkan satu baris ke akhir file teks secara aman."""
    util_ensure_dir(os.path.dirname(path) or ".")
    with open(path, "a", encoding="utf-8") as f:
        f.write(str(line).rstrip("\r\n") + "\n")
    return path


def sync_tail_file_lines(path, n=50):
    """195. Mengambil N baris terakhir dari sebuah file teks."""
    if not os.path.exists(path):
        return []
    with open(path, "r", encoding="utf-8", errors="ignore") as f:
        lines = f.readlines()
    return [ln.rstrip("\r\n") for ln in lines[-max(1, int(n)):]]


def sync_rotate_log_file(path, max_lines=1000):
    """196. Memangkas file log agar tidak melebihi batas baris maksimum."""
    if not os.path.exists(path):
        return 0
    lines = sync_tail_file_lines(path, n=max_lines)
    sync_save_lines(path, lines)
    return len(lines)


def sync_get_file_age_hours(path):
    """197. Mengembalikan umur modifikasi terakhir file dalam satuan jam."""
    if not os.path.exists(path):
        return None
    age_sec = time.time() - os.path.getmtime(path)
    return round(max(0.0, age_sec) / 3600.0, 2)


def sync_is_file_stale(path, max_age_hours=24):
    """198. Mengecek apakah file belum diperbarui lebih dari max_age_hours jam."""
    age = sync_get_file_age_hours(path)
    return age is None or age > float(max_age_hours)


def sync_copy_file_backup(src_path, suffix=".bak"):
    """199. Membuat salinan cadangan file dengan ekstensi suffix."""
    if not os.path.exists(src_path):
        return None
    dst_path = src_path + suffix
    shutil.copy2(src_path, dst_path)
    return dst_path


def sync_remove_files_by_suffix(dir_path=".", suffix=".bak"):
    """200. Menghapus semua file di direktori dengan akhiran suffix tertentu."""
    if not os.path.isdir(dir_path):
        return 0
    removed = 0
    for fn in os.listdir(dir_path):
        if fn.endswith(suffix):
            fp = os.path.join(dir_path, fn)
            if os.path.isfile(fp):
                try:
                    os.remove(fp)
                    removed += 1
                except Exception:
                    pass
    return removed


def export_blogspot_xml(rows, output_file=BLOGSPOT_OUTPUT_FILE, max_posts=BLOGSPOT_MAX_POSTS, chunk_size=BLOGSPOT_CHUNK_SIZE):
    """Export artikel ke format Blogger/Blogspot Atom XML (Settings -> Manage blog -> Import content)."""
    if not rows:
        print("[BLOGSPOT] Tidak ada artikel untuk di-export.")
        return []

    os.makedirs(OUTPUT_DIR, exist_ok=True)
    selected = list(rows)[:max(1, int(max_posts))]
    chunk_sz = max(1, int(chunk_size))
    chunks = [selected[i : i + chunk_sz] for i in range(0, len(selected), chunk_sz)]
    now_iso = format_iso_utc_z(now_utc())
    base_name, ext = os.path.splitext(output_file)
    if not ext:
        ext = ".xml"

    written_files = []
    for part_idx, chunk in enumerate(chunks, 1):
        fname = output_file if len(chunks) == 1 else f"{base_name}_part{part_idx}{ext}"
        out_path = os.path.join(OUTPUT_DIR, fname)

        entries_xml = []
        for row in chunk:
            artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = row
            pub_iso = format_iso_utc_z(tanggal_publish) if tanggal_publish else now_iso
            upd_iso = format_iso_utc_z(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else pub_iso
            category = detect_category(judul)
            source_name = extract_source_domain(link)

            safe_title = xml_escape(str(judul or "Untitled Article").strip())
            safe_cat = xml_escape(category)
            safe_src = xml_escape(source_name)
            safe_author = xml_escape(BLOGSPOT_AUTHOR)
            safe_content = xml_escape(str(konten or ""))

            entries_xml.append(
                f"  <entry>\n"
                f"    <id>tag:blogger.com,1999:blog-1.post-{artikel_id}</id>\n"
                f"    <published>{pub_iso}</published>\n"
                f"    <updated>{upd_iso}</updated>\n"
                f"    <category scheme=\"http://schemas.google.com/g/2005#kind\" term=\"http://schemas.google.com/blogger/2008/kind#post\"/>\n"
                f"    <category scheme=\"http://www.blogger.com/atom/ns#\" term=\"{safe_cat}\"/>\n"
                f"    <category scheme=\"http://www.blogger.com/atom/ns#\" term=\"{safe_src}\"/>\n"
                f"    <title type=\"text\">{safe_title}</title>\n"
                f"    <content type=\"html\">{safe_content}</content>\n"
                f"    <author><name>{safe_author}</name></author>\n"
                f"  </entry>"
            )

        xml_doc = (
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
            "<feed xmlns=\"http://www.w3.org/2005/Atom\"\n"
            "      xmlns:openSearch=\"http://a9.com/-/spec/opensearchrss/1.0/\"\n"
            "      xmlns:blogger=\"http://schemas.google.com/blogger/2008\"\n"
            "      xmlns:gd=\"http://schemas.google.com/g/2005\"\n"
            "      xmlns:thr=\"http://purl.org/syndication/thread/1.0\">\n"
            f"  <id>tag:blogger.com,1999:blog-1</id>\n"
            f"  <updated>{now_iso}</updated>\n"
            f"  <title type=\"text\">{xml_escape(BLOGSPOT_BLOG_TITLE)}</title>\n"
            f"  <author><name>{xml_escape(BLOGSPOT_AUTHOR)}</name></author>\n"
            "  <generator version=\"7.00\" uri=\"https://www.blogger.com\">Blogger</generator>\n"
            + "\n".join(entries_xml)
            + "\n</feed>\n"
        )
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(xml_doc)
        written_files.append(out_path)

    print(f"✅ Export Blogspot XML selesai: {len(selected)} artikel dalam {len(written_files)} file ({', '.join(written_files)})")
    return written_files


def scrape_massive_rss(batch_size=DEFAULT_BATCH_SIZE):
    if not os.path.exists(RSS_FILE):
        print(f"[ERROR] File {RSS_FILE} tidak ditemukan!")
        return

    init_db()
    loaded = load_keywords(KEYWORDS_FILE)
    if isinstance(loaded, tuple) and len(loaded) == 2 and isinstance(loaded[1], int):
        (_, kw_bundle), total_kw = loaded
    else:
        kw_bundle, total_kw = None, 0

    if os.path.exists(KEYWORDS_FILE):
        print(f"[*] Keyword Filter Aktif   : {total_kw} keyword unik dari {KEYWORDS_FILE}")
    else:
        print(f"[*] Keyword Filter         : Nonaktif ({KEYWORDS_FILE} tidak ada, memproses semua artikel)")

    all_rss_urls = []
    seen_rss = set()
    with open(RSS_FILE, "r", encoding="utf-8") as f:
        for line in f:
            raw_u = line.strip()
            if not raw_u or raw_u.startswith("#"):
                continue
            norm_u = normalize_feed_url(raw_u)
            if norm_u and norm_u not in seen_rss:
                seen_rss.add(norm_u)
                all_rss_urls.append(norm_u)

    total_clean_rss = len(all_rss_urls)
    reset_checkpoint_if_completed(total_clean_rss)
    batch_urls, start_idx, end_idx = get_rss_batch(all_rss_urls, batch_size=batch_size)

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT judul, konten FROM artikel ORDER BY id DESC LIMIT 1000")
    recent_rows = cur.fetchall()
    shared_titles = [r[0] for r in recent_rows]
    shared_hashes = {compute_content_hash(r[1]) for r in recent_rows if r[1]}
    conn.close()
    shared_links = load_existing_links_set(DB_PATH)

    print(f"[*] Target Domain Otomatis : {BASE_URL}")
    age_label = f"Maks {MAX_ARTICLE_AGE_HOURS} jam" if MAX_ARTICLE_AGE_HOURS > 0 else "Tanpa batas jam (semua)"
    print(f"[*] Filter Usia Artikel    : {age_label} | Hanya Hari Ini: {ONLY_TODAY} (UTC{LOCAL_TZ_OFFSET_HOURS:+d}) | Bahasa: English Only")
    print(f"[*] Total RSS Dibaca       : {total_clean_rss}")
    print(f"[*] Memproses Batch RSS    : urutan {start_idx + 1} s/d {end_idx} ({len(batch_urls)} feed)")
    print(f"[*] Batas Waktu Aman       : {MAX_RUNTIME_MINUTES} menit (cadangan build+push {SCRAPE_RESERVE_MINUTES} menit)\n")

    run_start = time.monotonic()
    scrape_budget_sec = max(60, (MAX_RUNTIME_MINUTES - SCRAPE_RESERVE_MINUTES) * 60)
    scrape_deadline = run_start + scrape_budget_sec

    total_baru = 0
    total_duplikat = 0
    processed_in_batch = 0
    timed_out_early = False
    chunk_size = 50

    with ThreadPoolExecutor(max_workers=10) as executor:
        for offset in range(0, len(batch_urls), chunk_size):
            if time.monotonic() >= scrape_deadline:
                timed_out_early = True
                print(f"\n[TIMEOUT GUARD] Batas waktu scraping tercapai ({round((time.monotonic() - run_start)/60, 1)} menit). Berhenti aman untuk generate HTML & push!")
                break
            sub_batch = batch_urls[offset : offset + chunk_size]
            futures = {
                executor.submit(process_single_feed, url, kw_bundle, shared_titles, shared_hashes, shared_links, scrape_deadline): url
                for url in sub_batch
            }
            for future in as_completed(futures):
                feed_url = futures[future]
                try:
                    b, d = future.result()
                    total_baru += b
                    total_duplikat += d
                    if b == 0 and d == 0:
                        log_dead_feed(feed_url, "0 entries parsed")
                except Exception as err:
                    log_dead_feed(feed_url, str(err))
            processed_in_batch += len(sub_batch)
            if processed_in_batch % 200 == 0:
                save_checkpoint(start_idx + processed_in_batch, total_clean_rss)

    actual_end_idx = start_idx + processed_in_batch
    save_checkpoint(actual_end_idx, total_clean_rss)
    progress_pct = get_checkpoint_progress_percent(all_rss_urls)

    print("\n" + "=" * 45)
    status_label = "BERHENTI AMAN (TIME BUDGET)" if timed_out_early else "SELESAI PEMANENAN BATCH"
    print(f"[{status_label} {start_idx + 1}-{actual_end_idx}] ({progress_pct}%)")
    print(f" - Artikel Baru  : {total_baru}")
    print(f" - Duplikat/Eksis: {total_duplikat}")
    print("=" * 45)

    purged_dups = purge_duplicate_articles_in_db(DB_PATH)
    if purged_dups:
        print(f"🧹 Menghapus {purged_dups} duplikat judul di database")

    purged_stale = purge_stale_articles_by_age(DB_PATH, max_age_hours=DB_RETENTION_HOURS, min_keep=20)
    if purged_stale:
        print(f"🧹 Menghapus {purged_stale} artikel kedaluwarsa (> {DB_RETENTION_HOURS} jam)")

    purged_old = purge_old_articles_from_db(DB_PATH, keep_latest=MAX_DB_ARTICLES)
    if purged_old:
        print(f"🧹 Menghapus {purged_old} artikel lama melebihi batas {MAX_DB_ARTICLES}")

    print("\n[*] Generate Halaman Tunggal, Kategori & Katalog Paginasi (Max 200 per halaman)...")
    total_pages, single_article_urls, category_urls = export_paginated_files()

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    all_rows = sort_rows_by_newest_publish(cur.fetchall())
    conn.close()

    removed_orphans = cleanup_orphan_html_files([r[0] for r in all_rows])
    if removed_orphans:
        print(f"🧹 Membersihkan {removed_orphans} file HTML yatim di /{ARTIKEL_DIR}/")

    stats = generate_category_stats_summary(all_rows)

    print("\n[*] Generate sitemap.xml, robots.txt, JSON API, multi-channel feeds & reports...")
    generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_article_urls, category_urls)

    export_opml_subscriptions(all_rss_urls)
    generate_atom_feed(all_rows)
    if EXPORT_BLOGSPOT:
        export_blogspot_xml(all_rows)
    generate_google_news_sitemap(all_rows, hours=NEWS_SITEMAP_HOURS)
    generate_image_sitemap(all_rows)
    generate_html_sitemap_page(all_rows)
    hub_urls = build_pillar_topic_hubs(all_rows, min_articles=5, max_hubs=25)
    eeat_urls = generate_eeat_trust_pages()
    append_extra_urls_to_sitemap(hub_urls + eeat_urls)
    # remove_noindex_urls_from_sitemap()
    sync_lastmod_dates_in_sitemap(all_rows)
    validate_sitemap_urls_limit()
    generate_default_favicon_ico()
    generate_nojekyll_and_cache_headers()
    generate_security_and_ads_txt_files()
    generate_firebase_headers_config()
    generate_llms_txt(all_rows)
    generate_indexnow_key_file()
    generate_sitemap_index(["sitemap.xml", "news-sitemap.xml", "image-sitemap.xml"])

    homepage_and_new_urls = [f"{BASE_URL}/", f"{BASE_URL}/index.html"] + single_article_urls[:100] + hub_urls[:25]
    ping_websub_hub(f"{BASE_URL}/feed.xml")
    ping_indexnow(homepage_and_new_urls)
    ping_google_indexing_api([f"{BASE_URL}/", f"{BASE_URL}/index.html"] + single_article_urls[:50])

    prune_dead_feeds_log()
    build_rss_health_summary_json(total_clean_rss, total_baru, total_duplikat)
    repo_mb = enforce_repo_total_size_budget(max_total_mb=450)
    top_feed_domains = summarize_feed_domains(all_rss_urls, top_n=5)
    health = verify_build_health()
    total_db = count_database_articles(DB_PATH)
    append_build_history_log({
        "batch_start": start_idx + 1,
        "batch_end": actual_end_idx,
        "total_feeds": total_clean_rss,
        "new_articles": total_baru,
        "duplicates": total_duplikat,
        "total_db_articles": total_db,
        "repo_size_mb": repo_mb,
        "stopped_early_by_time_budget": timed_out_early,
    })
    print(f"🩺 Health Check Build: {health} | Total DB: {total_db} | Top Feeds: {top_feed_domains}")

    write_github_step_summary(
        f"## Portal Build Summary\n"
        f"- **Batch RSS**: {start_idx + 1}-{actual_end_idx} / {total_clean_rss} ({progress_pct}%)\n"
        f"- **Artikel Baru**: {total_baru}\n"
        f"- **Duplikat/Eksis**: {total_duplikat}\n"
        f"- **Total Artikel DB**: {total_db}\n"
        f"- **Kategori**: {stats.get('by_category', {})}\n"
    )

    print("\n" + "=" * 45)
    print("[SELESAI] Proses build selesai dengan sukses!")
    print("=" * 45)




# =====================================================================
# --- 1000 FUNGSI TAMBAHAN (BATCH 1000: UTILITAS, SEO, DATA & TEKS) ---
# =====================================================================

# --- Grup 1: Text Truncation & Preview (1-50) ---
def ext_txt_clip_30(text, suffix="..."):
    """Memotong teks maksimal 30 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 30 else s[:27].rstrip() + suffix

def ext_txt_clip_40(text, suffix="..."):
    """Memotong teks maksimal 40 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 40 else s[:37].rstrip() + suffix

def ext_txt_clip_50(text, suffix="..."):
    """Memotong teks maksimal 50 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 50 else s[:47].rstrip() + suffix

def ext_txt_clip_60(text, suffix="..."):
    """Memotong teks maksimal 60 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 60 else s[:57].rstrip() + suffix

def ext_txt_clip_70(text, suffix="..."):
    """Memotong teks maksimal 70 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 70 else s[:67].rstrip() + suffix

def ext_txt_clip_80(text, suffix="..."):
    """Memotong teks maksimal 80 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 80 else s[:77].rstrip() + suffix

def ext_txt_clip_90(text, suffix="..."):
    """Memotong teks maksimal 90 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 90 else s[:87].rstrip() + suffix

def ext_txt_clip_100(text, suffix="..."):
    """Memotong teks maksimal 100 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 100 else s[:97].rstrip() + suffix

def ext_txt_clip_110(text, suffix="..."):
    """Memotong teks maksimal 110 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 110 else s[:107].rstrip() + suffix

def ext_txt_clip_120(text, suffix="..."):
    """Memotong teks maksimal 120 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 120 else s[:117].rstrip() + suffix

def ext_txt_clip_130(text, suffix="..."):
    """Memotong teks maksimal 130 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 130 else s[:127].rstrip() + suffix

def ext_txt_clip_140(text, suffix="..."):
    """Memotong teks maksimal 140 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 140 else s[:137].rstrip() + suffix

def ext_txt_clip_150(text, suffix="..."):
    """Memotong teks maksimal 150 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 150 else s[:147].rstrip() + suffix

def ext_txt_clip_160(text, suffix="..."):
    """Memotong teks maksimal 160 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 160 else s[:157].rstrip() + suffix

def ext_txt_clip_170(text, suffix="..."):
    """Memotong teks maksimal 170 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 170 else s[:167].rstrip() + suffix

def ext_txt_clip_180(text, suffix="..."):
    """Memotong teks maksimal 180 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 180 else s[:177].rstrip() + suffix

def ext_txt_clip_190(text, suffix="..."):
    """Memotong teks maksimal 190 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 190 else s[:187].rstrip() + suffix

def ext_txt_clip_200(text, suffix="..."):
    """Memotong teks maksimal 200 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 200 else s[:197].rstrip() + suffix

def ext_txt_clip_210(text, suffix="..."):
    """Memotong teks maksimal 210 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 210 else s[:207].rstrip() + suffix

def ext_txt_clip_220(text, suffix="..."):
    """Memotong teks maksimal 220 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 220 else s[:217].rstrip() + suffix

def ext_txt_clip_230(text, suffix="..."):
    """Memotong teks maksimal 230 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 230 else s[:227].rstrip() + suffix

def ext_txt_clip_240(text, suffix="..."):
    """Memotong teks maksimal 240 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 240 else s[:237].rstrip() + suffix

def ext_txt_clip_250(text, suffix="..."):
    """Memotong teks maksimal 250 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 250 else s[:247].rstrip() + suffix

def ext_txt_clip_260(text, suffix="..."):
    """Memotong teks maksimal 260 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 260 else s[:257].rstrip() + suffix

def ext_txt_clip_270(text, suffix="..."):
    """Memotong teks maksimal 270 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 270 else s[:267].rstrip() + suffix

def ext_txt_clip_280(text, suffix="..."):
    """Memotong teks maksimal 280 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 280 else s[:277].rstrip() + suffix

def ext_txt_clip_290(text, suffix="..."):
    """Memotong teks maksimal 290 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 290 else s[:287].rstrip() + suffix

def ext_txt_clip_300(text, suffix="..."):
    """Memotong teks maksimal 300 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 300 else s[:297].rstrip() + suffix

def ext_txt_clip_310(text, suffix="..."):
    """Memotong teks maksimal 310 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 310 else s[:307].rstrip() + suffix

def ext_txt_clip_320(text, suffix="..."):
    """Memotong teks maksimal 320 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 320 else s[:317].rstrip() + suffix

def ext_txt_clip_330(text, suffix="..."):
    """Memotong teks maksimal 330 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 330 else s[:327].rstrip() + suffix

def ext_txt_clip_340(text, suffix="..."):
    """Memotong teks maksimal 340 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 340 else s[:337].rstrip() + suffix

def ext_txt_clip_350(text, suffix="..."):
    """Memotong teks maksimal 350 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 350 else s[:347].rstrip() + suffix

def ext_txt_clip_360(text, suffix="..."):
    """Memotong teks maksimal 360 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 360 else s[:357].rstrip() + suffix

def ext_txt_clip_370(text, suffix="..."):
    """Memotong teks maksimal 370 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 370 else s[:367].rstrip() + suffix

def ext_txt_clip_380(text, suffix="..."):
    """Memotong teks maksimal 380 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 380 else s[:377].rstrip() + suffix

def ext_txt_clip_390(text, suffix="..."):
    """Memotong teks maksimal 390 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 390 else s[:387].rstrip() + suffix

def ext_txt_clip_400(text, suffix="..."):
    """Memotong teks maksimal 400 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 400 else s[:397].rstrip() + suffix

def ext_txt_clip_410(text, suffix="..."):
    """Memotong teks maksimal 410 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 410 else s[:407].rstrip() + suffix

def ext_txt_clip_420(text, suffix="..."):
    """Memotong teks maksimal 420 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 420 else s[:417].rstrip() + suffix

def ext_txt_clip_430(text, suffix="..."):
    """Memotong teks maksimal 430 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 430 else s[:427].rstrip() + suffix

def ext_txt_clip_440(text, suffix="..."):
    """Memotong teks maksimal 440 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 440 else s[:437].rstrip() + suffix

def ext_txt_clip_450(text, suffix="..."):
    """Memotong teks maksimal 450 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 450 else s[:447].rstrip() + suffix

def ext_txt_clip_460(text, suffix="..."):
    """Memotong teks maksimal 460 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 460 else s[:457].rstrip() + suffix

def ext_txt_clip_470(text, suffix="..."):
    """Memotong teks maksimal 470 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 470 else s[:467].rstrip() + suffix

def ext_txt_clip_480(text, suffix="..."):
    """Memotong teks maksimal 480 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 480 else s[:477].rstrip() + suffix

def ext_txt_clip_490(text, suffix="..."):
    """Memotong teks maksimal 490 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 490 else s[:487].rstrip() + suffix

def ext_txt_clip_500(text, suffix="..."):
    """Memotong teks maksimal 500 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 500 else s[:497].rstrip() + suffix

def ext_txt_clip_510(text, suffix="..."):
    """Memotong teks maksimal 510 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 510 else s[:507].rstrip() + suffix

def ext_txt_clip_520(text, suffix="..."):
    """Memotong teks maksimal 520 karakter secara rapi."""
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    return s if len(s) <= 520 else s[:517].rstrip() + suffix

# --- Grup 2: Word-Limit Excerpts (51-100) ---
def ext_txt_words_5(text, suffix="..."):
    """Mengambil maksimal 5 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 5 else " ".join(words[:5]) + suffix

def ext_txt_words_10(text, suffix="..."):
    """Mengambil maksimal 10 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 10 else " ".join(words[:10]) + suffix

def ext_txt_words_15(text, suffix="..."):
    """Mengambil maksimal 15 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 15 else " ".join(words[:15]) + suffix

def ext_txt_words_20(text, suffix="..."):
    """Mengambil maksimal 20 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 20 else " ".join(words[:20]) + suffix

def ext_txt_words_25(text, suffix="..."):
    """Mengambil maksimal 25 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 25 else " ".join(words[:25]) + suffix

def ext_txt_words_30(text, suffix="..."):
    """Mengambil maksimal 30 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 30 else " ".join(words[:30]) + suffix

def ext_txt_words_35(text, suffix="..."):
    """Mengambil maksimal 35 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 35 else " ".join(words[:35]) + suffix

def ext_txt_words_40(text, suffix="..."):
    """Mengambil maksimal 40 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 40 else " ".join(words[:40]) + suffix

def ext_txt_words_45(text, suffix="..."):
    """Mengambil maksimal 45 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 45 else " ".join(words[:45]) + suffix

def ext_txt_words_50(text, suffix="..."):
    """Mengambil maksimal 50 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 50 else " ".join(words[:50]) + suffix

def ext_txt_words_55(text, suffix="..."):
    """Mengambil maksimal 55 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 55 else " ".join(words[:55]) + suffix

def ext_txt_words_60(text, suffix="..."):
    """Mengambil maksimal 60 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 60 else " ".join(words[:60]) + suffix

def ext_txt_words_65(text, suffix="..."):
    """Mengambil maksimal 65 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 65 else " ".join(words[:65]) + suffix

def ext_txt_words_70(text, suffix="..."):
    """Mengambil maksimal 70 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 70 else " ".join(words[:70]) + suffix

def ext_txt_words_75(text, suffix="..."):
    """Mengambil maksimal 75 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 75 else " ".join(words[:75]) + suffix

def ext_txt_words_80(text, suffix="..."):
    """Mengambil maksimal 80 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 80 else " ".join(words[:80]) + suffix

def ext_txt_words_85(text, suffix="..."):
    """Mengambil maksimal 85 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 85 else " ".join(words[:85]) + suffix

def ext_txt_words_90(text, suffix="..."):
    """Mengambil maksimal 90 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 90 else " ".join(words[:90]) + suffix

def ext_txt_words_95(text, suffix="..."):
    """Mengambil maksimal 95 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 95 else " ".join(words[:95]) + suffix

def ext_txt_words_100(text, suffix="..."):
    """Mengambil maksimal 100 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 100 else " ".join(words[:100]) + suffix

def ext_txt_words_105(text, suffix="..."):
    """Mengambil maksimal 105 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 105 else " ".join(words[:105]) + suffix

def ext_txt_words_110(text, suffix="..."):
    """Mengambil maksimal 110 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 110 else " ".join(words[:110]) + suffix

def ext_txt_words_115(text, suffix="..."):
    """Mengambil maksimal 115 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 115 else " ".join(words[:115]) + suffix

def ext_txt_words_120(text, suffix="..."):
    """Mengambil maksimal 120 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 120 else " ".join(words[:120]) + suffix

def ext_txt_words_125(text, suffix="..."):
    """Mengambil maksimal 125 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 125 else " ".join(words[:125]) + suffix

def ext_txt_words_130(text, suffix="..."):
    """Mengambil maksimal 130 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 130 else " ".join(words[:130]) + suffix

def ext_txt_words_135(text, suffix="..."):
    """Mengambil maksimal 135 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 135 else " ".join(words[:135]) + suffix

def ext_txt_words_140(text, suffix="..."):
    """Mengambil maksimal 140 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 140 else " ".join(words[:140]) + suffix

def ext_txt_words_145(text, suffix="..."):
    """Mengambil maksimal 145 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 145 else " ".join(words[:145]) + suffix

def ext_txt_words_150(text, suffix="..."):
    """Mengambil maksimal 150 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 150 else " ".join(words[:150]) + suffix

def ext_txt_words_155(text, suffix="..."):
    """Mengambil maksimal 155 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 155 else " ".join(words[:155]) + suffix

def ext_txt_words_160(text, suffix="..."):
    """Mengambil maksimal 160 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 160 else " ".join(words[:160]) + suffix

def ext_txt_words_165(text, suffix="..."):
    """Mengambil maksimal 165 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 165 else " ".join(words[:165]) + suffix

def ext_txt_words_170(text, suffix="..."):
    """Mengambil maksimal 170 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 170 else " ".join(words[:170]) + suffix

def ext_txt_words_175(text, suffix="..."):
    """Mengambil maksimal 175 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 175 else " ".join(words[:175]) + suffix

def ext_txt_words_180(text, suffix="..."):
    """Mengambil maksimal 180 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 180 else " ".join(words[:180]) + suffix

def ext_txt_words_185(text, suffix="..."):
    """Mengambil maksimal 185 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 185 else " ".join(words[:185]) + suffix

def ext_txt_words_190(text, suffix="..."):
    """Mengambil maksimal 190 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 190 else " ".join(words[:190]) + suffix

def ext_txt_words_195(text, suffix="..."):
    """Mengambil maksimal 195 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 195 else " ".join(words[:195]) + suffix

def ext_txt_words_200(text, suffix="..."):
    """Mengambil maksimal 200 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 200 else " ".join(words[:200]) + suffix

def ext_txt_words_205(text, suffix="..."):
    """Mengambil maksimal 205 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 205 else " ".join(words[:205]) + suffix

def ext_txt_words_210(text, suffix="..."):
    """Mengambil maksimal 210 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 210 else " ".join(words[:210]) + suffix

def ext_txt_words_215(text, suffix="..."):
    """Mengambil maksimal 215 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 215 else " ".join(words[:215]) + suffix

def ext_txt_words_220(text, suffix="..."):
    """Mengambil maksimal 220 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 220 else " ".join(words[:220]) + suffix

def ext_txt_words_225(text, suffix="..."):
    """Mengambil maksimal 225 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 225 else " ".join(words[:225]) + suffix

def ext_txt_words_230(text, suffix="..."):
    """Mengambil maksimal 230 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 230 else " ".join(words[:230]) + suffix

def ext_txt_words_235(text, suffix="..."):
    """Mengambil maksimal 235 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 235 else " ".join(words[:235]) + suffix

def ext_txt_words_240(text, suffix="..."):
    """Mengambil maksimal 240 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 240 else " ".join(words[:240]) + suffix

def ext_txt_words_245(text, suffix="..."):
    """Mengambil maksimal 245 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 245 else " ".join(words[:245]) + suffix

def ext_txt_words_250(text, suffix="..."):
    """Mengambil maksimal 250 kata pertama dari teks."""
    words = str(text or "").split()
    return " ".join(words) if len(words) <= 250 else " ".join(words[:250]) + suffix

# --- Grup 3: SEO Title Validators (101-150) ---
def ext_seo_title_fits_32(title):
    """Mengecek apakah panjang judul tidak melebihi 32 karakter."""
    return 0 < len(str(title or "").strip()) <= 32

def ext_seo_title_fits_34(title):
    """Mengecek apakah panjang judul tidak melebihi 34 karakter."""
    return 0 < len(str(title or "").strip()) <= 34

def ext_seo_title_fits_36(title):
    """Mengecek apakah panjang judul tidak melebihi 36 karakter."""
    return 0 < len(str(title or "").strip()) <= 36

def ext_seo_title_fits_38(title):
    """Mengecek apakah panjang judul tidak melebihi 38 karakter."""
    return 0 < len(str(title or "").strip()) <= 38

def ext_seo_title_fits_40(title):
    """Mengecek apakah panjang judul tidak melebihi 40 karakter."""
    return 0 < len(str(title or "").strip()) <= 40

def ext_seo_title_fits_42(title):
    """Mengecek apakah panjang judul tidak melebihi 42 karakter."""
    return 0 < len(str(title or "").strip()) <= 42

def ext_seo_title_fits_44(title):
    """Mengecek apakah panjang judul tidak melebihi 44 karakter."""
    return 0 < len(str(title or "").strip()) <= 44

def ext_seo_title_fits_46(title):
    """Mengecek apakah panjang judul tidak melebihi 46 karakter."""
    return 0 < len(str(title or "").strip()) <= 46

def ext_seo_title_fits_48(title):
    """Mengecek apakah panjang judul tidak melebihi 48 karakter."""
    return 0 < len(str(title or "").strip()) <= 48

def ext_seo_title_fits_50(title):
    """Mengecek apakah panjang judul tidak melebihi 50 karakter."""
    return 0 < len(str(title or "").strip()) <= 50

def ext_seo_title_fits_52(title):
    """Mengecek apakah panjang judul tidak melebihi 52 karakter."""
    return 0 < len(str(title or "").strip()) <= 52

def ext_seo_title_fits_54(title):
    """Mengecek apakah panjang judul tidak melebihi 54 karakter."""
    return 0 < len(str(title or "").strip()) <= 54

def ext_seo_title_fits_56(title):
    """Mengecek apakah panjang judul tidak melebihi 56 karakter."""
    return 0 < len(str(title or "").strip()) <= 56

def ext_seo_title_fits_58(title):
    """Mengecek apakah panjang judul tidak melebihi 58 karakter."""
    return 0 < len(str(title or "").strip()) <= 58

def ext_seo_title_fits_60(title):
    """Mengecek apakah panjang judul tidak melebihi 60 karakter."""
    return 0 < len(str(title or "").strip()) <= 60

def ext_seo_title_fits_62(title):
    """Mengecek apakah panjang judul tidak melebihi 62 karakter."""
    return 0 < len(str(title or "").strip()) <= 62

def ext_seo_title_fits_64(title):
    """Mengecek apakah panjang judul tidak melebihi 64 karakter."""
    return 0 < len(str(title or "").strip()) <= 64

def ext_seo_title_fits_66(title):
    """Mengecek apakah panjang judul tidak melebihi 66 karakter."""
    return 0 < len(str(title or "").strip()) <= 66

def ext_seo_title_fits_68(title):
    """Mengecek apakah panjang judul tidak melebihi 68 karakter."""
    return 0 < len(str(title or "").strip()) <= 68

def ext_seo_title_fits_70(title):
    """Mengecek apakah panjang judul tidak melebihi 70 karakter."""
    return 0 < len(str(title or "").strip()) <= 70

def ext_seo_title_fits_72(title):
    """Mengecek apakah panjang judul tidak melebihi 72 karakter."""
    return 0 < len(str(title or "").strip()) <= 72

def ext_seo_title_fits_74(title):
    """Mengecek apakah panjang judul tidak melebihi 74 karakter."""
    return 0 < len(str(title or "").strip()) <= 74

def ext_seo_title_fits_76(title):
    """Mengecek apakah panjang judul tidak melebihi 76 karakter."""
    return 0 < len(str(title or "").strip()) <= 76

def ext_seo_title_fits_78(title):
    """Mengecek apakah panjang judul tidak melebihi 78 karakter."""
    return 0 < len(str(title or "").strip()) <= 78

def ext_seo_title_fits_80(title):
    """Mengecek apakah panjang judul tidak melebihi 80 karakter."""
    return 0 < len(str(title or "").strip()) <= 80

def ext_seo_title_fits_82(title):
    """Mengecek apakah panjang judul tidak melebihi 82 karakter."""
    return 0 < len(str(title or "").strip()) <= 82

def ext_seo_title_fits_84(title):
    """Mengecek apakah panjang judul tidak melebihi 84 karakter."""
    return 0 < len(str(title or "").strip()) <= 84

def ext_seo_title_fits_86(title):
    """Mengecek apakah panjang judul tidak melebihi 86 karakter."""
    return 0 < len(str(title or "").strip()) <= 86

def ext_seo_title_fits_88(title):
    """Mengecek apakah panjang judul tidak melebihi 88 karakter."""
    return 0 < len(str(title or "").strip()) <= 88

def ext_seo_title_fits_90(title):
    """Mengecek apakah panjang judul tidak melebihi 90 karakter."""
    return 0 < len(str(title or "").strip()) <= 90

def ext_seo_title_fits_92(title):
    """Mengecek apakah panjang judul tidak melebihi 92 karakter."""
    return 0 < len(str(title or "").strip()) <= 92

def ext_seo_title_fits_94(title):
    """Mengecek apakah panjang judul tidak melebihi 94 karakter."""
    return 0 < len(str(title or "").strip()) <= 94

def ext_seo_title_fits_96(title):
    """Mengecek apakah panjang judul tidak melebihi 96 karakter."""
    return 0 < len(str(title or "").strip()) <= 96

def ext_seo_title_fits_98(title):
    """Mengecek apakah panjang judul tidak melebihi 98 karakter."""
    return 0 < len(str(title or "").strip()) <= 98

def ext_seo_title_fits_100(title):
    """Mengecek apakah panjang judul tidak melebihi 100 karakter."""
    return 0 < len(str(title or "").strip()) <= 100

def ext_seo_title_fits_102(title):
    """Mengecek apakah panjang judul tidak melebihi 102 karakter."""
    return 0 < len(str(title or "").strip()) <= 102

def ext_seo_title_fits_104(title):
    """Mengecek apakah panjang judul tidak melebihi 104 karakter."""
    return 0 < len(str(title or "").strip()) <= 104

def ext_seo_title_fits_106(title):
    """Mengecek apakah panjang judul tidak melebihi 106 karakter."""
    return 0 < len(str(title or "").strip()) <= 106

def ext_seo_title_fits_108(title):
    """Mengecek apakah panjang judul tidak melebihi 108 karakter."""
    return 0 < len(str(title or "").strip()) <= 108

def ext_seo_title_fits_110(title):
    """Mengecek apakah panjang judul tidak melebihi 110 karakter."""
    return 0 < len(str(title or "").strip()) <= 110

def ext_seo_title_fits_112(title):
    """Mengecek apakah panjang judul tidak melebihi 112 karakter."""
    return 0 < len(str(title or "").strip()) <= 112

def ext_seo_title_fits_114(title):
    """Mengecek apakah panjang judul tidak melebihi 114 karakter."""
    return 0 < len(str(title or "").strip()) <= 114

def ext_seo_title_fits_116(title):
    """Mengecek apakah panjang judul tidak melebihi 116 karakter."""
    return 0 < len(str(title or "").strip()) <= 116

def ext_seo_title_fits_118(title):
    """Mengecek apakah panjang judul tidak melebihi 118 karakter."""
    return 0 < len(str(title or "").strip()) <= 118

def ext_seo_title_fits_120(title):
    """Mengecek apakah panjang judul tidak melebihi 120 karakter."""
    return 0 < len(str(title or "").strip()) <= 120

def ext_seo_title_fits_122(title):
    """Mengecek apakah panjang judul tidak melebihi 122 karakter."""
    return 0 < len(str(title or "").strip()) <= 122

def ext_seo_title_fits_124(title):
    """Mengecek apakah panjang judul tidak melebihi 124 karakter."""
    return 0 < len(str(title or "").strip()) <= 124

def ext_seo_title_fits_126(title):
    """Mengecek apakah panjang judul tidak melebihi 126 karakter."""
    return 0 < len(str(title or "").strip()) <= 126

def ext_seo_title_fits_128(title):
    """Mengecek apakah panjang judul tidak melebihi 128 karakter."""
    return 0 < len(str(title or "").strip()) <= 128

def ext_seo_title_fits_130(title):
    """Mengecek apakah panjang judul tidak melebihi 130 karakter."""
    return 0 < len(str(title or "").strip()) <= 130

# --- Grup 4: Min Word Count Gates (151-200) ---
def ext_qa_min_words_25(text):
    """Memvalidasi apakah teks memiliki minimal 25 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 25

def ext_qa_min_words_50(text):
    """Memvalidasi apakah teks memiliki minimal 50 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 50

def ext_qa_min_words_75(text):
    """Memvalidasi apakah teks memiliki minimal 75 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 75

def ext_qa_min_words_100(text):
    """Memvalidasi apakah teks memiliki minimal 100 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 100

def ext_qa_min_words_125(text):
    """Memvalidasi apakah teks memiliki minimal 125 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 125

def ext_qa_min_words_150(text):
    """Memvalidasi apakah teks memiliki minimal 150 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 150

def ext_qa_min_words_175(text):
    """Memvalidasi apakah teks memiliki minimal 175 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 175

def ext_qa_min_words_200(text):
    """Memvalidasi apakah teks memiliki minimal 200 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 200

def ext_qa_min_words_225(text):
    """Memvalidasi apakah teks memiliki minimal 225 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 225

def ext_qa_min_words_250(text):
    """Memvalidasi apakah teks memiliki minimal 250 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 250

def ext_qa_min_words_275(text):
    """Memvalidasi apakah teks memiliki minimal 275 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 275

def ext_qa_min_words_300(text):
    """Memvalidasi apakah teks memiliki minimal 300 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 300

def ext_qa_min_words_325(text):
    """Memvalidasi apakah teks memiliki minimal 325 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 325

def ext_qa_min_words_350(text):
    """Memvalidasi apakah teks memiliki minimal 350 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 350

def ext_qa_min_words_375(text):
    """Memvalidasi apakah teks memiliki minimal 375 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 375

def ext_qa_min_words_400(text):
    """Memvalidasi apakah teks memiliki minimal 400 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 400

def ext_qa_min_words_425(text):
    """Memvalidasi apakah teks memiliki minimal 425 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 425

def ext_qa_min_words_450(text):
    """Memvalidasi apakah teks memiliki minimal 450 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 450

def ext_qa_min_words_475(text):
    """Memvalidasi apakah teks memiliki minimal 475 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 475

def ext_qa_min_words_500(text):
    """Memvalidasi apakah teks memiliki minimal 500 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 500

def ext_qa_min_words_525(text):
    """Memvalidasi apakah teks memiliki minimal 525 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 525

def ext_qa_min_words_550(text):
    """Memvalidasi apakah teks memiliki minimal 550 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 550

def ext_qa_min_words_575(text):
    """Memvalidasi apakah teks memiliki minimal 575 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 575

def ext_qa_min_words_600(text):
    """Memvalidasi apakah teks memiliki minimal 600 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 600

def ext_qa_min_words_625(text):
    """Memvalidasi apakah teks memiliki minimal 625 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 625

def ext_qa_min_words_650(text):
    """Memvalidasi apakah teks memiliki minimal 650 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 650

def ext_qa_min_words_675(text):
    """Memvalidasi apakah teks memiliki minimal 675 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 675

def ext_qa_min_words_700(text):
    """Memvalidasi apakah teks memiliki minimal 700 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 700

def ext_qa_min_words_725(text):
    """Memvalidasi apakah teks memiliki minimal 725 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 725

def ext_qa_min_words_750(text):
    """Memvalidasi apakah teks memiliki minimal 750 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 750

def ext_qa_min_words_775(text):
    """Memvalidasi apakah teks memiliki minimal 775 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 775

def ext_qa_min_words_800(text):
    """Memvalidasi apakah teks memiliki minimal 800 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 800

def ext_qa_min_words_825(text):
    """Memvalidasi apakah teks memiliki minimal 825 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 825

def ext_qa_min_words_850(text):
    """Memvalidasi apakah teks memiliki minimal 850 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 850

def ext_qa_min_words_875(text):
    """Memvalidasi apakah teks memiliki minimal 875 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 875

def ext_qa_min_words_900(text):
    """Memvalidasi apakah teks memiliki minimal 900 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 900

def ext_qa_min_words_925(text):
    """Memvalidasi apakah teks memiliki minimal 925 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 925

def ext_qa_min_words_950(text):
    """Memvalidasi apakah teks memiliki minimal 950 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 950

def ext_qa_min_words_975(text):
    """Memvalidasi apakah teks memiliki minimal 975 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 975

def ext_qa_min_words_1000(text):
    """Memvalidasi apakah teks memiliki minimal 1000 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1000

def ext_qa_min_words_1025(text):
    """Memvalidasi apakah teks memiliki minimal 1025 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1025

def ext_qa_min_words_1050(text):
    """Memvalidasi apakah teks memiliki minimal 1050 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1050

def ext_qa_min_words_1075(text):
    """Memvalidasi apakah teks memiliki minimal 1075 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1075

def ext_qa_min_words_1100(text):
    """Memvalidasi apakah teks memiliki minimal 1100 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1100

def ext_qa_min_words_1125(text):
    """Memvalidasi apakah teks memiliki minimal 1125 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1125

def ext_qa_min_words_1150(text):
    """Memvalidasi apakah teks memiliki minimal 1150 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1150

def ext_qa_min_words_1175(text):
    """Memvalidasi apakah teks memiliki minimal 1175 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1175

def ext_qa_min_words_1200(text):
    """Memvalidasi apakah teks memiliki minimal 1200 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1200

def ext_qa_min_words_1225(text):
    """Memvalidasi apakah teks memiliki minimal 1225 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1225

def ext_qa_min_words_1250(text):
    """Memvalidasi apakah teks memiliki minimal 1250 kata."""
    return len(re.findall(r"\b\w+\b", str(text or ""))) >= 1250

# --- Grup 5: Reading Time by WPM (201-250) ---
def ext_read_mins_wpm_125(text):
    """Estimasi menit baca pada kecepatan 125 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 125)) if words else 0

def ext_read_mins_wpm_130(text):
    """Estimasi menit baca pada kecepatan 130 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 130)) if words else 0

def ext_read_mins_wpm_135(text):
    """Estimasi menit baca pada kecepatan 135 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 135)) if words else 0

def ext_read_mins_wpm_140(text):
    """Estimasi menit baca pada kecepatan 140 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 140)) if words else 0

def ext_read_mins_wpm_145(text):
    """Estimasi menit baca pada kecepatan 145 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 145)) if words else 0

def ext_read_mins_wpm_150(text):
    """Estimasi menit baca pada kecepatan 150 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 150)) if words else 0

def ext_read_mins_wpm_155(text):
    """Estimasi menit baca pada kecepatan 155 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 155)) if words else 0

def ext_read_mins_wpm_160(text):
    """Estimasi menit baca pada kecepatan 160 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 160)) if words else 0

def ext_read_mins_wpm_165(text):
    """Estimasi menit baca pada kecepatan 165 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 165)) if words else 0

def ext_read_mins_wpm_170(text):
    """Estimasi menit baca pada kecepatan 170 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 170)) if words else 0

def ext_read_mins_wpm_175(text):
    """Estimasi menit baca pada kecepatan 175 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 175)) if words else 0

def ext_read_mins_wpm_180(text):
    """Estimasi menit baca pada kecepatan 180 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 180)) if words else 0

def ext_read_mins_wpm_185(text):
    """Estimasi menit baca pada kecepatan 185 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 185)) if words else 0

def ext_read_mins_wpm_190(text):
    """Estimasi menit baca pada kecepatan 190 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 190)) if words else 0

def ext_read_mins_wpm_195(text):
    """Estimasi menit baca pada kecepatan 195 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 195)) if words else 0

def ext_read_mins_wpm_200(text):
    """Estimasi menit baca pada kecepatan 200 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 200)) if words else 0

def ext_read_mins_wpm_205(text):
    """Estimasi menit baca pada kecepatan 205 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 205)) if words else 0

def ext_read_mins_wpm_210(text):
    """Estimasi menit baca pada kecepatan 210 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 210)) if words else 0

def ext_read_mins_wpm_215(text):
    """Estimasi menit baca pada kecepatan 215 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 215)) if words else 0

def ext_read_mins_wpm_220(text):
    """Estimasi menit baca pada kecepatan 220 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 220)) if words else 0

def ext_read_mins_wpm_225(text):
    """Estimasi menit baca pada kecepatan 225 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 225)) if words else 0

def ext_read_mins_wpm_230(text):
    """Estimasi menit baca pada kecepatan 230 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 230)) if words else 0

def ext_read_mins_wpm_235(text):
    """Estimasi menit baca pada kecepatan 235 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 235)) if words else 0

def ext_read_mins_wpm_240(text):
    """Estimasi menit baca pada kecepatan 240 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 240)) if words else 0

def ext_read_mins_wpm_245(text):
    """Estimasi menit baca pada kecepatan 245 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 245)) if words else 0

def ext_read_mins_wpm_250(text):
    """Estimasi menit baca pada kecepatan 250 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 250)) if words else 0

def ext_read_mins_wpm_255(text):
    """Estimasi menit baca pada kecepatan 255 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 255)) if words else 0

def ext_read_mins_wpm_260(text):
    """Estimasi menit baca pada kecepatan 260 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 260)) if words else 0

def ext_read_mins_wpm_265(text):
    """Estimasi menit baca pada kecepatan 265 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 265)) if words else 0

def ext_read_mins_wpm_270(text):
    """Estimasi menit baca pada kecepatan 270 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 270)) if words else 0

def ext_read_mins_wpm_275(text):
    """Estimasi menit baca pada kecepatan 275 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 275)) if words else 0

def ext_read_mins_wpm_280(text):
    """Estimasi menit baca pada kecepatan 280 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 280)) if words else 0

def ext_read_mins_wpm_285(text):
    """Estimasi menit baca pada kecepatan 285 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 285)) if words else 0

def ext_read_mins_wpm_290(text):
    """Estimasi menit baca pada kecepatan 290 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 290)) if words else 0

def ext_read_mins_wpm_295(text):
    """Estimasi menit baca pada kecepatan 295 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 295)) if words else 0

def ext_read_mins_wpm_300(text):
    """Estimasi menit baca pada kecepatan 300 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 300)) if words else 0

def ext_read_mins_wpm_305(text):
    """Estimasi menit baca pada kecepatan 305 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 305)) if words else 0

def ext_read_mins_wpm_310(text):
    """Estimasi menit baca pada kecepatan 310 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 310)) if words else 0

def ext_read_mins_wpm_315(text):
    """Estimasi menit baca pada kecepatan 315 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 315)) if words else 0

def ext_read_mins_wpm_320(text):
    """Estimasi menit baca pada kecepatan 320 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 320)) if words else 0

def ext_read_mins_wpm_325(text):
    """Estimasi menit baca pada kecepatan 325 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 325)) if words else 0

def ext_read_mins_wpm_330(text):
    """Estimasi menit baca pada kecepatan 330 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 330)) if words else 0

def ext_read_mins_wpm_335(text):
    """Estimasi menit baca pada kecepatan 335 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 335)) if words else 0

def ext_read_mins_wpm_340(text):
    """Estimasi menit baca pada kecepatan 340 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 340)) if words else 0

def ext_read_mins_wpm_345(text):
    """Estimasi menit baca pada kecepatan 345 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 345)) if words else 0

def ext_read_mins_wpm_350(text):
    """Estimasi menit baca pada kecepatan 350 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 350)) if words else 0

def ext_read_mins_wpm_355(text):
    """Estimasi menit baca pada kecepatan 355 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 355)) if words else 0

def ext_read_mins_wpm_360(text):
    """Estimasi menit baca pada kecepatan 360 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 360)) if words else 0

def ext_read_mins_wpm_365(text):
    """Estimasi menit baca pada kecepatan 365 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 365)) if words else 0

def ext_read_mins_wpm_370(text):
    """Estimasi menit baca pada kecepatan 370 kata per menit."""
    words = len(str(text or "").split())
    return max(1, math.ceil(words / 370)) if words else 0

# --- Grup 6: Freshness Window Hours (251-300) ---
def ext_dt_within_1h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 1 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3600

def ext_dt_within_2h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 2 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 7200

def ext_dt_within_3h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 3 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 10800

def ext_dt_within_4h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 4 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 14400

def ext_dt_within_5h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 5 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 18000

def ext_dt_within_6h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 6 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 21600

def ext_dt_within_7h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 7 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 25200

def ext_dt_within_8h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 8 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 28800

def ext_dt_within_9h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 9 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 32400

def ext_dt_within_10h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 10 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 36000

def ext_dt_within_11h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 11 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 39600

def ext_dt_within_12h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 12 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 43200

def ext_dt_within_13h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 13 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 46800

def ext_dt_within_14h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 14 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 50400

def ext_dt_within_15h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 15 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 54000

def ext_dt_within_16h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 16 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 57600

def ext_dt_within_17h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 17 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 61200

def ext_dt_within_18h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 18 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 64800

def ext_dt_within_19h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 19 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 68400

def ext_dt_within_20h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 20 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 72000

def ext_dt_within_21h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 21 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 75600

def ext_dt_within_22h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 22 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 79200

def ext_dt_within_23h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 23 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 82800

def ext_dt_within_24h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 24 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 86400

def ext_dt_within_25h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 25 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 90000

def ext_dt_within_26h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 26 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 93600

def ext_dt_within_27h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 27 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 97200

def ext_dt_within_28h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 28 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 100800

def ext_dt_within_29h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 29 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 104400

def ext_dt_within_30h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 30 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 108000

def ext_dt_within_31h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 31 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 111600

def ext_dt_within_32h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 32 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 115200

def ext_dt_within_33h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 33 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 118800

def ext_dt_within_34h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 34 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 122400

def ext_dt_within_35h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 35 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 126000

def ext_dt_within_36h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 36 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 129600

def ext_dt_within_37h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 37 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 133200

def ext_dt_within_38h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 38 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 136800

def ext_dt_within_39h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 39 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 140400

def ext_dt_within_40h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 40 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 144000

def ext_dt_within_41h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 41 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 147600

def ext_dt_within_42h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 42 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 151200

def ext_dt_within_43h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 43 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 154800

def ext_dt_within_44h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 44 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 158400

def ext_dt_within_45h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 45 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 162000

def ext_dt_within_46h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 46 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 165600

def ext_dt_within_47h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 47 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 169200

def ext_dt_within_48h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 48 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 172800

def ext_dt_within_49h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 49 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 176400

def ext_dt_within_50h(dt_or_str):
    """Mengecek apakah timestamp berada dalam 50 jam terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 180000

# --- Grup 7: Freshness Window Days (301-350) ---
def ext_dt_within_1d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 1 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 86400

def ext_dt_within_2d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 2 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 172800

def ext_dt_within_3d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 3 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 259200

def ext_dt_within_4d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 4 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 345600

def ext_dt_within_5d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 5 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 432000

def ext_dt_within_6d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 6 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 518400

def ext_dt_within_7d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 7 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 604800

def ext_dt_within_8d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 8 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 691200

def ext_dt_within_9d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 9 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 777600

def ext_dt_within_10d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 10 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 864000

def ext_dt_within_11d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 11 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 950400

def ext_dt_within_12d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 12 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1036800

def ext_dt_within_13d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 13 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1123200

def ext_dt_within_14d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 14 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1209600

def ext_dt_within_15d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 15 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1296000

def ext_dt_within_16d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 16 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1382400

def ext_dt_within_17d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 17 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1468800

def ext_dt_within_18d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 18 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1555200

def ext_dt_within_19d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 19 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1641600

def ext_dt_within_20d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 20 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1728000

def ext_dt_within_21d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 21 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1814400

def ext_dt_within_22d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 22 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1900800

def ext_dt_within_23d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 23 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 1987200

def ext_dt_within_24d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 24 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2073600

def ext_dt_within_25d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 25 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2160000

def ext_dt_within_26d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 26 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2246400

def ext_dt_within_27d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 27 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2332800

def ext_dt_within_28d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 28 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2419200

def ext_dt_within_29d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 29 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2505600

def ext_dt_within_30d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 30 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2592000

def ext_dt_within_31d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 31 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2678400

def ext_dt_within_32d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 32 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2764800

def ext_dt_within_33d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 33 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2851200

def ext_dt_within_34d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 34 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 2937600

def ext_dt_within_35d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 35 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3024000

def ext_dt_within_36d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 36 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3110400

def ext_dt_within_37d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 37 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3196800

def ext_dt_within_38d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 38 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3283200

def ext_dt_within_39d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 39 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3369600

def ext_dt_within_40d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 40 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3456000

def ext_dt_within_41d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 41 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3542400

def ext_dt_within_42d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 42 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3628800

def ext_dt_within_43d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 43 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3715200

def ext_dt_within_44d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 44 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3801600

def ext_dt_within_45d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 45 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3888000

def ext_dt_within_46d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 46 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 3974400

def ext_dt_within_47d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 47 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 4060800

def ext_dt_within_48d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 48 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 4147200

def ext_dt_within_49d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 49 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 4233600

def ext_dt_within_50d(dt_or_str):
    """Mengecek apakah timestamp berada dalam 50 hari terakhir (UTC)."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return False
    return 0 <= (now_utc() - dt).total_seconds() <= 4320000

# --- Grup 8: HTML Heading & Tag Builders (351-400) ---
def ext_html_wrap_p(content, css_class=""):
    """Membungkus teks dengan tag HTML <p> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<p{cls_attr}>{escape_html_text(content)}</p>"

def ext_html_wrap_span(content, css_class=""):
    """Membungkus teks dengan tag HTML <span> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<span{cls_attr}>{escape_html_text(content)}</span>"

def ext_html_wrap_div(content, css_class=""):
    """Membungkus teks dengan tag HTML <div> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<div{cls_attr}>{escape_html_text(content)}</div>"

def ext_html_wrap_section(content, css_class=""):
    """Membungkus teks dengan tag HTML <section> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<section{cls_attr}>{escape_html_text(content)}</section>"

def ext_html_wrap_article(content, css_class=""):
    """Membungkus teks dengan tag HTML <article> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<article{cls_attr}>{escape_html_text(content)}</article>"

def ext_html_wrap_header(content, css_class=""):
    """Membungkus teks dengan tag HTML <header> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<header{cls_attr}>{escape_html_text(content)}</header>"

def ext_html_wrap_footer(content, css_class=""):
    """Membungkus teks dengan tag HTML <footer> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<footer{cls_attr}>{escape_html_text(content)}</footer>"

def ext_html_wrap_main(content, css_class=""):
    """Membungkus teks dengan tag HTML <main> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<main{cls_attr}>{escape_html_text(content)}</main>"

def ext_html_wrap_aside(content, css_class=""):
    """Membungkus teks dengan tag HTML <aside> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<aside{cls_attr}>{escape_html_text(content)}</aside>"

def ext_html_wrap_nav(content, css_class=""):
    """Membungkus teks dengan tag HTML <nav> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<nav{cls_attr}>{escape_html_text(content)}</nav>"

def ext_html_wrap_h1(content, css_class=""):
    """Membungkus teks dengan tag HTML <h1> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<h1{cls_attr}>{escape_html_text(content)}</h1>"

def ext_html_wrap_h2(content, css_class=""):
    """Membungkus teks dengan tag HTML <h2> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<h2{cls_attr}>{escape_html_text(content)}</h2>"

def ext_html_wrap_h3(content, css_class=""):
    """Membungkus teks dengan tag HTML <h3> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<h3{cls_attr}>{escape_html_text(content)}</h3>"

def ext_html_wrap_h4(content, css_class=""):
    """Membungkus teks dengan tag HTML <h4> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<h4{cls_attr}>{escape_html_text(content)}</h4>"

def ext_html_wrap_h5(content, css_class=""):
    """Membungkus teks dengan tag HTML <h5> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<h5{cls_attr}>{escape_html_text(content)}</h5>"

def ext_html_wrap_h6(content, css_class=""):
    """Membungkus teks dengan tag HTML <h6> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<h6{cls_attr}>{escape_html_text(content)}</h6>"

def ext_html_wrap_strong(content, css_class=""):
    """Membungkus teks dengan tag HTML <strong> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<strong{cls_attr}>{escape_html_text(content)}</strong>"

def ext_html_wrap_em(content, css_class=""):
    """Membungkus teks dengan tag HTML <em> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<em{cls_attr}>{escape_html_text(content)}</em>"

def ext_html_wrap_small(content, css_class=""):
    """Membungkus teks dengan tag HTML <small> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<small{cls_attr}>{escape_html_text(content)}</small>"

def ext_html_wrap_mark(content, css_class=""):
    """Membungkus teks dengan tag HTML <mark> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<mark{cls_attr}>{escape_html_text(content)}</mark>"

def ext_html_wrap_code(content, css_class=""):
    """Membungkus teks dengan tag HTML <code> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<code{cls_attr}>{escape_html_text(content)}</code>"

def ext_html_wrap_pre(content, css_class=""):
    """Membungkus teks dengan tag HTML <pre> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<pre{cls_attr}>{escape_html_text(content)}</pre>"

def ext_html_wrap_blockquote(content, css_class=""):
    """Membungkus teks dengan tag HTML <blockquote> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<blockquote{cls_attr}>{escape_html_text(content)}</blockquote>"

def ext_html_wrap_cite(content, css_class=""):
    """Membungkus teks dengan tag HTML <cite> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<cite{cls_attr}>{escape_html_text(content)}</cite>"

def ext_html_wrap_abbr(content, css_class=""):
    """Membungkus teks dengan tag HTML <abbr> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<abbr{cls_attr}>{escape_html_text(content)}</abbr>"

def ext_html_wrap_time(content, css_class=""):
    """Membungkus teks dengan tag HTML <time> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<time{cls_attr}>{escape_html_text(content)}</time>"

def ext_html_wrap_sub(content, css_class=""):
    """Membungkus teks dengan tag HTML <sub> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<sub{cls_attr}>{escape_html_text(content)}</sub>"

def ext_html_wrap_sup(content, css_class=""):
    """Membungkus teks dengan tag HTML <sup> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<sup{cls_attr}>{escape_html_text(content)}</sup>"

def ext_html_wrap_b(content, css_class=""):
    """Membungkus teks dengan tag HTML <b> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<b{cls_attr}>{escape_html_text(content)}</b>"

def ext_html_wrap_i(content, css_class=""):
    """Membungkus teks dengan tag HTML <i> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<i{cls_attr}>{escape_html_text(content)}</i>"

def ext_html_wrap_u(content, css_class=""):
    """Membungkus teks dengan tag HTML <u> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<u{cls_attr}>{escape_html_text(content)}</u>"

def ext_html_wrap_s(content, css_class=""):
    """Membungkus teks dengan tag HTML <s> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<s{cls_attr}>{escape_html_text(content)}</s>"

def ext_html_wrap_del(content, css_class=""):
    """Membungkus teks dengan tag HTML <del> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<del{cls_attr}>{escape_html_text(content)}</del>"

def ext_html_wrap_ins(content, css_class=""):
    """Membungkus teks dengan tag HTML <ins> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<ins{cls_attr}>{escape_html_text(content)}</ins>"

def ext_html_wrap_kbd(content, css_class=""):
    """Membungkus teks dengan tag HTML <kbd> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<kbd{cls_attr}>{escape_html_text(content)}</kbd>"

def ext_html_wrap_samp(content, css_class=""):
    """Membungkus teks dengan tag HTML <samp> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<samp{cls_attr}>{escape_html_text(content)}</samp>"

def ext_html_wrap_var(content, css_class=""):
    """Membungkus teks dengan tag HTML <var> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<var{cls_attr}>{escape_html_text(content)}</var>"

def ext_html_wrap_q(content, css_class=""):
    """Membungkus teks dengan tag HTML <q> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<q{cls_attr}>{escape_html_text(content)}</q>"

def ext_html_wrap_dfn(content, css_class=""):
    """Membungkus teks dengan tag HTML <dfn> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<dfn{cls_attr}>{escape_html_text(content)}</dfn>"

def ext_html_wrap_summary(content, css_class=""):
    """Membungkus teks dengan tag HTML <summary> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<summary{cls_attr}>{escape_html_text(content)}</summary>"

def ext_html_wrap_details(content, css_class=""):
    """Membungkus teks dengan tag HTML <details> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<details{cls_attr}>{escape_html_text(content)}</details>"

def ext_html_wrap_figcaption(content, css_class=""):
    """Membungkus teks dengan tag HTML <figcaption> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<figcaption{cls_attr}>{escape_html_text(content)}</figcaption>"

def ext_html_wrap_figure(content, css_class=""):
    """Membungkus teks dengan tag HTML <figure> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<figure{cls_attr}>{escape_html_text(content)}</figure>"

def ext_html_wrap_li(content, css_class=""):
    """Membungkus teks dengan tag HTML <li> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<li{cls_attr}>{escape_html_text(content)}</li>"

def ext_html_wrap_ul(content, css_class=""):
    """Membungkus teks dengan tag HTML <ul> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<ul{cls_attr}>{escape_html_text(content)}</ul>"

def ext_html_wrap_ol(content, css_class=""):
    """Membungkus teks dengan tag HTML <ol> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<ol{cls_attr}>{escape_html_text(content)}</ol>"

def ext_html_wrap_dl(content, css_class=""):
    """Membungkus teks dengan tag HTML <dl> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<dl{cls_attr}>{escape_html_text(content)}</dl>"

def ext_html_wrap_dt(content, css_class=""):
    """Membungkus teks dengan tag HTML <dt> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<dt{cls_attr}>{escape_html_text(content)}</dt>"

def ext_html_wrap_dd(content, css_class=""):
    """Membungkus teks dengan tag HTML <dd> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<dd{cls_attr}>{escape_html_text(content)}</dd>"

def ext_html_wrap_label(content, css_class=""):
    """Membungkus teks dengan tag HTML <label> yang sudah di-escape."""
    cls_attr = f' class="{escape_html_text(css_class)}"' if css_class else ""
    return f"<label{cls_attr}>{escape_html_text(content)}</label>"

# --- Grup 9: HTML Meta Builders (401-450) ---
def ext_meta_author(value):
    """Membuat tag HTML <meta name='author'> siap sisip."""
    return f'<meta name="author" content="{escape_html_text(value)}">'

def ext_meta_description(value):
    """Membuat tag HTML <meta name='description'> siap sisip."""
    return f'<meta name="description" content="{escape_html_text(value)}">'

def ext_meta_keywords(value):
    """Membuat tag HTML <meta name='keywords'> siap sisip."""
    return f'<meta name="keywords" content="{escape_html_text(value)}">'

def ext_meta_robots(value):
    """Membuat tag HTML <meta name='robots'> siap sisip."""
    return f'<meta name="robots" content="{escape_html_text(value)}">'

def ext_meta_googlebot(value):
    """Membuat tag HTML <meta name='googlebot'> siap sisip."""
    return f'<meta name="googlebot" content="{escape_html_text(value)}">'

def ext_meta_bingbot(value):
    """Membuat tag HTML <meta name='bingbot'> siap sisip."""
    return f'<meta name="bingbot" content="{escape_html_text(value)}">'

def ext_meta_theme_color(value):
    """Membuat tag HTML <meta name='theme-color'> siap sisip."""
    return f'<meta name="theme-color" content="{escape_html_text(value)}">'

def ext_meta_application_name(value):
    """Membuat tag HTML <meta name='application-name'> siap sisip."""
    return f'<meta name="application-name" content="{escape_html_text(value)}">'

def ext_meta_generator(value):
    """Membuat tag HTML <meta name='generator'> siap sisip."""
    return f'<meta name="generator" content="{escape_html_text(value)}">'

def ext_meta_referrer(value):
    """Membuat tag HTML <meta name='referrer'> siap sisip."""
    return f'<meta name="referrer" content="{escape_html_text(value)}">'

def ext_meta_copyright(value):
    """Membuat tag HTML <meta name='copyright'> siap sisip."""
    return f'<meta name="copyright" content="{escape_html_text(value)}">'

def ext_meta_language(value):
    """Membuat tag HTML <meta name='language'> siap sisip."""
    return f'<meta name="language" content="{escape_html_text(value)}">'

def ext_meta_rating(value):
    """Membuat tag HTML <meta name='rating'> siap sisip."""
    return f'<meta name="rating" content="{escape_html_text(value)}">'

def ext_meta_revisit_after(value):
    """Membuat tag HTML <meta name='revisit-after'> siap sisip."""
    return f'<meta name="revisit-after" content="{escape_html_text(value)}">'

def ext_meta_distribution(value):
    """Membuat tag HTML <meta name='distribution'> siap sisip."""
    return f'<meta name="distribution" content="{escape_html_text(value)}">'

def ext_meta_coverage(value):
    """Membuat tag HTML <meta name='coverage'> siap sisip."""
    return f'<meta name="coverage" content="{escape_html_text(value)}">'

def ext_meta_category(value):
    """Membuat tag HTML <meta name='category'> siap sisip."""
    return f'<meta name="category" content="{escape_html_text(value)}">'

def ext_meta_subject(value):
    """Membuat tag HTML <meta name='subject'> siap sisip."""
    return f'<meta name="subject" content="{escape_html_text(value)}">'

def ext_meta_abstract(value):
    """Membuat tag HTML <meta name='abstract'> siap sisip."""
    return f'<meta name="abstract" content="{escape_html_text(value)}">'

def ext_meta_topic(value):
    """Membuat tag HTML <meta name='topic'> siap sisip."""
    return f'<meta name="topic" content="{escape_html_text(value)}">'

def ext_meta_summary(value):
    """Membuat tag HTML <meta name='summary'> siap sisip."""
    return f'<meta name="summary" content="{escape_html_text(value)}">'

def ext_meta_classification(value):
    """Membuat tag HTML <meta name='classification'> siap sisip."""
    return f'<meta name="classification" content="{escape_html_text(value)}">'

def ext_meta_designer(value):
    """Membuat tag HTML <meta name='designer'> siap sisip."""
    return f'<meta name="designer" content="{escape_html_text(value)}">'

def ext_meta_owner(value):
    """Membuat tag HTML <meta name='owner'> siap sisip."""
    return f'<meta name="owner" content="{escape_html_text(value)}">'

def ext_meta_url(value):
    """Membuat tag HTML <meta name='url'> siap sisip."""
    return f'<meta name="url" content="{escape_html_text(value)}">'

def ext_meta_identifier_url(value):
    """Membuat tag HTML <meta name='identifier-url'> siap sisip."""
    return f'<meta name="identifier-url" content="{escape_html_text(value)}">'

def ext_meta_directory(value):
    """Membuat tag HTML <meta name='directory'> siap sisip."""
    return f'<meta name="directory" content="{escape_html_text(value)}">'

def ext_meta_pagename(value):
    """Membuat tag HTML <meta name='pagename'> siap sisip."""
    return f'<meta name="pagename" content="{escape_html_text(value)}">'

def ext_meta_subtitle(value):
    """Membuat tag HTML <meta name='subtitle'> siap sisip."""
    return f'<meta name="subtitle" content="{escape_html_text(value)}">'

def ext_meta_target(value):
    """Membuat tag HTML <meta name='target'> siap sisip."""
    return f'<meta name="target" content="{escape_html_text(value)}">'

def ext_meta_handheldfriendly(value):
    """Membuat tag HTML <meta name='handheldfriendly'> siap sisip."""
    return f'<meta name="handheldfriendly" content="{escape_html_text(value)}">'

def ext_meta_mobileoptimized(value):
    """Membuat tag HTML <meta name='mobileoptimized'> siap sisip."""
    return f'<meta name="mobileoptimized" content="{escape_html_text(value)}">'

def ext_meta_format_detection(value):
    """Membuat tag HTML <meta name='format-detection'> siap sisip."""
    return f'<meta name="format-detection" content="{escape_html_text(value)}">'

def ext_meta_apple_mobile_web_app_title(value):
    """Membuat tag HTML <meta name='apple-mobile-web-app-title'> siap sisip."""
    return f'<meta name="apple-mobile-web-app-title" content="{escape_html_text(value)}">'

def ext_meta_apple_mobile_web_app_capable(value):
    """Membuat tag HTML <meta name='apple-mobile-web-app-capable'> siap sisip."""
    return f'<meta name="apple-mobile-web-app-capable" content="{escape_html_text(value)}">'

def ext_meta_msapplication_tilecolor(value):
    """Membuat tag HTML <meta name='msapplication-tilecolor'> siap sisip."""
    return f'<meta name="msapplication-tilecolor" content="{escape_html_text(value)}">'

def ext_meta_msapplication_config(value):
    """Membuat tag HTML <meta name='msapplication-config'> siap sisip."""
    return f'<meta name="msapplication-config" content="{escape_html_text(value)}">'

def ext_meta_news_keywords(value):
    """Membuat tag HTML <meta name='news-keywords'> siap sisip."""
    return f'<meta name="news-keywords" content="{escape_html_text(value)}">'

def ext_meta_syndication_source(value):
    """Membuat tag HTML <meta name='syndication-source'> siap sisip."""
    return f'<meta name="syndication-source" content="{escape_html_text(value)}">'

def ext_meta_original_source(value):
    """Membuat tag HTML <meta name='original-source'> siap sisip."""
    return f'<meta name="original-source" content="{escape_html_text(value)}">'

def ext_meta_article_id(value):
    """Membuat tag HTML <meta name='article-id'> siap sisip."""
    return f'<meta name="article-id" content="{escape_html_text(value)}">'

def ext_meta_pubdate(value):
    """Membuat tag HTML <meta name='pubdate'> siap sisip."""
    return f'<meta name="pubdate" content="{escape_html_text(value)}">'

def ext_meta_lastmod(value):
    """Membuat tag HTML <meta name='lastmod'> siap sisip."""
    return f'<meta name="lastmod" content="{escape_html_text(value)}">'

def ext_meta_revision(value):
    """Membuat tag HTML <meta name='revision'> siap sisip."""
    return f'<meta name="revision" content="{escape_html_text(value)}">'

def ext_meta_version(value):
    """Membuat tag HTML <meta name='version'> siap sisip."""
    return f'<meta name="version" content="{escape_html_text(value)}">'

def ext_meta_viewport_fit(value):
    """Membuat tag HTML <meta name='viewport-fit'> siap sisip."""
    return f'<meta name="viewport-fit" content="{escape_html_text(value)}">'

def ext_meta_color_scheme(value):
    """Membuat tag HTML <meta name='color-scheme'> siap sisip."""
    return f'<meta name="color-scheme" content="{escape_html_text(value)}">'

def ext_meta_supported_color_schemes(value):
    """Membuat tag HTML <meta name='supported-color-schemes'> siap sisip."""
    return f'<meta name="supported-color-schemes" content="{escape_html_text(value)}">'

def ext_meta_publisher(value):
    """Membuat tag HTML <meta name='publisher'> siap sisip."""
    return f'<meta name="publisher" content="{escape_html_text(value)}">'

def ext_meta_edition(value):
    """Membuat tag HTML <meta name='edition'> siap sisip."""
    return f'<meta name="edition" content="{escape_html_text(value)}">'

# --- Grup 10: Sitemap Priority Helpers (451-500) ---
def ext_sitemap_url_p002(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.02."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.02</priority></url>"

def ext_sitemap_url_p004(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.04."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.04</priority></url>"

def ext_sitemap_url_p006(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.06."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.06</priority></url>"

def ext_sitemap_url_p008(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.08."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.08</priority></url>"

def ext_sitemap_url_p010(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.10."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.10</priority></url>"

def ext_sitemap_url_p012(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.12."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.12</priority></url>"

def ext_sitemap_url_p014(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.14."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.14</priority></url>"

def ext_sitemap_url_p016(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.16."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.16</priority></url>"

def ext_sitemap_url_p018(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.18."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.18</priority></url>"

def ext_sitemap_url_p020(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.20."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.20</priority></url>"

def ext_sitemap_url_p022(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.22."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.22</priority></url>"

def ext_sitemap_url_p024(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.24."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.24</priority></url>"

def ext_sitemap_url_p026(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.26."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.26</priority></url>"

def ext_sitemap_url_p028(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.28."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.28</priority></url>"

def ext_sitemap_url_p030(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.30."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.30</priority></url>"

def ext_sitemap_url_p032(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.32."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.32</priority></url>"

def ext_sitemap_url_p034(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.34."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.34</priority></url>"

def ext_sitemap_url_p036(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.36."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.36</priority></url>"

def ext_sitemap_url_p038(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.38."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.38</priority></url>"

def ext_sitemap_url_p040(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.40."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.40</priority></url>"

def ext_sitemap_url_p042(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.42."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.42</priority></url>"

def ext_sitemap_url_p044(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.44."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.44</priority></url>"

def ext_sitemap_url_p046(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.46."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.46</priority></url>"

def ext_sitemap_url_p048(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.48."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.48</priority></url>"

def ext_sitemap_url_p050(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.50."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.50</priority></url>"

def ext_sitemap_url_p052(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.52."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.52</priority></url>"

def ext_sitemap_url_p054(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.54."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.54</priority></url>"

def ext_sitemap_url_p056(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.56."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.56</priority></url>"

def ext_sitemap_url_p058(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.58."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.58</priority></url>"

def ext_sitemap_url_p060(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.60."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.60</priority></url>"

def ext_sitemap_url_p062(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.62."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.62</priority></url>"

def ext_sitemap_url_p064(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.64."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.64</priority></url>"

def ext_sitemap_url_p066(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.66."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.66</priority></url>"

def ext_sitemap_url_p068(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.68."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.68</priority></url>"

def ext_sitemap_url_p070(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.70."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.70</priority></url>"

def ext_sitemap_url_p072(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.72."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.72</priority></url>"

def ext_sitemap_url_p074(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.74."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.74</priority></url>"

def ext_sitemap_url_p076(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.76."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.76</priority></url>"

def ext_sitemap_url_p078(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.78."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.78</priority></url>"

def ext_sitemap_url_p080(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.80."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.80</priority></url>"

def ext_sitemap_url_p082(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.82."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.82</priority></url>"

def ext_sitemap_url_p084(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.84."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.84</priority></url>"

def ext_sitemap_url_p086(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.86."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.86</priority></url>"

def ext_sitemap_url_p088(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.88."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.88</priority></url>"

def ext_sitemap_url_p090(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.90."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.90</priority></url>"

def ext_sitemap_url_p092(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.92."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.92</priority></url>"

def ext_sitemap_url_p094(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.94."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.94</priority></url>"

def ext_sitemap_url_p096(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.96."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.96</priority></url>"

def ext_sitemap_url_p098(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 0.98."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>0.98</priority></url>"

def ext_sitemap_url_p100(loc, lastmod=None, changefreq="daily"):
    """Membuat entri <url> sitemap dengan prioritas tetap 1.00."""
    lm = f"<lastmod>{xml_escape(str(lastmod))}</lastmod>" if lastmod else ""
    return f"  <url><loc>{xml_escape(str(loc))}</loc>{lm}<changefreq>{changefreq}</changefreq><priority>1.00</priority></url>"

# --- Grup 11: Batch & List Chunkers (501-550) ---
def ext_chunk_size_2(items):
    """Memecah sequence menjadi batch berukuran 2 item."""
    seq = list(items or [])
    return [seq[j : j + 2] for j in range(0, len(seq), 2)]

def ext_chunk_size_4(items):
    """Memecah sequence menjadi batch berukuran 4 item."""
    seq = list(items or [])
    return [seq[j : j + 4] for j in range(0, len(seq), 4)]

def ext_chunk_size_6(items):
    """Memecah sequence menjadi batch berukuran 6 item."""
    seq = list(items or [])
    return [seq[j : j + 6] for j in range(0, len(seq), 6)]

def ext_chunk_size_8(items):
    """Memecah sequence menjadi batch berukuran 8 item."""
    seq = list(items or [])
    return [seq[j : j + 8] for j in range(0, len(seq), 8)]

def ext_chunk_size_10(items):
    """Memecah sequence menjadi batch berukuran 10 item."""
    seq = list(items or [])
    return [seq[j : j + 10] for j in range(0, len(seq), 10)]

def ext_chunk_size_12(items):
    """Memecah sequence menjadi batch berukuran 12 item."""
    seq = list(items or [])
    return [seq[j : j + 12] for j in range(0, len(seq), 12)]

def ext_chunk_size_14(items):
    """Memecah sequence menjadi batch berukuran 14 item."""
    seq = list(items or [])
    return [seq[j : j + 14] for j in range(0, len(seq), 14)]

def ext_chunk_size_16(items):
    """Memecah sequence menjadi batch berukuran 16 item."""
    seq = list(items or [])
    return [seq[j : j + 16] for j in range(0, len(seq), 16)]

def ext_chunk_size_18(items):
    """Memecah sequence menjadi batch berukuran 18 item."""
    seq = list(items or [])
    return [seq[j : j + 18] for j in range(0, len(seq), 18)]

def ext_chunk_size_20(items):
    """Memecah sequence menjadi batch berukuran 20 item."""
    seq = list(items or [])
    return [seq[j : j + 20] for j in range(0, len(seq), 20)]

def ext_chunk_size_22(items):
    """Memecah sequence menjadi batch berukuran 22 item."""
    seq = list(items or [])
    return [seq[j : j + 22] for j in range(0, len(seq), 22)]

def ext_chunk_size_24(items):
    """Memecah sequence menjadi batch berukuran 24 item."""
    seq = list(items or [])
    return [seq[j : j + 24] for j in range(0, len(seq), 24)]

def ext_chunk_size_26(items):
    """Memecah sequence menjadi batch berukuran 26 item."""
    seq = list(items or [])
    return [seq[j : j + 26] for j in range(0, len(seq), 26)]

def ext_chunk_size_28(items):
    """Memecah sequence menjadi batch berukuran 28 item."""
    seq = list(items or [])
    return [seq[j : j + 28] for j in range(0, len(seq), 28)]

def ext_chunk_size_30(items):
    """Memecah sequence menjadi batch berukuran 30 item."""
    seq = list(items or [])
    return [seq[j : j + 30] for j in range(0, len(seq), 30)]

def ext_chunk_size_32(items):
    """Memecah sequence menjadi batch berukuran 32 item."""
    seq = list(items or [])
    return [seq[j : j + 32] for j in range(0, len(seq), 32)]

def ext_chunk_size_34(items):
    """Memecah sequence menjadi batch berukuran 34 item."""
    seq = list(items or [])
    return [seq[j : j + 34] for j in range(0, len(seq), 34)]

def ext_chunk_size_36(items):
    """Memecah sequence menjadi batch berukuran 36 item."""
    seq = list(items or [])
    return [seq[j : j + 36] for j in range(0, len(seq), 36)]

def ext_chunk_size_38(items):
    """Memecah sequence menjadi batch berukuran 38 item."""
    seq = list(items or [])
    return [seq[j : j + 38] for j in range(0, len(seq), 38)]

def ext_chunk_size_40(items):
    """Memecah sequence menjadi batch berukuran 40 item."""
    seq = list(items or [])
    return [seq[j : j + 40] for j in range(0, len(seq), 40)]

def ext_chunk_size_42(items):
    """Memecah sequence menjadi batch berukuran 42 item."""
    seq = list(items or [])
    return [seq[j : j + 42] for j in range(0, len(seq), 42)]

def ext_chunk_size_44(items):
    """Memecah sequence menjadi batch berukuran 44 item."""
    seq = list(items or [])
    return [seq[j : j + 44] for j in range(0, len(seq), 44)]

def ext_chunk_size_46(items):
    """Memecah sequence menjadi batch berukuran 46 item."""
    seq = list(items or [])
    return [seq[j : j + 46] for j in range(0, len(seq), 46)]

def ext_chunk_size_48(items):
    """Memecah sequence menjadi batch berukuran 48 item."""
    seq = list(items or [])
    return [seq[j : j + 48] for j in range(0, len(seq), 48)]

def ext_chunk_size_50(items):
    """Memecah sequence menjadi batch berukuran 50 item."""
    seq = list(items or [])
    return [seq[j : j + 50] for j in range(0, len(seq), 50)]

def ext_chunk_size_52(items):
    """Memecah sequence menjadi batch berukuran 52 item."""
    seq = list(items or [])
    return [seq[j : j + 52] for j in range(0, len(seq), 52)]

def ext_chunk_size_54(items):
    """Memecah sequence menjadi batch berukuran 54 item."""
    seq = list(items or [])
    return [seq[j : j + 54] for j in range(0, len(seq), 54)]

def ext_chunk_size_56(items):
    """Memecah sequence menjadi batch berukuran 56 item."""
    seq = list(items or [])
    return [seq[j : j + 56] for j in range(0, len(seq), 56)]

def ext_chunk_size_58(items):
    """Memecah sequence menjadi batch berukuran 58 item."""
    seq = list(items or [])
    return [seq[j : j + 58] for j in range(0, len(seq), 58)]

def ext_chunk_size_60(items):
    """Memecah sequence menjadi batch berukuran 60 item."""
    seq = list(items or [])
    return [seq[j : j + 60] for j in range(0, len(seq), 60)]

def ext_chunk_size_62(items):
    """Memecah sequence menjadi batch berukuran 62 item."""
    seq = list(items or [])
    return [seq[j : j + 62] for j in range(0, len(seq), 62)]

def ext_chunk_size_64(items):
    """Memecah sequence menjadi batch berukuran 64 item."""
    seq = list(items or [])
    return [seq[j : j + 64] for j in range(0, len(seq), 64)]

def ext_chunk_size_66(items):
    """Memecah sequence menjadi batch berukuran 66 item."""
    seq = list(items or [])
    return [seq[j : j + 66] for j in range(0, len(seq), 66)]

def ext_chunk_size_68(items):
    """Memecah sequence menjadi batch berukuran 68 item."""
    seq = list(items or [])
    return [seq[j : j + 68] for j in range(0, len(seq), 68)]

def ext_chunk_size_70(items):
    """Memecah sequence menjadi batch berukuran 70 item."""
    seq = list(items or [])
    return [seq[j : j + 70] for j in range(0, len(seq), 70)]

def ext_chunk_size_72(items):
    """Memecah sequence menjadi batch berukuran 72 item."""
    seq = list(items or [])
    return [seq[j : j + 72] for j in range(0, len(seq), 72)]

def ext_chunk_size_74(items):
    """Memecah sequence menjadi batch berukuran 74 item."""
    seq = list(items or [])
    return [seq[j : j + 74] for j in range(0, len(seq), 74)]

def ext_chunk_size_76(items):
    """Memecah sequence menjadi batch berukuran 76 item."""
    seq = list(items or [])
    return [seq[j : j + 76] for j in range(0, len(seq), 76)]

def ext_chunk_size_78(items):
    """Memecah sequence menjadi batch berukuran 78 item."""
    seq = list(items or [])
    return [seq[j : j + 78] for j in range(0, len(seq), 78)]

def ext_chunk_size_80(items):
    """Memecah sequence menjadi batch berukuran 80 item."""
    seq = list(items or [])
    return [seq[j : j + 80] for j in range(0, len(seq), 80)]

def ext_chunk_size_82(items):
    """Memecah sequence menjadi batch berukuran 82 item."""
    seq = list(items or [])
    return [seq[j : j + 82] for j in range(0, len(seq), 82)]

def ext_chunk_size_84(items):
    """Memecah sequence menjadi batch berukuran 84 item."""
    seq = list(items or [])
    return [seq[j : j + 84] for j in range(0, len(seq), 84)]

def ext_chunk_size_86(items):
    """Memecah sequence menjadi batch berukuran 86 item."""
    seq = list(items or [])
    return [seq[j : j + 86] for j in range(0, len(seq), 86)]

def ext_chunk_size_88(items):
    """Memecah sequence menjadi batch berukuran 88 item."""
    seq = list(items or [])
    return [seq[j : j + 88] for j in range(0, len(seq), 88)]

def ext_chunk_size_90(items):
    """Memecah sequence menjadi batch berukuran 90 item."""
    seq = list(items or [])
    return [seq[j : j + 90] for j in range(0, len(seq), 90)]

def ext_chunk_size_92(items):
    """Memecah sequence menjadi batch berukuran 92 item."""
    seq = list(items or [])
    return [seq[j : j + 92] for j in range(0, len(seq), 92)]

def ext_chunk_size_94(items):
    """Memecah sequence menjadi batch berukuran 94 item."""
    seq = list(items or [])
    return [seq[j : j + 94] for j in range(0, len(seq), 94)]

def ext_chunk_size_96(items):
    """Memecah sequence menjadi batch berukuran 96 item."""
    seq = list(items or [])
    return [seq[j : j + 96] for j in range(0, len(seq), 96)]

def ext_chunk_size_98(items):
    """Memecah sequence menjadi batch berukuran 98 item."""
    seq = list(items or [])
    return [seq[j : j + 98] for j in range(0, len(seq), 98)]

def ext_chunk_size_100(items):
    """Memecah sequence menjadi batch berukuran 100 item."""
    seq = list(items or [])
    return [seq[j : j + 100] for j in range(0, len(seq), 100)]

# --- Grup 12: Top-N & Tail Slice Helpers (551-600) ---
def ext_list_top_1(items):
    """Mengambil 1 elemen pertama dari sebuah iterable."""
    return list(items or [])[:1]

def ext_list_top_2(items):
    """Mengambil 2 elemen pertama dari sebuah iterable."""
    return list(items or [])[:2]

def ext_list_top_3(items):
    """Mengambil 3 elemen pertama dari sebuah iterable."""
    return list(items or [])[:3]

def ext_list_top_4(items):
    """Mengambil 4 elemen pertama dari sebuah iterable."""
    return list(items or [])[:4]

def ext_list_top_5(items):
    """Mengambil 5 elemen pertama dari sebuah iterable."""
    return list(items or [])[:5]

def ext_list_top_6(items):
    """Mengambil 6 elemen pertama dari sebuah iterable."""
    return list(items or [])[:6]

def ext_list_top_7(items):
    """Mengambil 7 elemen pertama dari sebuah iterable."""
    return list(items or [])[:7]

def ext_list_top_8(items):
    """Mengambil 8 elemen pertama dari sebuah iterable."""
    return list(items or [])[:8]

def ext_list_top_9(items):
    """Mengambil 9 elemen pertama dari sebuah iterable."""
    return list(items or [])[:9]

def ext_list_top_10(items):
    """Mengambil 10 elemen pertama dari sebuah iterable."""
    return list(items or [])[:10]

def ext_list_top_11(items):
    """Mengambil 11 elemen pertama dari sebuah iterable."""
    return list(items or [])[:11]

def ext_list_top_12(items):
    """Mengambil 12 elemen pertama dari sebuah iterable."""
    return list(items or [])[:12]

def ext_list_top_13(items):
    """Mengambil 13 elemen pertama dari sebuah iterable."""
    return list(items or [])[:13]

def ext_list_top_14(items):
    """Mengambil 14 elemen pertama dari sebuah iterable."""
    return list(items or [])[:14]

def ext_list_top_15(items):
    """Mengambil 15 elemen pertama dari sebuah iterable."""
    return list(items or [])[:15]

def ext_list_top_16(items):
    """Mengambil 16 elemen pertama dari sebuah iterable."""
    return list(items or [])[:16]

def ext_list_top_17(items):
    """Mengambil 17 elemen pertama dari sebuah iterable."""
    return list(items or [])[:17]

def ext_list_top_18(items):
    """Mengambil 18 elemen pertama dari sebuah iterable."""
    return list(items or [])[:18]

def ext_list_top_19(items):
    """Mengambil 19 elemen pertama dari sebuah iterable."""
    return list(items or [])[:19]

def ext_list_top_20(items):
    """Mengambil 20 elemen pertama dari sebuah iterable."""
    return list(items or [])[:20]

def ext_list_top_21(items):
    """Mengambil 21 elemen pertama dari sebuah iterable."""
    return list(items or [])[:21]

def ext_list_top_22(items):
    """Mengambil 22 elemen pertama dari sebuah iterable."""
    return list(items or [])[:22]

def ext_list_top_23(items):
    """Mengambil 23 elemen pertama dari sebuah iterable."""
    return list(items or [])[:23]

def ext_list_top_24(items):
    """Mengambil 24 elemen pertama dari sebuah iterable."""
    return list(items or [])[:24]

def ext_list_top_25(items):
    """Mengambil 25 elemen pertama dari sebuah iterable."""
    return list(items or [])[:25]

def ext_list_top_26(items):
    """Mengambil 26 elemen pertama dari sebuah iterable."""
    return list(items or [])[:26]

def ext_list_top_27(items):
    """Mengambil 27 elemen pertama dari sebuah iterable."""
    return list(items or [])[:27]

def ext_list_top_28(items):
    """Mengambil 28 elemen pertama dari sebuah iterable."""
    return list(items or [])[:28]

def ext_list_top_29(items):
    """Mengambil 29 elemen pertama dari sebuah iterable."""
    return list(items or [])[:29]

def ext_list_top_30(items):
    """Mengambil 30 elemen pertama dari sebuah iterable."""
    return list(items or [])[:30]

def ext_list_top_31(items):
    """Mengambil 31 elemen pertama dari sebuah iterable."""
    return list(items or [])[:31]

def ext_list_top_32(items):
    """Mengambil 32 elemen pertama dari sebuah iterable."""
    return list(items or [])[:32]

def ext_list_top_33(items):
    """Mengambil 33 elemen pertama dari sebuah iterable."""
    return list(items or [])[:33]

def ext_list_top_34(items):
    """Mengambil 34 elemen pertama dari sebuah iterable."""
    return list(items or [])[:34]

def ext_list_top_35(items):
    """Mengambil 35 elemen pertama dari sebuah iterable."""
    return list(items or [])[:35]

def ext_list_top_36(items):
    """Mengambil 36 elemen pertama dari sebuah iterable."""
    return list(items or [])[:36]

def ext_list_top_37(items):
    """Mengambil 37 elemen pertama dari sebuah iterable."""
    return list(items or [])[:37]

def ext_list_top_38(items):
    """Mengambil 38 elemen pertama dari sebuah iterable."""
    return list(items or [])[:38]

def ext_list_top_39(items):
    """Mengambil 39 elemen pertama dari sebuah iterable."""
    return list(items or [])[:39]

def ext_list_top_40(items):
    """Mengambil 40 elemen pertama dari sebuah iterable."""
    return list(items or [])[:40]

def ext_list_top_41(items):
    """Mengambil 41 elemen pertama dari sebuah iterable."""
    return list(items or [])[:41]

def ext_list_top_42(items):
    """Mengambil 42 elemen pertama dari sebuah iterable."""
    return list(items or [])[:42]

def ext_list_top_43(items):
    """Mengambil 43 elemen pertama dari sebuah iterable."""
    return list(items or [])[:43]

def ext_list_top_44(items):
    """Mengambil 44 elemen pertama dari sebuah iterable."""
    return list(items or [])[:44]

def ext_list_top_45(items):
    """Mengambil 45 elemen pertama dari sebuah iterable."""
    return list(items or [])[:45]

def ext_list_top_46(items):
    """Mengambil 46 elemen pertama dari sebuah iterable."""
    return list(items or [])[:46]

def ext_list_top_47(items):
    """Mengambil 47 elemen pertama dari sebuah iterable."""
    return list(items or [])[:47]

def ext_list_top_48(items):
    """Mengambil 48 elemen pertama dari sebuah iterable."""
    return list(items or [])[:48]

def ext_list_top_49(items):
    """Mengambil 49 elemen pertama dari sebuah iterable."""
    return list(items or [])[:49]

def ext_list_top_50(items):
    """Mengambil 50 elemen pertama dari sebuah iterable."""
    return list(items or [])[:50]

# --- Grup 13: URL Extension Checkers (601-650) ---
def ext_url_is_html(url):
    """Mengecek apakah path URL berakhiran .html."""
    return urlparse(str(url or "")).path.lower().endswith(".html")

def ext_url_is_htm(url):
    """Mengecek apakah path URL berakhiran .htm."""
    return urlparse(str(url or "")).path.lower().endswith(".htm")

def ext_url_is_xml(url):
    """Mengecek apakah path URL berakhiran .xml."""
    return urlparse(str(url or "")).path.lower().endswith(".xml")

def ext_url_is_json(url):
    """Mengecek apakah path URL berakhiran .json."""
    return urlparse(str(url or "")).path.lower().endswith(".json")

def ext_url_is_jsonl(url):
    """Mengecek apakah path URL berakhiran .jsonl."""
    return urlparse(str(url or "")).path.lower().endswith(".jsonl")

def ext_url_is_txt(url):
    """Mengecek apakah path URL berakhiran .txt."""
    return urlparse(str(url or "")).path.lower().endswith(".txt")

def ext_url_is_csv(url):
    """Mengecek apakah path URL berakhiran .csv."""
    return urlparse(str(url or "")).path.lower().endswith(".csv")

def ext_url_is_tsv(url):
    """Mengecek apakah path URL berakhiran .tsv."""
    return urlparse(str(url or "")).path.lower().endswith(".tsv")

def ext_url_is_md(url):
    """Mengecek apakah path URL berakhiran .md."""
    return urlparse(str(url or "")).path.lower().endswith(".md")

def ext_url_is_pdf(url):
    """Mengecek apakah path URL berakhiran .pdf."""
    return urlparse(str(url or "")).path.lower().endswith(".pdf")

def ext_url_is_doc(url):
    """Mengecek apakah path URL berakhiran .doc."""
    return urlparse(str(url or "")).path.lower().endswith(".doc")

def ext_url_is_docx(url):
    """Mengecek apakah path URL berakhiran .docx."""
    return urlparse(str(url or "")).path.lower().endswith(".docx")

def ext_url_is_xls(url):
    """Mengecek apakah path URL berakhiran .xls."""
    return urlparse(str(url or "")).path.lower().endswith(".xls")

def ext_url_is_xlsx(url):
    """Mengecek apakah path URL berakhiran .xlsx."""
    return urlparse(str(url or "")).path.lower().endswith(".xlsx")

def ext_url_is_ppt(url):
    """Mengecek apakah path URL berakhiran .ppt."""
    return urlparse(str(url or "")).path.lower().endswith(".ppt")

def ext_url_is_pptx(url):
    """Mengecek apakah path URL berakhiran .pptx."""
    return urlparse(str(url or "")).path.lower().endswith(".pptx")

def ext_url_is_rss(url):
    """Mengecek apakah path URL berakhiran .rss."""
    return urlparse(str(url or "")).path.lower().endswith(".rss")

def ext_url_is_atom(url):
    """Mengecek apakah path URL berakhiran .atom."""
    return urlparse(str(url or "")).path.lower().endswith(".atom")

def ext_url_is_opml(url):
    """Mengecek apakah path URL berakhiran .opml."""
    return urlparse(str(url or "")).path.lower().endswith(".opml")

def ext_url_is_ico(url):
    """Mengecek apakah path URL berakhiran .ico."""
    return urlparse(str(url or "")).path.lower().endswith(".ico")

def ext_url_is_png(url):
    """Mengecek apakah path URL berakhiran .png."""
    return urlparse(str(url or "")).path.lower().endswith(".png")

def ext_url_is_jpg(url):
    """Mengecek apakah path URL berakhiran .jpg."""
    return urlparse(str(url or "")).path.lower().endswith(".jpg")

def ext_url_is_jpeg(url):
    """Mengecek apakah path URL berakhiran .jpeg."""
    return urlparse(str(url or "")).path.lower().endswith(".jpeg")

def ext_url_is_gif(url):
    """Mengecek apakah path URL berakhiran .gif."""
    return urlparse(str(url or "")).path.lower().endswith(".gif")

def ext_url_is_webp(url):
    """Mengecek apakah path URL berakhiran .webp."""
    return urlparse(str(url or "")).path.lower().endswith(".webp")

def ext_url_is_svg(url):
    """Mengecek apakah path URL berakhiran .svg."""
    return urlparse(str(url or "")).path.lower().endswith(".svg")

def ext_url_is_bmp(url):
    """Mengecek apakah path URL berakhiran .bmp."""
    return urlparse(str(url or "")).path.lower().endswith(".bmp")

def ext_url_is_avif(url):
    """Mengecek apakah path URL berakhiran .avif."""
    return urlparse(str(url or "")).path.lower().endswith(".avif")

def ext_url_is_mp4(url):
    """Mengecek apakah path URL berakhiran .mp4."""
    return urlparse(str(url or "")).path.lower().endswith(".mp4")

def ext_url_is_webm(url):
    """Mengecek apakah path URL berakhiran .webm."""
    return urlparse(str(url or "")).path.lower().endswith(".webm")

def ext_url_is_mp3(url):
    """Mengecek apakah path URL berakhiran .mp3."""
    return urlparse(str(url or "")).path.lower().endswith(".mp3")

def ext_url_is_wav(url):
    """Mengecek apakah path URL berakhiran .wav."""
    return urlparse(str(url or "")).path.lower().endswith(".wav")

def ext_url_is_ogg(url):
    """Mengecek apakah path URL berakhiran .ogg."""
    return urlparse(str(url or "")).path.lower().endswith(".ogg")

def ext_url_is_m4a(url):
    """Mengecek apakah path URL berakhiran .m4a."""
    return urlparse(str(url or "")).path.lower().endswith(".m4a")

def ext_url_is_zip(url):
    """Mengecek apakah path URL berakhiran .zip."""
    return urlparse(str(url or "")).path.lower().endswith(".zip")

def ext_url_is_gz(url):
    """Mengecek apakah path URL berakhiran .gz."""
    return urlparse(str(url or "")).path.lower().endswith(".gz")

def ext_url_is_tar(url):
    """Mengecek apakah path URL berakhiran .tar."""
    return urlparse(str(url or "")).path.lower().endswith(".tar")

def ext_url_is_rar(url):
    """Mengecek apakah path URL berakhiran .rar."""
    return urlparse(str(url or "")).path.lower().endswith(".rar")

def ext_url_is_7z(url):
    """Mengecek apakah path URL berakhiran .7z."""
    return urlparse(str(url or "")).path.lower().endswith(".7z")

def ext_url_is_css(url):
    """Mengecek apakah path URL berakhiran .css."""
    return urlparse(str(url or "")).path.lower().endswith(".css")

def ext_url_is_js(url):
    """Mengecek apakah path URL berakhiran .js."""
    return urlparse(str(url or "")).path.lower().endswith(".js")

def ext_url_is_mjs(url):
    """Mengecek apakah path URL berakhiran .mjs."""
    return urlparse(str(url or "")).path.lower().endswith(".mjs")

def ext_url_is_ts(url):
    """Mengecek apakah path URL berakhiran .ts."""
    return urlparse(str(url or "")).path.lower().endswith(".ts")

def ext_url_is_py(url):
    """Mengecek apakah path URL berakhiran .py."""
    return urlparse(str(url or "")).path.lower().endswith(".py")

def ext_url_is_php(url):
    """Mengecek apakah path URL berakhiran .php."""
    return urlparse(str(url or "")).path.lower().endswith(".php")

def ext_url_is_asp(url):
    """Mengecek apakah path URL berakhiran .asp."""
    return urlparse(str(url or "")).path.lower().endswith(".asp")

def ext_url_is_jsp(url):
    """Mengecek apakah path URL berakhiran .jsp."""
    return urlparse(str(url or "")).path.lower().endswith(".jsp")

def ext_url_is_woff(url):
    """Mengecek apakah path URL berakhiran .woff."""
    return urlparse(str(url or "")).path.lower().endswith(".woff")

def ext_url_is_woff2(url):
    """Mengecek apakah path URL berakhiran .woff2."""
    return urlparse(str(url or "")).path.lower().endswith(".woff2")

def ext_url_is_ttf(url):
    """Mengecek apakah path URL berakhiran .ttf."""
    return urlparse(str(url or "")).path.lower().endswith(".ttf")

# --- Grup 14: Character & Pattern Strippers (651-700) ---
def ext_strip_digits(text):
    """Menghapus semua angka dari teks."""
    return re.sub(r"\\d+", "", str(text or ""))

def ext_strip_letters(text):
    """Menghapus semua huruf ASCII dari teks."""
    return re.sub(r"[a-zA-Z]+", "", str(text or ""))

def ext_strip_punct(text):
    """Menghapus semua tanda baca dari teks."""
    return re.sub(r"[^\\w\\s]", "", str(text or ""))

def ext_strip_spaces(text):
    """Menghapus semua spasi/whitespace dari teks."""
    return re.sub(r"\\s+", "", str(text or ""))

def ext_strip_tabs(text):
    """Menghapus semua tab dari teks."""
    return re.sub(r"\\t+", "", str(text or ""))

def ext_strip_newlines(text):
    """Menghapus semua baris baru dari teks."""
    return re.sub(r"[\\r\\n]+", "", str(text or ""))

def ext_strip_brackets(text):
    """Menghapus semua kurung siku dari teks."""
    return re.sub(r"[\\[\\]]", "", str(text or ""))

def ext_strip_parens(text):
    """Menghapus semua kurung biasa dari teks."""
    return re.sub(r"[()]", "", str(text or ""))

def ext_strip_braces(text):
    """Menghapus semua kurung kurawal dari teks."""
    return re.sub(r"[{}]", "", str(text or ""))

def ext_strip_angle(text):
    """Menghapus semua kurung sudut dari teks."""
    return re.sub(r"[<>]", "", str(text or ""))

def ext_strip_slashes(text):
    """Menghapus semua garis miring dari teks."""
    return re.sub(r"[/\\\\]+", "", str(text or ""))

def ext_strip_pipes(text):
    """Menghapus semua karakter pipe dari teks."""
    return re.sub(r"\\|+", "", str(text or ""))

def ext_strip_hashes(text):
    """Menghapus semua tanda pagar dari teks."""
    return re.sub(r"#+", "", str(text or ""))

def ext_strip_stars(text):
    """Menghapus semua tanda bintang dari teks."""
    return re.sub(r"\\*+", "", str(text or ""))

def ext_strip_plus(text):
    """Menghapus semua tanda tambah dari teks."""
    return re.sub(r"\\++", "", str(text or ""))

def ext_strip_equals(text):
    """Menghapus semua tanda sama dengan dari teks."""
    return re.sub(r"=+", "", str(text or ""))

def ext_strip_underscores(text):
    """Menghapus semua underscore dari teks."""
    return re.sub(r"_+", "", str(text or ""))

def ext_strip_hyphens(text):
    """Menghapus semua tanda hubung dari teks."""
    return re.sub(r"-+", "", str(text or ""))

def ext_strip_quotes(text):
    """Menghapus semua tanda kutip dari teks."""
    return re.sub(r"[\"']", "", str(text or ""))

def ext_strip_commas(text):
    """Menghapus semua koma dari teks."""
    return re.sub(r",+", "", str(text or ""))

def ext_strip_colons(text):
    """Menghapus semua titik dua dari teks."""
    return re.sub(r":+", "", str(text or ""))

def ext_strip_semicolons(text):
    """Menghapus semua titik koma dari teks."""
    return re.sub(r";+", "", str(text or ""))

def ext_strip_periods(text):
    """Menghapus semua titik dari teks."""
    return re.sub(r"\\.+", "", str(text or ""))

def ext_strip_bangs(text):
    """Menghapus semua tanda seru dari teks."""
    return re.sub(r"!+", "", str(text or ""))

def ext_strip_questions(text):
    """Menghapus semua tanda tanya dari teks."""
    return re.sub(r"\\?+", "", str(text or ""))

def ext_count_digits(text):
    """Menghitung kemunculan pola angka pada teks."""
    return len(re.findall(r"\\d+", str(text or "")))

def ext_count_letters(text):
    """Menghitung kemunculan pola huruf ASCII pada teks."""
    return len(re.findall(r"[a-zA-Z]+", str(text or "")))

def ext_count_punct(text):
    """Menghitung kemunculan pola tanda baca pada teks."""
    return len(re.findall(r"[^\\w\\s]", str(text or "")))

def ext_count_spaces(text):
    """Menghitung kemunculan pola spasi/whitespace pada teks."""
    return len(re.findall(r"\\s+", str(text or "")))

def ext_count_tabs(text):
    """Menghitung kemunculan pola tab pada teks."""
    return len(re.findall(r"\\t+", str(text or "")))

def ext_count_newlines(text):
    """Menghitung kemunculan pola baris baru pada teks."""
    return len(re.findall(r"[\\r\\n]+", str(text or "")))

def ext_count_brackets(text):
    """Menghitung kemunculan pola kurung siku pada teks."""
    return len(re.findall(r"[\\[\\]]", str(text or "")))

def ext_count_parens(text):
    """Menghitung kemunculan pola kurung biasa pada teks."""
    return len(re.findall(r"[()]", str(text or "")))

def ext_count_braces(text):
    """Menghitung kemunculan pola kurung kurawal pada teks."""
    return len(re.findall(r"[{}]", str(text or "")))

def ext_count_angle(text):
    """Menghitung kemunculan pola kurung sudut pada teks."""
    return len(re.findall(r"[<>]", str(text or "")))

def ext_count_slashes(text):
    """Menghitung kemunculan pola garis miring pada teks."""
    return len(re.findall(r"[/\\\\]+", str(text or "")))

def ext_count_pipes(text):
    """Menghitung kemunculan pola karakter pipe pada teks."""
    return len(re.findall(r"\\|+", str(text or "")))

def ext_count_hashes(text):
    """Menghitung kemunculan pola tanda pagar pada teks."""
    return len(re.findall(r"#+", str(text or "")))

def ext_count_stars(text):
    """Menghitung kemunculan pola tanda bintang pada teks."""
    return len(re.findall(r"\\*+", str(text or "")))

def ext_count_plus(text):
    """Menghitung kemunculan pola tanda tambah pada teks."""
    return len(re.findall(r"\\++", str(text or "")))

def ext_count_equals(text):
    """Menghitung kemunculan pola tanda sama dengan pada teks."""
    return len(re.findall(r"=+", str(text or "")))

def ext_count_underscores(text):
    """Menghitung kemunculan pola underscore pada teks."""
    return len(re.findall(r"_+", str(text or "")))

def ext_count_hyphens(text):
    """Menghitung kemunculan pola tanda hubung pada teks."""
    return len(re.findall(r"-+", str(text or "")))

def ext_count_quotes(text):
    """Menghitung kemunculan pola tanda kutip pada teks."""
    return len(re.findall(r"[\"']", str(text or "")))

def ext_count_commas(text):
    """Menghitung kemunculan pola koma pada teks."""
    return len(re.findall(r",+", str(text or "")))

def ext_count_colons(text):
    """Menghitung kemunculan pola titik dua pada teks."""
    return len(re.findall(r":+", str(text or "")))

def ext_count_semicolons(text):
    """Menghitung kemunculan pola titik koma pada teks."""
    return len(re.findall(r";+", str(text or "")))

def ext_count_periods(text):
    """Menghitung kemunculan pola titik pada teks."""
    return len(re.findall(r"\\.+", str(text or "")))

def ext_count_bangs(text):
    """Menghitung kemunculan pola tanda seru pada teks."""
    return len(re.findall(r"!+", str(text or "")))

def ext_count_questions(text):
    """Menghitung kemunculan pola tanda tanya pada teks."""
    return len(re.findall(r"\\?+", str(text or "")))

# --- Grup 15: Numeric Helpers & Percentage Calculators (701-750) ---
def ext_math_pct_2(value):
    """Menghitung 2% dari nilai numerik."""
    return round(float(value or 0) * 0.02, 4)

def ext_math_pct_4(value):
    """Menghitung 4% dari nilai numerik."""
    return round(float(value or 0) * 0.04, 4)

def ext_math_pct_6(value):
    """Menghitung 6% dari nilai numerik."""
    return round(float(value or 0) * 0.06, 4)

def ext_math_pct_8(value):
    """Menghitung 8% dari nilai numerik."""
    return round(float(value or 0) * 0.08, 4)

def ext_math_pct_10(value):
    """Menghitung 10% dari nilai numerik."""
    return round(float(value or 0) * 0.1, 4)

def ext_math_pct_12(value):
    """Menghitung 12% dari nilai numerik."""
    return round(float(value or 0) * 0.12, 4)

def ext_math_pct_14(value):
    """Menghitung 14% dari nilai numerik."""
    return round(float(value or 0) * 0.14, 4)

def ext_math_pct_16(value):
    """Menghitung 16% dari nilai numerik."""
    return round(float(value or 0) * 0.16, 4)

def ext_math_pct_18(value):
    """Menghitung 18% dari nilai numerik."""
    return round(float(value or 0) * 0.18, 4)

def ext_math_pct_20(value):
    """Menghitung 20% dari nilai numerik."""
    return round(float(value or 0) * 0.2, 4)

def ext_math_pct_22(value):
    """Menghitung 22% dari nilai numerik."""
    return round(float(value or 0) * 0.22, 4)

def ext_math_pct_24(value):
    """Menghitung 24% dari nilai numerik."""
    return round(float(value or 0) * 0.24, 4)

def ext_math_pct_26(value):
    """Menghitung 26% dari nilai numerik."""
    return round(float(value or 0) * 0.26, 4)

def ext_math_pct_28(value):
    """Menghitung 28% dari nilai numerik."""
    return round(float(value or 0) * 0.28, 4)

def ext_math_pct_30(value):
    """Menghitung 30% dari nilai numerik."""
    return round(float(value or 0) * 0.3, 4)

def ext_math_pct_32(value):
    """Menghitung 32% dari nilai numerik."""
    return round(float(value or 0) * 0.32, 4)

def ext_math_pct_34(value):
    """Menghitung 34% dari nilai numerik."""
    return round(float(value or 0) * 0.34, 4)

def ext_math_pct_36(value):
    """Menghitung 36% dari nilai numerik."""
    return round(float(value or 0) * 0.36, 4)

def ext_math_pct_38(value):
    """Menghitung 38% dari nilai numerik."""
    return round(float(value or 0) * 0.38, 4)

def ext_math_pct_40(value):
    """Menghitung 40% dari nilai numerik."""
    return round(float(value or 0) * 0.4, 4)

def ext_math_pct_42(value):
    """Menghitung 42% dari nilai numerik."""
    return round(float(value or 0) * 0.42, 4)

def ext_math_pct_44(value):
    """Menghitung 44% dari nilai numerik."""
    return round(float(value or 0) * 0.44, 4)

def ext_math_pct_46(value):
    """Menghitung 46% dari nilai numerik."""
    return round(float(value or 0) * 0.46, 4)

def ext_math_pct_48(value):
    """Menghitung 48% dari nilai numerik."""
    return round(float(value or 0) * 0.48, 4)

def ext_math_pct_50(value):
    """Menghitung 50% dari nilai numerik."""
    return round(float(value or 0) * 0.5, 4)

def ext_math_pct_52(value):
    """Menghitung 52% dari nilai numerik."""
    return round(float(value or 0) * 0.52, 4)

def ext_math_pct_54(value):
    """Menghitung 54% dari nilai numerik."""
    return round(float(value or 0) * 0.54, 4)

def ext_math_pct_56(value):
    """Menghitung 56% dari nilai numerik."""
    return round(float(value or 0) * 0.56, 4)

def ext_math_pct_58(value):
    """Menghitung 58% dari nilai numerik."""
    return round(float(value or 0) * 0.58, 4)

def ext_math_pct_60(value):
    """Menghitung 60% dari nilai numerik."""
    return round(float(value or 0) * 0.6, 4)

def ext_math_pct_62(value):
    """Menghitung 62% dari nilai numerik."""
    return round(float(value or 0) * 0.62, 4)

def ext_math_pct_64(value):
    """Menghitung 64% dari nilai numerik."""
    return round(float(value or 0) * 0.64, 4)

def ext_math_pct_66(value):
    """Menghitung 66% dari nilai numerik."""
    return round(float(value or 0) * 0.66, 4)

def ext_math_pct_68(value):
    """Menghitung 68% dari nilai numerik."""
    return round(float(value or 0) * 0.68, 4)

def ext_math_pct_70(value):
    """Menghitung 70% dari nilai numerik."""
    return round(float(value or 0) * 0.7, 4)

def ext_math_pct_72(value):
    """Menghitung 72% dari nilai numerik."""
    return round(float(value or 0) * 0.72, 4)

def ext_math_pct_74(value):
    """Menghitung 74% dari nilai numerik."""
    return round(float(value or 0) * 0.74, 4)

def ext_math_pct_76(value):
    """Menghitung 76% dari nilai numerik."""
    return round(float(value or 0) * 0.76, 4)

def ext_math_pct_78(value):
    """Menghitung 78% dari nilai numerik."""
    return round(float(value or 0) * 0.78, 4)

def ext_math_pct_80(value):
    """Menghitung 80% dari nilai numerik."""
    return round(float(value or 0) * 0.8, 4)

def ext_math_pct_82(value):
    """Menghitung 82% dari nilai numerik."""
    return round(float(value or 0) * 0.82, 4)

def ext_math_pct_84(value):
    """Menghitung 84% dari nilai numerik."""
    return round(float(value or 0) * 0.84, 4)

def ext_math_pct_86(value):
    """Menghitung 86% dari nilai numerik."""
    return round(float(value or 0) * 0.86, 4)

def ext_math_pct_88(value):
    """Menghitung 88% dari nilai numerik."""
    return round(float(value or 0) * 0.88, 4)

def ext_math_pct_90(value):
    """Menghitung 90% dari nilai numerik."""
    return round(float(value or 0) * 0.9, 4)

def ext_math_pct_92(value):
    """Menghitung 92% dari nilai numerik."""
    return round(float(value or 0) * 0.92, 4)

def ext_math_pct_94(value):
    """Menghitung 94% dari nilai numerik."""
    return round(float(value or 0) * 0.94, 4)

def ext_math_pct_96(value):
    """Menghitung 96% dari nilai numerik."""
    return round(float(value or 0) * 0.96, 4)

def ext_math_pct_98(value):
    """Menghitung 98% dari nilai numerik."""
    return round(float(value or 0) * 0.98, 4)

def ext_math_pct_100(value):
    """Menghitung 100% dari nilai numerik."""
    return round(float(value or 0) * 1.0, 4)

# --- Grup 16: HTTP Status Validators (751-800) ---
def ext_http_is_100(status_code):
    """Mengecek apakah kode status HTTP bernilai 100."""
    return int(status_code or 0) == 100

def ext_http_is_101(status_code):
    """Mengecek apakah kode status HTTP bernilai 101."""
    return int(status_code or 0) == 101

def ext_http_is_200(status_code):
    """Mengecek apakah kode status HTTP bernilai 200."""
    return int(status_code or 0) == 200

def ext_http_is_201(status_code):
    """Mengecek apakah kode status HTTP bernilai 201."""
    return int(status_code or 0) == 201

def ext_http_is_202(status_code):
    """Mengecek apakah kode status HTTP bernilai 202."""
    return int(status_code or 0) == 202

def ext_http_is_203(status_code):
    """Mengecek apakah kode status HTTP bernilai 203."""
    return int(status_code or 0) == 203

def ext_http_is_204(status_code):
    """Mengecek apakah kode status HTTP bernilai 204."""
    return int(status_code or 0) == 204

def ext_http_is_205(status_code):
    """Mengecek apakah kode status HTTP bernilai 205."""
    return int(status_code or 0) == 205

def ext_http_is_206(status_code):
    """Mengecek apakah kode status HTTP bernilai 206."""
    return int(status_code or 0) == 206

def ext_http_is_300(status_code):
    """Mengecek apakah kode status HTTP bernilai 300."""
    return int(status_code or 0) == 300

def ext_http_is_301(status_code):
    """Mengecek apakah kode status HTTP bernilai 301."""
    return int(status_code or 0) == 301

def ext_http_is_302(status_code):
    """Mengecek apakah kode status HTTP bernilai 302."""
    return int(status_code or 0) == 302

def ext_http_is_303(status_code):
    """Mengecek apakah kode status HTTP bernilai 303."""
    return int(status_code or 0) == 303

def ext_http_is_304(status_code):
    """Mengecek apakah kode status HTTP bernilai 304."""
    return int(status_code or 0) == 304

def ext_http_is_307(status_code):
    """Mengecek apakah kode status HTTP bernilai 307."""
    return int(status_code or 0) == 307

def ext_http_is_308(status_code):
    """Mengecek apakah kode status HTTP bernilai 308."""
    return int(status_code or 0) == 308

def ext_http_is_400(status_code):
    """Mengecek apakah kode status HTTP bernilai 400."""
    return int(status_code or 0) == 400

def ext_http_is_401(status_code):
    """Mengecek apakah kode status HTTP bernilai 401."""
    return int(status_code or 0) == 401

def ext_http_is_402(status_code):
    """Mengecek apakah kode status HTTP bernilai 402."""
    return int(status_code or 0) == 402

def ext_http_is_403(status_code):
    """Mengecek apakah kode status HTTP bernilai 403."""
    return int(status_code or 0) == 403

def ext_http_is_404(status_code):
    """Mengecek apakah kode status HTTP bernilai 404."""
    return int(status_code or 0) == 404

def ext_http_is_405(status_code):
    """Mengecek apakah kode status HTTP bernilai 405."""
    return int(status_code or 0) == 405

def ext_http_is_406(status_code):
    """Mengecek apakah kode status HTTP bernilai 406."""
    return int(status_code or 0) == 406

def ext_http_is_407(status_code):
    """Mengecek apakah kode status HTTP bernilai 407."""
    return int(status_code or 0) == 407

def ext_http_is_408(status_code):
    """Mengecek apakah kode status HTTP bernilai 408."""
    return int(status_code or 0) == 408

def ext_http_is_409(status_code):
    """Mengecek apakah kode status HTTP bernilai 409."""
    return int(status_code or 0) == 409

def ext_http_is_410(status_code):
    """Mengecek apakah kode status HTTP bernilai 410."""
    return int(status_code or 0) == 410

def ext_http_is_411(status_code):
    """Mengecek apakah kode status HTTP bernilai 411."""
    return int(status_code or 0) == 411

def ext_http_is_412(status_code):
    """Mengecek apakah kode status HTTP bernilai 412."""
    return int(status_code or 0) == 412

def ext_http_is_413(status_code):
    """Mengecek apakah kode status HTTP bernilai 413."""
    return int(status_code or 0) == 413

def ext_http_is_414(status_code):
    """Mengecek apakah kode status HTTP bernilai 414."""
    return int(status_code or 0) == 414

def ext_http_is_415(status_code):
    """Mengecek apakah kode status HTTP bernilai 415."""
    return int(status_code or 0) == 415

def ext_http_is_416(status_code):
    """Mengecek apakah kode status HTTP bernilai 416."""
    return int(status_code or 0) == 416

def ext_http_is_417(status_code):
    """Mengecek apakah kode status HTTP bernilai 417."""
    return int(status_code or 0) == 417

def ext_http_is_418(status_code):
    """Mengecek apakah kode status HTTP bernilai 418."""
    return int(status_code or 0) == 418

def ext_http_is_421(status_code):
    """Mengecek apakah kode status HTTP bernilai 421."""
    return int(status_code or 0) == 421

def ext_http_is_422(status_code):
    """Mengecek apakah kode status HTTP bernilai 422."""
    return int(status_code or 0) == 422

def ext_http_is_423(status_code):
    """Mengecek apakah kode status HTTP bernilai 423."""
    return int(status_code or 0) == 423

def ext_http_is_425(status_code):
    """Mengecek apakah kode status HTTP bernilai 425."""
    return int(status_code or 0) == 425

def ext_http_is_426(status_code):
    """Mengecek apakah kode status HTTP bernilai 426."""
    return int(status_code or 0) == 426

def ext_http_is_428(status_code):
    """Mengecek apakah kode status HTTP bernilai 428."""
    return int(status_code or 0) == 428

def ext_http_is_429(status_code):
    """Mengecek apakah kode status HTTP bernilai 429."""
    return int(status_code or 0) == 429

def ext_http_is_431(status_code):
    """Mengecek apakah kode status HTTP bernilai 431."""
    return int(status_code or 0) == 431

def ext_http_is_451(status_code):
    """Mengecek apakah kode status HTTP bernilai 451."""
    return int(status_code or 0) == 451

def ext_http_is_500(status_code):
    """Mengecek apakah kode status HTTP bernilai 500."""
    return int(status_code or 0) == 500

def ext_http_is_501(status_code):
    """Mengecek apakah kode status HTTP bernilai 501."""
    return int(status_code or 0) == 501

def ext_http_is_502(status_code):
    """Mengecek apakah kode status HTTP bernilai 502."""
    return int(status_code or 0) == 502

def ext_http_is_503(status_code):
    """Mengecek apakah kode status HTTP bernilai 503."""
    return int(status_code or 0) == 503

def ext_http_is_504(status_code):
    """Mengecek apakah kode status HTTP bernilai 504."""
    return int(status_code or 0) == 504

def ext_http_is_505(status_code):
    """Mengecek apakah kode status HTTP bernilai 505."""
    return int(status_code or 0) == 505

# --- Grup 17: Theme & Badge Color Builders (801-850) ---
def ext_badge_blue(text):
    """Membuat HTML badge berwarna blue (#2563eb)."""
    return f'<span style="background:#2563eb;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_navy(text):
    """Membuat HTML badge berwarna navy (#1e3a8a)."""
    return f'<span style="background:#1e3a8a;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_sky(text):
    """Membuat HTML badge berwarna sky (#0ea5e9)."""
    return f'<span style="background:#0ea5e9;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_cyan(text):
    """Membuat HTML badge berwarna cyan (#06b6d4)."""
    return f'<span style="background:#06b6d4;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_teal(text):
    """Membuat HTML badge berwarna teal (#14b8a6)."""
    return f'<span style="background:#14b8a6;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_emerald(text):
    """Membuat HTML badge berwarna emerald (#10b981)."""
    return f'<span style="background:#10b981;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_green(text):
    """Membuat HTML badge berwarna green (#16a34a)."""
    return f'<span style="background:#16a34a;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_lime(text):
    """Membuat HTML badge berwarna lime (#84cc16)."""
    return f'<span style="background:#84cc16;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_yellow(text):
    """Membuat HTML badge berwarna yellow (#eab308)."""
    return f'<span style="background:#eab308;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_amber(text):
    """Membuat HTML badge berwarna amber (#f59e0b)."""
    return f'<span style="background:#f59e0b;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_orange(text):
    """Membuat HTML badge berwarna orange (#f97316)."""
    return f'<span style="background:#f97316;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_red(text):
    """Membuat HTML badge berwarna red (#dc2626)."""
    return f'<span style="background:#dc2626;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_rose(text):
    """Membuat HTML badge berwarna rose (#f43f5e)."""
    return f'<span style="background:#f43f5e;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_pink(text):
    """Membuat HTML badge berwarna pink (#ec4899)."""
    return f'<span style="background:#ec4899;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_fuchsia(text):
    """Membuat HTML badge berwarna fuchsia (#d946ef)."""
    return f'<span style="background:#d946ef;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_purple(text):
    """Membuat HTML badge berwarna purple (#9333ea)."""
    return f'<span style="background:#9333ea;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_violet(text):
    """Membuat HTML badge berwarna violet (#7c3aed)."""
    return f'<span style="background:#7c3aed;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_indigo(text):
    """Membuat HTML badge berwarna indigo (#4f46e5)."""
    return f'<span style="background:#4f46e5;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_slate(text):
    """Membuat HTML badge berwarna slate (#64748b)."""
    return f'<span style="background:#64748b;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_gray(text):
    """Membuat HTML badge berwarna gray (#6b7280)."""
    return f'<span style="background:#6b7280;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_zinc(text):
    """Membuat HTML badge berwarna zinc (#71717a)."""
    return f'<span style="background:#71717a;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_neutral(text):
    """Membuat HTML badge berwarna neutral (#737373)."""
    return f'<span style="background:#737373;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_stone(text):
    """Membuat HTML badge berwarna stone (#78716c)."""
    return f'<span style="background:#78716c;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_black(text):
    """Membuat HTML badge berwarna black (#000000)."""
    return f'<span style="background:#000000;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_badge_white(text):
    """Membuat HTML badge berwarna white (#ffffff)."""
    return f'<span style="background:#ffffff;color:#fff;padding:2px 8px;border-radius:6px;font-size:12px;">{escape_html_text(text)}</span>'

def ext_text_blue(text):
    """Membuat HTML span teks berwarna blue (#2563eb)."""
    return f'<span style="color:#2563eb;">{escape_html_text(text)}</span>'

def ext_text_navy(text):
    """Membuat HTML span teks berwarna navy (#1e3a8a)."""
    return f'<span style="color:#1e3a8a;">{escape_html_text(text)}</span>'

def ext_text_sky(text):
    """Membuat HTML span teks berwarna sky (#0ea5e9)."""
    return f'<span style="color:#0ea5e9;">{escape_html_text(text)}</span>'

def ext_text_cyan(text):
    """Membuat HTML span teks berwarna cyan (#06b6d4)."""
    return f'<span style="color:#06b6d4;">{escape_html_text(text)}</span>'

def ext_text_teal(text):
    """Membuat HTML span teks berwarna teal (#14b8a6)."""
    return f'<span style="color:#14b8a6;">{escape_html_text(text)}</span>'

def ext_text_emerald(text):
    """Membuat HTML span teks berwarna emerald (#10b981)."""
    return f'<span style="color:#10b981;">{escape_html_text(text)}</span>'

def ext_text_green(text):
    """Membuat HTML span teks berwarna green (#16a34a)."""
    return f'<span style="color:#16a34a;">{escape_html_text(text)}</span>'

def ext_text_lime(text):
    """Membuat HTML span teks berwarna lime (#84cc16)."""
    return f'<span style="color:#84cc16;">{escape_html_text(text)}</span>'

def ext_text_yellow(text):
    """Membuat HTML span teks berwarna yellow (#eab308)."""
    return f'<span style="color:#eab308;">{escape_html_text(text)}</span>'

def ext_text_amber(text):
    """Membuat HTML span teks berwarna amber (#f59e0b)."""
    return f'<span style="color:#f59e0b;">{escape_html_text(text)}</span>'

def ext_text_orange(text):
    """Membuat HTML span teks berwarna orange (#f97316)."""
    return f'<span style="color:#f97316;">{escape_html_text(text)}</span>'

def ext_text_red(text):
    """Membuat HTML span teks berwarna red (#dc2626)."""
    return f'<span style="color:#dc2626;">{escape_html_text(text)}</span>'

def ext_text_rose(text):
    """Membuat HTML span teks berwarna rose (#f43f5e)."""
    return f'<span style="color:#f43f5e;">{escape_html_text(text)}</span>'

def ext_text_pink(text):
    """Membuat HTML span teks berwarna pink (#ec4899)."""
    return f'<span style="color:#ec4899;">{escape_html_text(text)}</span>'

def ext_text_fuchsia(text):
    """Membuat HTML span teks berwarna fuchsia (#d946ef)."""
    return f'<span style="color:#d946ef;">{escape_html_text(text)}</span>'

def ext_text_purple(text):
    """Membuat HTML span teks berwarna purple (#9333ea)."""
    return f'<span style="color:#9333ea;">{escape_html_text(text)}</span>'

def ext_text_violet(text):
    """Membuat HTML span teks berwarna violet (#7c3aed)."""
    return f'<span style="color:#7c3aed;">{escape_html_text(text)}</span>'

def ext_text_indigo(text):
    """Membuat HTML span teks berwarna indigo (#4f46e5)."""
    return f'<span style="color:#4f46e5;">{escape_html_text(text)}</span>'

def ext_text_slate(text):
    """Membuat HTML span teks berwarna slate (#64748b)."""
    return f'<span style="color:#64748b;">{escape_html_text(text)}</span>'

def ext_text_gray(text):
    """Membuat HTML span teks berwarna gray (#6b7280)."""
    return f'<span style="color:#6b7280;">{escape_html_text(text)}</span>'

def ext_text_zinc(text):
    """Membuat HTML span teks berwarna zinc (#71717a)."""
    return f'<span style="color:#71717a;">{escape_html_text(text)}</span>'

def ext_text_neutral(text):
    """Membuat HTML span teks berwarna neutral (#737373)."""
    return f'<span style="color:#737373;">{escape_html_text(text)}</span>'

def ext_text_stone(text):
    """Membuat HTML span teks berwarna stone (#78716c)."""
    return f'<span style="color:#78716c;">{escape_html_text(text)}</span>'

def ext_text_black(text):
    """Membuat HTML span teks berwarna black (#000000)."""
    return f'<span style="color:#000000;">{escape_html_text(text)}</span>'

def ext_text_white(text):
    """Membuat HTML span teks berwarna white (#ffffff)."""
    return f'<span style="color:#ffffff;">{escape_html_text(text)}</span>'

# --- Grup 18: Topic Keyword Matchers (851-900) ---
def ext_topic_has_ai(text):
    """Mengecek apakah teks memuat kata kunci topik 'ai'."""
    return bool(re.search(r"\bai\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_openai(text):
    """Mengecek apakah teks memuat kata kunci topik 'openai'."""
    return bool(re.search(r"\bopenai\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_anthropic(text):
    """Mengecek apakah teks memuat kata kunci topik 'anthropic'."""
    return bool(re.search(r"\banthropic\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_gemini(text):
    """Mengecek apakah teks memuat kata kunci topik 'gemini'."""
    return bool(re.search(r"\bgemini\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_chatgpt(text):
    """Mengecek apakah teks memuat kata kunci topik 'chatgpt'."""
    return bool(re.search(r"\bchatgpt\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_llm(text):
    """Mengecek apakah teks memuat kata kunci topik 'llm'."""
    return bool(re.search(r"\bllm\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_robot(text):
    """Mengecek apakah teks memuat kata kunci topik 'robot'."""
    return bool(re.search(r"\brobot\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_robotics(text):
    """Mengecek apakah teks memuat kata kunci topik 'robotics'."""
    return bool(re.search(r"\brobotics\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_cloud(text):
    """Mengecek apakah teks memuat kata kunci topik 'cloud'."""
    return bool(re.search(r"\bcloud\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_aws(text):
    """Mengecek apakah teks memuat kata kunci topik 'aws'."""
    return bool(re.search(r"\baws\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_azure(text):
    """Mengecek apakah teks memuat kata kunci topik 'azure'."""
    return bool(re.search(r"\bazure\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_gcp(text):
    """Mengecek apakah teks memuat kata kunci topik 'gcp'."""
    return bool(re.search(r"\bgcp\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_google(text):
    """Mengecek apakah teks memuat kata kunci topik 'google'."""
    return bool(re.search(r"\bgoogle\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_microsoft(text):
    """Mengecek apakah teks memuat kata kunci topik 'microsoft'."""
    return bool(re.search(r"\bmicrosoft\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_apple(text):
    """Mengecek apakah teks memuat kata kunci topik 'apple'."""
    return bool(re.search(r"\bapple\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_meta(text):
    """Mengecek apakah teks memuat kata kunci topik 'meta'."""
    return bool(re.search(r"\bmeta\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_amazon(text):
    """Mengecek apakah teks memuat kata kunci topik 'amazon'."""
    return bool(re.search(r"\bamazon\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_nvidia(text):
    """Mengecek apakah teks memuat kata kunci topik 'nvidia'."""
    return bool(re.search(r"\bnvidia\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_amd(text):
    """Mengecek apakah teks memuat kata kunci topik 'amd'."""
    return bool(re.search(r"\bamd\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_intel(text):
    """Mengecek apakah teks memuat kata kunci topik 'intel'."""
    return bool(re.search(r"\bintel\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_tsmc(text):
    """Mengecek apakah teks memuat kata kunci topik 'tsmc'."""
    return bool(re.search(r"\btsmc\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_gpu(text):
    """Mengecek apakah teks memuat kata kunci topik 'gpu'."""
    return bool(re.search(r"\bgpu\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_cpu(text):
    """Mengecek apakah teks memuat kata kunci topik 'cpu'."""
    return bool(re.search(r"\bcpu\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_chip(text):
    """Mengecek apakah teks memuat kata kunci topik 'chip'."""
    return bool(re.search(r"\bchip\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_semiconductor(text):
    """Mengecek apakah teks memuat kata kunci topik 'semiconductor'."""
    return bool(re.search(r"\bsemiconductor\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_tesla(text):
    """Mengecek apakah teks memuat kata kunci topik 'tesla'."""
    return bool(re.search(r"\btesla\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_byd(text):
    """Mengecek apakah teks memuat kata kunci topik 'byd'."""
    return bool(re.search(r"\bbyd\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_rivian(text):
    """Mengecek apakah teks memuat kata kunci topik 'rivian'."""
    return bool(re.search(r"\brivian\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_waymo(text):
    """Mengecek apakah teks memuat kata kunci topik 'waymo'."""
    return bool(re.search(r"\bwaymo\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_ev(text):
    """Mengecek apakah teks memuat kata kunci topik 'ev'."""
    return bool(re.search(r"\bev\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_battery(text):
    """Mengecek apakah teks memuat kata kunci topik 'battery'."""
    return bool(re.search(r"\bbattery\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_iphone(text):
    """Mengecek apakah teks memuat kata kunci topik 'iphone'."""
    return bool(re.search(r"\biphone\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_android(text):
    """Mengecek apakah teks memuat kata kunci topik 'android'."""
    return bool(re.search(r"\bandroid\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_samsung(text):
    """Mengecek apakah teks memuat kata kunci topik 'samsung'."""
    return bool(re.search(r"\bsamsung\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_pixel(text):
    """Mengecek apakah teks memuat kata kunci topik 'pixel'."""
    return bool(re.search(r"\bpixel\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_windows(text):
    """Mengecek apakah teks memuat kata kunci topik 'windows'."""
    return bool(re.search(r"\bwindows\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_linux(text):
    """Mengecek apakah teks memuat kata kunci topik 'linux'."""
    return bool(re.search(r"\blinux\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_macos(text):
    """Mengecek apakah teks memuat kata kunci topik 'macos'."""
    return bool(re.search(r"\bmacos\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_security(text):
    """Mengecek apakah teks memuat kata kunci topik 'security'."""
    return bool(re.search(r"\bsecurity\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_cyber(text):
    """Mengecek apakah teks memuat kata kunci topik 'cyber'."""
    return bool(re.search(r"\bcyber\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_crypto(text):
    """Mengecek apakah teks memuat kata kunci topik 'crypto'."""
    return bool(re.search(r"\bcrypto\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_bitcoin(text):
    """Mengecek apakah teks memuat kata kunci topik 'bitcoin'."""
    return bool(re.search(r"\bbitcoin\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_ethereum(text):
    """Mengecek apakah teks memuat kata kunci topik 'ethereum'."""
    return bool(re.search(r"\bethereum\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_blockchain(text):
    """Mengecek apakah teks memuat kata kunci topik 'blockchain'."""
    return bool(re.search(r"\bblockchain\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_startup(text):
    """Mengecek apakah teks memuat kata kunci topik 'startup'."""
    return bool(re.search(r"\bstartup\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_ipo(text):
    """Mengecek apakah teks memuat kata kunci topik 'ipo'."""
    return bool(re.search(r"\bipo\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_stock(text):
    """Mengecek apakah teks memuat kata kunci topik 'stock'."""
    return bool(re.search(r"\bstock\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_market(text):
    """Mengecek apakah teks memuat kata kunci topik 'market'."""
    return bool(re.search(r"\bmarket\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_tariff(text):
    """Mengecek apakah teks memuat kata kunci topik 'tariff'."""
    return bool(re.search(r"\btariff\b", str(text or ""), flags=re.IGNORECASE))

def ext_topic_has_science(text):
    """Mengecek apakah teks memuat kata kunci topik 'science'."""
    return bool(re.search(r"\bscience\b", str(text or ""), flags=re.IGNORECASE))

# --- Grup 19: Cache-Control Header Builders (901-950) ---
def ext_cache_header_5m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 5 menit (300 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=300{tail}"

def ext_cache_header_10m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 10 menit (600 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=600{tail}"

def ext_cache_header_15m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 15 menit (900 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=900{tail}"

def ext_cache_header_20m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 20 menit (1200 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=1200{tail}"

def ext_cache_header_25m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 25 menit (1500 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=1500{tail}"

def ext_cache_header_30m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 30 menit (1800 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=1800{tail}"

def ext_cache_header_35m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 35 menit (2100 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=2100{tail}"

def ext_cache_header_40m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 40 menit (2400 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=2400{tail}"

def ext_cache_header_45m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 45 menit (2700 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=2700{tail}"

def ext_cache_header_50m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 50 menit (3000 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=3000{tail}"

def ext_cache_header_55m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 55 menit (3300 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=3300{tail}"

def ext_cache_header_60m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 60 menit (3600 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=3600{tail}"

def ext_cache_header_65m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 65 menit (3900 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=3900{tail}"

def ext_cache_header_70m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 70 menit (4200 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=4200{tail}"

def ext_cache_header_75m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 75 menit (4500 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=4500{tail}"

def ext_cache_header_80m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 80 menit (4800 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=4800{tail}"

def ext_cache_header_85m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 85 menit (5100 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=5100{tail}"

def ext_cache_header_90m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 90 menit (5400 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=5400{tail}"

def ext_cache_header_95m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 95 menit (5700 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=5700{tail}"

def ext_cache_header_100m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 100 menit (6000 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=6000{tail}"

def ext_cache_header_105m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 105 menit (6300 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=6300{tail}"

def ext_cache_header_110m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 110 menit (6600 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=6600{tail}"

def ext_cache_header_115m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 115 menit (6900 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=6900{tail}"

def ext_cache_header_120m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 120 menit (7200 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=7200{tail}"

def ext_cache_header_125m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 125 menit (7500 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=7500{tail}"

def ext_cache_header_130m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 130 menit (7800 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=7800{tail}"

def ext_cache_header_135m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 135 menit (8100 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=8100{tail}"

def ext_cache_header_140m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 140 menit (8400 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=8400{tail}"

def ext_cache_header_145m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 145 menit (8700 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=8700{tail}"

def ext_cache_header_150m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 150 menit (9000 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=9000{tail}"

def ext_cache_header_155m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 155 menit (9300 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=9300{tail}"

def ext_cache_header_160m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 160 menit (9600 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=9600{tail}"

def ext_cache_header_165m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 165 menit (9900 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=9900{tail}"

def ext_cache_header_170m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 170 menit (10200 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=10200{tail}"

def ext_cache_header_175m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 175 menit (10500 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=10500{tail}"

def ext_cache_header_180m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 180 menit (10800 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=10800{tail}"

def ext_cache_header_185m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 185 menit (11100 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=11100{tail}"

def ext_cache_header_190m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 190 menit (11400 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=11400{tail}"

def ext_cache_header_195m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 195 menit (11700 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=11700{tail}"

def ext_cache_header_200m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 200 menit (12000 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=12000{tail}"

def ext_cache_header_205m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 205 menit (12300 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=12300{tail}"

def ext_cache_header_210m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 210 menit (12600 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=12600{tail}"

def ext_cache_header_215m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 215 menit (12900 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=12900{tail}"

def ext_cache_header_220m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 220 menit (13200 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=13200{tail}"

def ext_cache_header_225m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 225 menit (13500 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=13500{tail}"

def ext_cache_header_230m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 230 menit (13800 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=13800{tail}"

def ext_cache_header_235m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 235 menit (14100 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=14100{tail}"

def ext_cache_header_240m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 240 menit (14400 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=14400{tail}"

def ext_cache_header_245m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 245 menit (14700 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=14700{tail}"

def ext_cache_header_250m(must_revalidate=True):
    """Membuat header Cache-Control publik berdurasi 250 menit (15000 detik)."""
    tail = ", must-revalidate" if must_revalidate else ""
    return f"public, max-age=15000{tail}"

# --- Grup 20: Safe Tuple/List Index Getters (951-1000) ---
def ext_seq_get_0(seq, default=None):
    """Mengambil elemen indeks ke-0 dari list/tuple secara aman."""
    try:
        return seq[0] if seq is not None and len(seq) > 0 else default
    except Exception:
        return default

def ext_seq_get_1(seq, default=None):
    """Mengambil elemen indeks ke-1 dari list/tuple secara aman."""
    try:
        return seq[1] if seq is not None and len(seq) > 1 else default
    except Exception:
        return default

def ext_seq_get_2(seq, default=None):
    """Mengambil elemen indeks ke-2 dari list/tuple secara aman."""
    try:
        return seq[2] if seq is not None and len(seq) > 2 else default
    except Exception:
        return default

def ext_seq_get_3(seq, default=None):
    """Mengambil elemen indeks ke-3 dari list/tuple secara aman."""
    try:
        return seq[3] if seq is not None and len(seq) > 3 else default
    except Exception:
        return default

def ext_seq_get_4(seq, default=None):
    """Mengambil elemen indeks ke-4 dari list/tuple secara aman."""
    try:
        return seq[4] if seq is not None and len(seq) > 4 else default
    except Exception:
        return default

def ext_seq_get_5(seq, default=None):
    """Mengambil elemen indeks ke-5 dari list/tuple secara aman."""
    try:
        return seq[5] if seq is not None and len(seq) > 5 else default
    except Exception:
        return default

def ext_seq_get_6(seq, default=None):
    """Mengambil elemen indeks ke-6 dari list/tuple secara aman."""
    try:
        return seq[6] if seq is not None and len(seq) > 6 else default
    except Exception:
        return default

def ext_seq_get_7(seq, default=None):
    """Mengambil elemen indeks ke-7 dari list/tuple secara aman."""
    try:
        return seq[7] if seq is not None and len(seq) > 7 else default
    except Exception:
        return default

def ext_seq_get_8(seq, default=None):
    """Mengambil elemen indeks ke-8 dari list/tuple secara aman."""
    try:
        return seq[8] if seq is not None and len(seq) > 8 else default
    except Exception:
        return default

def ext_seq_get_9(seq, default=None):
    """Mengambil elemen indeks ke-9 dari list/tuple secara aman."""
    try:
        return seq[9] if seq is not None and len(seq) > 9 else default
    except Exception:
        return default

def ext_seq_get_10(seq, default=None):
    """Mengambil elemen indeks ke-10 dari list/tuple secara aman."""
    try:
        return seq[10] if seq is not None and len(seq) > 10 else default
    except Exception:
        return default

def ext_seq_get_11(seq, default=None):
    """Mengambil elemen indeks ke-11 dari list/tuple secara aman."""
    try:
        return seq[11] if seq is not None and len(seq) > 11 else default
    except Exception:
        return default

def ext_seq_get_12(seq, default=None):
    """Mengambil elemen indeks ke-12 dari list/tuple secara aman."""
    try:
        return seq[12] if seq is not None and len(seq) > 12 else default
    except Exception:
        return default

def ext_seq_get_13(seq, default=None):
    """Mengambil elemen indeks ke-13 dari list/tuple secara aman."""
    try:
        return seq[13] if seq is not None and len(seq) > 13 else default
    except Exception:
        return default

def ext_seq_get_14(seq, default=None):
    """Mengambil elemen indeks ke-14 dari list/tuple secara aman."""
    try:
        return seq[14] if seq is not None and len(seq) > 14 else default
    except Exception:
        return default

def ext_seq_get_15(seq, default=None):
    """Mengambil elemen indeks ke-15 dari list/tuple secara aman."""
    try:
        return seq[15] if seq is not None and len(seq) > 15 else default
    except Exception:
        return default

def ext_seq_get_16(seq, default=None):
    """Mengambil elemen indeks ke-16 dari list/tuple secara aman."""
    try:
        return seq[16] if seq is not None and len(seq) > 16 else default
    except Exception:
        return default

def ext_seq_get_17(seq, default=None):
    """Mengambil elemen indeks ke-17 dari list/tuple secara aman."""
    try:
        return seq[17] if seq is not None and len(seq) > 17 else default
    except Exception:
        return default

def ext_seq_get_18(seq, default=None):
    """Mengambil elemen indeks ke-18 dari list/tuple secara aman."""
    try:
        return seq[18] if seq is not None and len(seq) > 18 else default
    except Exception:
        return default

def ext_seq_get_19(seq, default=None):
    """Mengambil elemen indeks ke-19 dari list/tuple secara aman."""
    try:
        return seq[19] if seq is not None and len(seq) > 19 else default
    except Exception:
        return default

def ext_seq_get_20(seq, default=None):
    """Mengambil elemen indeks ke-20 dari list/tuple secara aman."""
    try:
        return seq[20] if seq is not None and len(seq) > 20 else default
    except Exception:
        return default

def ext_seq_get_21(seq, default=None):
    """Mengambil elemen indeks ke-21 dari list/tuple secara aman."""
    try:
        return seq[21] if seq is not None and len(seq) > 21 else default
    except Exception:
        return default

def ext_seq_get_22(seq, default=None):
    """Mengambil elemen indeks ke-22 dari list/tuple secara aman."""
    try:
        return seq[22] if seq is not None and len(seq) > 22 else default
    except Exception:
        return default

def ext_seq_get_23(seq, default=None):
    """Mengambil elemen indeks ke-23 dari list/tuple secara aman."""
    try:
        return seq[23] if seq is not None and len(seq) > 23 else default
    except Exception:
        return default

def ext_seq_get_24(seq, default=None):
    """Mengambil elemen indeks ke-24 dari list/tuple secara aman."""
    try:
        return seq[24] if seq is not None and len(seq) > 24 else default
    except Exception:
        return default

def ext_seq_get_25(seq, default=None):
    """Mengambil elemen indeks ke-25 dari list/tuple secara aman."""
    try:
        return seq[25] if seq is not None and len(seq) > 25 else default
    except Exception:
        return default

def ext_seq_get_26(seq, default=None):
    """Mengambil elemen indeks ke-26 dari list/tuple secara aman."""
    try:
        return seq[26] if seq is not None and len(seq) > 26 else default
    except Exception:
        return default

def ext_seq_get_27(seq, default=None):
    """Mengambil elemen indeks ke-27 dari list/tuple secara aman."""
    try:
        return seq[27] if seq is not None and len(seq) > 27 else default
    except Exception:
        return default

def ext_seq_get_28(seq, default=None):
    """Mengambil elemen indeks ke-28 dari list/tuple secara aman."""
    try:
        return seq[28] if seq is not None and len(seq) > 28 else default
    except Exception:
        return default

def ext_seq_get_29(seq, default=None):
    """Mengambil elemen indeks ke-29 dari list/tuple secara aman."""
    try:
        return seq[29] if seq is not None and len(seq) > 29 else default
    except Exception:
        return default

def ext_seq_get_30(seq, default=None):
    """Mengambil elemen indeks ke-30 dari list/tuple secara aman."""
    try:
        return seq[30] if seq is not None and len(seq) > 30 else default
    except Exception:
        return default

def ext_seq_get_31(seq, default=None):
    """Mengambil elemen indeks ke-31 dari list/tuple secara aman."""
    try:
        return seq[31] if seq is not None and len(seq) > 31 else default
    except Exception:
        return default

def ext_seq_get_32(seq, default=None):
    """Mengambil elemen indeks ke-32 dari list/tuple secara aman."""
    try:
        return seq[32] if seq is not None and len(seq) > 32 else default
    except Exception:
        return default

def ext_seq_get_33(seq, default=None):
    """Mengambil elemen indeks ke-33 dari list/tuple secara aman."""
    try:
        return seq[33] if seq is not None and len(seq) > 33 else default
    except Exception:
        return default

def ext_seq_get_34(seq, default=None):
    """Mengambil elemen indeks ke-34 dari list/tuple secara aman."""
    try:
        return seq[34] if seq is not None and len(seq) > 34 else default
    except Exception:
        return default

def ext_seq_get_35(seq, default=None):
    """Mengambil elemen indeks ke-35 dari list/tuple secara aman."""
    try:
        return seq[35] if seq is not None and len(seq) > 35 else default
    except Exception:
        return default

def ext_seq_get_36(seq, default=None):
    """Mengambil elemen indeks ke-36 dari list/tuple secara aman."""
    try:
        return seq[36] if seq is not None and len(seq) > 36 else default
    except Exception:
        return default

def ext_seq_get_37(seq, default=None):
    """Mengambil elemen indeks ke-37 dari list/tuple secara aman."""
    try:
        return seq[37] if seq is not None and len(seq) > 37 else default
    except Exception:
        return default

def ext_seq_get_38(seq, default=None):
    """Mengambil elemen indeks ke-38 dari list/tuple secara aman."""
    try:
        return seq[38] if seq is not None and len(seq) > 38 else default
    except Exception:
        return default

def ext_seq_get_39(seq, default=None):
    """Mengambil elemen indeks ke-39 dari list/tuple secara aman."""
    try:
        return seq[39] if seq is not None and len(seq) > 39 else default
    except Exception:
        return default

def ext_seq_get_40(seq, default=None):
    """Mengambil elemen indeks ke-40 dari list/tuple secara aman."""
    try:
        return seq[40] if seq is not None and len(seq) > 40 else default
    except Exception:
        return default

def ext_seq_get_41(seq, default=None):
    """Mengambil elemen indeks ke-41 dari list/tuple secara aman."""
    try:
        return seq[41] if seq is not None and len(seq) > 41 else default
    except Exception:
        return default

def ext_seq_get_42(seq, default=None):
    """Mengambil elemen indeks ke-42 dari list/tuple secara aman."""
    try:
        return seq[42] if seq is not None and len(seq) > 42 else default
    except Exception:
        return default

def ext_seq_get_43(seq, default=None):
    """Mengambil elemen indeks ke-43 dari list/tuple secara aman."""
    try:
        return seq[43] if seq is not None and len(seq) > 43 else default
    except Exception:
        return default

def ext_seq_get_44(seq, default=None):
    """Mengambil elemen indeks ke-44 dari list/tuple secara aman."""
    try:
        return seq[44] if seq is not None and len(seq) > 44 else default
    except Exception:
        return default

def ext_seq_get_45(seq, default=None):
    """Mengambil elemen indeks ke-45 dari list/tuple secara aman."""
    try:
        return seq[45] if seq is not None and len(seq) > 45 else default
    except Exception:
        return default

def ext_seq_get_46(seq, default=None):
    """Mengambil elemen indeks ke-46 dari list/tuple secara aman."""
    try:
        return seq[46] if seq is not None and len(seq) > 46 else default
    except Exception:
        return default

def ext_seq_get_47(seq, default=None):
    """Mengambil elemen indeks ke-47 dari list/tuple secara aman."""
    try:
        return seq[47] if seq is not None and len(seq) > 47 else default
    except Exception:
        return default

def ext_seq_get_48(seq, default=None):
    """Mengambil elemen indeks ke-48 dari list/tuple secara aman."""
    try:
        return seq[48] if seq is not None and len(seq) > 48 else default
    except Exception:
        return default

def ext_seq_get_49(seq, default=None):
    """Mengambil elemen indeks ke-49 dari list/tuple secara aman."""
    try:
        return seq[49] if seq is not None and len(seq) > 49 else default
    except Exception:
        return default




# =====================================================================
# --- 1000 FUNGSI TAMBAHAN BATCH 2 (1001-2000) ---
# =====================================================================

# --- Batch2 Grup 1: Slug & ID Formatters (1-100) ---
def ext2_slug_max_1(text):
    """Membuat slug URL maksimal 1 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:1]

def ext2_slug_max_2(text):
    """Membuat slug URL maksimal 2 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:2]

def ext2_slug_max_3(text):
    """Membuat slug URL maksimal 3 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:3]

def ext2_slug_max_4(text):
    """Membuat slug URL maksimal 4 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:4]

def ext2_slug_max_5(text):
    """Membuat slug URL maksimal 5 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:5]

def ext2_slug_max_6(text):
    """Membuat slug URL maksimal 6 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:6]

def ext2_slug_max_7(text):
    """Membuat slug URL maksimal 7 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:7]

def ext2_slug_max_8(text):
    """Membuat slug URL maksimal 8 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:8]

def ext2_slug_max_9(text):
    """Membuat slug URL maksimal 9 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:9]

def ext2_slug_max_10(text):
    """Membuat slug URL maksimal 10 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:10]

def ext2_slug_max_11(text):
    """Membuat slug URL maksimal 11 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:11]

def ext2_slug_max_12(text):
    """Membuat slug URL maksimal 12 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:12]

def ext2_slug_max_13(text):
    """Membuat slug URL maksimal 13 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:13]

def ext2_slug_max_14(text):
    """Membuat slug URL maksimal 14 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:14]

def ext2_slug_max_15(text):
    """Membuat slug URL maksimal 15 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:15]

def ext2_slug_max_16(text):
    """Membuat slug URL maksimal 16 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:16]

def ext2_slug_max_17(text):
    """Membuat slug URL maksimal 17 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:17]

def ext2_slug_max_18(text):
    """Membuat slug URL maksimal 18 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:18]

def ext2_slug_max_19(text):
    """Membuat slug URL maksimal 19 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:19]

def ext2_slug_max_20(text):
    """Membuat slug URL maksimal 20 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:20]

def ext2_slug_max_21(text):
    """Membuat slug URL maksimal 21 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:21]

def ext2_slug_max_22(text):
    """Membuat slug URL maksimal 22 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:22]

def ext2_slug_max_23(text):
    """Membuat slug URL maksimal 23 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:23]

def ext2_slug_max_24(text):
    """Membuat slug URL maksimal 24 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:24]

def ext2_slug_max_25(text):
    """Membuat slug URL maksimal 25 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:25]

def ext2_slug_max_26(text):
    """Membuat slug URL maksimal 26 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:26]

def ext2_slug_max_27(text):
    """Membuat slug URL maksimal 27 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:27]

def ext2_slug_max_28(text):
    """Membuat slug URL maksimal 28 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:28]

def ext2_slug_max_29(text):
    """Membuat slug URL maksimal 29 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:29]

def ext2_slug_max_30(text):
    """Membuat slug URL maksimal 30 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:30]

def ext2_slug_max_31(text):
    """Membuat slug URL maksimal 31 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:31]

def ext2_slug_max_32(text):
    """Membuat slug URL maksimal 32 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:32]

def ext2_slug_max_33(text):
    """Membuat slug URL maksimal 33 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:33]

def ext2_slug_max_34(text):
    """Membuat slug URL maksimal 34 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:34]

def ext2_slug_max_35(text):
    """Membuat slug URL maksimal 35 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:35]

def ext2_slug_max_36(text):
    """Membuat slug URL maksimal 36 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:36]

def ext2_slug_max_37(text):
    """Membuat slug URL maksimal 37 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:37]

def ext2_slug_max_38(text):
    """Membuat slug URL maksimal 38 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:38]

def ext2_slug_max_39(text):
    """Membuat slug URL maksimal 39 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:39]

def ext2_slug_max_40(text):
    """Membuat slug URL maksimal 40 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:40]

def ext2_slug_max_41(text):
    """Membuat slug URL maksimal 41 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:41]

def ext2_slug_max_42(text):
    """Membuat slug URL maksimal 42 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:42]

def ext2_slug_max_43(text):
    """Membuat slug URL maksimal 43 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:43]

def ext2_slug_max_44(text):
    """Membuat slug URL maksimal 44 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:44]

def ext2_slug_max_45(text):
    """Membuat slug URL maksimal 45 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:45]

def ext2_slug_max_46(text):
    """Membuat slug URL maksimal 46 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:46]

def ext2_slug_max_47(text):
    """Membuat slug URL maksimal 47 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:47]

def ext2_slug_max_48(text):
    """Membuat slug URL maksimal 48 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:48]

def ext2_slug_max_49(text):
    """Membuat slug URL maksimal 49 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:49]

def ext2_slug_max_50(text):
    """Membuat slug URL maksimal 50 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:50]

def ext2_slug_max_51(text):
    """Membuat slug URL maksimal 51 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:51]

def ext2_slug_max_52(text):
    """Membuat slug URL maksimal 52 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:52]

def ext2_slug_max_53(text):
    """Membuat slug URL maksimal 53 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:53]

def ext2_slug_max_54(text):
    """Membuat slug URL maksimal 54 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:54]

def ext2_slug_max_55(text):
    """Membuat slug URL maksimal 55 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:55]

def ext2_slug_max_56(text):
    """Membuat slug URL maksimal 56 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:56]

def ext2_slug_max_57(text):
    """Membuat slug URL maksimal 57 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:57]

def ext2_slug_max_58(text):
    """Membuat slug URL maksimal 58 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:58]

def ext2_slug_max_59(text):
    """Membuat slug URL maksimal 59 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:59]

def ext2_slug_max_60(text):
    """Membuat slug URL maksimal 60 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:60]

def ext2_slug_max_61(text):
    """Membuat slug URL maksimal 61 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:61]

def ext2_slug_max_62(text):
    """Membuat slug URL maksimal 62 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:62]

def ext2_slug_max_63(text):
    """Membuat slug URL maksimal 63 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:63]

def ext2_slug_max_64(text):
    """Membuat slug URL maksimal 64 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:64]

def ext2_slug_max_65(text):
    """Membuat slug URL maksimal 65 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:65]

def ext2_slug_max_66(text):
    """Membuat slug URL maksimal 66 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:66]

def ext2_slug_max_67(text):
    """Membuat slug URL maksimal 67 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:67]

def ext2_slug_max_68(text):
    """Membuat slug URL maksimal 68 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:68]

def ext2_slug_max_69(text):
    """Membuat slug URL maksimal 69 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:69]

def ext2_slug_max_70(text):
    """Membuat slug URL maksimal 70 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:70]

def ext2_slug_max_71(text):
    """Membuat slug URL maksimal 71 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:71]

def ext2_slug_max_72(text):
    """Membuat slug URL maksimal 72 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:72]

def ext2_slug_max_73(text):
    """Membuat slug URL maksimal 73 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:73]

def ext2_slug_max_74(text):
    """Membuat slug URL maksimal 74 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:74]

def ext2_slug_max_75(text):
    """Membuat slug URL maksimal 75 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:75]

def ext2_slug_max_76(text):
    """Membuat slug URL maksimal 76 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:76]

def ext2_slug_max_77(text):
    """Membuat slug URL maksimal 77 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:77]

def ext2_slug_max_78(text):
    """Membuat slug URL maksimal 78 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:78]

def ext2_slug_max_79(text):
    """Membuat slug URL maksimal 79 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:79]

def ext2_slug_max_80(text):
    """Membuat slug URL maksimal 80 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:80]

def ext2_slug_max_81(text):
    """Membuat slug URL maksimal 81 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:81]

def ext2_slug_max_82(text):
    """Membuat slug URL maksimal 82 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:82]

def ext2_slug_max_83(text):
    """Membuat slug URL maksimal 83 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:83]

def ext2_slug_max_84(text):
    """Membuat slug URL maksimal 84 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:84]

def ext2_slug_max_85(text):
    """Membuat slug URL maksimal 85 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:85]

def ext2_slug_max_86(text):
    """Membuat slug URL maksimal 86 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:86]

def ext2_slug_max_87(text):
    """Membuat slug URL maksimal 87 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:87]

def ext2_slug_max_88(text):
    """Membuat slug URL maksimal 88 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:88]

def ext2_slug_max_89(text):
    """Membuat slug URL maksimal 89 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:89]

def ext2_slug_max_90(text):
    """Membuat slug URL maksimal 90 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:90]

def ext2_slug_max_91(text):
    """Membuat slug URL maksimal 91 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:91]

def ext2_slug_max_92(text):
    """Membuat slug URL maksimal 92 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:92]

def ext2_slug_max_93(text):
    """Membuat slug URL maksimal 93 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:93]

def ext2_slug_max_94(text):
    """Membuat slug URL maksimal 94 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:94]

def ext2_slug_max_95(text):
    """Membuat slug URL maksimal 95 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:95]

def ext2_slug_max_96(text):
    """Membuat slug URL maksimal 96 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:96]

def ext2_slug_max_97(text):
    """Membuat slug URL maksimal 97 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:97]

def ext2_slug_max_98(text):
    """Membuat slug URL maksimal 98 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:98]

def ext2_slug_max_99(text):
    """Membuat slug URL maksimal 99 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:99]

def ext2_slug_max_100(text):
    """Membuat slug URL maksimal 100 karakter."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    return re.sub(r"[\s-]+", "-", s).strip("-")[:100]

# --- Batch2 Grup 2: Character Length Gates (101-200) ---
def ext2_len_at_least_5(text):
    """Mengecek apakah teks memiliki minimal 5 karakter."""
    return len(str(text or "").strip()) >= 5

def ext2_len_at_least_10(text):
    """Mengecek apakah teks memiliki minimal 10 karakter."""
    return len(str(text or "").strip()) >= 10

def ext2_len_at_least_15(text):
    """Mengecek apakah teks memiliki minimal 15 karakter."""
    return len(str(text or "").strip()) >= 15

def ext2_len_at_least_20(text):
    """Mengecek apakah teks memiliki minimal 20 karakter."""
    return len(str(text or "").strip()) >= 20

def ext2_len_at_least_25(text):
    """Mengecek apakah teks memiliki minimal 25 karakter."""
    return len(str(text or "").strip()) >= 25

def ext2_len_at_least_30(text):
    """Mengecek apakah teks memiliki minimal 30 karakter."""
    return len(str(text or "").strip()) >= 30

def ext2_len_at_least_35(text):
    """Mengecek apakah teks memiliki minimal 35 karakter."""
    return len(str(text or "").strip()) >= 35

def ext2_len_at_least_40(text):
    """Mengecek apakah teks memiliki minimal 40 karakter."""
    return len(str(text or "").strip()) >= 40

def ext2_len_at_least_45(text):
    """Mengecek apakah teks memiliki minimal 45 karakter."""
    return len(str(text or "").strip()) >= 45

def ext2_len_at_least_50(text):
    """Mengecek apakah teks memiliki minimal 50 karakter."""
    return len(str(text or "").strip()) >= 50

def ext2_len_at_least_55(text):
    """Mengecek apakah teks memiliki minimal 55 karakter."""
    return len(str(text or "").strip()) >= 55

def ext2_len_at_least_60(text):
    """Mengecek apakah teks memiliki minimal 60 karakter."""
    return len(str(text or "").strip()) >= 60

def ext2_len_at_least_65(text):
    """Mengecek apakah teks memiliki minimal 65 karakter."""
    return len(str(text or "").strip()) >= 65

def ext2_len_at_least_70(text):
    """Mengecek apakah teks memiliki minimal 70 karakter."""
    return len(str(text or "").strip()) >= 70

def ext2_len_at_least_75(text):
    """Mengecek apakah teks memiliki minimal 75 karakter."""
    return len(str(text or "").strip()) >= 75

def ext2_len_at_least_80(text):
    """Mengecek apakah teks memiliki minimal 80 karakter."""
    return len(str(text or "").strip()) >= 80

def ext2_len_at_least_85(text):
    """Mengecek apakah teks memiliki minimal 85 karakter."""
    return len(str(text or "").strip()) >= 85

def ext2_len_at_least_90(text):
    """Mengecek apakah teks memiliki minimal 90 karakter."""
    return len(str(text or "").strip()) >= 90

def ext2_len_at_least_95(text):
    """Mengecek apakah teks memiliki minimal 95 karakter."""
    return len(str(text or "").strip()) >= 95

def ext2_len_at_least_100(text):
    """Mengecek apakah teks memiliki minimal 100 karakter."""
    return len(str(text or "").strip()) >= 100

def ext2_len_at_least_105(text):
    """Mengecek apakah teks memiliki minimal 105 karakter."""
    return len(str(text or "").strip()) >= 105

def ext2_len_at_least_110(text):
    """Mengecek apakah teks memiliki minimal 110 karakter."""
    return len(str(text or "").strip()) >= 110

def ext2_len_at_least_115(text):
    """Mengecek apakah teks memiliki minimal 115 karakter."""
    return len(str(text or "").strip()) >= 115

def ext2_len_at_least_120(text):
    """Mengecek apakah teks memiliki minimal 120 karakter."""
    return len(str(text or "").strip()) >= 120

def ext2_len_at_least_125(text):
    """Mengecek apakah teks memiliki minimal 125 karakter."""
    return len(str(text or "").strip()) >= 125

def ext2_len_at_least_130(text):
    """Mengecek apakah teks memiliki minimal 130 karakter."""
    return len(str(text or "").strip()) >= 130

def ext2_len_at_least_135(text):
    """Mengecek apakah teks memiliki minimal 135 karakter."""
    return len(str(text or "").strip()) >= 135

def ext2_len_at_least_140(text):
    """Mengecek apakah teks memiliki minimal 140 karakter."""
    return len(str(text or "").strip()) >= 140

def ext2_len_at_least_145(text):
    """Mengecek apakah teks memiliki minimal 145 karakter."""
    return len(str(text or "").strip()) >= 145

def ext2_len_at_least_150(text):
    """Mengecek apakah teks memiliki minimal 150 karakter."""
    return len(str(text or "").strip()) >= 150

def ext2_len_at_least_155(text):
    """Mengecek apakah teks memiliki minimal 155 karakter."""
    return len(str(text or "").strip()) >= 155

def ext2_len_at_least_160(text):
    """Mengecek apakah teks memiliki minimal 160 karakter."""
    return len(str(text or "").strip()) >= 160

def ext2_len_at_least_165(text):
    """Mengecek apakah teks memiliki minimal 165 karakter."""
    return len(str(text or "").strip()) >= 165

def ext2_len_at_least_170(text):
    """Mengecek apakah teks memiliki minimal 170 karakter."""
    return len(str(text or "").strip()) >= 170

def ext2_len_at_least_175(text):
    """Mengecek apakah teks memiliki minimal 175 karakter."""
    return len(str(text or "").strip()) >= 175

def ext2_len_at_least_180(text):
    """Mengecek apakah teks memiliki minimal 180 karakter."""
    return len(str(text or "").strip()) >= 180

def ext2_len_at_least_185(text):
    """Mengecek apakah teks memiliki minimal 185 karakter."""
    return len(str(text or "").strip()) >= 185

def ext2_len_at_least_190(text):
    """Mengecek apakah teks memiliki minimal 190 karakter."""
    return len(str(text or "").strip()) >= 190

def ext2_len_at_least_195(text):
    """Mengecek apakah teks memiliki minimal 195 karakter."""
    return len(str(text or "").strip()) >= 195

def ext2_len_at_least_200(text):
    """Mengecek apakah teks memiliki minimal 200 karakter."""
    return len(str(text or "").strip()) >= 200

def ext2_len_at_least_205(text):
    """Mengecek apakah teks memiliki minimal 205 karakter."""
    return len(str(text or "").strip()) >= 205

def ext2_len_at_least_210(text):
    """Mengecek apakah teks memiliki minimal 210 karakter."""
    return len(str(text or "").strip()) >= 210

def ext2_len_at_least_215(text):
    """Mengecek apakah teks memiliki minimal 215 karakter."""
    return len(str(text or "").strip()) >= 215

def ext2_len_at_least_220(text):
    """Mengecek apakah teks memiliki minimal 220 karakter."""
    return len(str(text or "").strip()) >= 220

def ext2_len_at_least_225(text):
    """Mengecek apakah teks memiliki minimal 225 karakter."""
    return len(str(text or "").strip()) >= 225

def ext2_len_at_least_230(text):
    """Mengecek apakah teks memiliki minimal 230 karakter."""
    return len(str(text or "").strip()) >= 230

def ext2_len_at_least_235(text):
    """Mengecek apakah teks memiliki minimal 235 karakter."""
    return len(str(text or "").strip()) >= 235

def ext2_len_at_least_240(text):
    """Mengecek apakah teks memiliki minimal 240 karakter."""
    return len(str(text or "").strip()) >= 240

def ext2_len_at_least_245(text):
    """Mengecek apakah teks memiliki minimal 245 karakter."""
    return len(str(text or "").strip()) >= 245

def ext2_len_at_least_250(text):
    """Mengecek apakah teks memiliki minimal 250 karakter."""
    return len(str(text or "").strip()) >= 250

def ext2_len_at_least_255(text):
    """Mengecek apakah teks memiliki minimal 255 karakter."""
    return len(str(text or "").strip()) >= 255

def ext2_len_at_least_260(text):
    """Mengecek apakah teks memiliki minimal 260 karakter."""
    return len(str(text or "").strip()) >= 260

def ext2_len_at_least_265(text):
    """Mengecek apakah teks memiliki minimal 265 karakter."""
    return len(str(text or "").strip()) >= 265

def ext2_len_at_least_270(text):
    """Mengecek apakah teks memiliki minimal 270 karakter."""
    return len(str(text or "").strip()) >= 270

def ext2_len_at_least_275(text):
    """Mengecek apakah teks memiliki minimal 275 karakter."""
    return len(str(text or "").strip()) >= 275

def ext2_len_at_least_280(text):
    """Mengecek apakah teks memiliki minimal 280 karakter."""
    return len(str(text or "").strip()) >= 280

def ext2_len_at_least_285(text):
    """Mengecek apakah teks memiliki minimal 285 karakter."""
    return len(str(text or "").strip()) >= 285

def ext2_len_at_least_290(text):
    """Mengecek apakah teks memiliki minimal 290 karakter."""
    return len(str(text or "").strip()) >= 290

def ext2_len_at_least_295(text):
    """Mengecek apakah teks memiliki minimal 295 karakter."""
    return len(str(text or "").strip()) >= 295

def ext2_len_at_least_300(text):
    """Mengecek apakah teks memiliki minimal 300 karakter."""
    return len(str(text or "").strip()) >= 300

def ext2_len_at_least_305(text):
    """Mengecek apakah teks memiliki minimal 305 karakter."""
    return len(str(text or "").strip()) >= 305

def ext2_len_at_least_310(text):
    """Mengecek apakah teks memiliki minimal 310 karakter."""
    return len(str(text or "").strip()) >= 310

def ext2_len_at_least_315(text):
    """Mengecek apakah teks memiliki minimal 315 karakter."""
    return len(str(text or "").strip()) >= 315

def ext2_len_at_least_320(text):
    """Mengecek apakah teks memiliki minimal 320 karakter."""
    return len(str(text or "").strip()) >= 320

def ext2_len_at_least_325(text):
    """Mengecek apakah teks memiliki minimal 325 karakter."""
    return len(str(text or "").strip()) >= 325

def ext2_len_at_least_330(text):
    """Mengecek apakah teks memiliki minimal 330 karakter."""
    return len(str(text or "").strip()) >= 330

def ext2_len_at_least_335(text):
    """Mengecek apakah teks memiliki minimal 335 karakter."""
    return len(str(text or "").strip()) >= 335

def ext2_len_at_least_340(text):
    """Mengecek apakah teks memiliki minimal 340 karakter."""
    return len(str(text or "").strip()) >= 340

def ext2_len_at_least_345(text):
    """Mengecek apakah teks memiliki minimal 345 karakter."""
    return len(str(text or "").strip()) >= 345

def ext2_len_at_least_350(text):
    """Mengecek apakah teks memiliki minimal 350 karakter."""
    return len(str(text or "").strip()) >= 350

def ext2_len_at_least_355(text):
    """Mengecek apakah teks memiliki minimal 355 karakter."""
    return len(str(text or "").strip()) >= 355

def ext2_len_at_least_360(text):
    """Mengecek apakah teks memiliki minimal 360 karakter."""
    return len(str(text or "").strip()) >= 360

def ext2_len_at_least_365(text):
    """Mengecek apakah teks memiliki minimal 365 karakter."""
    return len(str(text or "").strip()) >= 365

def ext2_len_at_least_370(text):
    """Mengecek apakah teks memiliki minimal 370 karakter."""
    return len(str(text or "").strip()) >= 370

def ext2_len_at_least_375(text):
    """Mengecek apakah teks memiliki minimal 375 karakter."""
    return len(str(text or "").strip()) >= 375

def ext2_len_at_least_380(text):
    """Mengecek apakah teks memiliki minimal 380 karakter."""
    return len(str(text or "").strip()) >= 380

def ext2_len_at_least_385(text):
    """Mengecek apakah teks memiliki minimal 385 karakter."""
    return len(str(text or "").strip()) >= 385

def ext2_len_at_least_390(text):
    """Mengecek apakah teks memiliki minimal 390 karakter."""
    return len(str(text or "").strip()) >= 390

def ext2_len_at_least_395(text):
    """Mengecek apakah teks memiliki minimal 395 karakter."""
    return len(str(text or "").strip()) >= 395

def ext2_len_at_least_400(text):
    """Mengecek apakah teks memiliki minimal 400 karakter."""
    return len(str(text or "").strip()) >= 400

def ext2_len_at_least_405(text):
    """Mengecek apakah teks memiliki minimal 405 karakter."""
    return len(str(text or "").strip()) >= 405

def ext2_len_at_least_410(text):
    """Mengecek apakah teks memiliki minimal 410 karakter."""
    return len(str(text or "").strip()) >= 410

def ext2_len_at_least_415(text):
    """Mengecek apakah teks memiliki minimal 415 karakter."""
    return len(str(text or "").strip()) >= 415

def ext2_len_at_least_420(text):
    """Mengecek apakah teks memiliki minimal 420 karakter."""
    return len(str(text or "").strip()) >= 420

def ext2_len_at_least_425(text):
    """Mengecek apakah teks memiliki minimal 425 karakter."""
    return len(str(text or "").strip()) >= 425

def ext2_len_at_least_430(text):
    """Mengecek apakah teks memiliki minimal 430 karakter."""
    return len(str(text or "").strip()) >= 430

def ext2_len_at_least_435(text):
    """Mengecek apakah teks memiliki minimal 435 karakter."""
    return len(str(text or "").strip()) >= 435

def ext2_len_at_least_440(text):
    """Mengecek apakah teks memiliki minimal 440 karakter."""
    return len(str(text or "").strip()) >= 440

def ext2_len_at_least_445(text):
    """Mengecek apakah teks memiliki minimal 445 karakter."""
    return len(str(text or "").strip()) >= 445

def ext2_len_at_least_450(text):
    """Mengecek apakah teks memiliki minimal 450 karakter."""
    return len(str(text or "").strip()) >= 450

def ext2_len_at_least_455(text):
    """Mengecek apakah teks memiliki minimal 455 karakter."""
    return len(str(text or "").strip()) >= 455

def ext2_len_at_least_460(text):
    """Mengecek apakah teks memiliki minimal 460 karakter."""
    return len(str(text or "").strip()) >= 460

def ext2_len_at_least_465(text):
    """Mengecek apakah teks memiliki minimal 465 karakter."""
    return len(str(text or "").strip()) >= 465

def ext2_len_at_least_470(text):
    """Mengecek apakah teks memiliki minimal 470 karakter."""
    return len(str(text or "").strip()) >= 470

def ext2_len_at_least_475(text):
    """Mengecek apakah teks memiliki minimal 475 karakter."""
    return len(str(text or "").strip()) >= 475

def ext2_len_at_least_480(text):
    """Mengecek apakah teks memiliki minimal 480 karakter."""
    return len(str(text or "").strip()) >= 480

def ext2_len_at_least_485(text):
    """Mengecek apakah teks memiliki minimal 485 karakter."""
    return len(str(text or "").strip()) >= 485

def ext2_len_at_least_490(text):
    """Mengecek apakah teks memiliki minimal 490 karakter."""
    return len(str(text or "").strip()) >= 490

def ext2_len_at_least_495(text):
    """Mengecek apakah teks memiliki minimal 495 karakter."""
    return len(str(text or "").strip()) >= 495

def ext2_len_at_least_500(text):
    """Mengecek apakah teks memiliki minimal 500 karakter."""
    return len(str(text or "").strip()) >= 500

# --- Batch2 Grup 3: Percentage Multipliers (201-300) ---
def ext2_pct_of_1(value):
    """Menghitung 1% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.01, 4)

def ext2_pct_of_2(value):
    """Menghitung 2% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.02, 4)

def ext2_pct_of_3(value):
    """Menghitung 3% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.03, 4)

def ext2_pct_of_4(value):
    """Menghitung 4% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.04, 4)

def ext2_pct_of_5(value):
    """Menghitung 5% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.05, 4)

def ext2_pct_of_6(value):
    """Menghitung 6% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.06, 4)

def ext2_pct_of_7(value):
    """Menghitung 7% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.07, 4)

def ext2_pct_of_8(value):
    """Menghitung 8% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.08, 4)

def ext2_pct_of_9(value):
    """Menghitung 9% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.09, 4)

def ext2_pct_of_10(value):
    """Menghitung 10% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.1, 4)

def ext2_pct_of_11(value):
    """Menghitung 11% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.11, 4)

def ext2_pct_of_12(value):
    """Menghitung 12% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.12, 4)

def ext2_pct_of_13(value):
    """Menghitung 13% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.13, 4)

def ext2_pct_of_14(value):
    """Menghitung 14% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.14, 4)

def ext2_pct_of_15(value):
    """Menghitung 15% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.15, 4)

def ext2_pct_of_16(value):
    """Menghitung 16% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.16, 4)

def ext2_pct_of_17(value):
    """Menghitung 17% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.17, 4)

def ext2_pct_of_18(value):
    """Menghitung 18% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.18, 4)

def ext2_pct_of_19(value):
    """Menghitung 19% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.19, 4)

def ext2_pct_of_20(value):
    """Menghitung 20% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.2, 4)

def ext2_pct_of_21(value):
    """Menghitung 21% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.21, 4)

def ext2_pct_of_22(value):
    """Menghitung 22% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.22, 4)

def ext2_pct_of_23(value):
    """Menghitung 23% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.23, 4)

def ext2_pct_of_24(value):
    """Menghitung 24% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.24, 4)

def ext2_pct_of_25(value):
    """Menghitung 25% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.25, 4)

def ext2_pct_of_26(value):
    """Menghitung 26% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.26, 4)

def ext2_pct_of_27(value):
    """Menghitung 27% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.27, 4)

def ext2_pct_of_28(value):
    """Menghitung 28% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.28, 4)

def ext2_pct_of_29(value):
    """Menghitung 29% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.29, 4)

def ext2_pct_of_30(value):
    """Menghitung 30% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.3, 4)

def ext2_pct_of_31(value):
    """Menghitung 31% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.31, 4)

def ext2_pct_of_32(value):
    """Menghitung 32% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.32, 4)

def ext2_pct_of_33(value):
    """Menghitung 33% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.33, 4)

def ext2_pct_of_34(value):
    """Menghitung 34% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.34, 4)

def ext2_pct_of_35(value):
    """Menghitung 35% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.35, 4)

def ext2_pct_of_36(value):
    """Menghitung 36% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.36, 4)

def ext2_pct_of_37(value):
    """Menghitung 37% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.37, 4)

def ext2_pct_of_38(value):
    """Menghitung 38% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.38, 4)

def ext2_pct_of_39(value):
    """Menghitung 39% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.39, 4)

def ext2_pct_of_40(value):
    """Menghitung 40% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.4, 4)

def ext2_pct_of_41(value):
    """Menghitung 41% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.41, 4)

def ext2_pct_of_42(value):
    """Menghitung 42% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.42, 4)

def ext2_pct_of_43(value):
    """Menghitung 43% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.43, 4)

def ext2_pct_of_44(value):
    """Menghitung 44% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.44, 4)

def ext2_pct_of_45(value):
    """Menghitung 45% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.45, 4)

def ext2_pct_of_46(value):
    """Menghitung 46% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.46, 4)

def ext2_pct_of_47(value):
    """Menghitung 47% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.47, 4)

def ext2_pct_of_48(value):
    """Menghitung 48% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.48, 4)

def ext2_pct_of_49(value):
    """Menghitung 49% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.49, 4)

def ext2_pct_of_50(value):
    """Menghitung 50% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.5, 4)

def ext2_pct_of_51(value):
    """Menghitung 51% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.51, 4)

def ext2_pct_of_52(value):
    """Menghitung 52% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.52, 4)

def ext2_pct_of_53(value):
    """Menghitung 53% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.53, 4)

def ext2_pct_of_54(value):
    """Menghitung 54% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.54, 4)

def ext2_pct_of_55(value):
    """Menghitung 55% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.55, 4)

def ext2_pct_of_56(value):
    """Menghitung 56% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.56, 4)

def ext2_pct_of_57(value):
    """Menghitung 57% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.57, 4)

def ext2_pct_of_58(value):
    """Menghitung 58% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.58, 4)

def ext2_pct_of_59(value):
    """Menghitung 59% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.59, 4)

def ext2_pct_of_60(value):
    """Menghitung 60% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.6, 4)

def ext2_pct_of_61(value):
    """Menghitung 61% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.61, 4)

def ext2_pct_of_62(value):
    """Menghitung 62% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.62, 4)

def ext2_pct_of_63(value):
    """Menghitung 63% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.63, 4)

def ext2_pct_of_64(value):
    """Menghitung 64% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.64, 4)

def ext2_pct_of_65(value):
    """Menghitung 65% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.65, 4)

def ext2_pct_of_66(value):
    """Menghitung 66% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.66, 4)

def ext2_pct_of_67(value):
    """Menghitung 67% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.67, 4)

def ext2_pct_of_68(value):
    """Menghitung 68% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.68, 4)

def ext2_pct_of_69(value):
    """Menghitung 69% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.69, 4)

def ext2_pct_of_70(value):
    """Menghitung 70% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.7, 4)

def ext2_pct_of_71(value):
    """Menghitung 71% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.71, 4)

def ext2_pct_of_72(value):
    """Menghitung 72% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.72, 4)

def ext2_pct_of_73(value):
    """Menghitung 73% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.73, 4)

def ext2_pct_of_74(value):
    """Menghitung 74% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.74, 4)

def ext2_pct_of_75(value):
    """Menghitung 75% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.75, 4)

def ext2_pct_of_76(value):
    """Menghitung 76% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.76, 4)

def ext2_pct_of_77(value):
    """Menghitung 77% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.77, 4)

def ext2_pct_of_78(value):
    """Menghitung 78% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.78, 4)

def ext2_pct_of_79(value):
    """Menghitung 79% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.79, 4)

def ext2_pct_of_80(value):
    """Menghitung 80% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.8, 4)

def ext2_pct_of_81(value):
    """Menghitung 81% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.81, 4)

def ext2_pct_of_82(value):
    """Menghitung 82% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.82, 4)

def ext2_pct_of_83(value):
    """Menghitung 83% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.83, 4)

def ext2_pct_of_84(value):
    """Menghitung 84% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.84, 4)

def ext2_pct_of_85(value):
    """Menghitung 85% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.85, 4)

def ext2_pct_of_86(value):
    """Menghitung 86% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.86, 4)

def ext2_pct_of_87(value):
    """Menghitung 87% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.87, 4)

def ext2_pct_of_88(value):
    """Menghitung 88% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.88, 4)

def ext2_pct_of_89(value):
    """Menghitung 89% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.89, 4)

def ext2_pct_of_90(value):
    """Menghitung 90% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.9, 4)

def ext2_pct_of_91(value):
    """Menghitung 91% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.91, 4)

def ext2_pct_of_92(value):
    """Menghitung 92% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.92, 4)

def ext2_pct_of_93(value):
    """Menghitung 93% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.93, 4)

def ext2_pct_of_94(value):
    """Menghitung 94% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.94, 4)

def ext2_pct_of_95(value):
    """Menghitung 95% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.95, 4)

def ext2_pct_of_96(value):
    """Menghitung 96% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.96, 4)

def ext2_pct_of_97(value):
    """Menghitung 97% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.97, 4)

def ext2_pct_of_98(value):
    """Menghitung 98% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.98, 4)

def ext2_pct_of_99(value):
    """Menghitung 99% dari sebuah nilai numerik."""
    return round(float(value or 0) * 0.99, 4)

def ext2_pct_of_100(value):
    """Menghitung 100% dari sebuah nilai numerik."""
    return round(float(value or 0) * 1.0, 4)

# --- Batch2 Grup 4: Pagination Offsets (301-400) ---
def ext2_page_offset_5(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 5 item."""
    return max(0, int(page_num or 1) - 1) * 5

def ext2_page_offset_10(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 10 item."""
    return max(0, int(page_num or 1) - 1) * 10

def ext2_page_offset_15(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 15 item."""
    return max(0, int(page_num or 1) - 1) * 15

def ext2_page_offset_20(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 20 item."""
    return max(0, int(page_num or 1) - 1) * 20

def ext2_page_offset_25(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 25 item."""
    return max(0, int(page_num or 1) - 1) * 25

def ext2_page_offset_30(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 30 item."""
    return max(0, int(page_num or 1) - 1) * 30

def ext2_page_offset_35(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 35 item."""
    return max(0, int(page_num or 1) - 1) * 35

def ext2_page_offset_40(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 40 item."""
    return max(0, int(page_num or 1) - 1) * 40

def ext2_page_offset_45(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 45 item."""
    return max(0, int(page_num or 1) - 1) * 45

def ext2_page_offset_50(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 50 item."""
    return max(0, int(page_num or 1) - 1) * 50

def ext2_page_offset_55(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 55 item."""
    return max(0, int(page_num or 1) - 1) * 55

def ext2_page_offset_60(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 60 item."""
    return max(0, int(page_num or 1) - 1) * 60

def ext2_page_offset_65(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 65 item."""
    return max(0, int(page_num or 1) - 1) * 65

def ext2_page_offset_70(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 70 item."""
    return max(0, int(page_num or 1) - 1) * 70

def ext2_page_offset_75(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 75 item."""
    return max(0, int(page_num or 1) - 1) * 75

def ext2_page_offset_80(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 80 item."""
    return max(0, int(page_num or 1) - 1) * 80

def ext2_page_offset_85(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 85 item."""
    return max(0, int(page_num or 1) - 1) * 85

def ext2_page_offset_90(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 90 item."""
    return max(0, int(page_num or 1) - 1) * 90

def ext2_page_offset_95(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 95 item."""
    return max(0, int(page_num or 1) - 1) * 95

def ext2_page_offset_100(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 100 item."""
    return max(0, int(page_num or 1) - 1) * 100

def ext2_page_offset_105(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 105 item."""
    return max(0, int(page_num or 1) - 1) * 105

def ext2_page_offset_110(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 110 item."""
    return max(0, int(page_num or 1) - 1) * 110

def ext2_page_offset_115(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 115 item."""
    return max(0, int(page_num or 1) - 1) * 115

def ext2_page_offset_120(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 120 item."""
    return max(0, int(page_num or 1) - 1) * 120

def ext2_page_offset_125(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 125 item."""
    return max(0, int(page_num or 1) - 1) * 125

def ext2_page_offset_130(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 130 item."""
    return max(0, int(page_num or 1) - 1) * 130

def ext2_page_offset_135(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 135 item."""
    return max(0, int(page_num or 1) - 1) * 135

def ext2_page_offset_140(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 140 item."""
    return max(0, int(page_num or 1) - 1) * 140

def ext2_page_offset_145(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 145 item."""
    return max(0, int(page_num or 1) - 1) * 145

def ext2_page_offset_150(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 150 item."""
    return max(0, int(page_num or 1) - 1) * 150

def ext2_page_offset_155(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 155 item."""
    return max(0, int(page_num or 1) - 1) * 155

def ext2_page_offset_160(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 160 item."""
    return max(0, int(page_num or 1) - 1) * 160

def ext2_page_offset_165(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 165 item."""
    return max(0, int(page_num or 1) - 1) * 165

def ext2_page_offset_170(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 170 item."""
    return max(0, int(page_num or 1) - 1) * 170

def ext2_page_offset_175(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 175 item."""
    return max(0, int(page_num or 1) - 1) * 175

def ext2_page_offset_180(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 180 item."""
    return max(0, int(page_num or 1) - 1) * 180

def ext2_page_offset_185(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 185 item."""
    return max(0, int(page_num or 1) - 1) * 185

def ext2_page_offset_190(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 190 item."""
    return max(0, int(page_num or 1) - 1) * 190

def ext2_page_offset_195(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 195 item."""
    return max(0, int(page_num or 1) - 1) * 195

def ext2_page_offset_200(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 200 item."""
    return max(0, int(page_num or 1) - 1) * 200

def ext2_page_offset_205(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 205 item."""
    return max(0, int(page_num or 1) - 1) * 205

def ext2_page_offset_210(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 210 item."""
    return max(0, int(page_num or 1) - 1) * 210

def ext2_page_offset_215(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 215 item."""
    return max(0, int(page_num or 1) - 1) * 215

def ext2_page_offset_220(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 220 item."""
    return max(0, int(page_num or 1) - 1) * 220

def ext2_page_offset_225(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 225 item."""
    return max(0, int(page_num or 1) - 1) * 225

def ext2_page_offset_230(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 230 item."""
    return max(0, int(page_num or 1) - 1) * 230

def ext2_page_offset_235(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 235 item."""
    return max(0, int(page_num or 1) - 1) * 235

def ext2_page_offset_240(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 240 item."""
    return max(0, int(page_num or 1) - 1) * 240

def ext2_page_offset_245(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 245 item."""
    return max(0, int(page_num or 1) - 1) * 245

def ext2_page_offset_250(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 250 item."""
    return max(0, int(page_num or 1) - 1) * 250

def ext2_page_offset_255(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 255 item."""
    return max(0, int(page_num or 1) - 1) * 255

def ext2_page_offset_260(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 260 item."""
    return max(0, int(page_num or 1) - 1) * 260

def ext2_page_offset_265(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 265 item."""
    return max(0, int(page_num or 1) - 1) * 265

def ext2_page_offset_270(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 270 item."""
    return max(0, int(page_num or 1) - 1) * 270

def ext2_page_offset_275(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 275 item."""
    return max(0, int(page_num or 1) - 1) * 275

def ext2_page_offset_280(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 280 item."""
    return max(0, int(page_num or 1) - 1) * 280

def ext2_page_offset_285(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 285 item."""
    return max(0, int(page_num or 1) - 1) * 285

def ext2_page_offset_290(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 290 item."""
    return max(0, int(page_num or 1) - 1) * 290

def ext2_page_offset_295(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 295 item."""
    return max(0, int(page_num or 1) - 1) * 295

def ext2_page_offset_300(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 300 item."""
    return max(0, int(page_num or 1) - 1) * 300

def ext2_page_offset_305(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 305 item."""
    return max(0, int(page_num or 1) - 1) * 305

def ext2_page_offset_310(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 310 item."""
    return max(0, int(page_num or 1) - 1) * 310

def ext2_page_offset_315(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 315 item."""
    return max(0, int(page_num or 1) - 1) * 315

def ext2_page_offset_320(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 320 item."""
    return max(0, int(page_num or 1) - 1) * 320

def ext2_page_offset_325(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 325 item."""
    return max(0, int(page_num or 1) - 1) * 325

def ext2_page_offset_330(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 330 item."""
    return max(0, int(page_num or 1) - 1) * 330

def ext2_page_offset_335(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 335 item."""
    return max(0, int(page_num or 1) - 1) * 335

def ext2_page_offset_340(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 340 item."""
    return max(0, int(page_num or 1) - 1) * 340

def ext2_page_offset_345(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 345 item."""
    return max(0, int(page_num or 1) - 1) * 345

def ext2_page_offset_350(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 350 item."""
    return max(0, int(page_num or 1) - 1) * 350

def ext2_page_offset_355(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 355 item."""
    return max(0, int(page_num or 1) - 1) * 355

def ext2_page_offset_360(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 360 item."""
    return max(0, int(page_num or 1) - 1) * 360

def ext2_page_offset_365(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 365 item."""
    return max(0, int(page_num or 1) - 1) * 365

def ext2_page_offset_370(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 370 item."""
    return max(0, int(page_num or 1) - 1) * 370

def ext2_page_offset_375(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 375 item."""
    return max(0, int(page_num or 1) - 1) * 375

def ext2_page_offset_380(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 380 item."""
    return max(0, int(page_num or 1) - 1) * 380

def ext2_page_offset_385(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 385 item."""
    return max(0, int(page_num or 1) - 1) * 385

def ext2_page_offset_390(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 390 item."""
    return max(0, int(page_num or 1) - 1) * 390

def ext2_page_offset_395(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 395 item."""
    return max(0, int(page_num or 1) - 1) * 395

def ext2_page_offset_400(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 400 item."""
    return max(0, int(page_num or 1) - 1) * 400

def ext2_page_offset_405(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 405 item."""
    return max(0, int(page_num or 1) - 1) * 405

def ext2_page_offset_410(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 410 item."""
    return max(0, int(page_num or 1) - 1) * 410

def ext2_page_offset_415(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 415 item."""
    return max(0, int(page_num or 1) - 1) * 415

def ext2_page_offset_420(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 420 item."""
    return max(0, int(page_num or 1) - 1) * 420

def ext2_page_offset_425(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 425 item."""
    return max(0, int(page_num or 1) - 1) * 425

def ext2_page_offset_430(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 430 item."""
    return max(0, int(page_num or 1) - 1) * 430

def ext2_page_offset_435(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 435 item."""
    return max(0, int(page_num or 1) - 1) * 435

def ext2_page_offset_440(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 440 item."""
    return max(0, int(page_num or 1) - 1) * 440

def ext2_page_offset_445(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 445 item."""
    return max(0, int(page_num or 1) - 1) * 445

def ext2_page_offset_450(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 450 item."""
    return max(0, int(page_num or 1) - 1) * 450

def ext2_page_offset_455(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 455 item."""
    return max(0, int(page_num or 1) - 1) * 455

def ext2_page_offset_460(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 460 item."""
    return max(0, int(page_num or 1) - 1) * 460

def ext2_page_offset_465(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 465 item."""
    return max(0, int(page_num or 1) - 1) * 465

def ext2_page_offset_470(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 470 item."""
    return max(0, int(page_num or 1) - 1) * 470

def ext2_page_offset_475(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 475 item."""
    return max(0, int(page_num or 1) - 1) * 475

def ext2_page_offset_480(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 480 item."""
    return max(0, int(page_num or 1) - 1) * 480

def ext2_page_offset_485(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 485 item."""
    return max(0, int(page_num or 1) - 1) * 485

def ext2_page_offset_490(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 490 item."""
    return max(0, int(page_num or 1) - 1) * 490

def ext2_page_offset_495(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 495 item."""
    return max(0, int(page_num or 1) - 1) * 495

def ext2_page_offset_500(page_num):
    """Menghitung offset 0-based untuk ukuran halaman 500 item."""
    return max(0, int(page_num or 1) - 1) * 500

# --- Batch2 Grup 5: Last-N Sequence Slicers (401-500) ---
def ext2_list_tail_1(items):
    """Mengambil 1 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-1:] if seq else []

def ext2_list_tail_2(items):
    """Mengambil 2 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-2:] if seq else []

def ext2_list_tail_3(items):
    """Mengambil 3 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-3:] if seq else []

def ext2_list_tail_4(items):
    """Mengambil 4 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-4:] if seq else []

def ext2_list_tail_5(items):
    """Mengambil 5 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-5:] if seq else []

def ext2_list_tail_6(items):
    """Mengambil 6 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-6:] if seq else []

def ext2_list_tail_7(items):
    """Mengambil 7 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-7:] if seq else []

def ext2_list_tail_8(items):
    """Mengambil 8 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-8:] if seq else []

def ext2_list_tail_9(items):
    """Mengambil 9 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-9:] if seq else []

def ext2_list_tail_10(items):
    """Mengambil 10 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-10:] if seq else []

def ext2_list_tail_11(items):
    """Mengambil 11 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-11:] if seq else []

def ext2_list_tail_12(items):
    """Mengambil 12 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-12:] if seq else []

def ext2_list_tail_13(items):
    """Mengambil 13 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-13:] if seq else []

def ext2_list_tail_14(items):
    """Mengambil 14 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-14:] if seq else []

def ext2_list_tail_15(items):
    """Mengambil 15 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-15:] if seq else []

def ext2_list_tail_16(items):
    """Mengambil 16 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-16:] if seq else []

def ext2_list_tail_17(items):
    """Mengambil 17 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-17:] if seq else []

def ext2_list_tail_18(items):
    """Mengambil 18 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-18:] if seq else []

def ext2_list_tail_19(items):
    """Mengambil 19 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-19:] if seq else []

def ext2_list_tail_20(items):
    """Mengambil 20 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-20:] if seq else []

def ext2_list_tail_21(items):
    """Mengambil 21 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-21:] if seq else []

def ext2_list_tail_22(items):
    """Mengambil 22 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-22:] if seq else []

def ext2_list_tail_23(items):
    """Mengambil 23 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-23:] if seq else []

def ext2_list_tail_24(items):
    """Mengambil 24 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-24:] if seq else []

def ext2_list_tail_25(items):
    """Mengambil 25 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-25:] if seq else []

def ext2_list_tail_26(items):
    """Mengambil 26 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-26:] if seq else []

def ext2_list_tail_27(items):
    """Mengambil 27 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-27:] if seq else []

def ext2_list_tail_28(items):
    """Mengambil 28 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-28:] if seq else []

def ext2_list_tail_29(items):
    """Mengambil 29 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-29:] if seq else []

def ext2_list_tail_30(items):
    """Mengambil 30 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-30:] if seq else []

def ext2_list_tail_31(items):
    """Mengambil 31 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-31:] if seq else []

def ext2_list_tail_32(items):
    """Mengambil 32 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-32:] if seq else []

def ext2_list_tail_33(items):
    """Mengambil 33 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-33:] if seq else []

def ext2_list_tail_34(items):
    """Mengambil 34 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-34:] if seq else []

def ext2_list_tail_35(items):
    """Mengambil 35 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-35:] if seq else []

def ext2_list_tail_36(items):
    """Mengambil 36 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-36:] if seq else []

def ext2_list_tail_37(items):
    """Mengambil 37 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-37:] if seq else []

def ext2_list_tail_38(items):
    """Mengambil 38 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-38:] if seq else []

def ext2_list_tail_39(items):
    """Mengambil 39 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-39:] if seq else []

def ext2_list_tail_40(items):
    """Mengambil 40 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-40:] if seq else []

def ext2_list_tail_41(items):
    """Mengambil 41 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-41:] if seq else []

def ext2_list_tail_42(items):
    """Mengambil 42 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-42:] if seq else []

def ext2_list_tail_43(items):
    """Mengambil 43 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-43:] if seq else []

def ext2_list_tail_44(items):
    """Mengambil 44 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-44:] if seq else []

def ext2_list_tail_45(items):
    """Mengambil 45 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-45:] if seq else []

def ext2_list_tail_46(items):
    """Mengambil 46 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-46:] if seq else []

def ext2_list_tail_47(items):
    """Mengambil 47 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-47:] if seq else []

def ext2_list_tail_48(items):
    """Mengambil 48 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-48:] if seq else []

def ext2_list_tail_49(items):
    """Mengambil 49 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-49:] if seq else []

def ext2_list_tail_50(items):
    """Mengambil 50 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-50:] if seq else []

def ext2_list_tail_51(items):
    """Mengambil 51 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-51:] if seq else []

def ext2_list_tail_52(items):
    """Mengambil 52 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-52:] if seq else []

def ext2_list_tail_53(items):
    """Mengambil 53 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-53:] if seq else []

def ext2_list_tail_54(items):
    """Mengambil 54 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-54:] if seq else []

def ext2_list_tail_55(items):
    """Mengambil 55 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-55:] if seq else []

def ext2_list_tail_56(items):
    """Mengambil 56 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-56:] if seq else []

def ext2_list_tail_57(items):
    """Mengambil 57 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-57:] if seq else []

def ext2_list_tail_58(items):
    """Mengambil 58 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-58:] if seq else []

def ext2_list_tail_59(items):
    """Mengambil 59 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-59:] if seq else []

def ext2_list_tail_60(items):
    """Mengambil 60 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-60:] if seq else []

def ext2_list_tail_61(items):
    """Mengambil 61 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-61:] if seq else []

def ext2_list_tail_62(items):
    """Mengambil 62 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-62:] if seq else []

def ext2_list_tail_63(items):
    """Mengambil 63 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-63:] if seq else []

def ext2_list_tail_64(items):
    """Mengambil 64 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-64:] if seq else []

def ext2_list_tail_65(items):
    """Mengambil 65 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-65:] if seq else []

def ext2_list_tail_66(items):
    """Mengambil 66 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-66:] if seq else []

def ext2_list_tail_67(items):
    """Mengambil 67 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-67:] if seq else []

def ext2_list_tail_68(items):
    """Mengambil 68 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-68:] if seq else []

def ext2_list_tail_69(items):
    """Mengambil 69 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-69:] if seq else []

def ext2_list_tail_70(items):
    """Mengambil 70 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-70:] if seq else []

def ext2_list_tail_71(items):
    """Mengambil 71 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-71:] if seq else []

def ext2_list_tail_72(items):
    """Mengambil 72 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-72:] if seq else []

def ext2_list_tail_73(items):
    """Mengambil 73 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-73:] if seq else []

def ext2_list_tail_74(items):
    """Mengambil 74 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-74:] if seq else []

def ext2_list_tail_75(items):
    """Mengambil 75 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-75:] if seq else []

def ext2_list_tail_76(items):
    """Mengambil 76 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-76:] if seq else []

def ext2_list_tail_77(items):
    """Mengambil 77 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-77:] if seq else []

def ext2_list_tail_78(items):
    """Mengambil 78 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-78:] if seq else []

def ext2_list_tail_79(items):
    """Mengambil 79 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-79:] if seq else []

def ext2_list_tail_80(items):
    """Mengambil 80 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-80:] if seq else []

def ext2_list_tail_81(items):
    """Mengambil 81 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-81:] if seq else []

def ext2_list_tail_82(items):
    """Mengambil 82 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-82:] if seq else []

def ext2_list_tail_83(items):
    """Mengambil 83 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-83:] if seq else []

def ext2_list_tail_84(items):
    """Mengambil 84 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-84:] if seq else []

def ext2_list_tail_85(items):
    """Mengambil 85 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-85:] if seq else []

def ext2_list_tail_86(items):
    """Mengambil 86 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-86:] if seq else []

def ext2_list_tail_87(items):
    """Mengambil 87 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-87:] if seq else []

def ext2_list_tail_88(items):
    """Mengambil 88 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-88:] if seq else []

def ext2_list_tail_89(items):
    """Mengambil 89 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-89:] if seq else []

def ext2_list_tail_90(items):
    """Mengambil 90 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-90:] if seq else []

def ext2_list_tail_91(items):
    """Mengambil 91 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-91:] if seq else []

def ext2_list_tail_92(items):
    """Mengambil 92 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-92:] if seq else []

def ext2_list_tail_93(items):
    """Mengambil 93 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-93:] if seq else []

def ext2_list_tail_94(items):
    """Mengambil 94 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-94:] if seq else []

def ext2_list_tail_95(items):
    """Mengambil 95 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-95:] if seq else []

def ext2_list_tail_96(items):
    """Mengambil 96 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-96:] if seq else []

def ext2_list_tail_97(items):
    """Mengambil 97 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-97:] if seq else []

def ext2_list_tail_98(items):
    """Mengambil 98 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-98:] if seq else []

def ext2_list_tail_99(items):
    """Mengambil 99 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-99:] if seq else []

def ext2_list_tail_100(items):
    """Mengambil 100 elemen terakhir dari sequence."""
    seq = list(items or [])
    return seq[-100:] if seq else []

# --- Batch2 Grup 6: Common Dict Key Getters (501-600) ---
def ext2_get_key_id(mapping, default=None):
    """Mengambil nilai key 'id' dari dict secara aman."""
    return mapping.get("id", default) if isinstance(mapping, dict) else default

def ext2_get_key_url(mapping, default=None):
    """Mengambil nilai key 'url' dari dict secara aman."""
    return mapping.get("url", default) if isinstance(mapping, dict) else default

def ext2_get_key_link(mapping, default=None):
    """Mengambil nilai key 'link' dari dict secara aman."""
    return mapping.get("link", default) if isinstance(mapping, dict) else default

def ext2_get_key_title(mapping, default=None):
    """Mengambil nilai key 'title' dari dict secara aman."""
    return mapping.get("title", default) if isinstance(mapping, dict) else default

def ext2_get_key_judul(mapping, default=None):
    """Mengambil nilai key 'judul' dari dict secara aman."""
    return mapping.get("judul", default) if isinstance(mapping, dict) else default

def ext2_get_key_name(mapping, default=None):
    """Mengambil nilai key 'name' dari dict secara aman."""
    return mapping.get("name", default) if isinstance(mapping, dict) else default

def ext2_get_key_slug(mapping, default=None):
    """Mengambil nilai key 'slug' dari dict secara aman."""
    return mapping.get("slug", default) if isinstance(mapping, dict) else default

def ext2_get_key_author(mapping, default=None):
    """Mengambil nilai key 'author' dari dict secara aman."""
    return mapping.get("author", default) if isinstance(mapping, dict) else default

def ext2_get_key_source(mapping, default=None):
    """Mengambil nilai key 'source' dari dict secara aman."""
    return mapping.get("source", default) if isinstance(mapping, dict) else default

def ext2_get_key_domain(mapping, default=None):
    """Mengambil nilai key 'domain' dari dict secara aman."""
    return mapping.get("domain", default) if isinstance(mapping, dict) else default

def ext2_get_key_category(mapping, default=None):
    """Mengambil nilai key 'category' dari dict secara aman."""
    return mapping.get("category", default) if isinstance(mapping, dict) else default

def ext2_get_key_tag(mapping, default=None):
    """Mengambil nilai key 'tag' dari dict secara aman."""
    return mapping.get("tag", default) if isinstance(mapping, dict) else default

def ext2_get_key_tags(mapping, default=None):
    """Mengambil nilai key 'tags' dari dict secara aman."""
    return mapping.get("tags", default) if isinstance(mapping, dict) else default

def ext2_get_key_summary(mapping, default=None):
    """Mengambil nilai key 'summary' dari dict secara aman."""
    return mapping.get("summary", default) if isinstance(mapping, dict) else default

def ext2_get_key_description(mapping, default=None):
    """Mengambil nilai key 'description' dari dict secara aman."""
    return mapping.get("description", default) if isinstance(mapping, dict) else default

def ext2_get_key_content(mapping, default=None):
    """Mengambil nilai key 'content' dari dict secara aman."""
    return mapping.get("content", default) if isinstance(mapping, dict) else default

def ext2_get_key_konten(mapping, default=None):
    """Mengambil nilai key 'konten' dari dict secara aman."""
    return mapping.get("konten", default) if isinstance(mapping, dict) else default

def ext2_get_key_body(mapping, default=None):
    """Mengambil nilai key 'body' dari dict secara aman."""
    return mapping.get("body", default) if isinstance(mapping, dict) else default

def ext2_get_key_text(mapping, default=None):
    """Mengambil nilai key 'text' dari dict secara aman."""
    return mapping.get("text", default) if isinstance(mapping, dict) else default

def ext2_get_key_html(mapping, default=None):
    """Mengambil nilai key 'html' dari dict secara aman."""
    return mapping.get("html", default) if isinstance(mapping, dict) else default

def ext2_get_key_image(mapping, default=None):
    """Mengambil nilai key 'image' dari dict secara aman."""
    return mapping.get("image", default) if isinstance(mapping, dict) else default

def ext2_get_key_gambar(mapping, default=None):
    """Mengambil nilai key 'gambar' dari dict secara aman."""
    return mapping.get("gambar", default) if isinstance(mapping, dict) else default

def ext2_get_key_thumbnail(mapping, default=None):
    """Mengambil nilai key 'thumbnail' dari dict secara aman."""
    return mapping.get("thumbnail", default) if isinstance(mapping, dict) else default

def ext2_get_key_icon(mapping, default=None):
    """Mengambil nilai key 'icon' dari dict secara aman."""
    return mapping.get("icon", default) if isinstance(mapping, dict) else default

def ext2_get_key_logo(mapping, default=None):
    """Mengambil nilai key 'logo' dari dict secara aman."""
    return mapping.get("logo", default) if isinstance(mapping, dict) else default

def ext2_get_key_avatar(mapping, default=None):
    """Mengambil nilai key 'avatar' dari dict secara aman."""
    return mapping.get("avatar", default) if isinstance(mapping, dict) else default

def ext2_get_key_banner(mapping, default=None):
    """Mengambil nilai key 'banner' dari dict secara aman."""
    return mapping.get("banner", default) if isinstance(mapping, dict) else default

def ext2_get_key_cover(mapping, default=None):
    """Mengambil nilai key 'cover' dari dict secara aman."""
    return mapping.get("cover", default) if isinstance(mapping, dict) else default

def ext2_get_key_caption(mapping, default=None):
    """Mengambil nilai key 'caption' dari dict secara aman."""
    return mapping.get("caption", default) if isinstance(mapping, dict) else default

def ext2_get_key_alt(mapping, default=None):
    """Mengambil nilai key 'alt' dari dict secara aman."""
    return mapping.get("alt", default) if isinstance(mapping, dict) else default

def ext2_get_key_date(mapping, default=None):
    """Mengambil nilai key 'date' dari dict secara aman."""
    return mapping.get("date", default) if isinstance(mapping, dict) else default

def ext2_get_key_published(mapping, default=None):
    """Mengambil nilai key 'published' dari dict secara aman."""
    return mapping.get("published", default) if isinstance(mapping, dict) else default

def ext2_get_key_updated(mapping, default=None):
    """Mengambil nilai key 'updated' dari dict secara aman."""
    return mapping.get("updated", default) if isinstance(mapping, dict) else default

def ext2_get_key_created(mapping, default=None):
    """Mengambil nilai key 'created' dari dict secara aman."""
    return mapping.get("created", default) if isinstance(mapping, dict) else default

def ext2_get_key_modified(mapping, default=None):
    """Mengambil nilai key 'modified' dari dict secara aman."""
    return mapping.get("modified", default) if isinstance(mapping, dict) else default

def ext2_get_key_timestamp(mapping, default=None):
    """Mengambil nilai key 'timestamp' dari dict secara aman."""
    return mapping.get("timestamp", default) if isinstance(mapping, dict) else default

def ext2_get_key_timezone(mapping, default=None):
    """Mengambil nilai key 'timezone' dari dict secara aman."""
    return mapping.get("timezone", default) if isinstance(mapping, dict) else default

def ext2_get_key_locale(mapping, default=None):
    """Mengambil nilai key 'locale' dari dict secara aman."""
    return mapping.get("locale", default) if isinstance(mapping, dict) else default

def ext2_get_key_lang(mapping, default=None):
    """Mengambil nilai key 'lang' dari dict secara aman."""
    return mapping.get("lang", default) if isinstance(mapping, dict) else default

def ext2_get_key_language(mapping, default=None):
    """Mengambil nilai key 'language' dari dict secara aman."""
    return mapping.get("language", default) if isinstance(mapping, dict) else default

def ext2_get_key_status(mapping, default=None):
    """Mengambil nilai key 'status' dari dict secara aman."""
    return mapping.get("status", default) if isinstance(mapping, dict) else default

def ext2_get_key_state(mapping, default=None):
    """Mengambil nilai key 'state' dari dict secara aman."""
    return mapping.get("state", default) if isinstance(mapping, dict) else default

def ext2_get_key_type(mapping, default=None):
    """Mengambil nilai key 'type' dari dict secara aman."""
    return mapping.get("type", default) if isinstance(mapping, dict) else default

def ext2_get_key_kind(mapping, default=None):
    """Mengambil nilai key 'kind' dari dict secara aman."""
    return mapping.get("kind", default) if isinstance(mapping, dict) else default

def ext2_get_key_format(mapping, default=None):
    """Mengambil nilai key 'format' dari dict secara aman."""
    return mapping.get("format", default) if isinstance(mapping, dict) else default

def ext2_get_key_version(mapping, default=None):
    """Mengambil nilai key 'version' dari dict secara aman."""
    return mapping.get("version", default) if isinstance(mapping, dict) else default

def ext2_get_key_score(mapping, default=None):
    """Mengambil nilai key 'score' dari dict secara aman."""
    return mapping.get("score", default) if isinstance(mapping, dict) else default

def ext2_get_key_rating(mapping, default=None):
    """Mengambil nilai key 'rating' dari dict secara aman."""
    return mapping.get("rating", default) if isinstance(mapping, dict) else default

def ext2_get_key_rank(mapping, default=None):
    """Mengambil nilai key 'rank' dari dict secara aman."""
    return mapping.get("rank", default) if isinstance(mapping, dict) else default

def ext2_get_key_priority(mapping, default=None):
    """Mengambil nilai key 'priority' dari dict secara aman."""
    return mapping.get("priority", default) if isinstance(mapping, dict) else default

def ext2_get_key_count(mapping, default=None):
    """Mengambil nilai key 'count' dari dict secara aman."""
    return mapping.get("count", default) if isinstance(mapping, dict) else default

def ext2_get_key_total(mapping, default=None):
    """Mengambil nilai key 'total' dari dict secara aman."""
    return mapping.get("total", default) if isinstance(mapping, dict) else default

def ext2_get_key_limit(mapping, default=None):
    """Mengambil nilai key 'limit' dari dict secara aman."""
    return mapping.get("limit", default) if isinstance(mapping, dict) else default

def ext2_get_key_offset(mapping, default=None):
    """Mengambil nilai key 'offset' dari dict secara aman."""
    return mapping.get("offset", default) if isinstance(mapping, dict) else default

def ext2_get_key_page(mapping, default=None):
    """Mengambil nilai key 'page' dari dict secara aman."""
    return mapping.get("page", default) if isinstance(mapping, dict) else default

def ext2_get_key_pages(mapping, default=None):
    """Mengambil nilai key 'pages' dari dict secara aman."""
    return mapping.get("pages", default) if isinstance(mapping, dict) else default

def ext2_get_key_size(mapping, default=None):
    """Mengambil nilai key 'size' dari dict secara aman."""
    return mapping.get("size", default) if isinstance(mapping, dict) else default

def ext2_get_key_width(mapping, default=None):
    """Mengambil nilai key 'width' dari dict secara aman."""
    return mapping.get("width", default) if isinstance(mapping, dict) else default

def ext2_get_key_height(mapping, default=None):
    """Mengambil nilai key 'height' dari dict secara aman."""
    return mapping.get("height", default) if isinstance(mapping, dict) else default

def ext2_get_key_length(mapping, default=None):
    """Mengambil nilai key 'length' dari dict secara aman."""
    return mapping.get("length", default) if isinstance(mapping, dict) else default

def ext2_get_key_bytes(mapping, default=None):
    """Mengambil nilai key 'bytes' dari dict secara aman."""
    return mapping.get("bytes", default) if isinstance(mapping, dict) else default

def ext2_get_key_kb(mapping, default=None):
    """Mengambil nilai key 'kb' dari dict secara aman."""
    return mapping.get("kb", default) if isinstance(mapping, dict) else default

def ext2_get_key_mb(mapping, default=None):
    """Mengambil nilai key 'mb' dari dict secara aman."""
    return mapping.get("mb", default) if isinstance(mapping, dict) else default

def ext2_get_key_words(mapping, default=None):
    """Mengambil nilai key 'words' dari dict secara aman."""
    return mapping.get("words", default) if isinstance(mapping, dict) else default

def ext2_get_key_chars(mapping, default=None):
    """Mengambil nilai key 'chars' dari dict secara aman."""
    return mapping.get("chars", default) if isinstance(mapping, dict) else default

def ext2_get_key_sentences(mapping, default=None):
    """Mengambil nilai key 'sentences' dari dict secara aman."""
    return mapping.get("sentences", default) if isinstance(mapping, dict) else default

def ext2_get_key_paragraphs(mapping, default=None):
    """Mengambil nilai key 'paragraphs' dari dict secara aman."""
    return mapping.get("paragraphs", default) if isinstance(mapping, dict) else default

def ext2_get_key_minutes(mapping, default=None):
    """Mengambil nilai key 'minutes' dari dict secara aman."""
    return mapping.get("minutes", default) if isinstance(mapping, dict) else default

def ext2_get_key_seconds(mapping, default=None):
    """Mengambil nilai key 'seconds' dari dict secara aman."""
    return mapping.get("seconds", default) if isinstance(mapping, dict) else default

def ext2_get_key_hours(mapping, default=None):
    """Mengambil nilai key 'hours' dari dict secara aman."""
    return mapping.get("hours", default) if isinstance(mapping, dict) else default

def ext2_get_key_days(mapping, default=None):
    """Mengambil nilai key 'days' dari dict secara aman."""
    return mapping.get("days", default) if isinstance(mapping, dict) else default

def ext2_get_key_weeks(mapping, default=None):
    """Mengambil nilai key 'weeks' dari dict secara aman."""
    return mapping.get("weeks", default) if isinstance(mapping, dict) else default

def ext2_get_key_months(mapping, default=None):
    """Mengambil nilai key 'months' dari dict secara aman."""
    return mapping.get("months", default) if isinstance(mapping, dict) else default

def ext2_get_key_years(mapping, default=None):
    """Mengambil nilai key 'years' dari dict secara aman."""
    return mapping.get("years", default) if isinstance(mapping, dict) else default

def ext2_get_key_email(mapping, default=None):
    """Mengambil nilai key 'email' dari dict secara aman."""
    return mapping.get("email", default) if isinstance(mapping, dict) else default

def ext2_get_key_phone(mapping, default=None):
    """Mengambil nilai key 'phone' dari dict secara aman."""
    return mapping.get("phone", default) if isinstance(mapping, dict) else default

def ext2_get_key_address(mapping, default=None):
    """Mengambil nilai key 'address' dari dict secara aman."""
    return mapping.get("address", default) if isinstance(mapping, dict) else default

def ext2_get_key_city(mapping, default=None):
    """Mengambil nilai key 'city' dari dict secara aman."""
    return mapping.get("city", default) if isinstance(mapping, dict) else default

def ext2_get_key_country(mapping, default=None):
    """Mengambil nilai key 'country' dari dict secara aman."""
    return mapping.get("country", default) if isinstance(mapping, dict) else default

def ext2_get_key_region(mapping, default=None):
    """Mengambil nilai key 'region' dari dict secara aman."""
    return mapping.get("region", default) if isinstance(mapping, dict) else default

def ext2_get_key_host(mapping, default=None):
    """Mengambil nilai key 'host' dari dict secara aman."""
    return mapping.get("host", default) if isinstance(mapping, dict) else default

def ext2_get_key_port(mapping, default=None):
    """Mengambil nilai key 'port' dari dict secara aman."""
    return mapping.get("port", default) if isinstance(mapping, dict) else default

def ext2_get_key_path(mapping, default=None):
    """Mengambil nilai key 'path' dari dict secara aman."""
    return mapping.get("path", default) if isinstance(mapping, dict) else default

def ext2_get_key_query(mapping, default=None):
    """Mengambil nilai key 'query' dari dict secara aman."""
    return mapping.get("query", default) if isinstance(mapping, dict) else default

def ext2_get_key_fragment(mapping, default=None):
    """Mengambil nilai key 'fragment' dari dict secara aman."""
    return mapping.get("fragment", default) if isinstance(mapping, dict) else default

def ext2_get_key_scheme(mapping, default=None):
    """Mengambil nilai key 'scheme' dari dict secara aman."""
    return mapping.get("scheme", default) if isinstance(mapping, dict) else default

def ext2_get_key_hash(mapping, default=None):
    """Mengambil nilai key 'hash' dari dict secara aman."""
    return mapping.get("hash", default) if isinstance(mapping, dict) else default

def ext2_get_key_token(mapping, default=None):
    """Mengambil nilai key 'token' dari dict secara aman."""
    return mapping.get("token", default) if isinstance(mapping, dict) else default

def ext2_get_key_key(mapping, default=None):
    """Mengambil nilai key 'key' dari dict secara aman."""
    return mapping.get("key", default) if isinstance(mapping, dict) else default

def ext2_get_key_value(mapping, default=None):
    """Mengambil nilai key 'value' dari dict secara aman."""
    return mapping.get("value", default) if isinstance(mapping, dict) else default

def ext2_get_key_label(mapping, default=None):
    """Mengambil nilai key 'label' dari dict secara aman."""
    return mapping.get("label", default) if isinstance(mapping, dict) else default

def ext2_get_key_code(mapping, default=None):
    """Mengambil nilai key 'code' dari dict secara aman."""
    return mapping.get("code", default) if isinstance(mapping, dict) else default

def ext2_get_key_message(mapping, default=None):
    """Mengambil nilai key 'message' dari dict secara aman."""
    return mapping.get("message", default) if isinstance(mapping, dict) else default

def ext2_get_key_error(mapping, default=None):
    """Mengambil nilai key 'error' dari dict secara aman."""
    return mapping.get("error", default) if isinstance(mapping, dict) else default

def ext2_get_key_warning(mapping, default=None):
    """Mengambil nilai key 'warning' dari dict secara aman."""
    return mapping.get("warning", default) if isinstance(mapping, dict) else default

def ext2_get_key_info(mapping, default=None):
    """Mengambil nilai key 'info' dari dict secara aman."""
    return mapping.get("info", default) if isinstance(mapping, dict) else default

def ext2_get_key_debug(mapping, default=None):
    """Mengambil nilai key 'debug' dari dict secara aman."""
    return mapping.get("debug", default) if isinstance(mapping, dict) else default

def ext2_get_key_meta(mapping, default=None):
    """Mengambil nilai key 'meta' dari dict secara aman."""
    return mapping.get("meta", default) if isinstance(mapping, dict) else default

def ext2_get_key_extra(mapping, default=None):
    """Mengambil nilai key 'extra' dari dict secara aman."""
    return mapping.get("extra", default) if isinstance(mapping, dict) else default

def ext2_get_key_data(mapping, default=None):
    """Mengambil nilai key 'data' dari dict secara aman."""
    return mapping.get("data", default) if isinstance(mapping, dict) else default

# --- Batch2 Grup 7: UTC Time Shift Hours (601-700) ---
def ext2_dt_ago_1h():
    """Mengembalikan waktu UTC tepat 1 jam yang lalu."""
    return now_utc() - timedelta(hours=1)

def ext2_dt_ago_2h():
    """Mengembalikan waktu UTC tepat 2 jam yang lalu."""
    return now_utc() - timedelta(hours=2)

def ext2_dt_ago_3h():
    """Mengembalikan waktu UTC tepat 3 jam yang lalu."""
    return now_utc() - timedelta(hours=3)

def ext2_dt_ago_4h():
    """Mengembalikan waktu UTC tepat 4 jam yang lalu."""
    return now_utc() - timedelta(hours=4)

def ext2_dt_ago_5h():
    """Mengembalikan waktu UTC tepat 5 jam yang lalu."""
    return now_utc() - timedelta(hours=5)

def ext2_dt_ago_6h():
    """Mengembalikan waktu UTC tepat 6 jam yang lalu."""
    return now_utc() - timedelta(hours=6)

def ext2_dt_ago_7h():
    """Mengembalikan waktu UTC tepat 7 jam yang lalu."""
    return now_utc() - timedelta(hours=7)

def ext2_dt_ago_8h():
    """Mengembalikan waktu UTC tepat 8 jam yang lalu."""
    return now_utc() - timedelta(hours=8)

def ext2_dt_ago_9h():
    """Mengembalikan waktu UTC tepat 9 jam yang lalu."""
    return now_utc() - timedelta(hours=9)

def ext2_dt_ago_10h():
    """Mengembalikan waktu UTC tepat 10 jam yang lalu."""
    return now_utc() - timedelta(hours=10)

def ext2_dt_ago_11h():
    """Mengembalikan waktu UTC tepat 11 jam yang lalu."""
    return now_utc() - timedelta(hours=11)

def ext2_dt_ago_12h():
    """Mengembalikan waktu UTC tepat 12 jam yang lalu."""
    return now_utc() - timedelta(hours=12)

def ext2_dt_ago_13h():
    """Mengembalikan waktu UTC tepat 13 jam yang lalu."""
    return now_utc() - timedelta(hours=13)

def ext2_dt_ago_14h():
    """Mengembalikan waktu UTC tepat 14 jam yang lalu."""
    return now_utc() - timedelta(hours=14)

def ext2_dt_ago_15h():
    """Mengembalikan waktu UTC tepat 15 jam yang lalu."""
    return now_utc() - timedelta(hours=15)

def ext2_dt_ago_16h():
    """Mengembalikan waktu UTC tepat 16 jam yang lalu."""
    return now_utc() - timedelta(hours=16)

def ext2_dt_ago_17h():
    """Mengembalikan waktu UTC tepat 17 jam yang lalu."""
    return now_utc() - timedelta(hours=17)

def ext2_dt_ago_18h():
    """Mengembalikan waktu UTC tepat 18 jam yang lalu."""
    return now_utc() - timedelta(hours=18)

def ext2_dt_ago_19h():
    """Mengembalikan waktu UTC tepat 19 jam yang lalu."""
    return now_utc() - timedelta(hours=19)

def ext2_dt_ago_20h():
    """Mengembalikan waktu UTC tepat 20 jam yang lalu."""
    return now_utc() - timedelta(hours=20)

def ext2_dt_ago_21h():
    """Mengembalikan waktu UTC tepat 21 jam yang lalu."""
    return now_utc() - timedelta(hours=21)

def ext2_dt_ago_22h():
    """Mengembalikan waktu UTC tepat 22 jam yang lalu."""
    return now_utc() - timedelta(hours=22)

def ext2_dt_ago_23h():
    """Mengembalikan waktu UTC tepat 23 jam yang lalu."""
    return now_utc() - timedelta(hours=23)

def ext2_dt_ago_24h():
    """Mengembalikan waktu UTC tepat 24 jam yang lalu."""
    return now_utc() - timedelta(hours=24)

def ext2_dt_ago_25h():
    """Mengembalikan waktu UTC tepat 25 jam yang lalu."""
    return now_utc() - timedelta(hours=25)

def ext2_dt_ago_26h():
    """Mengembalikan waktu UTC tepat 26 jam yang lalu."""
    return now_utc() - timedelta(hours=26)

def ext2_dt_ago_27h():
    """Mengembalikan waktu UTC tepat 27 jam yang lalu."""
    return now_utc() - timedelta(hours=27)

def ext2_dt_ago_28h():
    """Mengembalikan waktu UTC tepat 28 jam yang lalu."""
    return now_utc() - timedelta(hours=28)

def ext2_dt_ago_29h():
    """Mengembalikan waktu UTC tepat 29 jam yang lalu."""
    return now_utc() - timedelta(hours=29)

def ext2_dt_ago_30h():
    """Mengembalikan waktu UTC tepat 30 jam yang lalu."""
    return now_utc() - timedelta(hours=30)

def ext2_dt_ago_31h():
    """Mengembalikan waktu UTC tepat 31 jam yang lalu."""
    return now_utc() - timedelta(hours=31)

def ext2_dt_ago_32h():
    """Mengembalikan waktu UTC tepat 32 jam yang lalu."""
    return now_utc() - timedelta(hours=32)

def ext2_dt_ago_33h():
    """Mengembalikan waktu UTC tepat 33 jam yang lalu."""
    return now_utc() - timedelta(hours=33)

def ext2_dt_ago_34h():
    """Mengembalikan waktu UTC tepat 34 jam yang lalu."""
    return now_utc() - timedelta(hours=34)

def ext2_dt_ago_35h():
    """Mengembalikan waktu UTC tepat 35 jam yang lalu."""
    return now_utc() - timedelta(hours=35)

def ext2_dt_ago_36h():
    """Mengembalikan waktu UTC tepat 36 jam yang lalu."""
    return now_utc() - timedelta(hours=36)

def ext2_dt_ago_37h():
    """Mengembalikan waktu UTC tepat 37 jam yang lalu."""
    return now_utc() - timedelta(hours=37)

def ext2_dt_ago_38h():
    """Mengembalikan waktu UTC tepat 38 jam yang lalu."""
    return now_utc() - timedelta(hours=38)

def ext2_dt_ago_39h():
    """Mengembalikan waktu UTC tepat 39 jam yang lalu."""
    return now_utc() - timedelta(hours=39)

def ext2_dt_ago_40h():
    """Mengembalikan waktu UTC tepat 40 jam yang lalu."""
    return now_utc() - timedelta(hours=40)

def ext2_dt_ago_41h():
    """Mengembalikan waktu UTC tepat 41 jam yang lalu."""
    return now_utc() - timedelta(hours=41)

def ext2_dt_ago_42h():
    """Mengembalikan waktu UTC tepat 42 jam yang lalu."""
    return now_utc() - timedelta(hours=42)

def ext2_dt_ago_43h():
    """Mengembalikan waktu UTC tepat 43 jam yang lalu."""
    return now_utc() - timedelta(hours=43)

def ext2_dt_ago_44h():
    """Mengembalikan waktu UTC tepat 44 jam yang lalu."""
    return now_utc() - timedelta(hours=44)

def ext2_dt_ago_45h():
    """Mengembalikan waktu UTC tepat 45 jam yang lalu."""
    return now_utc() - timedelta(hours=45)

def ext2_dt_ago_46h():
    """Mengembalikan waktu UTC tepat 46 jam yang lalu."""
    return now_utc() - timedelta(hours=46)

def ext2_dt_ago_47h():
    """Mengembalikan waktu UTC tepat 47 jam yang lalu."""
    return now_utc() - timedelta(hours=47)

def ext2_dt_ago_48h():
    """Mengembalikan waktu UTC tepat 48 jam yang lalu."""
    return now_utc() - timedelta(hours=48)

def ext2_dt_ago_49h():
    """Mengembalikan waktu UTC tepat 49 jam yang lalu."""
    return now_utc() - timedelta(hours=49)

def ext2_dt_ago_50h():
    """Mengembalikan waktu UTC tepat 50 jam yang lalu."""
    return now_utc() - timedelta(hours=50)

def ext2_dt_ago_51h():
    """Mengembalikan waktu UTC tepat 51 jam yang lalu."""
    return now_utc() - timedelta(hours=51)

def ext2_dt_ago_52h():
    """Mengembalikan waktu UTC tepat 52 jam yang lalu."""
    return now_utc() - timedelta(hours=52)

def ext2_dt_ago_53h():
    """Mengembalikan waktu UTC tepat 53 jam yang lalu."""
    return now_utc() - timedelta(hours=53)

def ext2_dt_ago_54h():
    """Mengembalikan waktu UTC tepat 54 jam yang lalu."""
    return now_utc() - timedelta(hours=54)

def ext2_dt_ago_55h():
    """Mengembalikan waktu UTC tepat 55 jam yang lalu."""
    return now_utc() - timedelta(hours=55)

def ext2_dt_ago_56h():
    """Mengembalikan waktu UTC tepat 56 jam yang lalu."""
    return now_utc() - timedelta(hours=56)

def ext2_dt_ago_57h():
    """Mengembalikan waktu UTC tepat 57 jam yang lalu."""
    return now_utc() - timedelta(hours=57)

def ext2_dt_ago_58h():
    """Mengembalikan waktu UTC tepat 58 jam yang lalu."""
    return now_utc() - timedelta(hours=58)

def ext2_dt_ago_59h():
    """Mengembalikan waktu UTC tepat 59 jam yang lalu."""
    return now_utc() - timedelta(hours=59)

def ext2_dt_ago_60h():
    """Mengembalikan waktu UTC tepat 60 jam yang lalu."""
    return now_utc() - timedelta(hours=60)

def ext2_dt_ago_61h():
    """Mengembalikan waktu UTC tepat 61 jam yang lalu."""
    return now_utc() - timedelta(hours=61)

def ext2_dt_ago_62h():
    """Mengembalikan waktu UTC tepat 62 jam yang lalu."""
    return now_utc() - timedelta(hours=62)

def ext2_dt_ago_63h():
    """Mengembalikan waktu UTC tepat 63 jam yang lalu."""
    return now_utc() - timedelta(hours=63)

def ext2_dt_ago_64h():
    """Mengembalikan waktu UTC tepat 64 jam yang lalu."""
    return now_utc() - timedelta(hours=64)

def ext2_dt_ago_65h():
    """Mengembalikan waktu UTC tepat 65 jam yang lalu."""
    return now_utc() - timedelta(hours=65)

def ext2_dt_ago_66h():
    """Mengembalikan waktu UTC tepat 66 jam yang lalu."""
    return now_utc() - timedelta(hours=66)

def ext2_dt_ago_67h():
    """Mengembalikan waktu UTC tepat 67 jam yang lalu."""
    return now_utc() - timedelta(hours=67)

def ext2_dt_ago_68h():
    """Mengembalikan waktu UTC tepat 68 jam yang lalu."""
    return now_utc() - timedelta(hours=68)

def ext2_dt_ago_69h():
    """Mengembalikan waktu UTC tepat 69 jam yang lalu."""
    return now_utc() - timedelta(hours=69)

def ext2_dt_ago_70h():
    """Mengembalikan waktu UTC tepat 70 jam yang lalu."""
    return now_utc() - timedelta(hours=70)

def ext2_dt_ago_71h():
    """Mengembalikan waktu UTC tepat 71 jam yang lalu."""
    return now_utc() - timedelta(hours=71)

def ext2_dt_ago_72h():
    """Mengembalikan waktu UTC tepat 72 jam yang lalu."""
    return now_utc() - timedelta(hours=72)

def ext2_dt_ago_73h():
    """Mengembalikan waktu UTC tepat 73 jam yang lalu."""
    return now_utc() - timedelta(hours=73)

def ext2_dt_ago_74h():
    """Mengembalikan waktu UTC tepat 74 jam yang lalu."""
    return now_utc() - timedelta(hours=74)

def ext2_dt_ago_75h():
    """Mengembalikan waktu UTC tepat 75 jam yang lalu."""
    return now_utc() - timedelta(hours=75)

def ext2_dt_ago_76h():
    """Mengembalikan waktu UTC tepat 76 jam yang lalu."""
    return now_utc() - timedelta(hours=76)

def ext2_dt_ago_77h():
    """Mengembalikan waktu UTC tepat 77 jam yang lalu."""
    return now_utc() - timedelta(hours=77)

def ext2_dt_ago_78h():
    """Mengembalikan waktu UTC tepat 78 jam yang lalu."""
    return now_utc() - timedelta(hours=78)

def ext2_dt_ago_79h():
    """Mengembalikan waktu UTC tepat 79 jam yang lalu."""
    return now_utc() - timedelta(hours=79)

def ext2_dt_ago_80h():
    """Mengembalikan waktu UTC tepat 80 jam yang lalu."""
    return now_utc() - timedelta(hours=80)

def ext2_dt_ago_81h():
    """Mengembalikan waktu UTC tepat 81 jam yang lalu."""
    return now_utc() - timedelta(hours=81)

def ext2_dt_ago_82h():
    """Mengembalikan waktu UTC tepat 82 jam yang lalu."""
    return now_utc() - timedelta(hours=82)

def ext2_dt_ago_83h():
    """Mengembalikan waktu UTC tepat 83 jam yang lalu."""
    return now_utc() - timedelta(hours=83)

def ext2_dt_ago_84h():
    """Mengembalikan waktu UTC tepat 84 jam yang lalu."""
    return now_utc() - timedelta(hours=84)

def ext2_dt_ago_85h():
    """Mengembalikan waktu UTC tepat 85 jam yang lalu."""
    return now_utc() - timedelta(hours=85)

def ext2_dt_ago_86h():
    """Mengembalikan waktu UTC tepat 86 jam yang lalu."""
    return now_utc() - timedelta(hours=86)

def ext2_dt_ago_87h():
    """Mengembalikan waktu UTC tepat 87 jam yang lalu."""
    return now_utc() - timedelta(hours=87)

def ext2_dt_ago_88h():
    """Mengembalikan waktu UTC tepat 88 jam yang lalu."""
    return now_utc() - timedelta(hours=88)

def ext2_dt_ago_89h():
    """Mengembalikan waktu UTC tepat 89 jam yang lalu."""
    return now_utc() - timedelta(hours=89)

def ext2_dt_ago_90h():
    """Mengembalikan waktu UTC tepat 90 jam yang lalu."""
    return now_utc() - timedelta(hours=90)

def ext2_dt_ago_91h():
    """Mengembalikan waktu UTC tepat 91 jam yang lalu."""
    return now_utc() - timedelta(hours=91)

def ext2_dt_ago_92h():
    """Mengembalikan waktu UTC tepat 92 jam yang lalu."""
    return now_utc() - timedelta(hours=92)

def ext2_dt_ago_93h():
    """Mengembalikan waktu UTC tepat 93 jam yang lalu."""
    return now_utc() - timedelta(hours=93)

def ext2_dt_ago_94h():
    """Mengembalikan waktu UTC tepat 94 jam yang lalu."""
    return now_utc() - timedelta(hours=94)

def ext2_dt_ago_95h():
    """Mengembalikan waktu UTC tepat 95 jam yang lalu."""
    return now_utc() - timedelta(hours=95)

def ext2_dt_ago_96h():
    """Mengembalikan waktu UTC tepat 96 jam yang lalu."""
    return now_utc() - timedelta(hours=96)

def ext2_dt_ago_97h():
    """Mengembalikan waktu UTC tepat 97 jam yang lalu."""
    return now_utc() - timedelta(hours=97)

def ext2_dt_ago_98h():
    """Mengembalikan waktu UTC tepat 98 jam yang lalu."""
    return now_utc() - timedelta(hours=98)

def ext2_dt_ago_99h():
    """Mengembalikan waktu UTC tepat 99 jam yang lalu."""
    return now_utc() - timedelta(hours=99)

def ext2_dt_ago_100h():
    """Mengembalikan waktu UTC tepat 100 jam yang lalu."""
    return now_utc() - timedelta(hours=100)

# --- Batch2 Grup 8: Inline Font-Size Span Builders (701-800) ---
def ext2_span_fs_9px(text):
    """Membungkus teks dengan span ukuran font 9px."""
    return f'<span style="font-size:9px;">{escape_html_text(text)}</span>'

def ext2_span_fs_10px(text):
    """Membungkus teks dengan span ukuran font 10px."""
    return f'<span style="font-size:10px;">{escape_html_text(text)}</span>'

def ext2_span_fs_11px(text):
    """Membungkus teks dengan span ukuran font 11px."""
    return f'<span style="font-size:11px;">{escape_html_text(text)}</span>'

def ext2_span_fs_12px(text):
    """Membungkus teks dengan span ukuran font 12px."""
    return f'<span style="font-size:12px;">{escape_html_text(text)}</span>'

def ext2_span_fs_13px(text):
    """Membungkus teks dengan span ukuran font 13px."""
    return f'<span style="font-size:13px;">{escape_html_text(text)}</span>'

def ext2_span_fs_14px(text):
    """Membungkus teks dengan span ukuran font 14px."""
    return f'<span style="font-size:14px;">{escape_html_text(text)}</span>'

def ext2_span_fs_15px(text):
    """Membungkus teks dengan span ukuran font 15px."""
    return f'<span style="font-size:15px;">{escape_html_text(text)}</span>'

def ext2_span_fs_16px(text):
    """Membungkus teks dengan span ukuran font 16px."""
    return f'<span style="font-size:16px;">{escape_html_text(text)}</span>'

def ext2_span_fs_17px(text):
    """Membungkus teks dengan span ukuran font 17px."""
    return f'<span style="font-size:17px;">{escape_html_text(text)}</span>'

def ext2_span_fs_18px(text):
    """Membungkus teks dengan span ukuran font 18px."""
    return f'<span style="font-size:18px;">{escape_html_text(text)}</span>'

def ext2_span_fs_19px(text):
    """Membungkus teks dengan span ukuran font 19px."""
    return f'<span style="font-size:19px;">{escape_html_text(text)}</span>'

def ext2_span_fs_20px(text):
    """Membungkus teks dengan span ukuran font 20px."""
    return f'<span style="font-size:20px;">{escape_html_text(text)}</span>'

def ext2_span_fs_21px(text):
    """Membungkus teks dengan span ukuran font 21px."""
    return f'<span style="font-size:21px;">{escape_html_text(text)}</span>'

def ext2_span_fs_22px(text):
    """Membungkus teks dengan span ukuran font 22px."""
    return f'<span style="font-size:22px;">{escape_html_text(text)}</span>'

def ext2_span_fs_23px(text):
    """Membungkus teks dengan span ukuran font 23px."""
    return f'<span style="font-size:23px;">{escape_html_text(text)}</span>'

def ext2_span_fs_24px(text):
    """Membungkus teks dengan span ukuran font 24px."""
    return f'<span style="font-size:24px;">{escape_html_text(text)}</span>'

def ext2_span_fs_25px(text):
    """Membungkus teks dengan span ukuran font 25px."""
    return f'<span style="font-size:25px;">{escape_html_text(text)}</span>'

def ext2_span_fs_26px(text):
    """Membungkus teks dengan span ukuran font 26px."""
    return f'<span style="font-size:26px;">{escape_html_text(text)}</span>'

def ext2_span_fs_27px(text):
    """Membungkus teks dengan span ukuran font 27px."""
    return f'<span style="font-size:27px;">{escape_html_text(text)}</span>'

def ext2_span_fs_28px(text):
    """Membungkus teks dengan span ukuran font 28px."""
    return f'<span style="font-size:28px;">{escape_html_text(text)}</span>'

def ext2_span_fs_29px(text):
    """Membungkus teks dengan span ukuran font 29px."""
    return f'<span style="font-size:29px;">{escape_html_text(text)}</span>'

def ext2_span_fs_30px(text):
    """Membungkus teks dengan span ukuran font 30px."""
    return f'<span style="font-size:30px;">{escape_html_text(text)}</span>'

def ext2_span_fs_31px(text):
    """Membungkus teks dengan span ukuran font 31px."""
    return f'<span style="font-size:31px;">{escape_html_text(text)}</span>'

def ext2_span_fs_32px(text):
    """Membungkus teks dengan span ukuran font 32px."""
    return f'<span style="font-size:32px;">{escape_html_text(text)}</span>'

def ext2_span_fs_33px(text):
    """Membungkus teks dengan span ukuran font 33px."""
    return f'<span style="font-size:33px;">{escape_html_text(text)}</span>'

def ext2_span_fs_34px(text):
    """Membungkus teks dengan span ukuran font 34px."""
    return f'<span style="font-size:34px;">{escape_html_text(text)}</span>'

def ext2_span_fs_35px(text):
    """Membungkus teks dengan span ukuran font 35px."""
    return f'<span style="font-size:35px;">{escape_html_text(text)}</span>'

def ext2_span_fs_36px(text):
    """Membungkus teks dengan span ukuran font 36px."""
    return f'<span style="font-size:36px;">{escape_html_text(text)}</span>'

def ext2_span_fs_37px(text):
    """Membungkus teks dengan span ukuran font 37px."""
    return f'<span style="font-size:37px;">{escape_html_text(text)}</span>'

def ext2_span_fs_38px(text):
    """Membungkus teks dengan span ukuran font 38px."""
    return f'<span style="font-size:38px;">{escape_html_text(text)}</span>'

def ext2_span_fs_39px(text):
    """Membungkus teks dengan span ukuran font 39px."""
    return f'<span style="font-size:39px;">{escape_html_text(text)}</span>'

def ext2_span_fs_40px(text):
    """Membungkus teks dengan span ukuran font 40px."""
    return f'<span style="font-size:40px;">{escape_html_text(text)}</span>'

def ext2_span_fs_41px(text):
    """Membungkus teks dengan span ukuran font 41px."""
    return f'<span style="font-size:41px;">{escape_html_text(text)}</span>'

def ext2_span_fs_42px(text):
    """Membungkus teks dengan span ukuran font 42px."""
    return f'<span style="font-size:42px;">{escape_html_text(text)}</span>'

def ext2_span_fs_43px(text):
    """Membungkus teks dengan span ukuran font 43px."""
    return f'<span style="font-size:43px;">{escape_html_text(text)}</span>'

def ext2_span_fs_44px(text):
    """Membungkus teks dengan span ukuran font 44px."""
    return f'<span style="font-size:44px;">{escape_html_text(text)}</span>'

def ext2_span_fs_45px(text):
    """Membungkus teks dengan span ukuran font 45px."""
    return f'<span style="font-size:45px;">{escape_html_text(text)}</span>'

def ext2_span_fs_46px(text):
    """Membungkus teks dengan span ukuran font 46px."""
    return f'<span style="font-size:46px;">{escape_html_text(text)}</span>'

def ext2_span_fs_47px(text):
    """Membungkus teks dengan span ukuran font 47px."""
    return f'<span style="font-size:47px;">{escape_html_text(text)}</span>'

def ext2_span_fs_48px(text):
    """Membungkus teks dengan span ukuran font 48px."""
    return f'<span style="font-size:48px;">{escape_html_text(text)}</span>'

def ext2_span_fs_49px(text):
    """Membungkus teks dengan span ukuran font 49px."""
    return f'<span style="font-size:49px;">{escape_html_text(text)}</span>'

def ext2_span_fs_50px(text):
    """Membungkus teks dengan span ukuran font 50px."""
    return f'<span style="font-size:50px;">{escape_html_text(text)}</span>'

def ext2_span_fs_51px(text):
    """Membungkus teks dengan span ukuran font 51px."""
    return f'<span style="font-size:51px;">{escape_html_text(text)}</span>'

def ext2_span_fs_52px(text):
    """Membungkus teks dengan span ukuran font 52px."""
    return f'<span style="font-size:52px;">{escape_html_text(text)}</span>'

def ext2_span_fs_53px(text):
    """Membungkus teks dengan span ukuran font 53px."""
    return f'<span style="font-size:53px;">{escape_html_text(text)}</span>'

def ext2_span_fs_54px(text):
    """Membungkus teks dengan span ukuran font 54px."""
    return f'<span style="font-size:54px;">{escape_html_text(text)}</span>'

def ext2_span_fs_55px(text):
    """Membungkus teks dengan span ukuran font 55px."""
    return f'<span style="font-size:55px;">{escape_html_text(text)}</span>'

def ext2_span_fs_56px(text):
    """Membungkus teks dengan span ukuran font 56px."""
    return f'<span style="font-size:56px;">{escape_html_text(text)}</span>'

def ext2_span_fs_57px(text):
    """Membungkus teks dengan span ukuran font 57px."""
    return f'<span style="font-size:57px;">{escape_html_text(text)}</span>'

def ext2_span_fs_58px(text):
    """Membungkus teks dengan span ukuran font 58px."""
    return f'<span style="font-size:58px;">{escape_html_text(text)}</span>'

def ext2_span_fs_59px(text):
    """Membungkus teks dengan span ukuran font 59px."""
    return f'<span style="font-size:59px;">{escape_html_text(text)}</span>'

def ext2_span_fs_60px(text):
    """Membungkus teks dengan span ukuran font 60px."""
    return f'<span style="font-size:60px;">{escape_html_text(text)}</span>'

def ext2_span_fs_61px(text):
    """Membungkus teks dengan span ukuran font 61px."""
    return f'<span style="font-size:61px;">{escape_html_text(text)}</span>'

def ext2_span_fs_62px(text):
    """Membungkus teks dengan span ukuran font 62px."""
    return f'<span style="font-size:62px;">{escape_html_text(text)}</span>'

def ext2_span_fs_63px(text):
    """Membungkus teks dengan span ukuran font 63px."""
    return f'<span style="font-size:63px;">{escape_html_text(text)}</span>'

def ext2_span_fs_64px(text):
    """Membungkus teks dengan span ukuran font 64px."""
    return f'<span style="font-size:64px;">{escape_html_text(text)}</span>'

def ext2_span_fs_65px(text):
    """Membungkus teks dengan span ukuran font 65px."""
    return f'<span style="font-size:65px;">{escape_html_text(text)}</span>'

def ext2_span_fs_66px(text):
    """Membungkus teks dengan span ukuran font 66px."""
    return f'<span style="font-size:66px;">{escape_html_text(text)}</span>'

def ext2_span_fs_67px(text):
    """Membungkus teks dengan span ukuran font 67px."""
    return f'<span style="font-size:67px;">{escape_html_text(text)}</span>'

def ext2_span_fs_68px(text):
    """Membungkus teks dengan span ukuran font 68px."""
    return f'<span style="font-size:68px;">{escape_html_text(text)}</span>'

def ext2_span_fs_69px(text):
    """Membungkus teks dengan span ukuran font 69px."""
    return f'<span style="font-size:69px;">{escape_html_text(text)}</span>'

def ext2_span_fs_70px(text):
    """Membungkus teks dengan span ukuran font 70px."""
    return f'<span style="font-size:70px;">{escape_html_text(text)}</span>'

def ext2_span_fs_71px(text):
    """Membungkus teks dengan span ukuran font 71px."""
    return f'<span style="font-size:71px;">{escape_html_text(text)}</span>'

def ext2_span_fs_72px(text):
    """Membungkus teks dengan span ukuran font 72px."""
    return f'<span style="font-size:72px;">{escape_html_text(text)}</span>'

def ext2_span_fs_73px(text):
    """Membungkus teks dengan span ukuran font 73px."""
    return f'<span style="font-size:73px;">{escape_html_text(text)}</span>'

def ext2_span_fs_74px(text):
    """Membungkus teks dengan span ukuran font 74px."""
    return f'<span style="font-size:74px;">{escape_html_text(text)}</span>'

def ext2_span_fs_75px(text):
    """Membungkus teks dengan span ukuran font 75px."""
    return f'<span style="font-size:75px;">{escape_html_text(text)}</span>'

def ext2_span_fs_76px(text):
    """Membungkus teks dengan span ukuran font 76px."""
    return f'<span style="font-size:76px;">{escape_html_text(text)}</span>'

def ext2_span_fs_77px(text):
    """Membungkus teks dengan span ukuran font 77px."""
    return f'<span style="font-size:77px;">{escape_html_text(text)}</span>'

def ext2_span_fs_78px(text):
    """Membungkus teks dengan span ukuran font 78px."""
    return f'<span style="font-size:78px;">{escape_html_text(text)}</span>'

def ext2_span_fs_79px(text):
    """Membungkus teks dengan span ukuran font 79px."""
    return f'<span style="font-size:79px;">{escape_html_text(text)}</span>'

def ext2_span_fs_80px(text):
    """Membungkus teks dengan span ukuran font 80px."""
    return f'<span style="font-size:80px;">{escape_html_text(text)}</span>'

def ext2_span_fs_81px(text):
    """Membungkus teks dengan span ukuran font 81px."""
    return f'<span style="font-size:81px;">{escape_html_text(text)}</span>'

def ext2_span_fs_82px(text):
    """Membungkus teks dengan span ukuran font 82px."""
    return f'<span style="font-size:82px;">{escape_html_text(text)}</span>'

def ext2_span_fs_83px(text):
    """Membungkus teks dengan span ukuran font 83px."""
    return f'<span style="font-size:83px;">{escape_html_text(text)}</span>'

def ext2_span_fs_84px(text):
    """Membungkus teks dengan span ukuran font 84px."""
    return f'<span style="font-size:84px;">{escape_html_text(text)}</span>'

def ext2_span_fs_85px(text):
    """Membungkus teks dengan span ukuran font 85px."""
    return f'<span style="font-size:85px;">{escape_html_text(text)}</span>'

def ext2_span_fs_86px(text):
    """Membungkus teks dengan span ukuran font 86px."""
    return f'<span style="font-size:86px;">{escape_html_text(text)}</span>'

def ext2_span_fs_87px(text):
    """Membungkus teks dengan span ukuran font 87px."""
    return f'<span style="font-size:87px;">{escape_html_text(text)}</span>'

def ext2_span_fs_88px(text):
    """Membungkus teks dengan span ukuran font 88px."""
    return f'<span style="font-size:88px;">{escape_html_text(text)}</span>'

def ext2_span_fs_89px(text):
    """Membungkus teks dengan span ukuran font 89px."""
    return f'<span style="font-size:89px;">{escape_html_text(text)}</span>'

def ext2_span_fs_90px(text):
    """Membungkus teks dengan span ukuran font 90px."""
    return f'<span style="font-size:90px;">{escape_html_text(text)}</span>'

def ext2_span_fs_91px(text):
    """Membungkus teks dengan span ukuran font 91px."""
    return f'<span style="font-size:91px;">{escape_html_text(text)}</span>'

def ext2_span_fs_92px(text):
    """Membungkus teks dengan span ukuran font 92px."""
    return f'<span style="font-size:92px;">{escape_html_text(text)}</span>'

def ext2_span_fs_93px(text):
    """Membungkus teks dengan span ukuran font 93px."""
    return f'<span style="font-size:93px;">{escape_html_text(text)}</span>'

def ext2_span_fs_94px(text):
    """Membungkus teks dengan span ukuran font 94px."""
    return f'<span style="font-size:94px;">{escape_html_text(text)}</span>'

def ext2_span_fs_95px(text):
    """Membungkus teks dengan span ukuran font 95px."""
    return f'<span style="font-size:95px;">{escape_html_text(text)}</span>'

def ext2_span_fs_96px(text):
    """Membungkus teks dengan span ukuran font 96px."""
    return f'<span style="font-size:96px;">{escape_html_text(text)}</span>'

def ext2_span_fs_97px(text):
    """Membungkus teks dengan span ukuran font 97px."""
    return f'<span style="font-size:97px;">{escape_html_text(text)}</span>'

def ext2_span_fs_98px(text):
    """Membungkus teks dengan span ukuran font 98px."""
    return f'<span style="font-size:98px;">{escape_html_text(text)}</span>'

def ext2_span_fs_99px(text):
    """Membungkus teks dengan span ukuran font 99px."""
    return f'<span style="font-size:99px;">{escape_html_text(text)}</span>'

def ext2_span_fs_100px(text):
    """Membungkus teks dengan span ukuran font 100px."""
    return f'<span style="font-size:100px;">{escape_html_text(text)}</span>'

def ext2_span_fs_101px(text):
    """Membungkus teks dengan span ukuran font 101px."""
    return f'<span style="font-size:101px;">{escape_html_text(text)}</span>'

def ext2_span_fs_102px(text):
    """Membungkus teks dengan span ukuran font 102px."""
    return f'<span style="font-size:102px;">{escape_html_text(text)}</span>'

def ext2_span_fs_103px(text):
    """Membungkus teks dengan span ukuran font 103px."""
    return f'<span style="font-size:103px;">{escape_html_text(text)}</span>'

def ext2_span_fs_104px(text):
    """Membungkus teks dengan span ukuran font 104px."""
    return f'<span style="font-size:104px;">{escape_html_text(text)}</span>'

def ext2_span_fs_105px(text):
    """Membungkus teks dengan span ukuran font 105px."""
    return f'<span style="font-size:105px;">{escape_html_text(text)}</span>'

def ext2_span_fs_106px(text):
    """Membungkus teks dengan span ukuran font 106px."""
    return f'<span style="font-size:106px;">{escape_html_text(text)}</span>'

def ext2_span_fs_107px(text):
    """Membungkus teks dengan span ukuran font 107px."""
    return f'<span style="font-size:107px;">{escape_html_text(text)}</span>'

def ext2_span_fs_108px(text):
    """Membungkus teks dengan span ukuran font 108px."""
    return f'<span style="font-size:108px;">{escape_html_text(text)}</span>'

# --- Batch2 Grup 9: Numeric Threshold Checkers (801-900) ---
def ext2_num_ge_1(value):
    """Mengecek apakah angka >= 1."""
    try:
        return float(value) >= 1
    except Exception:
        return False

def ext2_num_ge_2(value):
    """Mengecek apakah angka >= 2."""
    try:
        return float(value) >= 2
    except Exception:
        return False

def ext2_num_ge_3(value):
    """Mengecek apakah angka >= 3."""
    try:
        return float(value) >= 3
    except Exception:
        return False

def ext2_num_ge_4(value):
    """Mengecek apakah angka >= 4."""
    try:
        return float(value) >= 4
    except Exception:
        return False

def ext2_num_ge_5(value):
    """Mengecek apakah angka >= 5."""
    try:
        return float(value) >= 5
    except Exception:
        return False

def ext2_num_ge_6(value):
    """Mengecek apakah angka >= 6."""
    try:
        return float(value) >= 6
    except Exception:
        return False

def ext2_num_ge_7(value):
    """Mengecek apakah angka >= 7."""
    try:
        return float(value) >= 7
    except Exception:
        return False

def ext2_num_ge_8(value):
    """Mengecek apakah angka >= 8."""
    try:
        return float(value) >= 8
    except Exception:
        return False

def ext2_num_ge_9(value):
    """Mengecek apakah angka >= 9."""
    try:
        return float(value) >= 9
    except Exception:
        return False

def ext2_num_ge_10(value):
    """Mengecek apakah angka >= 10."""
    try:
        return float(value) >= 10
    except Exception:
        return False

def ext2_num_ge_11(value):
    """Mengecek apakah angka >= 11."""
    try:
        return float(value) >= 11
    except Exception:
        return False

def ext2_num_ge_12(value):
    """Mengecek apakah angka >= 12."""
    try:
        return float(value) >= 12
    except Exception:
        return False

def ext2_num_ge_13(value):
    """Mengecek apakah angka >= 13."""
    try:
        return float(value) >= 13
    except Exception:
        return False

def ext2_num_ge_14(value):
    """Mengecek apakah angka >= 14."""
    try:
        return float(value) >= 14
    except Exception:
        return False

def ext2_num_ge_15(value):
    """Mengecek apakah angka >= 15."""
    try:
        return float(value) >= 15
    except Exception:
        return False

def ext2_num_ge_16(value):
    """Mengecek apakah angka >= 16."""
    try:
        return float(value) >= 16
    except Exception:
        return False

def ext2_num_ge_17(value):
    """Mengecek apakah angka >= 17."""
    try:
        return float(value) >= 17
    except Exception:
        return False

def ext2_num_ge_18(value):
    """Mengecek apakah angka >= 18."""
    try:
        return float(value) >= 18
    except Exception:
        return False

def ext2_num_ge_19(value):
    """Mengecek apakah angka >= 19."""
    try:
        return float(value) >= 19
    except Exception:
        return False

def ext2_num_ge_20(value):
    """Mengecek apakah angka >= 20."""
    try:
        return float(value) >= 20
    except Exception:
        return False

def ext2_num_ge_21(value):
    """Mengecek apakah angka >= 21."""
    try:
        return float(value) >= 21
    except Exception:
        return False

def ext2_num_ge_22(value):
    """Mengecek apakah angka >= 22."""
    try:
        return float(value) >= 22
    except Exception:
        return False

def ext2_num_ge_23(value):
    """Mengecek apakah angka >= 23."""
    try:
        return float(value) >= 23
    except Exception:
        return False

def ext2_num_ge_24(value):
    """Mengecek apakah angka >= 24."""
    try:
        return float(value) >= 24
    except Exception:
        return False

def ext2_num_ge_25(value):
    """Mengecek apakah angka >= 25."""
    try:
        return float(value) >= 25
    except Exception:
        return False

def ext2_num_ge_26(value):
    """Mengecek apakah angka >= 26."""
    try:
        return float(value) >= 26
    except Exception:
        return False

def ext2_num_ge_27(value):
    """Mengecek apakah angka >= 27."""
    try:
        return float(value) >= 27
    except Exception:
        return False

def ext2_num_ge_28(value):
    """Mengecek apakah angka >= 28."""
    try:
        return float(value) >= 28
    except Exception:
        return False

def ext2_num_ge_29(value):
    """Mengecek apakah angka >= 29."""
    try:
        return float(value) >= 29
    except Exception:
        return False

def ext2_num_ge_30(value):
    """Mengecek apakah angka >= 30."""
    try:
        return float(value) >= 30
    except Exception:
        return False

def ext2_num_ge_31(value):
    """Mengecek apakah angka >= 31."""
    try:
        return float(value) >= 31
    except Exception:
        return False

def ext2_num_ge_32(value):
    """Mengecek apakah angka >= 32."""
    try:
        return float(value) >= 32
    except Exception:
        return False

def ext2_num_ge_33(value):
    """Mengecek apakah angka >= 33."""
    try:
        return float(value) >= 33
    except Exception:
        return False

def ext2_num_ge_34(value):
    """Mengecek apakah angka >= 34."""
    try:
        return float(value) >= 34
    except Exception:
        return False

def ext2_num_ge_35(value):
    """Mengecek apakah angka >= 35."""
    try:
        return float(value) >= 35
    except Exception:
        return False

def ext2_num_ge_36(value):
    """Mengecek apakah angka >= 36."""
    try:
        return float(value) >= 36
    except Exception:
        return False

def ext2_num_ge_37(value):
    """Mengecek apakah angka >= 37."""
    try:
        return float(value) >= 37
    except Exception:
        return False

def ext2_num_ge_38(value):
    """Mengecek apakah angka >= 38."""
    try:
        return float(value) >= 38
    except Exception:
        return False

def ext2_num_ge_39(value):
    """Mengecek apakah angka >= 39."""
    try:
        return float(value) >= 39
    except Exception:
        return False

def ext2_num_ge_40(value):
    """Mengecek apakah angka >= 40."""
    try:
        return float(value) >= 40
    except Exception:
        return False

def ext2_num_ge_41(value):
    """Mengecek apakah angka >= 41."""
    try:
        return float(value) >= 41
    except Exception:
        return False

def ext2_num_ge_42(value):
    """Mengecek apakah angka >= 42."""
    try:
        return float(value) >= 42
    except Exception:
        return False

def ext2_num_ge_43(value):
    """Mengecek apakah angka >= 43."""
    try:
        return float(value) >= 43
    except Exception:
        return False

def ext2_num_ge_44(value):
    """Mengecek apakah angka >= 44."""
    try:
        return float(value) >= 44
    except Exception:
        return False

def ext2_num_ge_45(value):
    """Mengecek apakah angka >= 45."""
    try:
        return float(value) >= 45
    except Exception:
        return False

def ext2_num_ge_46(value):
    """Mengecek apakah angka >= 46."""
    try:
        return float(value) >= 46
    except Exception:
        return False

def ext2_num_ge_47(value):
    """Mengecek apakah angka >= 47."""
    try:
        return float(value) >= 47
    except Exception:
        return False

def ext2_num_ge_48(value):
    """Mengecek apakah angka >= 48."""
    try:
        return float(value) >= 48
    except Exception:
        return False

def ext2_num_ge_49(value):
    """Mengecek apakah angka >= 49."""
    try:
        return float(value) >= 49
    except Exception:
        return False

def ext2_num_ge_50(value):
    """Mengecek apakah angka >= 50."""
    try:
        return float(value) >= 50
    except Exception:
        return False

def ext2_num_ge_51(value):
    """Mengecek apakah angka >= 51."""
    try:
        return float(value) >= 51
    except Exception:
        return False

def ext2_num_ge_52(value):
    """Mengecek apakah angka >= 52."""
    try:
        return float(value) >= 52
    except Exception:
        return False

def ext2_num_ge_53(value):
    """Mengecek apakah angka >= 53."""
    try:
        return float(value) >= 53
    except Exception:
        return False

def ext2_num_ge_54(value):
    """Mengecek apakah angka >= 54."""
    try:
        return float(value) >= 54
    except Exception:
        return False

def ext2_num_ge_55(value):
    """Mengecek apakah angka >= 55."""
    try:
        return float(value) >= 55
    except Exception:
        return False

def ext2_num_ge_56(value):
    """Mengecek apakah angka >= 56."""
    try:
        return float(value) >= 56
    except Exception:
        return False

def ext2_num_ge_57(value):
    """Mengecek apakah angka >= 57."""
    try:
        return float(value) >= 57
    except Exception:
        return False

def ext2_num_ge_58(value):
    """Mengecek apakah angka >= 58."""
    try:
        return float(value) >= 58
    except Exception:
        return False

def ext2_num_ge_59(value):
    """Mengecek apakah angka >= 59."""
    try:
        return float(value) >= 59
    except Exception:
        return False

def ext2_num_ge_60(value):
    """Mengecek apakah angka >= 60."""
    try:
        return float(value) >= 60
    except Exception:
        return False

def ext2_num_ge_61(value):
    """Mengecek apakah angka >= 61."""
    try:
        return float(value) >= 61
    except Exception:
        return False

def ext2_num_ge_62(value):
    """Mengecek apakah angka >= 62."""
    try:
        return float(value) >= 62
    except Exception:
        return False

def ext2_num_ge_63(value):
    """Mengecek apakah angka >= 63."""
    try:
        return float(value) >= 63
    except Exception:
        return False

def ext2_num_ge_64(value):
    """Mengecek apakah angka >= 64."""
    try:
        return float(value) >= 64
    except Exception:
        return False

def ext2_num_ge_65(value):
    """Mengecek apakah angka >= 65."""
    try:
        return float(value) >= 65
    except Exception:
        return False

def ext2_num_ge_66(value):
    """Mengecek apakah angka >= 66."""
    try:
        return float(value) >= 66
    except Exception:
        return False

def ext2_num_ge_67(value):
    """Mengecek apakah angka >= 67."""
    try:
        return float(value) >= 67
    except Exception:
        return False

def ext2_num_ge_68(value):
    """Mengecek apakah angka >= 68."""
    try:
        return float(value) >= 68
    except Exception:
        return False

def ext2_num_ge_69(value):
    """Mengecek apakah angka >= 69."""
    try:
        return float(value) >= 69
    except Exception:
        return False

def ext2_num_ge_70(value):
    """Mengecek apakah angka >= 70."""
    try:
        return float(value) >= 70
    except Exception:
        return False

def ext2_num_ge_71(value):
    """Mengecek apakah angka >= 71."""
    try:
        return float(value) >= 71
    except Exception:
        return False

def ext2_num_ge_72(value):
    """Mengecek apakah angka >= 72."""
    try:
        return float(value) >= 72
    except Exception:
        return False

def ext2_num_ge_73(value):
    """Mengecek apakah angka >= 73."""
    try:
        return float(value) >= 73
    except Exception:
        return False

def ext2_num_ge_74(value):
    """Mengecek apakah angka >= 74."""
    try:
        return float(value) >= 74
    except Exception:
        return False

def ext2_num_ge_75(value):
    """Mengecek apakah angka >= 75."""
    try:
        return float(value) >= 75
    except Exception:
        return False

def ext2_num_ge_76(value):
    """Mengecek apakah angka >= 76."""
    try:
        return float(value) >= 76
    except Exception:
        return False

def ext2_num_ge_77(value):
    """Mengecek apakah angka >= 77."""
    try:
        return float(value) >= 77
    except Exception:
        return False

def ext2_num_ge_78(value):
    """Mengecek apakah angka >= 78."""
    try:
        return float(value) >= 78
    except Exception:
        return False

def ext2_num_ge_79(value):
    """Mengecek apakah angka >= 79."""
    try:
        return float(value) >= 79
    except Exception:
        return False

def ext2_num_ge_80(value):
    """Mengecek apakah angka >= 80."""
    try:
        return float(value) >= 80
    except Exception:
        return False

def ext2_num_ge_81(value):
    """Mengecek apakah angka >= 81."""
    try:
        return float(value) >= 81
    except Exception:
        return False

def ext2_num_ge_82(value):
    """Mengecek apakah angka >= 82."""
    try:
        return float(value) >= 82
    except Exception:
        return False

def ext2_num_ge_83(value):
    """Mengecek apakah angka >= 83."""
    try:
        return float(value) >= 83
    except Exception:
        return False

def ext2_num_ge_84(value):
    """Mengecek apakah angka >= 84."""
    try:
        return float(value) >= 84
    except Exception:
        return False

def ext2_num_ge_85(value):
    """Mengecek apakah angka >= 85."""
    try:
        return float(value) >= 85
    except Exception:
        return False

def ext2_num_ge_86(value):
    """Mengecek apakah angka >= 86."""
    try:
        return float(value) >= 86
    except Exception:
        return False

def ext2_num_ge_87(value):
    """Mengecek apakah angka >= 87."""
    try:
        return float(value) >= 87
    except Exception:
        return False

def ext2_num_ge_88(value):
    """Mengecek apakah angka >= 88."""
    try:
        return float(value) >= 88
    except Exception:
        return False

def ext2_num_ge_89(value):
    """Mengecek apakah angka >= 89."""
    try:
        return float(value) >= 89
    except Exception:
        return False

def ext2_num_ge_90(value):
    """Mengecek apakah angka >= 90."""
    try:
        return float(value) >= 90
    except Exception:
        return False

def ext2_num_ge_91(value):
    """Mengecek apakah angka >= 91."""
    try:
        return float(value) >= 91
    except Exception:
        return False

def ext2_num_ge_92(value):
    """Mengecek apakah angka >= 92."""
    try:
        return float(value) >= 92
    except Exception:
        return False

def ext2_num_ge_93(value):
    """Mengecek apakah angka >= 93."""
    try:
        return float(value) >= 93
    except Exception:
        return False

def ext2_num_ge_94(value):
    """Mengecek apakah angka >= 94."""
    try:
        return float(value) >= 94
    except Exception:
        return False

def ext2_num_ge_95(value):
    """Mengecek apakah angka >= 95."""
    try:
        return float(value) >= 95
    except Exception:
        return False

def ext2_num_ge_96(value):
    """Mengecek apakah angka >= 96."""
    try:
        return float(value) >= 96
    except Exception:
        return False

def ext2_num_ge_97(value):
    """Mengecek apakah angka >= 97."""
    try:
        return float(value) >= 97
    except Exception:
        return False

def ext2_num_ge_98(value):
    """Mengecek apakah angka >= 98."""
    try:
        return float(value) >= 98
    except Exception:
        return False

def ext2_num_ge_99(value):
    """Mengecek apakah angka >= 99."""
    try:
        return float(value) >= 99
    except Exception:
        return False

def ext2_num_ge_100(value):
    """Mengecek apakah angka >= 100."""
    try:
        return float(value) >= 100
    except Exception:
        return False

# --- Batch2 Grup 10: Value Clamp Presets (901-1000) ---
def ext2_clamp_0_10(value):
    """Membatasi nilai angka di rentang 0 sampai 10."""
    return max(0, min(10, value))

def ext2_clamp_0_20(value):
    """Membatasi nilai angka di rentang 0 sampai 20."""
    return max(0, min(20, value))

def ext2_clamp_0_30(value):
    """Membatasi nilai angka di rentang 0 sampai 30."""
    return max(0, min(30, value))

def ext2_clamp_0_40(value):
    """Membatasi nilai angka di rentang 0 sampai 40."""
    return max(0, min(40, value))

def ext2_clamp_0_50(value):
    """Membatasi nilai angka di rentang 0 sampai 50."""
    return max(0, min(50, value))

def ext2_clamp_0_60(value):
    """Membatasi nilai angka di rentang 0 sampai 60."""
    return max(0, min(60, value))

def ext2_clamp_0_70(value):
    """Membatasi nilai angka di rentang 0 sampai 70."""
    return max(0, min(70, value))

def ext2_clamp_0_80(value):
    """Membatasi nilai angka di rentang 0 sampai 80."""
    return max(0, min(80, value))

def ext2_clamp_0_90(value):
    """Membatasi nilai angka di rentang 0 sampai 90."""
    return max(0, min(90, value))

def ext2_clamp_0_100(value):
    """Membatasi nilai angka di rentang 0 sampai 100."""
    return max(0, min(100, value))

def ext2_clamp_0_110(value):
    """Membatasi nilai angka di rentang 0 sampai 110."""
    return max(0, min(110, value))

def ext2_clamp_0_120(value):
    """Membatasi nilai angka di rentang 0 sampai 120."""
    return max(0, min(120, value))

def ext2_clamp_0_130(value):
    """Membatasi nilai angka di rentang 0 sampai 130."""
    return max(0, min(130, value))

def ext2_clamp_0_140(value):
    """Membatasi nilai angka di rentang 0 sampai 140."""
    return max(0, min(140, value))

def ext2_clamp_0_150(value):
    """Membatasi nilai angka di rentang 0 sampai 150."""
    return max(0, min(150, value))

def ext2_clamp_0_160(value):
    """Membatasi nilai angka di rentang 0 sampai 160."""
    return max(0, min(160, value))

def ext2_clamp_0_170(value):
    """Membatasi nilai angka di rentang 0 sampai 170."""
    return max(0, min(170, value))

def ext2_clamp_0_180(value):
    """Membatasi nilai angka di rentang 0 sampai 180."""
    return max(0, min(180, value))

def ext2_clamp_0_190(value):
    """Membatasi nilai angka di rentang 0 sampai 190."""
    return max(0, min(190, value))

def ext2_clamp_0_200(value):
    """Membatasi nilai angka di rentang 0 sampai 200."""
    return max(0, min(200, value))

def ext2_clamp_0_210(value):
    """Membatasi nilai angka di rentang 0 sampai 210."""
    return max(0, min(210, value))

def ext2_clamp_0_220(value):
    """Membatasi nilai angka di rentang 0 sampai 220."""
    return max(0, min(220, value))

def ext2_clamp_0_230(value):
    """Membatasi nilai angka di rentang 0 sampai 230."""
    return max(0, min(230, value))

def ext2_clamp_0_240(value):
    """Membatasi nilai angka di rentang 0 sampai 240."""
    return max(0, min(240, value))

def ext2_clamp_0_250(value):
    """Membatasi nilai angka di rentang 0 sampai 250."""
    return max(0, min(250, value))

def ext2_clamp_0_260(value):
    """Membatasi nilai angka di rentang 0 sampai 260."""
    return max(0, min(260, value))

def ext2_clamp_0_270(value):
    """Membatasi nilai angka di rentang 0 sampai 270."""
    return max(0, min(270, value))

def ext2_clamp_0_280(value):
    """Membatasi nilai angka di rentang 0 sampai 280."""
    return max(0, min(280, value))

def ext2_clamp_0_290(value):
    """Membatasi nilai angka di rentang 0 sampai 290."""
    return max(0, min(290, value))

def ext2_clamp_0_300(value):
    """Membatasi nilai angka di rentang 0 sampai 300."""
    return max(0, min(300, value))

def ext2_clamp_0_310(value):
    """Membatasi nilai angka di rentang 0 sampai 310."""
    return max(0, min(310, value))

def ext2_clamp_0_320(value):
    """Membatasi nilai angka di rentang 0 sampai 320."""
    return max(0, min(320, value))

def ext2_clamp_0_330(value):
    """Membatasi nilai angka di rentang 0 sampai 330."""
    return max(0, min(330, value))

def ext2_clamp_0_340(value):
    """Membatasi nilai angka di rentang 0 sampai 340."""
    return max(0, min(340, value))

def ext2_clamp_0_350(value):
    """Membatasi nilai angka di rentang 0 sampai 350."""
    return max(0, min(350, value))

def ext2_clamp_0_360(value):
    """Membatasi nilai angka di rentang 0 sampai 360."""
    return max(0, min(360, value))

def ext2_clamp_0_370(value):
    """Membatasi nilai angka di rentang 0 sampai 370."""
    return max(0, min(370, value))

def ext2_clamp_0_380(value):
    """Membatasi nilai angka di rentang 0 sampai 380."""
    return max(0, min(380, value))

def ext2_clamp_0_390(value):
    """Membatasi nilai angka di rentang 0 sampai 390."""
    return max(0, min(390, value))

def ext2_clamp_0_400(value):
    """Membatasi nilai angka di rentang 0 sampai 400."""
    return max(0, min(400, value))

def ext2_clamp_0_410(value):
    """Membatasi nilai angka di rentang 0 sampai 410."""
    return max(0, min(410, value))

def ext2_clamp_0_420(value):
    """Membatasi nilai angka di rentang 0 sampai 420."""
    return max(0, min(420, value))

def ext2_clamp_0_430(value):
    """Membatasi nilai angka di rentang 0 sampai 430."""
    return max(0, min(430, value))

def ext2_clamp_0_440(value):
    """Membatasi nilai angka di rentang 0 sampai 440."""
    return max(0, min(440, value))

def ext2_clamp_0_450(value):
    """Membatasi nilai angka di rentang 0 sampai 450."""
    return max(0, min(450, value))

def ext2_clamp_0_460(value):
    """Membatasi nilai angka di rentang 0 sampai 460."""
    return max(0, min(460, value))

def ext2_clamp_0_470(value):
    """Membatasi nilai angka di rentang 0 sampai 470."""
    return max(0, min(470, value))

def ext2_clamp_0_480(value):
    """Membatasi nilai angka di rentang 0 sampai 480."""
    return max(0, min(480, value))

def ext2_clamp_0_490(value):
    """Membatasi nilai angka di rentang 0 sampai 490."""
    return max(0, min(490, value))

def ext2_clamp_0_500(value):
    """Membatasi nilai angka di rentang 0 sampai 500."""
    return max(0, min(500, value))

def ext2_clamp_0_510(value):
    """Membatasi nilai angka di rentang 0 sampai 510."""
    return max(0, min(510, value))

def ext2_clamp_0_520(value):
    """Membatasi nilai angka di rentang 0 sampai 520."""
    return max(0, min(520, value))

def ext2_clamp_0_530(value):
    """Membatasi nilai angka di rentang 0 sampai 530."""
    return max(0, min(530, value))

def ext2_clamp_0_540(value):
    """Membatasi nilai angka di rentang 0 sampai 540."""
    return max(0, min(540, value))

def ext2_clamp_0_550(value):
    """Membatasi nilai angka di rentang 0 sampai 550."""
    return max(0, min(550, value))

def ext2_clamp_0_560(value):
    """Membatasi nilai angka di rentang 0 sampai 560."""
    return max(0, min(560, value))

def ext2_clamp_0_570(value):
    """Membatasi nilai angka di rentang 0 sampai 570."""
    return max(0, min(570, value))

def ext2_clamp_0_580(value):
    """Membatasi nilai angka di rentang 0 sampai 580."""
    return max(0, min(580, value))

def ext2_clamp_0_590(value):
    """Membatasi nilai angka di rentang 0 sampai 590."""
    return max(0, min(590, value))

def ext2_clamp_0_600(value):
    """Membatasi nilai angka di rentang 0 sampai 600."""
    return max(0, min(600, value))

def ext2_clamp_0_610(value):
    """Membatasi nilai angka di rentang 0 sampai 610."""
    return max(0, min(610, value))

def ext2_clamp_0_620(value):
    """Membatasi nilai angka di rentang 0 sampai 620."""
    return max(0, min(620, value))

def ext2_clamp_0_630(value):
    """Membatasi nilai angka di rentang 0 sampai 630."""
    return max(0, min(630, value))

def ext2_clamp_0_640(value):
    """Membatasi nilai angka di rentang 0 sampai 640."""
    return max(0, min(640, value))

def ext2_clamp_0_650(value):
    """Membatasi nilai angka di rentang 0 sampai 650."""
    return max(0, min(650, value))

def ext2_clamp_0_660(value):
    """Membatasi nilai angka di rentang 0 sampai 660."""
    return max(0, min(660, value))

def ext2_clamp_0_670(value):
    """Membatasi nilai angka di rentang 0 sampai 670."""
    return max(0, min(670, value))

def ext2_clamp_0_680(value):
    """Membatasi nilai angka di rentang 0 sampai 680."""
    return max(0, min(680, value))

def ext2_clamp_0_690(value):
    """Membatasi nilai angka di rentang 0 sampai 690."""
    return max(0, min(690, value))

def ext2_clamp_0_700(value):
    """Membatasi nilai angka di rentang 0 sampai 700."""
    return max(0, min(700, value))

def ext2_clamp_0_710(value):
    """Membatasi nilai angka di rentang 0 sampai 710."""
    return max(0, min(710, value))

def ext2_clamp_0_720(value):
    """Membatasi nilai angka di rentang 0 sampai 720."""
    return max(0, min(720, value))

def ext2_clamp_0_730(value):
    """Membatasi nilai angka di rentang 0 sampai 730."""
    return max(0, min(730, value))

def ext2_clamp_0_740(value):
    """Membatasi nilai angka di rentang 0 sampai 740."""
    return max(0, min(740, value))

def ext2_clamp_0_750(value):
    """Membatasi nilai angka di rentang 0 sampai 750."""
    return max(0, min(750, value))

def ext2_clamp_0_760(value):
    """Membatasi nilai angka di rentang 0 sampai 760."""
    return max(0, min(760, value))

def ext2_clamp_0_770(value):
    """Membatasi nilai angka di rentang 0 sampai 770."""
    return max(0, min(770, value))

def ext2_clamp_0_780(value):
    """Membatasi nilai angka di rentang 0 sampai 780."""
    return max(0, min(780, value))

def ext2_clamp_0_790(value):
    """Membatasi nilai angka di rentang 0 sampai 790."""
    return max(0, min(790, value))

def ext2_clamp_0_800(value):
    """Membatasi nilai angka di rentang 0 sampai 800."""
    return max(0, min(800, value))

def ext2_clamp_0_810(value):
    """Membatasi nilai angka di rentang 0 sampai 810."""
    return max(0, min(810, value))

def ext2_clamp_0_820(value):
    """Membatasi nilai angka di rentang 0 sampai 820."""
    return max(0, min(820, value))

def ext2_clamp_0_830(value):
    """Membatasi nilai angka di rentang 0 sampai 830."""
    return max(0, min(830, value))

def ext2_clamp_0_840(value):
    """Membatasi nilai angka di rentang 0 sampai 840."""
    return max(0, min(840, value))

def ext2_clamp_0_850(value):
    """Membatasi nilai angka di rentang 0 sampai 850."""
    return max(0, min(850, value))

def ext2_clamp_0_860(value):
    """Membatasi nilai angka di rentang 0 sampai 860."""
    return max(0, min(860, value))

def ext2_clamp_0_870(value):
    """Membatasi nilai angka di rentang 0 sampai 870."""
    return max(0, min(870, value))

def ext2_clamp_0_880(value):
    """Membatasi nilai angka di rentang 0 sampai 880."""
    return max(0, min(880, value))

def ext2_clamp_0_890(value):
    """Membatasi nilai angka di rentang 0 sampai 890."""
    return max(0, min(890, value))

def ext2_clamp_0_900(value):
    """Membatasi nilai angka di rentang 0 sampai 900."""
    return max(0, min(900, value))

def ext2_clamp_0_910(value):
    """Membatasi nilai angka di rentang 0 sampai 910."""
    return max(0, min(910, value))

def ext2_clamp_0_920(value):
    """Membatasi nilai angka di rentang 0 sampai 920."""
    return max(0, min(920, value))

def ext2_clamp_0_930(value):
    """Membatasi nilai angka di rentang 0 sampai 930."""
    return max(0, min(930, value))

def ext2_clamp_0_940(value):
    """Membatasi nilai angka di rentang 0 sampai 940."""
    return max(0, min(940, value))

def ext2_clamp_0_950(value):
    """Membatasi nilai angka di rentang 0 sampai 950."""
    return max(0, min(950, value))

def ext2_clamp_0_960(value):
    """Membatasi nilai angka di rentang 0 sampai 960."""
    return max(0, min(960, value))

def ext2_clamp_0_970(value):
    """Membatasi nilai angka di rentang 0 sampai 970."""
    return max(0, min(970, value))

def ext2_clamp_0_980(value):
    """Membatasi nilai angka di rentang 0 sampai 980."""
    return max(0, min(980, value))

def ext2_clamp_0_990(value):
    """Membatasi nilai angka di rentang 0 sampai 990."""
    return max(0, min(990, value))

def ext2_clamp_0_1000(value):
    """Membatasi nilai angka di rentang 0 sampai 1000."""
    return max(0, min(1000, value))


if __name__ == "__main__":
    scrape_massive_rss()
