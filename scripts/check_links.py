#!/usr/bin/env python3
"""Check that every internal link and asset of the built site exists.

Usage: python3 scripts/check_links.py _site
"""
import pathlib, re, sys, html
from urllib.parse import unquote, urljoin

root = pathlib.Path(sys.argv[1]).resolve()
ids, links = {}, []
for page in root.glob("**/*.html"):
    t = page.read_text(encoding="utf-8")
    rel = "/" + str(page.relative_to(root))
    ids[rel] = set(re.findall(r'\bid="([^"]+)"', t))
    base = re.search(r'<base href="([^"]*)"', t)
    b = urljoin(rel, base[1]) if base else rel
    body = re.sub(r"<script\b.*?</script>", "", t, flags=re.S)
    for u in set(re.findall(r'\b(?:href|src)="([^"]+)"', body)):
        links.append((rel, urljoin(b, html.unescape(u))))
bad = set()
for page, u in links:
    if re.match(r"\w+:", u):
        continue
    path, _, frag = u.partition("#")
    path = unquote(path)
    f = root / path.lstrip("/")
    if f.is_dir():
        path = path.rstrip("/") + "/index.html"
        f = root / path.lstrip("/")
    if not f.exists() or (frag and f.suffix == ".html" and unquote(frag) not in ids.get(path, ())):
        bad.add((page, u))
print(f"{len(ids)} pages, {len(links)} links, {len(bad)} broken")
for b in sorted(bad)[:20]:
    print("  ", *b)
sys.exit(bool(bad))
