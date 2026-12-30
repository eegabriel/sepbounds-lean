#!/usr/bin/env python3
"""Finish the HTML that Verso writes, for publishing.

Usage: python3 scripts/site.py <literate-html directory> <output directory>

Verso's literate pages leave five things undone that matter here:
  * Markdown tables come out as raw text, so they are turned into tables;
  * names in the prose are not links, so names of declarations and pages are linked;
  * the paper's LaTeX labels are opaque, so each gets its number and a tooltip;
  * list items come out as bare paragraphs, so they are made list items;
  * every proof state repeats full hover markup, and consecutive proof steps are
    nested hundreds deep.  Some pages are over 70 MB and take half a minute to
    open, so proof states are reduced to plain text and the steps are laid side
    by side.  Hovers in the code itself stay.
Nothing in the Lean code or in the wording is changed.
Only the Python standard library is used.
"""
import html, json, pathlib, re, shutil, sys

src, out = map(pathlib.Path, sys.argv[1:3])
root = pathlib.Path(__file__).resolve().parent.parent
if out.exists():
    shutil.rmtree(out)
shutil.copytree(src, out)
(out / ".nojekyll").touch()

LABELS = json.loads((root / "web" / "labels.json").read_text(encoding="utf-8"))
xref = json.loads((src / "xref.json").read_text(encoding="utf-8"))
NAMES = {}
for name, places in xref["VersoHtml.constant"]["contents"].items():
    if name.startswith("SeparableBounds.") and places:
        NAMES[name] = places[0]["address"].strip("/") + "/#" + places[0]["id"]
PAGES = {
    str(p.parent.relative_to(out)).replace("/", "."): str(p.parent.relative_to(out)) + "/"
    for p in out.glob("SeparableBounds/**/index.html")
}


def slim_states(t):
    """Replace the markup inside each proof state by its text."""
    start = '<span class="tactic-state">'
    parts, i = [], 0
    while (j := t.find(start, i)) >= 0:
        parts.append(t[i:j])
        depth, k = 0, j
        for m in SPAN.finditer(t, j):
            depth += 1 if m[0] != "</span>" else -1
            if depth == 0:
                k = m.end()
                break
        body = t[j:k]
        body = TOKEN_OPEN.sub("\x01", body)
        # drop the closing tag that belongs to each dropped opening tag
        stack, res, pos = [], [], 0
        for m in OPEN_CLOSE.finditer(body):
            res.append(body[pos:m.start()])
            pos = m.end()
            if m[0] == "\x01":
                stack.append(False)
            elif m[0] == "</span>":
                if stack.pop():
                    res.append(m[0])
            else:
                stack.append(True)
                res.append(m[0])
        res.append(body[pos:])
        parts.append(ANCHOR.sub("", "".join(res)))
        i = k
    parts.append(t[i:])
    return "".join(parts)


SPAN = re.compile(r"<span\b|</span>")
TOKEN_OPEN = re.compile(r'<span class="(?:inter-text|type|[\w ]*\btoken)"[^>]*>')
OPEN_CLOSE = re.compile(r"\x01|<span\b[^>]*>|</span>")
ANCHOR = re.compile(r"</?a\b[^>]*>")


STEP = re.compile(
    r'(?P<open><span class="tactic"><label[^>]*>)'
    r'|(?P<close></label><input[^>]*><span class="tactic-state">)'
)


def flatten_steps(t):
    """Move a proof step that starts another step's label out in front of it."""
    frames, pos = [["", []]], 0

    def text(s):
        if s:
            frames[-1][1].append((False, s))

    while m := STEP.search(t, pos):
        text(t[pos : m.start()])
        if m["open"]:
            frames.append([m["open"], []])
            pos = m.end()
            continue
        # find the end of the proof state, then of the step
        depth, ends = 2, []
        for s in SPAN.finditer(t, m.end()):
            depth += 1 if s[0] != "</span>" else -1
            if depth < 2:
                ends.append(s.end())
                if depth == 0:
                    break
        assert t[ends[0] : ends[1]] == "</span>", "unexpected markup after a proof state"
        opening, items = frames.pop()
        lead = 0
        while lead < len(items) and (items[lead][0] or not items[lead][1].strip()):
            lead += 1
        out_items, rest = items[:lead], "".join(s for _, s in items[lead:])
        if re.sub(r"<[^>]*>", "", rest).strip():
            out_items.append((True, opening + rest + t[m.start() : ends[1]]))
        elif rest:
            out_items.append((False, rest))
        frames[-1][1].extend(out_items)
        pos = ends[1]
    assert len(frames) == 1, "unbalanced proof steps"
    text(t[pos:])
    return "".join(s for _, s in frames[0][1])


def list_items(m):
    return re.sub(r"<(/?)p>", r"<\1li>", m[0])


def table(m):
    rows = [r.strip() for r in m[1].strip().split("\n")]
    if len(rows) < 2 or not re.fullmatch(r"[|\-: ]+", rows[1]):
        return m[0]
    cells = lambda r: [c.strip() for c in r.strip().strip("|").split("|")]
    head = "".join(f'<th scope="col">{c}</th>' for c in cells(rows[0]))
    body = "".join(
        "<tr>" + "".join(f"<td>{c}</td>" for c in cells(r)) + "</tr>" for r in rows[2:]
    )
    return (
        '<div class="table-wrap"><table><thead><tr>'
        f"{head}</tr></thead><tbody>{body}</tbody></table></div>"
    )


def code_link(m, setting2):
    s = html.unescape(m[1])
    if s in LABELS:
        num = LABELS[s].split(":")[0]
        short = re.sub(r"^(equation|Section|Table) ", "", num)
        tag = "" if short.startswith(("Result", "Theorem")) else f"<span>{short}</span>"
        return (
            f'<abbr class="label" title="{html.escape(LABELS[s])}"><code>{m[1]}</code>'
            f"{tag}</abbr>"
        )
    order = ["SeparableBounds.Setting2.", "SeparableBounds.", ""]
    if not setting2:
        order = ["SeparableBounds.", "SeparableBounds.Setting2.", ""]
    for pre in order:
        if pre + s in NAMES:
            return f'<a class="decl" href="{NAMES[pre + s]}">{m[0]}</a>'
    if s in PAGES:
        return f'<a class="decl" href="{PAGES[s]}">{m[0]}</a>'
    return m[0]


total = 0
for page in sorted(out.glob("**/index.html")):
    t = page.read_text(encoding="utf-8")
    t = flatten_steps(slim_states(t))
    t = re.sub(r"<(ul|ol)>\s*<p>.*?</\1>", list_items, t, flags=re.S)
    t = re.sub(r"<p>\s*(\|.*?)</p>", table, t, flags=re.S)
    s2 = "Setting2" in str(page.relative_to(out))
    # leave anything already inside a link alone
    bits = re.split(r"(<a\b.*?</a>|<abbr\b.*?</abbr>|<head>.*?</head>)", t, flags=re.S)
    for n in range(0, len(bits), 2):
        bits[n] = re.sub(r"<code>([^<]+)</code>", lambda m: code_link(m, s2), bits[n])
    t = "".join(bits)
    page.write_text(t, encoding="utf-8")
    total += len(t.encode())
print(f"{len(PAGES)} pages, {total / 1e6:.1f} MB of HTML, {len(NAMES)} linked names")
