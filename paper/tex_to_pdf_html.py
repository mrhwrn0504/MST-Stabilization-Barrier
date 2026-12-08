"""
Convert b05_paper/main.tex + references.bib into a publication-grade HTML (with MathJax 3)
and compile to b05_paper/main.pdf using headless Microsoft Edge.
"""
import os
import re
import subprocess
from pathlib import Path

PAPER_DIR = Path(r"C:/Users/Administrator/.gemini/antigravity/scratch/b05_paper")
TEX_PATH = PAPER_DIR / "main.tex"
BIB_PATH = PAPER_DIR / "references.bib"
HTML_PATH = PAPER_DIR / "main.html"
PDF_PATH = PAPER_DIR / "main.pdf"
EDGE_EXE = r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe"

tex = TEX_PATH.read_text(encoding="utf-8")
bib = BIB_PATH.read_text(encoding="utf-8")

# 1. Parse references.bib
bib_entries = {}
for m in re.finditer(r"@\w+\{([^,]+),([\s\S]*?)\n\}", bib):
    key = m.group(1).strip()
    body = m.group(2)
    fields = {}
    for fm in re.finditer(r"(\w+)\s*=\s*\{((?:[^{}]|\{[^{}]*\})*)\}", body):
        val = fm.group(2).replace("{", "").replace("}", "").replace(r"\"o", "ö").replace(r"\'e", "é").replace("--", "–")
        fields[fm.group(1).lower()] = " ".join(val.split())
    bib_entries[key] = fields

bib_order = sorted(bib_entries.keys(), key=lambda k: bib_entries[k].get("author", k))
cite_num = {k: i + 1 for i, k in enumerate(bib_order)}

# 2. Extract title, short title, subjclass, keywords, abstract, and body
title_m = re.search(r"\\title(?:\[([^\]]*)\])?\{([\s\S]*?)\}\s*\\author", tex)
short_title = title_m.group(1).strip() if (title_m and title_m.group(1)) else "Stabilization Barriers and Nested Floor Complexity"
title_html = title_m.group(2).replace("\\\\", "<br>").strip() if title_m else "Paper"

subj_m = re.search(r"\\subjclass\[2020\]\{([^}]*)\}", tex)
subj_str = subj_m.group(1).strip() if subj_m else ""
kw_m = re.search(r"\\keywords\{([^}]*)\}", tex)
kw_str = kw_m.group(1).strip() if kw_m else ""

doc_m = re.search(r"\\begin\{document\}([\s\S]*?)\\end\{document\}", tex)
body = doc_m.group(1)
body = re.sub(r"\\begin\{center\}\s*\\rule\{\\textwidth\}\{4pt\}[\s\S]*?\\end\{center\}", "", body)
body = re.sub(r"\\maketitle", "", body)
body = re.sub(r"\\bibliographystyle\{.*?\}", "", body)
body = re.sub(r"\\bibliography\{.*?\}", "", body)

# 3. Pre-pass: assign numbers to sections, theorems/lemmas/defs/remarks, equations
sec_num = 0
thm_num = 0
eq_num = 0
labels = {}

# Protect math blocks while scanning labels? Actually labels are simple \label{...}
# Scan sequentially in body for \section, \begin{theorem|lemma|definition|remark}, \begin{equation}
tokens = list(re.finditer(
    r"(\\section\{[^}]+\})|(\\begin\{(theorem|lemma|definition|remark|corollary|proposition)\}(?:\[[^\]]*\])?)|(\\begin\{equation\})",
    body
))

# Map character positions to assigned numbers
pos_nums = {}
for tok in tokens:
    s = tok.group(0)
    start = tok.start()
    end = tok.end()
    if s.startswith(r"\section"):
        sec_num += 1
        thm_num = 0
        pos_nums[start] = f"{sec_num}"
        lm = re.match(r"\s*\\label\{([^}]+)\}", body[end:end+80])
        if lm:
            labels[lm.group(1)] = f"{sec_num}"
    elif s.startswith(r"\begin{equation}"):
        eq_num += 1
        pos_nums[start] = f"{eq_num}"
        lm = re.match(r"\s*\\label\{([^}]+)\}", body[end:end+80])
        if lm:
            labels[lm.group(1)] = f"{eq_num}"
    else:
        thm_num += 1
        num_str = f"{sec_num}.{thm_num}"
        pos_nums[start] = num_str
        lm = re.match(r"\s*\\label\{([^}]+)\}", body[end:end+80])
        if lm:
            labels[lm.group(1)] = num_str

# 4. Transform LaTeX body to clean HTML while preserving MathJax math verbatim!
# First replace \section{...} and theorem environments with markers using pos_nums
out = []
i = 0
# Helper to resolve inline LaTeX outside math
def format_text_only(txt: str) -> str:
    txt = txt.replace("---", "&mdash;").replace("--", "&ndash;")
    txt = txt.replace("``", "&ldquo;").replace("''", "&rdquo;")
    txt = txt.replace(r"\'o", "&oacute;").replace(r"\'e", "&eacute;").replace(r"\'a", "&aacute;")
    txt = txt.replace(r"\%", "%").replace(r"\&", "&amp;")
    txt = txt.replace(r"\ ", " ").replace("~", "&nbsp;")
    txt = re.sub(r"\\leavevmode", "", txt)
    txt = re.sub(r"\\label\{[^}]+\}", "", txt)
    def repl_ref(m):
        k = m.group(1)
        return labels.get(k, "??")
    txt = re.sub(r"\\ref\{([^}]+)\}", repl_ref, txt)
    def repl_eqref(m):
        k = m.group(1)
        return f"({labels.get(k, '??')})"
    txt = re.sub(r"\\eqref\{([^}]+)\}", repl_eqref, txt)
    def repl_cite(m):
        opt = m.group(1)
        keys = [x.strip() for x in m.group(2).split(",")]
        nums = [str(cite_num.get(k, "?")) for k in keys]
        if opt:
            return f"[{', '.join(nums)}, {format_text_only(opt)}]"
        return f"[{', '.join(nums)}]"
    txt = re.sub(r"\\cite(?:\[([^\]]*)\])?\{([^}]+)\}", repl_cite, txt)
    for _ in range(4):
        txt = re.sub(r"\\emph\{([^{}]*)\}", r"<em>\1</em>", txt)
        txt = re.sub(r"\\textbf\{([^{}]*)\}", r"<strong>\1</strong>", txt)
        txt = re.sub(r"\\texttt\{([^{}]*)\}", r"<code>\1</code>", txt)
    txt = re.sub(r"\\paragraph\{([^{}]*)\}", r'<p class="para-head"><strong>\1</strong> ', txt)
    return txt

# Split by math delimiters so we NEVER corrupt math with HTML escaping or text regexes
# Wait: also handle structural LaTeX commands outside math!
# Better: first handle structural LaTeX tags, then protect math when running format_text_only.

# Replace sections
def repl_sec(m):
    num = pos_nums.get(m.start(), "")
    return f'\n<h2><span class="sec-num">{num}</span> {m.group(1)}</h2>\n'

body_work = body
# Replace from back to front using exact positions for sections & theorem headers!
edits = []
for tok in tokens:
    s = tok.group(0)
    num = pos_nums[tok.start()]
    if s.startswith(r"\section"):
        t = re.match(r"\\section\{([^}]+)\}", s).group(1)
        edits.append((tok.start(), tok.end(), f'\n<h2>{num}&nbsp;&nbsp;{t}</h2>\n'))
    elif s.startswith(r"\begin{equation}"):
        edits.append((tok.start(), tok.end(), f'\n<div class="eq-row"><div class="eq-main">\\begin{{equation}}'))
    else:
        kind = tok.group(3)
        kind_cap = kind.capitalize()
        opt_m = re.search(r"\[([^\]]*)\]\s*$", s)
        opt_html = f" <span class='thm-opt'>({opt_m.group(1)})</span>" if opt_m else ""
        cls = "ams-thm" if kind in ("theorem", "lemma", "corollary", "proposition") else ("ams-def" if kind == "definition" else "ams-rem")
        edits.append((tok.start(), tok.end(), f'\n<div class="{cls}"><span class="thm-head">{kind_cap} {num}{opt_html}.</span> '))

for st, en, rep in reversed(edits):
    body_work = body_work[:st] + rep + body_work[en:]

body_work = re.sub(r"\\end\{equation\}", r'\\end{equation}</div><div class="eq-num"></div></div>', body_work)
# Number equations in eq-num
eq_counter = [0]
def fill_eq_num(m):
    eq_counter[0] += 1
    return f'<div class="eq-num">({eq_counter[0]})</div></div>'
body_work = re.sub(r'<div class="eq-num"></div></div>', fill_eq_num, body_work)

for kind in ("theorem", "lemma", "definition", "remark", "corollary", "proposition"):
    body_work = body_work.replace(f"\\end{{{kind}}}", "</div>\n")

body_work = re.sub(r"\\begin\{abstract\}", '<div class="abstract"><div class="abs-title">Abstract</div>\n', body_work)
body_work = body_work.replace(r"\end{abstract}", "</div>\n")

body_work = re.sub(r"\\begin\{proof\}(?:\[([^\]]*)\])?", lambda m: f'<div class="proof"><span class="proof-head">{m.group(1) if m.group(1) else "Proof"}.</span> ', body_work)
body_work = body_work.replace(r"\end{proof}", '<span class="qed">&#9633;</span></div>\n')

body_work = body_work.replace(r"\begin{enumerate}", "<ol>")
body_work = body_work.replace(r"\end{enumerate}", "</ol>")
body_work = body_work.replace(r"\begin{itemize}", "<ul>")
body_work = body_work.replace(r"\end{itemize}", "</ul>")
body_work = body_work.replace(r"\item", "<li>")

# Handle tabular in center
def repl_tabular(m):
    tbl = m.group(1)
    tbl = re.sub(r"\\toprule|\\midrule|\\bottomrule", "", tbl)
    rows = [r.strip() for r in tbl.split(r"\\") if r.strip()]
    html_rows = []
    for idx, row in enumerate(rows):
        cells = [c.strip() for c in row.split("&")]
        tag = "th" if idx == 0 else "td"
        html_rows.append("<tr>" + "".join(f"<{tag}>{c}</{tag}>" for c in cells) + "</tr>")
    return '<table class="acad-table">' + "\n".join(html_rows) + "</table>"

body_work = re.sub(r"\\begin\{center\}\s*\\begin\{tabular\}\{[^}]+\}([\s\S]*?)\\end\{tabular\}\s*\\end\{center\}", repl_tabular, body_work)

# Remove comments
body_work = re.sub(r"(?m)^%.*$", "", body_work)

# Now protect math blocks (\[...\], $...$, \begin{equation}...\end{equation}) with placeholders FIRST
# so inline macros (\textbf{...$x$...}) and paragraph wrapping work across math!
math_pattern = re.compile(r"((?<!\\)\\\[[\s\S]*?(?<!\\)\\\]|\\begin\{equation\}[\s\S]*?\\end\{equation\}|\$(?:\\.|[^$])+\$)")
math_store = []
def stash_math(m):
    idx = len(math_store)
    p_clean = re.sub(r"\\label\{[^}]+\}", "", m.group(0))
    math_store.append(p_clean)
    return f"@@MATH_{idx}@@"

body_stashed = math_pattern.sub(stash_math, body_work)
body_fmt = format_text_only(body_stashed)

# Wrap blank-line separated text blocks into <p>...</p>
blocks = body_fmt.split("\n\n")
new_blocks = []
for blk in blocks:
    bs = blk.strip()
    if not bs:
        continue
    if bs.startswith(("<h2", "<div", "<ol", "<ul", "<table", "</div", "</ol", "</ul", "<li")):
        new_blocks.append(bs)
    else:
        new_blocks.append(f"<p>{bs}</p>")

main_html_body = "\n".join(new_blocks)
for idx, m_str in enumerate(math_store):
    main_html_body = main_html_body.replace(f"@@MATH_{idx}@@", m_str)

# Build Bibliography HTML
bib_items = []
for k in bib_order:
    f = bib_entries[k]
    n = cite_num[k]
    author = f.get("author", "")
    title = f.get("title", "")
    venue = f.get("journal", f.get("booktitle", ""))
    vol = f.get("volume", "")
    num = f.get("number", "")
    pages = f.get("pages", "")
    year = f.get("year", "")
    parts_b = [f"{author}.", f"{title}."]
    if venue:
        v_str = f"<em>{venue}</em>"
        if vol:
            v_str += f", {vol}"
            if num:
                v_str += f"({num})"
        if pages:
            v_str += f":{pages}"
        if year:
            v_str += f", {year}"
        parts_b.append(v_str + ".")
    bib_items.append(f'<li><span class="bib-num">[{n}]</span> {" ".join(parts_b)}</li>')

bib_html = f"""
<h2>References</h2>
<ul class="bib-list">
{''.join(bib_items)}
</ul>
"""

full_html = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>{short_title}</title>
<script>
window.MathJax = {{
  tex: {{
    inlineMath: [['$', '$'], ['\\\\(', '\\\\)']],
    displayMath: [['$$', '$$'], ['\\\\[', '\\\\]']],
    macros: {{
      Z: '\\\\mathbb{{Z}}',
      N: '\\\\mathbb{{N}}',
      Q: '\\\\mathbb{{Q}}',
      R: '\\\\mathbb{{R}}',
      T: '\\\\mathbb{{T}}',
      MB: '\\\\mathcal{{M}}_B',
      Rring: '\\\\mathcal{{R}}',
      IDEM: '\\\\mathrm{{IDEM}}',
      GCD: '\\\\mathrm{{GCD}}',
      TC: '\\\\mathrm{{TC}}',
      SL: '\\\\mathrm{{SL}}',
      Res: '\\\\operatorname{{Res}}',
      cont: '\\\\operatorname{{content}}',
      denom: '\\\\operatorname{{denom}}'
    }}
  }},
  startup: {{
    pageReady: () => MathJax.startup.defaultPageReady().then(() => {{
      document.body.setAttribute('data-mjx-ready', '1');
    }})
  }}
}};
</script>
<script src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js"></script>
<style>
  @page {{
    size: letter;
    margin: 0.9in 1.4in 0.9in 1.4in;
    @bottom-center {{
      content: counter(page);
      font-family: "Times New Roman", "Georgia", serif;
      font-size: 9pt;
      color: #222;
    }}
  }}
  body {{
    font-family: "Times New Roman", "Georgia", serif;
    font-size: 9.8pt;
    line-height: 1.24;
    color: #000;
    margin: 0;
    padding: 0;
    text-align: justify;
  }}
  .neurips-rule-top {{
    border: none;
    border-top: 4px solid #000;
    margin: 0 0 12px 0;
  }}
  .neurips-rule-bot {{
    border: none;
    border-top: 1px solid #000;
    margin: 10px 0 10px 0;
  }}
  h1.paper-title {{
    font-size: 15.2pt;
    line-height: 1.20;
    text-align: center;
    font-weight: 700;
    margin: 0;
  }}
  .paper-author {{
    text-align: center;
    font-size: 10pt;
    font-weight: 700;
    color: #000;
    margin: 10px 0 2px 0;
  }}
  .paper-email {{
    text-align: center;
    font-size: 9pt;
    font-family: "Consolas", "Courier New", monospace;
    color: #222;
    margin: 0 0 16px 0;
  }}
  mjx-container, mjx-container * {{
    font-weight: 400 !important;
  }}
  .abstract {{
    margin: 4px 24px 10px 24px;
    font-size: 9.2pt;
    line-height: 1.22;
  }}
  .abs-title {{
    text-align: center;
    font-weight: 700;
    font-size: 10.5pt;
    margin-bottom: 4px;
  }}
  h2 {{
    font-size: 11pt;
    font-weight: 700;
    text-align: left;
    margin: 12px 0 5px 0;
    page-break-after: avoid;
  }}
  p {{
    margin: 3.5px 0;
  }}
  .para-head {{
    margin-top: 6px;
  }}
  .ams-thm {{
    margin: 6px 0;
    font-style: italic;
  }}
  .ams-thm em {{
    font-style: normal;
  }}
  .ams-def, .ams-rem {{
    margin: 6px 0;
    font-style: normal;
  }}
  .thm-head {{
    font-weight: 700;
    font-style: normal;
  }}
  .thm-opt {{
    font-weight: 400;
    font-style: normal;
  }}
  .proof {{
    margin: 3.5px 0 7px 0;
  }}
  .proof-head {{
    font-style: italic;
    font-weight: 400;
  }}
  .qed {{
    float: right;
    font-size: 10pt;
  }}
  ol, ul {{
    margin: 2px 0 4px 20px;
    padding: 0;
  }}
  li {{
    margin: 1.5px 0;
  }}
  code {{
    font-family: "Consolas", "Courier New", monospace;
    font-size: 8.4pt;
    font-style: normal;
  }}
  .eq-row {{
    display: flex;
    align-items: center;
    margin: 4px 0;
  }}
  .eq-main {{
    flex: 1;
    text-align: center;
  }}
  .eq-num {{
    width: 44px;
    text-align: right;
    font-size: 10pt;
  }}
  table.acad-table {{
    width: 100%;
    border-collapse: collapse;
    margin: 10px 0;
    font-size: 8.6pt;
    page-break-inside: avoid;
  }}
  table.acad-table th {{
    border-top: 1.4px solid #000;
    border-bottom: 0.9px solid #000;
    padding: 5px 6px;
    text-align: left;
  }}
  table.acad-table td {{
    border-bottom: 0.4px solid #ccc;
    padding: 4px 6px;
    text-align: left;
  }}
  table.acad-table tr:last-child td {{
    border-bottom: 1.4px solid #000;
  }}
  .bib-list {{
    list-style: none;
    margin-left: 0;
    font-size: 9pt;
  }}
  .bib-list li {{
    margin: 4px 0;
    padding-left: 26px;
    text-indent: -26px;
  }}
  .bib-num {{
    display: inline-block;
    width: 24px;
    font-weight: 600;
  }}
</style>
</head>
<body>
<hr class="neurips-rule-top">
<h1 class="paper-title">{title_html}</h1>
<hr class="neurips-rule-bot">
<div class="paper-author">Quanzhi Wang</div>
<div class="paper-email">mrhwrn120504@gmail.com</div>
{main_html_body}
{bib_html}
</body>
</html>
"""

HTML_PATH.write_text(full_html, encoding="utf-8")
print(f"Wrote {HTML_PATH} ({len(full_html):,} bytes)")

# Render PDF via headless Edge with virtual-time-budget so MathJax renders completely
cmd = [
    EDGE_EXE,
    "--headless",
    "--disable-gpu",
    "--no-sandbox",
    f"--print-to-pdf={PDF_PATH}",
    "--no-pdf-header-footer",
    "--virtual-time-budget=12000",
    HTML_PATH.as_uri(),
]
res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
print("Edge exit:", res.returncode)
if res.stderr:
    print("Edge stderr:", res.stderr[:400])
assert PDF_PATH.exists() and PDF_PATH.stat().st_size > 10000, "PDF generation failed!"
print(f"Generated {PDF_PATH} ({PDF_PATH.stat().st_size:,} bytes)")
