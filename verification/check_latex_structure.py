r"""Lightweight structural checks for paper/main.tex.

This is not a TeX compiler. It catches unmatched environments, duplicate labels,
and unresolved \ref/\eqref targets before the manuscript is reviewed.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "paper" / "main.tex"
text = SOURCE.read_text(encoding="utf-8")

# Strip unescaped TeX comments line by line while preserving escaped percent signs.
clean_lines = []
for line in text.splitlines():
    cut = None
    for i, char in enumerate(line):
        if char == "%":
            slashes = 0
            j = i - 1
            while j >= 0 and line[j] == "\\":
                slashes += 1
                j -= 1
            if slashes % 2 == 0:
                cut = i
                break
    clean_lines.append(line if cut is None else line[:cut])
clean = "\n".join(clean_lines)

stack = []
theorem_like = []
theorem_like_envs = {"theorem", "lemma", "definition", "conjecture", "proposition", "corollary"}
for match in re.finditer(r"\\(begin|end)\{([^}]+)\}", clean):
    action, env = match.groups()
    line = clean.count("\n", 0, match.start()) + 1
    if action == "begin":
        if env in theorem_like_envs and theorem_like:
            parent, parent_line = theorem_like[-1]
            raise SystemExit(
                f"Nested theorem-like environment {env} at line {line} "
                f"inside {parent} from line {parent_line}"
            )
        stack.append((env, line))
        if env in theorem_like_envs:
            theorem_like.append((env, line))
        continue
    if not stack:
        raise SystemExit(f"Unmatched \\end{{{env}}} at line {line}")
    opened, opened_line = stack.pop()
    if opened != env:
        raise SystemExit(
            f"Environment mismatch at line {line}: "
            f"\\end{{{env}}} closes \\begin{{{opened}}} from line {opened_line}"
        )
    if env in theorem_like_envs:
        if not theorem_like or theorem_like[-1] != (env, opened_line):
            raise SystemExit(f"Theorem-like environment stack mismatch at line {line}")
        theorem_like.pop()
if stack:
    env, line = stack[-1]
    raise SystemExit(f"Unclosed \\begin{{{env}}} at line {line}")

labels = re.findall(r"\\label\{([^}]+)\}", clean)
duplicates = sorted({label for label in labels if labels.count(label) > 1})
if duplicates:
    raise SystemExit(f"Duplicate labels: {', '.join(duplicates)}")

label_set = set(labels)
refs = re.findall(r"\\(?:ref|eqref)\{([^}]+)\}", clean)
unresolved = sorted(set(refs) - label_set)
if unresolved:
    raise SystemExit(f"Unresolved references: {', '.join(unresolved)}")

# Check balanced inline `$` delimiters in every paragraph of the document body
doc_body = clean.split(r"\begin{document}", 1)[-1]
off = clean[: clean.find(r"\begin{document}")].count("\n") + 1
for para in doc_body.split("\n\n"):
    dollars = len(re.findall(r"(?<!\\)\$", para))
    if dollars % 2 != 0:
        raise SystemExit(f"Unmatched '$' ({dollars} occurrences) near line {off}: {para[:80]!r}")
    off += para.count("\n") + 2

print(
    f"PASS: {len(labels)} unique labels; all "
    f"{len(refs)} ref/eqref targets resolve; all TeX environments and '$' math delimiters are balanced."
)
