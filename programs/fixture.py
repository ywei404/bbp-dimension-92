"""Extract the tables and displayed formulae used by the verification scripts."""
import re
from pathlib import Path

def get_excerpt():
    source = Path("BBP_Dimension_92.tex").read_text(encoding="utf-8")
    source = source.split("% TOC-END",1)[1]
    marker = r"\clearpage\appendix"
    body, tables = source.split(marker,1)
    parts = [r"% Verification excerpts from version 13. Not a standalone LaTeX document."]
    rx = re.compile(r"^\\(?:section|subsection)\{[^\n]*(?:\n\\label\{[^}]+\})?|^\\paragraph\{A seventh-root coda\.\}\\phantomsection\\label\{late:coda\}|\\begin\{(equation\*?|align\*?|center|tabular\*?)\}.*?\\end\{\1\}|\\\[.*?\\\]",re.M|re.S)
    for m in rx.finditer(body):
        part = m[0]
        if 'Snapshot & Identifier' in part:
            continue
        parts.append(part)
    parts.append(marker+tables)
    result = "\n\n".join(parts)
    assert 'Public\\_v13' not in result and '@auckland' not in result and 'Identifier' not in result
    return result

if __name__ == "__main__":
    with open("verification_input.tex","w",encoding="utf8",newline="\n") as f:
        f.write(get_excerpt())
