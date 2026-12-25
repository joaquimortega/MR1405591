#!/usr/bin/env python3
"""Synchronise the formal statements quoted in the blueprint docs with the Lean sources.

For each `blueprint/Mxx_*.md` the "formal statements" section (the section whose heading starts with
`## 2.`) contains ```lean blocks quoting declarations.  Every quoted declaration (a block line starting
a `theorem`/`lemma`/`def`/`abbrev`/`structure`/`instance`/`inductive`/`class`) is looked up by name in the
Lean files of that module (table FILES; fallback: the whole library) and compared with the current source:

* theorems/lemmas: the statement, i.e. the text from the keyword up to (excluding) the first top-level `:=`;
* definitions, structures, instances: the whole declaration including its body.

Docstrings are omitted; modifiers/attributes (`noncomputable`, `private`, `@[simp]`) are kept.
Other lines of a block (`namespace`, comments, ...) are left untouched.

Usage (from the repository root):
  python3 scripts/sync_blueprint_statements.py           # rewrite the quoted blocks
  python3 scripts/sync_blueprint_statements.py --check   # exit 1 if a quoted block is stale or a name is missing
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "CharpentierOrtegaCerda"
DOCS = ROOT / "blueprint"

# module -> Lean files (relative to CharpentierOrtegaCerda/); a trailing `/` means the whole directory.
FILES = {
    "M00": ["Defs.lean", "Basic.lean"],
    "M01": ["Osgood.lean", "Osgood/"],
    "M02": ["Polydisc.lean", "Polydisc/"],
    "M03": ["OneVar.lean", "OneVar/"],
    "M04": ["Laurent.lean", "Laurent/"],
    "M05": ["Lemma1.lean"],
    "M06": ["Lemma2.lean", "Lemma2/"],
    "M07": ["Lemma3.lean", "Lemma3/"],
    "M08": ["Lemma4.lean"],
    "M09": ["Theorem1Prime.lean"],
    "M10": ["Theorem1.lean"],
    "M11": ["SectionIII.lean"],
    "M12": ["Examples.lean", "Examples/"],
    "M13": ["Proposition2.lean", "Rudin/"],
    "M14": ["Cousin/"],
    "M15": ["Theorem3.lean", "VanishingOrder.lean", "Factorization/"],
}

KW = r"(?:theorem|lemma|def|abbrev|structure|instance|inductive|class)"
MODS = r"(?:(?:public|private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
DECL_RE = re.compile(r"^(@\[[^\]]*\]\s*)?" + MODS + r"(" + KW + r")\s+([^\s:({\[⟨]+)")
BRACKETS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}


def module_files(mod):
    out = []
    for spec in FILES[mod]:
        if spec.endswith("/"):
            out += sorted((LEAN / spec).rglob("*.lean"))
        else:
            out.append(LEAN / spec)
    return out


def find_assign(text):
    """Index of the first `:=` at bracket depth 0, or None."""
    depth = 0
    i = 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return i
        i += 1
    return None


def parse_file(path):
    """Return list of (fullname, shortname, kind, text) for the declarations of one Lean file."""
    lines = path.read_text().split("\n")
    ns = []
    out = []
    n = len(lines)
    starts = []
    for i, ln in enumerate(lines):
        m = re.match(r"^namespace\s+(\S+)", ln)
        if m:
            ns.append(m.group(1))
            continue
        m = re.match(r"^end\s+(\S+)", ln)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
            continue
        m = DECL_RE.match(ln)
        if m:
            kind, name = m.group(2), m.group(3)
            s = i
            if i > 0 and re.match(r"^@\[.*\]\s*$", lines[i - 1]):
                s = i - 1
            starts.append((s, i, kind, name, ".".join(ns)))
    for s, i, kind, name, nsp in starts:
        # end of the declaration region: next col-0 non-blank line after i
        j = i + 1
        while j < n and (lines[j] == "" or lines[j][0] in " \t"):
            j += 1
        region = "\n".join(lines[s:j]).rstrip()
        if kind in ("theorem", "lemma"):
            k = find_assign(region)
            text = region[:k].rstrip() if k is not None else region
        else:
            text = region
        full = (nsp + "." if nsp else "") + name
        out.append((full, name, kind, text))
    return out


_cache = {}


def decls(path):
    if path not in _cache:
        _cache[path] = parse_file(path)
    return _cache[path]


def lookup(name, mod, ns):
    """Find the current text of declaration `name` as quoted in the doc.

    Order: exact full name `COC.<ns>.<name>` in the module's files (`ns` = `namespace` lines open in the doc
    block); a unique suffix match `*.<name>` in the module's files (doc blocks usually omit the `namespace`
    lines); finally the exact name `COC.<name>` anywhere in the library (a dependency quoted from another
    module).  Short-name matches in other modules are not accepted for names of the module itself.
    """
    mds = [d for f in module_files(mod) for d in decls(f)]
    for k in range(len(ns), -1, -1):
        c = ".".join(["COC"] + ns[:k] + [name])
        r = [(full, text) for full, short, kind, text in mds if full == c]
        if r:
            return r
    r = [(full, text) for full, short, kind, text in mds if full.endswith("." + name)]
    if len(r) == 1:
        return r
    ads = [d for f in sorted(LEAN.rglob("*.lean")) for d in decls(f)]
    return [(full, text) for full, short, kind, text in ads if full in ("COC." + name, name)]


SECTION_RE = re.compile(r"^## (2[. ]|4\. Basic API)")


def sections(lines):
    """(start, end) line indices of the statement sections: `## 2. ...` (all docs) and, in M00, `## 4. Basic API`."""
    res = []
    s = None
    for i, ln in enumerate(lines):
        if ln.startswith("## "):
            if s is not None:
                res.append((s, i))
                s = None
            if SECTION_RE.match(ln):
                s = i
    if s is not None:
        res.append((s, len(lines)))
    return res


def process(doc, rewrite):
    mod = doc.name[:3]
    lines = doc.read_text().split("\n")
    problems = []
    changed = False
    out = []
    pos = 0
    for s, e in sections(lines):
        out += lines[pos:s]
        pos = e
        ns = []
        i = s
        sec_out, ch = process_section(doc, mod, lines, s, e, ns, problems)
        out += sec_out
        changed = changed or ch
    out += lines[pos:]
    if rewrite and changed:
        doc.write_text("\n".join(out))
    return problems, changed


def process_section(doc, mod, lines, s, e, ns, problems):
    out = []
    i = s
    changed = False
    while i < e:
        ln = lines[i]
        out.append(ln)
        i += 1
        if ln.startswith("```lean"):
            blk = []
            while i < e and not lines[i].startswith("```"):
                blk.append(lines[i])
                i += 1
            newblk = []
            k = 0
            while k < len(blk):
                m = DECL_RE.match(blk[k])
                if not m:
                    nm = re.match(r"^namespace\s+(\S+)", blk[k])
                    if nm:
                        ns.append(nm.group(1))
                    nm = re.match(r"^end\s+(\S+)", blk[k])
                    if nm and ns and ns[-1] == nm.group(1):
                        ns.pop()
                    newblk.append(blk[k])
                    k += 1
                    continue
                # statement chunk: until the next column-0 line after blank/indented lines
                j = k + 1
                while j < len(blk) and (blk[j] == "" or blk[j][0] in " \t"):
                    j += 1
                end = j
                chunk = blk[k:end]
                tb = 0
                while chunk and chunk[-1] == "":
                    chunk.pop()
                    tb += 1
                # drop stale status comments right before / after the declaration
                while newblk and re.match(r"^-- (✓ proved|sorry)", newblk[-1]):
                    newblk.pop()
                while end < len(blk) and re.match(r"^-- (✓ proved|sorry)", blk[end]):
                    end += 1
                name = m.group(3)
                res = lookup(name, mod, ns)
                if not res:
                    problems.append(f"{doc.name}: MISSING declaration `{name}`")
                    newblk += blk[k:end]
                    k = end
                    continue
                new = res[0][1].split("\n")
                # the Lean text carries its own `@[attr]` line: do not duplicate one kept from the doc
                while newblk and re.match(r"^@\[.*\]\s*$", newblk[-1]) and newblk[-1] == new[0]:
                    newblk.pop()
                    chunk = [new[0]] + chunk
                if new != chunk:
                    problems.append(f"{doc.name}: STALE `{name}`")
                    changed = True
                newblk += new + [""] * tb
                k = end
            if newblk != blk:
                changed = True
            out += newblk
    return out, changed


def main():
    check = "--check" in sys.argv
    bad = False
    for doc in sorted(DOCS.glob("M[0-9][0-9]_*.md")):
        problems, changed = process(doc, rewrite=not check)
        for p in problems:
            print(p)
            if "MISSING" in p or (check and "STALE" in p) or "ambiguous" in p:
                bad = True
    if check:
        print("FAIL" if bad else "OK: all quoted statements match the Lean sources")
        sys.exit(1 if bad else 0)
    else:
        print("rewrite done" + (" (with issues above)" if bad else ""))


if __name__ == "__main__":
    main()
