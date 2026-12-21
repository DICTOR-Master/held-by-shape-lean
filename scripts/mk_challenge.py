#!/usr/bin/env python3
"""Write Challenge.lean and Solution.lean from the Lean library (DictoHeptahedra/, Rec066/).

Every definition and every theorem statement is copied character for character from the library file named in the
comment before its group, except that the exact data (c_p…, cs_p…, faces_p…) are written on one line each with the
spaces inside their values removed, to fit Palomar's caps of 1,000 lines and 100 KiB; the namespaces DictoHeptahedraProof and Rec066 become HeldByShape (Rec066.Admiral,
Rec066.Dyskin and Rec066.Cubes become HeldByShape.Admiral, HeldByShape.Dyskin and HeldByShape.Cubes). Challenge.lean
proves nothing (each proof is `sorry`); Solution.lean is the same text with each proof taken from the library.
Run from the repository root: python3 scripts/mk_challenge.py
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STOPS = ("/--", "/-!", "lemma ", "theorem ", "def ", "noncomputable ", "abbrev ", "instance ", "set_option ",
         "end ", "namespace ", "open ", "section", "@[")


def block(fname, name):
    """The docstring (`/-- … -/` only) and text of the declaration `name` in fname: up to the next blank line or
    declaration."""
    lines = (ROOT / fname).read_text(encoding="utf-8").split("\n")
    pat = re.compile(r"^(noncomputable )?(def|abbrev|theorem|lemma) " + re.escape(name) + r"[ :{(]")
    for i, line in enumerate(lines):
        if pat.match(line):
            start = i
            if lines[i - 1].rstrip().endswith("-/"):
                j = i - 1
                while not lines[j].startswith("/-"):
                    j -= 1
                if lines[j].startswith("/--"):
                    start = j
            end = i + 1
            while end < len(lines) and lines[end].strip() != "" and not lines[end].startswith(STOPS):
                end += 1
            return lines[start:end]
    raise SystemExit(f"{name} not found in {fname}")


def compact(lines):
    """A data definition on one line: the right-hand side of `:=` with every space and line break removed (the value is
    a literal of integer pairs, so only whitespace changes; Palomar caps the Challenge at 1,000 lines and 100 KiB)."""
    text = "\n".join(lines)
    i = text.index(" :=")
    doc_and_head, rhs = text[:i + 3], text[i + 3:]
    return [doc_and_head + " " + re.sub(r"\s+", "", rhs)]


def statement(fname, name):
    """Docstring and statement of theorem `name` (up to `:=`), without its proof."""
    text = "\n".join(block(fname, name))
    head, sep, _ = text.partition(" :=")
    if not sep:
        raise SystemExit(f"no := in {name}")
    return head


def pieces(fname, thm):
    """The piece numbers in the list of the aggregate theorem `thm`, in order."""
    return re.findall(r"\(c_p(\d+), cs_p\1\)", statement(fname, thm))


ADM, DYS, CUB, LOCK, ZPHI = "Rec066/Admiral.lean", "Rec066/Dyskin.lean", "Rec066/Cubes.lean", "Rec066/Lock.lean", \
    "DictoHeptahedra/ZPhi.lean"

# (library file, Challenge namespace, library namespace, aggregate theorems, pieces with an all-faces exit theorem)
LAYERS = [
    (ADM, "HeldByShape.Admiral", "Rec066.Admiral",
     ["admiral_caps_locked", "icosahedra_locked", "face_pyramids_locked", "face_pyramids_free"], ["face_pyramids_free"]),
    (DYS, "HeldByShape.Dyskin", "Rec066.Dyskin", ["dyskin_tetrahedra_locked"], []),
    (CUB, "HeldByShape.Cubes", "Rec066.Cubes", ["cubes_free"], ["cubes_free"]),
]

HEADER = '''/-!
# Held by Shape Alone, Proposition 2: the Admiral layer locks, checked by exact Farkas certificates

**Informal statement.** A piece of a layer, with reference point `c`, touches neighbours that are held fixed. Each
contact corner is a pair `(n, q)`: the outward normal `n` of the piece's face and one corner `q` of the contact polygon
(the exact overlap of the two touching faces). A first-order motion of the piece, velocity `v` and turning rate `ω`, is
admissible (`Admissible`) when `(v + ω × (q − c)) · n ≤ 0` at every contact corner. The piece is locked (`Locked`) when
only `v = ω = 0` is admissible, slide-locked (`SlideLocked`) when only `v = 0` is admissible with `ω = 0`, free (`Free`)
when some nonzero motion is admissible, slide-free (`SlideFree`) when some nonzero slide is. All coordinates are exact in
`ℤ[φ]` (`(a, b)` is `a + bφ`, `ev`, `evV`).

1. `Admiral.admiral_caps_locked`: the 21 interior Admiral Caps of the Admiral layer of #47 are locked.
2. `Admiral.icosahedra_locked`: its 3 icosahedra are locked.
3. `Admiral.face_pyramids_locked`: 18 of its face pyramids are locked.
4. `Admiral.face_pyramids_free`: the other 4 tested face pyramids are slide-free; `p012_slideFree_allFaces`,
   `p042_…`, `p050_…`, `p057_…`: each has a nonzero slide that presses into none of its faces except its base.
5. Calibration: `Dyskin.dyskin_tetrahedra_locked` (21 interior blocks of the tetrahedron layer of Dyskin et al.
   locked) and `Cubes.cubes_free` (12 upright cubes slide-free; with the all-faces exit theorems).
6. `slideLocked_of_locked`, `free_of_slideFree`: locked pieces are slide-locked and slide-free pieces are free, so
   slides alone and slides with twists give the same counts.

The Admiral data are 80 times the exact frame of the study, the cubes 2 times, the Dyskin layer 1 time.

**Sources.** DICTO, *Held by Shape Alone: the Octet's Mixed Layer and the Admiral Layer* (paper #101), Zenodo,
version 1, doi:10.5281/zenodo.24030329: Proposition 2 and its calibration. Topological interlocking and the
tetrahedron layer are those of Dyskin, Estrin, Kanel-Belov and Pasternak (2001, 2003); the Admiral Caps and the
Admiral layer are DICTO's (#47). The locking proofs are Farkas certificates. Every definition and statement is copied
character for character from the Lean library by `scripts/mk_challenge.py` (the exact data on one line each, spaces
removed); the comment before each group names its file. The Lean code was written with Claude (Anthropic).
-/'''


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out += ["public import Rec066.Admiral", "public import Rec066.Dyskin", "public import Rec066.Cubes"]
    out += ["", "@[expose] public section", "", HEADER, "", "namespace HeldByShape", ""]
    out += ["-- from ZPhi.lean", ""]
    for n in ["ZP", "ZV", "gold", "ev", "evV"]:
        out += block(ZPHI, n) + [""]
    out += ["-- from Lock.lean", "section", "open Matrix", ""]
    for n in ["Contact", "Admissible", "Locked", "SlideLocked", "Free", "SlideFree"]:
        out += block(LOCK, n) + [""]
    for n, args in [("slideLocked_of_locked", " h"), ("free_of_slideFree", " h")]:
        out.append(statement(LOCK, n) + " := by")
        out.append(f"  exact Rec066.{n}{args}" if solution else "  sorry")
        out.append("")
    out += ["end", "", "end HeldByShape", ""]
    for fname, ns, libns, thms, exits in LAYERS:
        out += [f"-- from {fname.split('/')[-1]}", f"namespace {ns}", "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
        seen, exitp = [], []
        for t in thms:
            for p in pieces(fname, t):
                if p not in seen:
                    seen.append(p)
        for t in exits:
            exitp += pieces(fname, t)
        for p in sorted(seen, key=int):
            out += compact(block(fname, f"c_p{p}")) + compact(block(fname, f"cs_p{p}"))
            if p in exitp:
                out += compact(block(fname, f"faces_p{p}"))
            out.append("")
        for t in thms:
            out.append(statement(fname, t) + " := by")
            out.append(f"  exact {libns}.{t}" if solution else "  sorry")
            out.append("")
        for p in sorted(exitp, key=int):
            t = f"p{p}_slideFree_allFaces"
            out.append(statement(fname, t) + " := by")
            out.append(f"  exact {libns}.{t}" if solution else "  sorry")
            out.append("")
        out += [f"end {ns}", ""]
    return "\n".join(out)


(ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
(ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
print("wrote Challenge.lean and Solution.lean")
