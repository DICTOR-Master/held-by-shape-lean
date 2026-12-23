#!/usr/bin/env python3
"""Write Challenge.lean and Solution.lean from the Lean library (DictoHeptahedra/, Rec066/).

Every definition and every theorem statement is copied character for character from the library file named in the
comment before its group, except that the exact data (c_p…, cs_p…, faces_p…) are written on one line each with the
spaces inside their values removed (also the layer pieces oc, tu, td and the bases base_p…), to fit Palomar's caps of 1,000 lines and 100 KiB; the namespaces DictoHeptahedraProof and Rec066 become HeldByShape (Rec066.Admiral,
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
    pat = re.compile(r"^(noncomputable )?(def|abbrev|theorem|lemma|structure) " + re.escape(name) + r"[ :{(]|^structure " + re.escape(name) + r"$|^structure " + re.escape(name) + r" where")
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
    tail = []
    while lines and lines[-1].lstrip().startswith("--"):
        tail.insert(0, lines[-1].strip())
        lines = lines[:-1]
    text = "\n".join(lines)
    i = text.index(" :=")
    doc_and_head, rhs = text[:i + 3], text[i + 3:]
    return [doc_and_head + " " + re.sub(r"\s+", "", rhs)] + tail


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
OCT = "Rec066/Octet.lean"

# (library file, Challenge namespace, library namespace, aggregate theorems, pieces with an all-faces exit theorem,
#  the theorem that they leave along the normal of their base)
LAYERS = [
    (ADM, "HeldByShape.Admiral", "Rec066.Admiral",
     ["admiral_caps_locked", "icosahedra_locked", "face_pyramids_locked", "face_pyramids_free"], ["face_pyramids_free"],
     "face_pyramids_exit"),
    (DYS, "HeldByShape.Dyskin", "Rec066.Dyskin", ["dyskin_tetrahedra_locked"], [], None),
    (CUB, "HeldByShape.Cubes", "Rec066.Cubes", ["cubes_free"], ["cubes_free"], "cubes_exit"),
]

HEADER = '''/-!
# Held by Shape Alone, Propositions 1 and 2: the octet's mixed (111) layer and the Admiral layer

**Informal statement.** A piece with centre `c` touches fixed neighbours; each contact corner `(n, q)` is the outward
normal `n` of its face and a corner `q` of the contact polygon. A motion `(v, ω)` is admissible when
`(v + ω × (q − c)) · n ≤ 0` at every contact corner; `Locked`: only zero is admissible; `SlideFree`: a nonzero slide is;
`LiftsOut`: the slide along the outward normal of a face `b` of the piece is admissible. Coordinates are exact in `ℤ[φ]`.

1. Proposition 1 (`Octet`: translates of an octahedron and two tetrahedra in one (111) layer, every side face a whole
   face of a neighbour): `octet_octahedra_locked`, `octet_tetrahedra_lift` (out through the surface face, `u · m < 0`).
2. Proposition 2 (Admiral layer of #47): `admiral_caps_locked` (21), `icosahedra_locked` (3), `face_pyramids_locked`
   (18), `face_pyramids_free` (4) and `face_pyramids_exit` (along the outward normal of the base, `u · m < 0`).
3. Calibration: `dyskin_tetrahedra_locked` (21 blocks of Dyskin et al.), `cubes_free` and `cubes_exit` (12 cubes).
4. Slides alone and with twists give the same counts; scaling by `k, m > 0` keeps `Locked`, `SlideLocked`, `Free`,
   `SlideFree` (`locked_scale`, …; the slide statements need only `m > 0`).

Data: Admiral 80 times the study's frame, cubes and octet 2 times, Dyskin 1 time.

**Sources.** DICTO, *Held by Shape Alone* (paper #101), Zenodo, version 1, doi:10.5281/zenodo.24030329. Interlocking
and the tetrahedron layer: Dyskin, Estrin, Kanel-Belov and Pasternak (2001, 2003); Admiral Caps and layer: DICTO (#47).
Definitions and statements copied from the library by `scripts/mk_challenge.py` (data on one line, spaces removed).
The Lean code was written with Claude (Anthropic).
-/'''


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out += ["public import Rec066.Octet", "public import Rec066.Admiral", "public import Rec066.Dyskin",
                "public import Rec066.Cubes"]
    out += ["", "@[expose] public section", "", HEADER, "", "namespace HeldByShape", ""]
    out += ["-- from ZPhi.lean", ""]
    for n in ["ZP", "ZV", "zpAdd", "zpNeg", "zpMul", "zvAdd", "zvNeg", "zvSmul", "gold", "ev", "evV"]:
        out += block(ZPHI, n) + [""]
    out += ["-- from Lock.lean", "section", "open Matrix", ""]

    def thm(fname, n, args, libns):
        return [statement(fname, n) + " := by", f"  exact {libns}.{n}{args}" if solution else "  sorry", ""]

    for n in ["Contact", "Admissible", "Locked", "SlideLocked", "Free", "SlideFree"]:
        out += block(LOCK, n) + [""]
    out += thm(LOCK, "slideLocked_of_locked", " h", "Rec066") + thm(LOCK, "free_of_slideFree", " h", "Rec066")
    out += block(LOCK, "scaleData") + [""]
    for n, args in [("locked_scale", " hk hm c cs"), ("slideLocked_scale", " hm c cs"), ("free_scale", " hk hm c cs"),
                    ("slideFree_scale", " hm c cs")]:
        out += thm(LOCK, n, args, "Rec066")
    for n in ["Face", "contacts", "IsFace", "LiftsOut", "shiftF"]:
        out += block(LOCK, n) + [""]
    out += thm(LOCK, "slideFree_of_liftsOut", " h", "Rec066")
    out += ["end", "", "end HeldByShape", ""]
    out += ["-- from Octet.lean", "namespace HeldByShape.Octet", "", "open Matrix", "",
            "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
    for n in ["Piece", "Piece.c", "Piece.side", "Piece.surf", "Piece.corners", "Piece.shift", "lv", "s111"]:
        out += block(OCT, n) + [""]
    for n in ["oc", "tu", "td"]:
        out += compact(block(OCT, n)) + [""]
    out += block(OCT, "cell") + [""]
    for n in ["octet_faces", "octet_layer", "octet_shared", "octet_octahedra_locked", "octet_tetrahedra_lift"]:
        out += thm(OCT, n, "", "Rec066.Octet")
    out += ["end HeldByShape.Octet", ""]
    for fname, ns, libns, thms, exits, exitthm in LAYERS:
        out += [f"-- from {fname.split('/')[-1]}", f"namespace {ns}", "", "open Matrix", "",
                "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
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
                if fname == ADM:
                    out += compact(block(fname, f"base_p{p}"))
            out.append("")
        for t in thms:
            out += thm(fname, t, "", libns)
        for p in sorted(exitp, key=int):
            out += thm(fname, f"p{p}_slideFree_allFaces", "", libns)
        if exitthm:
            if fname == CUB:
                out += block(fname, "bottom") + [""]
            out += thm(fname, exitthm, "", libns)
        out += [f"end {ns}", ""]
    return "\n".join(out)


(ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
(ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
print("wrote Challenge.lean and Solution.lean")
