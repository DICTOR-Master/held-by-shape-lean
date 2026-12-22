module

public import Rec066.Lock

@[expose] public section

/-! Proposition 1 of *Held by Shape Alone* (paper #101): one (111) layer of the octet.

Coordinates are 2 times the octet whose octahedron has the corners `±eᵢ`: the octahedron `oc` has the corners `±2eᵢ`
and centre `0`, the layer is the slab `-2 ≤ x + y + z ≤ 2`, its surfaces the planes `x + y + z = ±2`. The layer is the
octahedron `oc`, the tetrahedron `tu` (a face on the upper plane, the opposite corner on the lower) and the tetrahedron
`td` (the image of `tu` under `x ↦ -x`), with all their translates by `lv a b` (`a, b` integers). Each piece has its
side faces (`side`) and its faces on the layer's surface (`surf`); every side face is a whole face of a neighbouring
piece of the layer (`octet_shared`), so the contact polygons are the whole side faces. -/

namespace Rec066.Octet

open DictoHeptahedraProof Rec066

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A piece of the layer: its centre `c`, its side faces `side` and its faces on the layer's surface `surf`. -/
abbrev Piece := ZV × List Face × List Face

/-- The centre of a piece. -/
def Piece.c (P : Piece) : ZV := P.1

/-- The side faces of a piece. -/
def Piece.side (P : Piece) : List Face := P.2.1

/-- The faces of a piece on the layer's surface. -/
def Piece.surf (P : Piece) : List Face := P.2.2

/-- The corners of a piece (with repetitions): the corners of its faces. -/
def Piece.corners (P : Piece) : List ZV := (P.side ++ P.surf).flatMap Prod.snd

/-- The piece translated by `t`. -/
def Piece.shift (t : ZV) (P : Piece) : Piece := ⟨zvAdd P.c t, P.side.map (shiftF t), P.surf.map (shiftF t)⟩

/-- The translations of the layer: `a (2, -2, 0) + b (0, 2, -2)`. -/
def lv (a b : ℤ) : ZV := ((2 * a, 0), (2 * b - 2 * a, 0), (-2 * b, 0))

/-- The normal `(1, 1, 1)` of the layer's planes. -/
def s111 : ZV := ((1, 0), (1, 0), (1, 0))

/-- The octahedron: six side faces, and its faces on the planes `x + y + z = 2` and `x + y + z = -2`. -/
def oc : Piece := ⟨((0, 0), (0, 0), (0, 0)),
  [(((1, 0), (1, 0), (-1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))]),
    (((1, 0), (-1, 0), (1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))]),
    (((1, 0), (-1, 0), (-1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))]),
    (((-1, 0), (1, 0), (1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))]),
    (((-1, 0), (1, 0), (-1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))]),
    (((-1, 0), (-1, 0), (1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))])],
  [(((1, 0), (1, 0), (1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))]),
    (((-1, 0), (-1, 0), (-1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))])]⟩

/-- The tetrahedron with a face on the upper plane and the opposite corner on the lower. -/
def tu : Piece := ⟨((1, 0), (1, 0), (-1, 0)),
  [(((-1, 0), (-1, 0), (1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))]),
    (((1, 0), (-1, 0), (-1, 0)), [((2, 0), (0, 0), (0, 0)), ((2, 0), (2, 0), (-2, 0)), ((0, 0), (0, 0), (-2, 0))]),
    (((-1, 0), (1, 0), (-1, 0)), [((0, 0), (2, 0), (0, 0)), ((2, 0), (2, 0), (-2, 0)), ((0, 0), (0, 0), (-2, 0))])],
  [(((1, 0), (1, 0), (1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((2, 0), (2, 0), (-2, 0))])]⟩

/-- The tetrahedron with a face on the lower plane and the opposite corner on the upper. -/
def td : Piece := ⟨((-1, 0), (-1, 0), (1, 0)),
  [(((1, 0), (1, 0), (-1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))]),
    (((-1, 0), (1, 0), (1, 0)), [((-2, 0), (0, 0), (0, 0)), ((-2, 0), (-2, 0), (2, 0)), ((0, 0), (0, 0), (2, 0))]),
    (((1, 0), (-1, 0), (1, 0)), [((0, 0), (-2, 0), (0, 0)), ((-2, 0), (-2, 0), (2, 0)), ((0, 0), (0, 0), (2, 0))])],
  [(((-1, 0), (-1, 0), (-1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((-2, 0), (-2, 0), (2, 0))])]⟩

/-- The three pieces whose translates by `lv a b` make the layer. -/
def cell : List Piece := [oc, tu, td]

/-- Every listed face of every piece is a face of the piece, with outward normal. -/
theorem octet_faces : ∀ P ∈ cell, ∀ f ∈ P.side ++ P.surf, IsFace P.c P.corners f := by
  have h : cell.all (fun P => (P.side ++ P.surf).all (chkFace P.c P.corners)) = true := by decide +kernel
  simp only [List.all_eq_true] at h
  exact fun P hP f hf => isFace_of_chk (h P hP f hf)

/-- A single (111) layer: every corner of every piece lies between the planes `x + y + z = ±2`, every surface face lies
on one of them, and the translations keep the planes. -/
theorem octet_layer : (∀ P ∈ cell, (∀ q ∈ P.corners, -2 ≤ evV s111 ⬝ᵥ evV q ∧ evV s111 ⬝ᵥ evV q ≤ 2) ∧
    ∀ f ∈ P.surf, (∀ q ∈ f.2, evV s111 ⬝ᵥ evV q = 2) ∨ (∀ q ∈ f.2, evV s111 ⬝ᵥ evV q = -2)) ∧
    ∀ a b : ℤ, evV s111 ⬝ᵥ evV (lv a b) = 0 := by
  refine ⟨?_, fun a b => ?_⟩
  · have h : cell.all (fun P => P.corners.all (fun q => zpNonneg (zpSub (zvDot s111 q) (-2, 0)) &&
        zpNonneg (zpSub (2, 0) (zvDot s111 q))) && P.surf.all (fun f => f.2.all (fun q => decide (zvDot s111 q = (2, 0))) ||
        f.2.all (fun q => decide (zvDot s111 q = (-2, 0))))) = true := by decide +kernel
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro P hP
    obtain ⟨h1, h2⟩ := h P hP
    refine ⟨fun q hq => ?_, fun f hf => ?_⟩
    · obtain ⟨l, u⟩ := h1 q hq
      have l' := ev_nonneg l
      have u' := ev_nonneg u
      simp only [ev_sub] at l' u'
      rw [dot_ev]
      simp only [ev] at l' u' ⊢
      push_cast at l' u' ⊢
      constructor <;> linarith
    · rcases h2 f hf with h | h
      · exact Or.inl fun q hq => by rw [dot_ev, h q hq]; simp [ev]
      · exact Or.inr fun q hq => by rw [dot_ev, h q hq]; simp [ev]
  · simp only [lv, s111, evV, ev, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring

/-- Every side face of every piece is a whole face of a neighbouring piece of the layer (a translate of a piece of the
cell), with the opposite normal and the same corners. -/
theorem octet_shared : ∀ P ∈ cell, ∀ f ∈ P.side, ∃ a ∈ [-1, 0, 1], ∃ b ∈ [-1, 0, 1], ∃ Q ∈ cell,
    ∃ g ∈ (Q.shift (lv a b)).side, g.1 = zvNeg f.1 ∧ (∀ q ∈ g.2, q ∈ f.2) ∧ ∀ q ∈ f.2, q ∈ g.2 := by
  have h : cell.all (fun P => P.side.all (fun f => [-1, 0, 1].any (fun a => [-1, 0, 1].any (fun b => cell.any (fun Q =>
      (Q.shift (lv a b)).side.any (fun g => decide (g.1 = zvNeg f.1) && g.2.all (fun q => f.2.contains q) &&
        f.2.all (fun q => g.2.contains q))))))) = true := by decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    and_assoc] using h

/-- The locking certificate of the octahedron: twelve exact combinations of its contact rows. -/
def cert_oc : List (ℕ × List (ZP × Contact)) :=
  [(2, [((1, 0), (((1, 0), (1, 0), (-1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((1, 0), (-1, 0), (1, 0)), ((2, 0), (0, 0), (0, 0))))]),
   (2, [((1, 0), (((1, 0), (1, 0), (-1, 0)), ((0, 0), (2, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (1, 0)), ((0, 0), (2, 0), (0, 0))))]),
   (2, [((1, 0), (((1, 0), (-1, 0), (1, 0)), ((0, 0), (0, 0), (2, 0)))), ((1, 0), (((-1, 0), (1, 0), (1, 0)), ((0, 0), (0, 0), (2, 0))))]),
   (4, [((1, 0), (((1, 0), (1, 0), (-1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((1, 0), (-1, 0), (1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (-1, 0)), ((0, 0), (0, 0), (-2, 0)))), ((1, 0), (((-1, 0), (-1, 0), (1, 0)), ((0, 0), (0, 0), (2, 0))))]),
   (8, [((1, 0), (((1, 0), (1, 0), (-1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((1, 0), (-1, 0), (-1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (1, 0)), ((-2, 0), (0, 0), (0, 0)))), ((1, 0), (((-1, 0), (-1, 0), (1, 0)), ((-2, 0), (0, 0), (0, 0))))]),
   (8, [((1, 0), (((1, 0), (-1, 0), (1, 0)), ((0, 0), (-2, 0), (0, 0)))), ((1, 0), (((1, 0), (-1, 0), (-1, 0)), ((0, 0), (-2, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (1, 0)), ((0, 0), (2, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (-1, 0)), ((0, 0), (2, 0), (0, 0))))]),
   (2, [((1, 0), (((-1, 0), (1, 0), (-1, 0)), ((-2, 0), (0, 0), (0, 0)))), ((1, 0), (((-1, 0), (-1, 0), (1, 0)), ((-2, 0), (0, 0), (0, 0))))]),
   (2, [((1, 0), (((1, 0), (-1, 0), (-1, 0)), ((0, 0), (-2, 0), (0, 0)))), ((1, 0), (((-1, 0), (-1, 0), (1, 0)), ((0, 0), (-2, 0), (0, 0))))]),
   (2, [((1, 0), (((1, 0), (-1, 0), (-1, 0)), ((0, 0), (0, 0), (-2, 0)))), ((1, 0), (((-1, 0), (1, 0), (-1, 0)), ((0, 0), (0, 0), (-2, 0))))]),
   (4, [((1, 0), (((1, 0), (1, 0), (-1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((1, 0), (-1, 0), (1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (-1, 0)), ((0, 0), (2, 0), (0, 0)))), ((1, 0), (((-1, 0), (-1, 0), (1, 0)), ((0, 0), (-2, 0), (0, 0))))]),
   (4, [((1, 0), (((1, 0), (1, 0), (-1, 0)), ((0, 0), (2, 0), (0, 0)))), ((1, 0), (((1, 0), (-1, 0), (-1, 0)), ((0, 0), (-2, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (1, 0)), ((0, 0), (0, 0), (2, 0)))), ((1, 0), (((-1, 0), (-1, 0), (1, 0)), ((0, 0), (0, 0), (2, 0))))]),
   (8, [((1, 0), (((1, 0), (-1, 0), (1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((1, 0), (-1, 0), (-1, 0)), ((2, 0), (0, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (1, 0)), ((-2, 0), (0, 0), (0, 0)))), ((1, 0), (((-1, 0), (1, 0), (-1, 0)), ((-2, 0), (0, 0), (0, 0))))])]

/-- Proposition 1: every octahedron of the layer is locked against slides and twists. -/
theorem octet_octahedra_locked : ∀ a b : ℤ, Locked (oc.shift (lv a b)).c (contacts (oc.shift (lv a b)).side) := by
  intro a b
  show Locked (zvAdd oc.c (lv a b)) (contacts (oc.side.map (shiftF (lv a b))))
  rw [contacts_shift, locked_shift]
  exact locked_of_chk _ _ cert_oc (by decide +kernel)

/-- Proposition 1: every tetrahedron lifts straight out through its face on the layer's surface, moving strictly away
from every neighbour (`u · m < 0`). -/
theorem octet_tetrahedra_lift : ∀ P ∈ [tu, td], ∀ a b : ℤ, ∀ f ∈ (P.shift (lv a b)).surf,
    LiftsOut (P.shift (lv a b)).c (contacts (P.shift (lv a b)).side) f ∧
    ∀ p ∈ contacts (P.shift (lv a b)).side, evV f.1 ⬝ᵥ evV p.1 < 0 := by
  have h : [tu, td].all (fun P => P.surf.all (fun f => chkFace P.c (f.2 ++ (contacts P.side).map Prod.snd) f &&
      (contacts P.side).all (fun p => zpNonneg (zpNeg (zvDot f.1 p.1))) &&
      (contacts P.side).all (fun p => zpPos (zpNeg (zvDot f.1 p.1))))) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  intro P hP a b f hf
  simp only [Piece.shift, Piece.surf, Piece.side, Piece.c, List.mem_map] at hf ⊢
  obtain ⟨f0, hf0, rfl⟩ := hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := h P hP f0 hf0
  refine ⟨liftsOut_shift ⟨isFace_of_chk h1, admissible_slide_of_chk h2⟩, ?_⟩
  rw [contacts_shift]
  simp only [shiftData, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro p hp
  exact away_of_chk h3 p hp

end Rec066.Octet
