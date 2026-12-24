module

public import Rec066.OctetTiling
public import Rec066.HeldLayer

@[expose] public section

/-! No octahedron of the octet layer can make a small rigid motion, its neighbours fixed: the six tetrahedra on its
side faces are enough. The contact polygons (the six shared triangles) are checked by the kernel on a patch of the
layer; the statement is carried to every octahedron by the translations of the layer. -/

open DictoHeptahedraProof Matrix Pointwise

namespace Rec066.Octet

open Rec066

set_option maxRecDepth 100000

/-- The six tetrahedra on the side faces of the octahedron `oc`: upper (`true`) or lower, and the translation. -/
def nbrs : List (Bool × ℤ × ℤ) :=
  [(true, 0, 0), (true, 0, -1), (false, 1, 1), (true, -1, -1), (false, 0, 1), (false, 0, 0)]

/-- The octahedron `oc` and the six tetrahedra on its side faces. -/
def patch : List Body :=
  [oc.corners] :: nbrs.map fun t => [((if t.1 then tu else td).shift (lv t.2.1 t.2.2)).corners]

/-- The six shared triangles. -/
def recs : List Rec :=
  [⟨0, 1, 0, ((1, 0), (1, 0), (-1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0)), ((0, 0), (2, 0), (0, 0))], [((2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0)), ((0, 0), (2, 0), (0, 0))], [((2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0)), ((0, 0), (2, 0), (0, 0))]⟩,
   ⟨0, 2, 0, ((1, 0), (-1, 0), (1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (2, 0)), ((0, 0), (-2, 0), (0, 0))], [((2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (2, 0)), ((0, 0), (-2, 0), (0, 0))], [((2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (2, 0)), ((0, 0), (-2, 0), (0, 0))]⟩,
   ⟨0, 3, 0, ((1, 0), (-1, 0), (-1, 0)), [((2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))], [((2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))], [((2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))]⟩,
   ⟨0, 4, 0, ((-1, 0), (1, 0), (1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (2, 0)), ((0, 0), (2, 0), (0, 0))], [((-2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (2, 0)), ((0, 0), (2, 0), (0, 0))], [((-2, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (2, 0)), ((0, 0), (2, 0), (0, 0))]⟩,
   ⟨0, 5, 0, ((-1, 0), (1, 0), (-1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))], [((-2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))], [((-2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (-2, 0))]⟩,
   ⟨0, 6, 0, ((-1, 0), (-1, 0), (1, 0)), [((-2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))], [((-2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))], [((-2, 0), (0, 0), (0, 0)), ((0, 0), (-2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))]⟩]

theorem patch_chk : chkBody patch 0 (contacts (oc.shift (lv 0 0)).side) recs [] [] = true := by decide +kernel

lemma lv_add (a b a' b' : ℤ) : evV (lv a b) + evV (lv a' b') = evV (lv (a + a') (b + b')) := by
  funext i
  fin_cases i
  · show evV (lv a b) 0 + evV (lv a' b') 0 = evV (lv (a + a') (b + b')) 0
    rw [lv0, lv0, lv0]; push_cast; ring
  · show evV (lv a b) 1 + evV (lv a' b') 1 = evV (lv (a + a') (b + b')) 1
    rw [lv1, lv1, lv1]; push_cast; ring
  · show evV (lv a b) 2 + evV (lv a' b') 2 = evV (lv (a + a') (b + b')) 2
    rw [lv2, lv2, lv2]; push_cast; ring

lemma solid_vadd (t : ZV) (P : Piece) : (P.shift t).solid = evV t +ᵥ P.solid := by
  ext x
  rw [solid_shift, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

lemma getD_succ_mem {α : Type} (x : List α) (tl : List (List α)) {k : ℕ} {q : α}
    (h : q ∈ (x :: tl).getD (k + 1) []) : (x :: tl).getD (k + 1) [] ∈ tl := by
  rw [List.getD_cons_succ] at h ⊢
  by_cases hk : k < tl.length
  · rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  · rw [List.getD_eq_default _ _ (not_lt.mp hk)] at h; simp at h

/-- No octahedron of the octet layer can make a small rigid motion, the tetrahedra of the layer fixed: every rigid
motion near the identity, other than the identity, makes its interior overlap the interior of a tetrahedron. -/
theorem octet_octahedra_held : ∀ a b : ℤ,
    Held [(oc.shift (lv a b)).solid] {N | ∃ P ∈ [tu, td], ∃ a' b' : ℤ, N = (P.shift (lv a' b')).solid} := by
  intro a b
  have h0 : HeldIn patch 0 := heldIn_of_chk patch_chk (by decide) (octet_octahedra_locked 0 0)
  have h1 : Held [oc.solid] {N | ∃ P ∈ [tu, td], ∃ a' b' : ℤ, N = (P.shift (lv a' b')).solid} := by
    refine Held.mono (Ks := [oc.solid]) h0 ?_
    rintro N ⟨j, hj, qs, hqs, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hB := getD_succ_mem _ _ hqs
    obtain ⟨t, -, ht⟩ := List.mem_map.mp hB
    have hqs' : qs ∈ ([oc.corners] :: nbrs.map fun t =>
        [((if t.1 then tu else td).shift (lv t.2.1 t.2.2)).corners]).getD (k + 1) [] := hqs
    rw [← ht] at hqs'
    have hq : qs = ((if t.1 then tu else td).shift (lv t.2.1 t.2.2)).corners := by simpa using hqs'
    refine ⟨if t.1 then tu else td, by cases t.1 <;> simp, t.2.1, t.2.2, ?_⟩
    rw [hq]; rfl
  have h2 := h1.vadd (evV (lv a b))
  rw [List.map_cons, List.map_nil, ← solid_vadd] at h2
  refine h2.mono ?_
  rintro N ⟨N0, ⟨P, hP, a', b', rfl⟩, rfl⟩
  refine ⟨P, hP, a' + a, b' + b, ?_⟩
  show evV (lv a b) +ᵥ (P.shift (lv a' b')).solid = _
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, solid_shift, solid_shift, sub_sub, lv_add,
    add_comm a, add_comm b]

end Rec066.Octet
