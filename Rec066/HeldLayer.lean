module

public import Rec066.Contact
public import Rec066.Held

@[expose] public section

/-! The finite-motion statement for the pieces of a layer.

`HeldIn L i`: body `i` of the layer `L`, the other bodies fixed, cannot make any small rigid motion (`Held`).
`heldIn_of_chk`: a body with checked contact data (`chkBody`) that is `Locked` is `HeldIn`. -/

open DictoHeptahedraProof Matrix

namespace Rec066

lemma Er_form (n p q y : Fin 3 → ℝ) : (n ⨯₃ (q - p)) ⬝ᵥ y + -((n ⨯₃ (q - p)) ⬝ᵥ p) = Er n p q y := by
  rw [Er, dotProduct_sub]; ring

/-- A checked contact polygon is a face contact at each of its corners. -/
lemma touch_of_recOK {L : List Body} {i : ℕ} {cs : List Contact} {r : Rec} (ok : RecOK L i cs r) {q : ZV}
    (hq : q ∈ r.C) : Touch (hull (r.ps L i)) (hull (r.qs L)) (evV r.n) (evV q) := by
  have hCsub : hull r.C ⊆ hull (r.ps L i) ∩ hull (r.qs L) := ok.inter.symm.subset
  have hpl : ∀ x ∈ hull r.C, evV r.n ⬝ᵥ x = evV r.n ⬝ᵥ evV q := fun x hx =>
    le_antisymm (hull_le (ok.sep q hq).1 x (hCsub hx).1) (hull_ge (ok.sep q hq).2 x (hCsub hx).2)
  refine ⟨ok.nz, convex_hull _, convex_hull _, hull_le (ok.sep q hq).1, hull_ge (ok.sep q hq).2, ok.intP, ok.intQ,
    hull r.C, convex_hull _, mem_hull hq, fun x hx => (hCsub hx).1, hpl,
    (edges r.G).map (fun e => (evV r.n ⨯₃ (evV e.2 - evV e.1), -((evV r.n ⨯₃ (evV e.2 - evV e.1)) ⬝ᵥ evV e.1))),
    fun y hy hf => ?_, fun f hf => ?_⟩
  · refine ok.gin y (by rw [hy, ok.plane q hq]) (fun e he => ?_)
    have := hf _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    rwa [Er_form] at this
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    obtain ⟨h1, c, hc, h2⟩ := ok.gpos e he
    exact ⟨fun x hx => by rw [Er_form]; exact h1 x hx, evV c, mem_hull hc, by rw [Er_form]; exact h2⟩

/-- Every contact corner of a checked body lies on a face contact with a part of another body. -/
theorem touch_of_chk {L : List Body} {i : ℕ} {cs : List Contact} {recs : List Rec} {dirs : List ZV}
    {sepc : List (List (List (List ℕ)))} (h : chkBody L i cs recs dirs sepc = true) :
    ∀ p ∈ cs, ∃ ps ∈ L.getD i [], ∃ j, j ≠ i ∧ ∃ qs ∈ L.getD j [], Touch (hull ps) (hull qs) (evV p.1) (evV p.2) := by
  simp only [chkBody, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  intro p hp
  obtain ⟨r, hr, hn, hq⟩ := h2 p hp
  have ok := recOK_of_chk (h1 r hr)
  exact ⟨r.ps L i, ok.hps, r.j, ok.hj, r.qs L, ok.hqs, by rw [← hn]; exact touch_of_recOK ok hq⟩

/-- Body `i` of the layer `L`, the other bodies fixed, cannot make any small rigid motion. -/
def HeldIn (L : List Body) (i : ℕ) : Prop :=
  Held ((L.getD i []).map hull) {N | ∃ j, j ≠ i ∧ ∃ qs ∈ L.getD j [], N = hull qs}

/-- A locked body with checked contact data cannot make any small rigid motion. -/
theorem heldIn_of_chk {L : List Body} {i : ℕ} {cs : List Contact} {recs : List Rec} {dirs : List ZV}
    {sepc : List (List (List (List ℕ)))} {c : ZV} (h : chkBody L i cs recs dirs sepc = true) (hne : cs ≠ [])
    (hl : Locked c cs) : HeldIn L i := by
  have hne' : cs.map (fun p => (evV p.1, evV p.2)) ≠ [] := fun h0 => hne (List.map_eq_nil_iff.mp h0)
  unfold HeldIn
  refine held_of_locked ((L.getD i []).map hull) {N | ∃ j, j ≠ i ∧ ∃ qs ∈ L.getD j [], N = hull qs} (evV c)
    (cs.map (fun p => (evV p.1, evV p.2))) hne' ?_ ?_
  · intro p hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
    obtain ⟨ps, hps, j, hj, qs, hqs, hT⟩ := touch_of_chk h p0 hp0
    exact ⟨hull ps, List.mem_map.mpr ⟨ps, hps, rfl⟩, hull qs, ⟨j, hj, qs, hqs, rfl⟩, hT⟩
  · intro v ω hall
    refine hl v ω (fun p hp => ?_)
    have := hall (evV p.1, evV p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simpa only [pen] using this

/-- More fixed neighbours keep a held piece held. -/
lemma Held.mono {Ks : List (Set (Fin 3 → ℝ))} {Ns Ns' : Set (Set (Fin 3 → ℝ))} (h : Held Ks Ns) (hs : Ns ⊆ Ns') :
    Held Ks Ns' := by
  obtain ⟨ε, hε, hh⟩ := h
  refine ⟨ε, hε, fun A t hA hne hE ht => ?_⟩
  obtain ⟨K, hK, N, hN, ho⟩ := hh A t hA hne hE ht
  exact ⟨K, hK, N, hs hN, ho⟩

open Pointwise in
/-- A held piece moved by a translation, with its neighbours, is held. -/
lemma Held.vadd {Ks : List (Set (Fin 3 → ℝ))} {Ns : Set (Set (Fin 3 → ℝ))} (h : Held Ks Ns) (v : Fin 3 → ℝ) :
    Held (Ks.map (fun K => v +ᵥ K)) ((fun N => v +ᵥ N) '' Ns) := by
  obtain ⟨ε, hε, hh⟩ := h
  have hv : 0 ≤ ‖v‖ := norm_nonneg _
  refine ⟨ε / (3 * ‖v‖ + 2), by positivity, fun A t hA hne hE ht => ?_⟩
  have hle : ε / (3 * ‖v‖ + 2) ≤ ε := div_le_self hε.le (by linarith)
  have hmul : ε / (3 * ‖v‖ + 2) * (3 * ‖v‖ + 2) = ε := div_mul_cancel₀ _ (by positivity)
  have hb := mulVec_le (A - 1) (fun i j => (hE i j).le) v
  rw [sub_one_mulVec] at hb
  have ht' : ∀ i, |(t + (A *ᵥ v - v)) i| < ε := fun i => by
    have h1 := abs_le_norm (A *ᵥ v - v) i
    have h2 := ht i
    have h3 : (0 : ℝ) < ε / (3 * ‖v‖ + 2) := by positivity
    calc |(t + (A *ᵥ v - v)) i| ≤ |t i| + |(A *ᵥ v - v) i| := abs_add_le _ _
      _ < ε / (3 * ‖v‖ + 2) * (3 * ‖v‖ + 2) := by nlinarith
      _ = ε := hmul
  have hne' : A ≠ 1 ∨ t + (A *ᵥ v - v) ≠ 0 := by
    by_cases hA1 : A = 1
    · right
      rcases hne with h | h
      · exact absurd hA1 h
      · rw [hA1, Matrix.one_mulVec, sub_self, add_zero]; exact h
    · exact Or.inl hA1
  obtain ⟨K, hK, N, hN, x, ⟨y, hy, rfl⟩, hx⟩ := hh A (t + (A *ᵥ v - v)) hA hne'
    (fun i j => (hE i j).trans_le hle) ht'
  refine ⟨v +ᵥ K, List.mem_map.mpr ⟨K, hK, rfl⟩, v +ᵥ N, ⟨N, hN, rfl⟩, v + (A *ᵥ y + (t + (A *ᵥ v - v))), ⟨v + y, ?_, ?_⟩, ?_⟩
  · rw [interior_vadd]; exact Set.vadd_mem_vadd_set hy
  · simp only [Matrix.mulVec_add]; abel
  · rw [interior_vadd]; exact Set.vadd_mem_vadd_set hx

end Rec066
