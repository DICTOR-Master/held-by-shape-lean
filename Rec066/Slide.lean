module

public import Rec066.Contact

@[expose] public section

/-! A slide that makes two convex bodies overlap.

`slide_overlap_of_chk`: two convex bodies `hull P` and `hull I` that share a point; if `hull P` moved by `d` has an
interior point in common with `hull I` (an exact point, given as a combination with positive weights of four corners of
each body), then `hull P` moved by `s • d` overlaps `hull I` in its interior for every `0 < s ≤ 1`. -/

open DictoHeptahedraProof Matrix

namespace Rec066

lemma comb4_mem {T : Set (Fin 3 → ℝ)} (hT : Convex ℝ T) {a b c e : Fin 3 → ℝ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (he : e ∈ T) {α β γ η : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hη : 0 ≤ η) (h1 : α + β + γ + η = 1) :
    α • a + β • b + γ • c + η • e ∈ T := by
  have := hT.sum_mem (t := Finset.univ) (w := ![α, β, γ, η]) (z := ![a, b, c, e])
    (fun i _ => by fin_cases i <;> simp <;> assumption)
    (by simpa [Fin.sum_univ_four] using h1) (fun i _ => by fin_cases i <;> simp <;> assumption)
  simpa [Fin.sum_univ_four] using this

/-- A combination with positive weights of four points that span space is an interior point. -/
lemma interior_of_weights {S : Set (Fin 3 → ℝ)} (hS : Convex ℝ S) {a b c e : Fin 3 → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (he : e ∈ S) (hint : (interior (convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ)))).Nonempty)
    {α β γ η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hη : 0 < η) (h1 : α + β + γ + η = 1) :
    α • a + β • b + γ • c + η • e ∈ interior S := by
  have hTc : Convex ℝ (convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ))) := convex_convexHull ℝ _
  have hTS : convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ)) ⊆ S :=
    convexHull_min (by rintro x (rfl | rfl | rfl | rfl) <;> assumption) hS
  have maT : a ∈ convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ)) := subset_convexHull ℝ _ (by simp)
  have mbT : b ∈ convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ)) := subset_convexHull ℝ _ (by simp)
  have mcT : c ∈ convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ)) := subset_convexHull ℝ _ (by simp)
  have meT : e ∈ convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ)) := subset_convexHull ℝ _ (by simp)
  refine interior_mono hTS ?_
  obtain ⟨z, hz⟩ := hint
  obtain ⟨ε, hε, eα, eβ, eγ, eη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ α ∧ ε ≤ β ∧ ε ≤ γ ∧ ε ≤ η :=
    ⟨min (min α β) (min γ η), lt_min (lt_min hα hβ) (lt_min hγ hη),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hC : Convex ℝ {x : Fin 3 → ℝ | (1 + ε) • (α • a + β • b + γ • c + η • e) - ε • x ∈
      convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ))} := by
    intro x1 h1' x2 h2' p q hp hq hpq
    have e1 : (1 + ε) • (α • a + β • b + γ • c + η • e) - ε • (p • x1 + q • x2) =
        p • ((1 + ε) • (α • a + β • b + γ • c + η • e) - ε • x1) +
        q • ((1 + ε) • (α • a + β • b + γ • c + η • e) - ε • x2) := by
      have e2 : ∀ Y : Fin 3 → ℝ, p • (Y - ε • x1) + q • (Y - ε • x2) = (p + q) • Y - ε • (p • x1 + q • x2) :=
        fun Y => by module
      rw [e2, hpq, one_smul]
    show _ ∈ convexHull ℝ _
    rw [e1]; exact hTc h1' h2' hp hq hpq
  have pa := mul_pos hε hα
  have pb := mul_pos hε hβ
  have pc := mul_pos hε hγ
  have pe := mul_pos hε hη
  have hsub : ({a, b, c, e} : Set (Fin 3 → ℝ)) ⊆ {x : Fin 3 → ℝ | (1 + ε) • (α • a + β • b + γ • c + η • e) - ε • x ∈
      convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ))} := by
    rintro x (rfl | rfl | rfl | rfl)
    · show _ ∈ convexHull ℝ _
      have := comb4_mem hTc maT mbT mcT meT (α := (1 + ε) * α - ε) (β := (1 + ε) * β) (γ := (1 + ε) * γ)
        (η := (1 + ε) * η) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by linear_combination (1 + ε) * h1)
      convert this using 1; module
    · show _ ∈ convexHull ℝ _
      have := comb4_mem hTc maT mbT mcT meT (α := (1 + ε) * α) (β := (1 + ε) * β - ε) (γ := (1 + ε) * γ)
        (η := (1 + ε) * η) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by linear_combination (1 + ε) * h1)
      convert this using 1; module
    · show _ ∈ convexHull ℝ _
      have := comb4_mem hTc maT mbT mcT meT (α := (1 + ε) * α) (β := (1 + ε) * β) (γ := (1 + ε) * γ - ε)
        (η := (1 + ε) * η) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by linear_combination (1 + ε) * h1)
      convert this using 1; module
    · show _ ∈ convexHull ℝ _
      have := comb4_mem hTc maT mbT mcT meT (α := (1 + ε) * α) (β := (1 + ε) * β) (γ := (1 + ε) * γ)
        (η := (1 + ε) * η - ε) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by linear_combination (1 + ε) * h1)
      convert this using 1; module
  have hw : (1 + ε) • (α • a + β • b + γ • c + η • e) - ε • z ∈ convexHull ℝ ({a, b, c, e} : Set (Fin 3 → ℝ)) :=
    convexHull_min hsub hC (interior_subset hz)
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  refine hTc.openSegment_interior_closure_subset_interior hz (subset_closure hw)
    ⟨ε / (1 + ε), 1 / (1 + ε), div_pos hε h1ε, div_pos one_pos h1ε, by field_simp; ring, ?_⟩
  rw [smul_sub, smul_smul, smul_smul, one_div, inv_mul_cancel₀ h1ε.ne', one_smul, div_eq_mul_inv, mul_comm ε]
  abel

/-- The exact check: `X` is the combination of the four corners `cs` of `S` with the positive weights `ws`, of sum
`D`, and the four corners span space. -/
def chkW (S cs : List ZV) (ws : List ZP) (D : ZP) (X : ZV) : Bool :=
  match cs, ws with
  | [a, b, c, e], [wa, wb, wc, we] =>
    S.contains a && S.contains b && S.contains c && S.contains e &&
    zpPos wa && zpPos wb && zpPos wc && zpPos we && decide (zpAdd (zpAdd (zpAdd wa wb) wc) we = D) &&
    decide (zvAdd (zvAdd (zvAdd (zvSmul wa a) (zvSmul wb b)) (zvSmul wc c)) (zvSmul we e) = X) &&
    zpPos (zpMul (zvDet (zvSub b a) (zvSub c a) (zvSub e a)) (zvDet (zvSub b a) (zvSub c a) (zvSub e a)))
  | _, _ => false

lemma interior_of_chkW {S cs : List ZV} {ws : List ZP} {D : ZP} {X : ZV} (hD : zpPos D = true)
    (h : chkW S cs ws D X = true) : (ev D)⁻¹ • evV X ∈ interior (hull S) := by
  unfold chkW at h
  split at h
  · rename_i a b c e wa wb wc we
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, he⟩, pa⟩, pb⟩, pc⟩, pe⟩, hs⟩, hX⟩, hdet⟩ := h
    have hDp := ev_pos hD
    have hdet' : ev (zvDet (zvSub b a) (zvSub c a) (zvSub e a)) ≠ 0 := by
      intro h0; have := ev_pos hdet; rw [ev_mul, h0, mul_zero] at this; exact lt_irrefl _ this
    have hint : (interior (convexHull ℝ ({evV a, evV b, evV c, evV e} : Set (Fin 3 → ℝ)))).Nonempty :=
      interior_of_det (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hdet'
    have hs' : (ev D)⁻¹ * ev wa + (ev D)⁻¹ * ev wb + (ev D)⁻¹ * ev wc + (ev D)⁻¹ * ev we = 1 := by
      rw [← mul_add, ← mul_add, ← mul_add, ← ev_add, ← ev_add, ← ev_add, hs, inv_mul_cancel₀ hDp.ne']
    have := interior_of_weights (convex_hull S) (mem_hull ha) (mem_hull hb) (mem_hull hc) (mem_hull he) hint
      (mul_pos (inv_pos.2 hDp) (ev_pos pa)) (mul_pos (inv_pos.2 hDp) (ev_pos pb)) (mul_pos (inv_pos.2 hDp) (ev_pos pc))
      (mul_pos (inv_pos.2 hDp) (ev_pos pe)) hs'
    convert this using 1
    rw [← hX, evV_add, evV_add, evV_add, evV_smul, evV_smul, evV_smul, evV_smul, smul_add, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul]
  · exact Bool.noConfusion h

/-- The exact check of a slide that makes two bodies overlap: `X / D` is interior to `I`, `XK / D = X / D - d` is
interior to `P`, and the corner `q` of `I` lies on the segment of the corners `ea`, `eb` of `P`. -/
def chkSlide (P I : List ZV) (d q X XK : ZV) (D : ZP) (cP : List ZV) (wP : List ZP) (cI : List ZV) (wI : List ZP)
    (ea eb : ZV) (u1 u2 : ZP) : Bool :=
  zpPos D && chkW P cP wP D XK && chkW I cI wI D X && decide (X = zvAdd XK (zvSmul D d)) && I.contains q &&
  P.contains ea && P.contains eb && zpNonneg u1 && zpNonneg u2 && decide (zpAdd u1 u2 = (1, 0)) &&
  decide (zvAdd (zvSmul u1 ea) (zvSmul u2 eb) = q)

/-- A body that touches another and overlaps it after the slide `d` overlaps it after every part `s • d` of the slide,
`0 < s ≤ 1`. -/
theorem slide_overlap_of_chk {P I : List ZV} {d q X XK : ZV} {D : ZP} {cP : List ZV} {wP : List ZP} {cI : List ZV}
    {wI : List ZP} {ea eb : ZV} {u1 u2 : ZP} (h : chkSlide P I d q X XK D cP wP cI wI ea eb u1 u2 = true) :
    ∀ s : ℝ, 0 < s → s ≤ 1 → ((fun x => x + s • evV d) '' interior (hull P) ∩ interior (hull I)).Nonempty := by
  simp only [chkSlide, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hP⟩, hI⟩, hX⟩, hq⟩, hea⟩, heb⟩, hu1⟩, hu2⟩, hu⟩, hqe⟩ := h
  have hDp := ev_pos hD
  have hyN := interior_of_chkW hD hI
  have hyK := interior_of_chkW hD hP
  have hrel : (ev D)⁻¹ • evV XK = (ev D)⁻¹ • evV X - evV d := by
    rw [hX, evV_add, evV_smul, smul_add, smul_smul, inv_mul_cancel₀ hDp.ne', one_smul, add_sub_cancel_right]
  rw [hrel] at hyK
  have hqN : evV q ∈ hull I := mem_hull hq
  have hqK : evV q ∈ hull P := by
    rw [← hqe, evV_add, evV_smul, evV_smul]
    refine (convex_hull P) (mem_hull hea) (mem_hull heb) (ev_nonneg hu1) (ev_nonneg hu2) ?_
    rw [← ev_add, hu]; simp [ev]
  intro s hs0 hs1
  refine ⟨evV q + s • ((ev D)⁻¹ • evV X - evV q),
    ⟨evV q + s • ((ev D)⁻¹ • evV X - evV d - evV q), (convex_hull P).add_smul_sub_mem_interior hqK hyK ⟨hs0, hs1⟩, ?_⟩,
    (convex_hull I).add_smul_sub_mem_interior hqN hyN ⟨hs0, hs1⟩⟩
  show _ + _ = _
  module

end Rec066
