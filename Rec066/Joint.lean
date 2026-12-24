module

public import Rec066.Contact

@[expose] public section

/-! Several pieces moving at once, to first order, on their face contacts.

A row `(i, j, n, q, w)` is a face contact of the moving piece `i` with the body `j` (`none`: a fixed body), with the
normal `n` out of piece `i`, a contact corner `q` and a multiplier `w`. A first-order motion gives every piece a pair
`(v, ω)`; `rowval m c` is the rate at which piece `i` advances into the body `j` at the corner `q`.

`joint_tight_of_chk`: if the multipliers are positive and their forces and torques cancel on every piece (`chkJoint`),
then every first-order motion of the pieces that presses into no contact keeps every contact tight. -/

open DictoHeptahedraProof Matrix

namespace Rec066

/-- A face contact of piece `i` with body `j`: `(i, j, n, q, w)`. -/
abbrev JRow := ℕ × Option ℕ × ZV × ZV × ZP

/-- The row `(i, j, n, q, w)`. -/
abbrev jr (i : ℕ) (j : Option ℕ) (n q : ZV) (w : ZP) : JRow := (i, j, n, q, w)

/-- The rate at which the point `q` of a piece with the motion `(v, ω)` advances along `n`: `n · (v + ω × q)`. -/
noncomputable def adv (n q : ZV) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := evV n ⬝ᵥ p.1 + evV (zvCross q n) ⬝ᵥ p.2

/-- The rate at which piece `i` advances into body `j` at the contact corner. -/
noncomputable def rowval (m : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (c : JRow) : ℝ :=
  adv c.2.2.1 c.2.2.2.1 (m c.1) - (match c.2.1 with | some j => adv c.2.2.1 c.2.2.2.1 (m j) | none => 0)

def zz : ZV × ZV := (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)))

/-- The force and the torque of a row with its multiplier. -/
def wr (c : JRow) : ZV × ZV := (zvSmul c.2.2.2.2 c.2.2.1, zvSmul c.2.2.2.2 (zvCross c.2.2.2.1 c.2.2.1))

def padd (a b : ZV × ZV) : ZV × ZV := (zvAdd a.1 b.1, zvAdd a.2 b.2)
def psub (a b : ZV × ZV) : ZV × ZV := (zvSub a.1 b.1, zvSub a.2 b.2)

/-- The sum of the forces and of the torques on piece `i`. -/
def acc : List JRow → ℕ → ZV × ZV
  | [], _ => zz
  | c :: cs, i =>
    if c.1 = i then padd (acc cs i) (wr c) else if c.2.1 = some i then psub (acc cs i) (wr c) else acc cs i

noncomputable def ph (a : ZV × ZV) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := evV a.1 ⬝ᵥ p.1 + evV a.2 ⬝ᵥ p.2

lemma ph_zz (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ph zz p = 0 := by simp [ph, zz, evV_zero]

lemma ph_add (a b : ZV × ZV) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ph (padd a b) p = ph a p + ph b p := by
  simp only [ph, padd, evV_add, add_dotProduct]; ring

lemma ph_sub (a b : ZV × ZV) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ph (psub a b) p = ph a p - ph b p := by
  simp only [ph, psub, evV_sub, sub_dotProduct]; ring

lemma ph_wr (c : JRow) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ph (wr c) p = ev c.2.2.2.2 * adv c.2.2.1 c.2.2.2.1 p := by
  simp only [ph, wr, adv, evV_smul, smul_dotProduct, smul_eq_mul]; ring

/-- The sum of the rows with their multipliers. -/
noncomputable def total (cs : List JRow) (m : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  (cs.map fun c => ev c.2.2.2.2 * rowval m c).sum

lemma total_eq (N : ℕ) (m : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ∀ cs : List JRow,
    (∀ c ∈ cs, c.1 < N ∧ c.2.1 ≠ some c.1 ∧ ∀ j, c.2.1 = some j → j < N) →
    total cs m = ∑ i ∈ Finset.range N, ph (acc cs i) (m i)
  | [], _ => by simp [total, acc, ph_zz]
  | c :: cs, h => by
    have ih := total_eq N m cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    obtain ⟨h1, hne, h2⟩ := h c (List.mem_cons_self ..)
    have e1 : ∀ i, ph (acc (c :: cs) i) (m i) = ph (acc cs i) (m i) +
        (if c.1 = i then ph (wr c) (m i) else 0) - (if c.2.1 = some i then ph (wr c) (m i) else 0) := by
      intro i
      by_cases ha : c.1 = i
      · have hb : ¬ c.2.1 = some i := ha ▸ hne
        simp only [acc, if_pos ha, if_neg hb, ph_add]; ring
      · by_cases hb : c.2.1 = some i
        · simp only [acc, if_neg ha, if_pos hb, ph_sub]; ring
        · simp only [acc, if_neg ha, if_neg hb]; ring
    have e2 : total (c :: cs) m = ev c.2.2.2.2 * rowval m c + total cs m := by simp [total]
    rw [e2, ih, Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_range.2 h1), ph_wr]
    rcases hj : c.2.1 with _ | j
    · simp [rowval, hj]; ring
    · have e3 : ∀ i, (some j = some i) = (j = i) := fun i => by simp
      simp only [e3, Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (h2 j hj)), ph_wr, rowval, hj]
      ring

lemma sum_nonpos_list : ∀ l : List ℝ, (∀ x ∈ l, x ≤ 0) → l.sum ≤ 0
  | [], _ => by simp
  | a :: l, h => by
    rw [List.sum_cons]
    linarith [h a (List.mem_cons_self ..), sum_nonpos_list l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

lemma all_zero_of_sum : ∀ l : List ℝ, (∀ x ∈ l, x ≤ 0) → l.sum = 0 → ∀ x ∈ l, x = 0
  | [], _, _ => by simp
  | a :: l, h, hs => by
    have ha := h a (List.mem_cons_self ..)
    have hl : ∀ x ∈ l, x ≤ 0 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hl' : l.sum ≤ 0 := sum_nonpos_list l hl
    rw [List.sum_cons] at hs
    have h0 : l.sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · exact all_zero_of_sum l hl h0 x hx

/-- The exact check: the bodies of the rows have numbers below `N` and differ, the multipliers are positive, and on every piece
the forces and the torques of the rows with their multipliers cancel. -/
def chkJoint (N : ℕ) (cs : List JRow) : Bool :=
  cs.all (fun c => decide (c.1 < N) && (match c.2.1 with | some j => decide (j < N) && decide (j ≠ c.1) | none => true) &&
    zpPos c.2.2.2.2) && (List.range N).all (fun i => decide (acc cs i = zz))

/-- With positive multipliers whose forces and torques cancel on every piece, a first-order motion of the pieces that
presses into no contact keeps every contact tight. -/
theorem joint_tight_of_chk {N : ℕ} {cs : List JRow} (h : chkJoint N cs = true)
    (m : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (hm : ∀ c ∈ cs, rowval m c ≤ 0) : ∀ c ∈ cs, rowval m c = 0 := by
  simp only [chkJoint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨hc, hz⟩ := h
  have hb : ∀ c ∈ cs, c.1 < N ∧ c.2.1 ≠ some c.1 ∧ ∀ j, c.2.1 = some j → j < N := fun c hcm => by
    obtain ⟨⟨a, b⟩, -⟩ := hc c hcm
    refine ⟨a, fun hj => ?_, fun j hj => ?_⟩
    · rw [hj] at b; simp at b
    · rw [hj] at b; simp at b; exact b.1
  have ht : total cs m = 0 := by
    rw [total_eq N m cs hb]
    exact Finset.sum_eq_zero fun i hi => by rw [hz i (Finset.mem_range.1 hi), ph_zz]
  have key := all_zero_of_sum _ (fun x hx => by
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hx
    exact mul_nonpos_of_nonneg_of_nonpos (ev_pos (hc c hcm).2).le (hm c hcm)) ht
  intro c hcm
  have := key _ (List.mem_map.2 ⟨c, hcm, rfl⟩)
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 (ev_pos (hc c hcm).2).ne'
  · exact h0

end Rec066
