module

public import DictoHeptahedra.ZPhi

@[expose] public section

/-!
# First-order locking of one piece, with exact `ℤ[φ]` certificates (record 066, *Held by Shape Alone*)

A piece with reference point (centre) `c` touches its neighbours, which are held fixed. Each contact is given by the outward
normal `n` of the piece's face and one corner `q` of the contact polygon (the exact overlap of the two touching faces).
A first-order motion of the piece (velocity `v`, turning rate `ω`) is *admissible* when at every contact corner
`(v + ω × (q − c)) · n ≤ 0`. The piece is *locked* when only `v = ω = 0` is admissible, *slide-locked* when only `v = 0` is
admissible with `ω = 0`, *free* when a nonzero admissible motion exists.

`locked_of_chk`: twelve nonnegative exact combinations of the rows `(n, (q − c) × n)` equal to `D (±eᵢ)` prove locking
(Farkas). `slideFree_of_chk`: an exact translation `u ≠ 0` with `u · n ≤ 0` at every contact proves freedom.
All checks are decided by the kernel on `ℤ[φ]` pairs (`decide +kernel`).
-/

open DictoHeptahedraProof Matrix

namespace Rec066

/-- A contact corner: (outward normal `n` of the moving piece's face, corner `q` of the contact polygon). -/
abbrev Contact := ZV × ZV

/-- First-order non-penetration at every contact corner: `(v + ω × (q − c)) · n ≤ 0`. -/
def Admissible (c : ZV) (cs : List Contact) (v ω : Fin 3 → ℝ) : Prop :=
  ∀ p ∈ cs, (v + ω ⨯₃ (evV p.2 - evV c)) ⬝ᵥ evV p.1 ≤ 0

/-- Locked against all small slides and twists (first order, neighbours fixed). -/
def Locked (c : ZV) (cs : List Contact) : Prop := ∀ v ω, Admissible c cs v ω → v = 0 ∧ ω = 0

/-- Locked against all small slides (first order, neighbours fixed). -/
def SlideLocked (c : ZV) (cs : List Contact) : Prop := ∀ v, Admissible c cs v 0 → v = 0

/-- Some nonzero first-order motion is admissible. -/
def Free (c : ZV) (cs : List Contact) : Prop := ∃ v ω, (v ≠ 0 ∨ ω ≠ 0) ∧ Admissible c cs v ω

/-- Some nonzero slide (no twist) is admissible. -/
def SlideFree (c : ZV) (cs : List Contact) : Prop := ∃ v, v ≠ 0 ∧ Admissible c cs v 0

lemma slideLocked_of_locked {c : ZV} {cs : List Contact} (h : Locked c cs) : SlideLocked c cs :=
  fun v hv => (h v 0 hv).1

lemma free_of_slideFree {c : ZV} {cs : List Contact} (h : SlideFree c cs) : Free c cs := by
  obtain ⟨v, hv, hA⟩ := h; exact ⟨v, 0, Or.inl hv, hA⟩

/-! ## Exact rows -/

/-- The row `(n, (q − c) × n)` of one contact corner. -/
def mkRow (c n q : ZV) : ZV × ZV := (n, zvCross (zvSub q c) n)

/-- The real value of a row at the motion `(v, ω)`. -/
noncomputable def val6 (r : ZV × ZV) (v ω : Fin 3 → ℝ) : ℝ := evV r.1 ⬝ᵥ v + evV r.2 ⬝ᵥ ω

lemma pen_eq (c n q : ZV) (v ω : Fin 3 → ℝ) :
    (v + ω ⨯₃ (evV q - evV c)) ⬝ᵥ evV n = val6 (mkRow c n q) v ω := by
  simp only [mkRow, val6, evV, zvCross, zvSub, dotProduct, Fin.sum_univ_three, cross_apply, ev_sub, ev_mul,
    Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

def zero6 : ZV × ZV := (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)))
def add6 (a b : ZV × ZV) : ZV × ZV := (zvAdd a.1 b.1, zvAdd a.2 b.2)
def smul6 (k : ZP) (a : ZV × ZV) : ZV × ZV := (zvSmul k a.1, zvSmul k a.2)

lemma val6_zero (v ω : Fin 3 → ℝ) : val6 zero6 v ω = 0 := by
  simp [val6, zero6, evV, ev, dotProduct, Fin.sum_univ_three]

lemma val6_add (a b : ZV × ZV) (v ω : Fin 3 → ℝ) : val6 (add6 a b) v ω = val6 a v ω + val6 b v ω := by
  simp only [val6, add6, evV, zvAdd, ev_add, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma val6_smul (k : ZP) (a : ZV × ZV) (v ω : Fin 3 → ℝ) : val6 (smul6 k a) v ω = ev k * val6 a v ω := by
  simp only [val6, smul6, evV, zvSmul, ev_mul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The exact combination `Σ λₖ (row of contact k)`. -/
def combo (c : ZV) : List (ZP × Contact) → ZV × ZV
  | [] => zero6
  | e :: t => add6 (smul6 e.1 (mkRow c e.2.1 e.2.2)) (combo c t)

lemma combo_nonpos (c : ZV) (cs : List Contact) (v ω : Fin 3 → ℝ) (hA : Admissible c cs v ω) :
    ∀ l : List (ZP × Contact), (∀ e ∈ l, zpNonneg e.1 = true ∧ e.2 ∈ cs) → val6 (combo c l) v ω ≤ 0
  | [], _ => by simp [combo, val6_zero]
  | e :: t, h => by
    simp only [combo, val6_add, val6_smul]
    have he := h e (by simp)
    have h1 : val6 (mkRow c e.2.1 e.2.2) v ω ≤ 0 := by rw [← pen_eq]; exact hA e.2 he.2
    have h2 := combo_nonpos c cs v ω hA t (fun x hx => h x (by simp [hx]))
    nlinarith [ev_nonneg he.1]

/-- One certificate: `D > 0`, every `λₖ ≥ 0`, every contact in the list, and `Σ λₖ rowₖ = D t` exactly. -/
def chk (c : ZV) (cs : List Contact) (D : ℕ) (t : ZV × ZV) (l : List (ZP × Contact)) : Bool :=
  decide (0 < D) && l.all (fun e => zpNonneg e.1 && cs.contains e.2) && decide (combo c l = smul6 ((D : ℤ), 0) t)

lemma chk_sound {c : ZV} {cs : List Contact} {D : ℕ} {t : ZV × ZV} {l : List (ZP × Contact)}
    (h : chk c cs D t l = true) {v ω : Fin 3 → ℝ} (hA : Admissible c cs v ω) : val6 t v ω ≤ 0 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hD, hl⟩, hc⟩ := h
  have hn := combo_nonpos c cs v ω hA l (fun e he => ⟨(hl e he).1, (hl e he).2⟩)
  rw [hc, val6_smul] at hn
  have hDr : (0 : ℝ) < ev ((D : ℤ), 0) := by simp [ev]; exact_mod_cast hD
  by_contra hcon; push Not at hcon
  nlinarith

/-- The twelve targets `±eᵢ` in `ℝ⁶ = (v, ω)`. -/
def targets : List (ZV × ZV) :=
  [(((1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))), (((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))),
   (((0, 0), (0, 0), (1, 0)), ((0, 0), (0, 0), (0, 0))), (((0, 0), (0, 0), (0, 0)), ((1, 0), (0, 0), (0, 0))),
   (((0, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0))), (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))),
   (((-1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))), (((0, 0), (-1, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))),
   (((0, 0), (0, 0), (-1, 0)), ((0, 0), (0, 0), (0, 0))), (((0, 0), (0, 0), (0, 0)), ((-1, 0), (0, 0), (0, 0))),
   (((0, 0), (0, 0), (0, 0)), ((0, 0), (-1, 0), (0, 0))), (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (-1, 0)))]

/-- The locking certificate of one piece: every target is reached by one of the combinations. -/
def chkLocked (c : ZV) (cs : List Contact) (cert : List (ℕ × List (ZP × Contact))) : Bool :=
  targets.all (fun t => cert.any (fun dl => chk c cs dl.1 t dl.2))

theorem locked_of_chk (c : ZV) (cs : List Contact) (cert : List (ℕ × List (ZP × Contact)))
    (h : chkLocked c cs cert = true) : Locked c cs := by
  intro v ω hA
  have key : ∀ t ∈ targets, val6 t v ω ≤ 0 := by
    intro t ht
    simp only [chkLocked, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨dl, -, hdl⟩ := h t ht
    exact chk_sound hdl hA
  simp only [targets, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at key
  simp only [val6, evV, ev, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at key
  push_cast at key
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := key
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp <;> linarith

/-! ## Free pieces: an exact admissible translation -/

/-- `u ≠ 0` (one coordinate exactly nonzero) and `u · n ≤ 0` at every contact. -/
def chkSlideFree (c : ZV) (cs : List Contact) (u : ZV) : Bool :=
  (zpPos u.1 || zpPos u.2.1 || zpPos u.2.2 || zpPos (zpNeg u.1) || zpPos (zpNeg u.2.1) || zpPos (zpNeg u.2.2)) &&
    cs.all (fun p => zpNonneg (zpNeg (zvDot u p.1)))

theorem slideFree_of_chk (c : ZV) (cs : List Contact) (u : ZV) (h : chkSlideFree c cs u = true) :
    SlideFree c cs := by
  simp only [chkSlideFree, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨hne, hall⟩ := h
  refine ⟨evV u, ?_, ?_⟩
  · intro h0
    have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
    simp only [evV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] at e0 e1 e2
    rcases hne with ((((hp | hp) | hp) | hp) | hp) | hp
    · have := ev_pos hp; linarith
    · have := ev_pos hp; linarith
    · have := ev_pos hp; linarith
    · have := ev_pos hp; rw [ev_neg] at this; linarith
    · have := ev_pos hp; rw [ev_neg] at this; linarith
    · have := ev_pos hp; rw [ev_neg] at this; linarith
  · intro p hp
    have := ev_nonneg (hall p hp)
    rw [ev_neg] at this
    have hd : ev (zvDot u p.1) = evV u ⬝ᵥ evV p.1 := by
      simp only [zvDot, ev_add, ev_mul, evV, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [LinearMap.map_zero, LinearMap.zero_apply, add_zero]
    linarith

end Rec066
