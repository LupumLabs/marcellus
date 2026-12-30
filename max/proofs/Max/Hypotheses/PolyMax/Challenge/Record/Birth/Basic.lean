import Max.Hypotheses.PolyMax.Challenge.Record.Split

/-! # Separating the two charges at a split site -/

namespace Max.Hypotheses.PolyMax.Challenge.Record

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def shift (p : Fin n → Space) (i : Fin n) (e : Space) (s : ℝ) : Fin (n+1) → Space :=
  Fin.cons (p i + s • e) p

@[simp] theorem shift_zero (p : Fin n → Space) (i : Fin n) (e : Space) (s : ℝ) :
    shift p i e s 0 = p i + s • e := by simp [shift]

@[simp] theorem shift_succ (p : Fin n → Space) (i : Fin n) (e : Space) (s : ℝ)
    (j : Fin n) : shift p i e s j.succ = p j := by simp [shift]

@[simp] theorem split_succ_self (q : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    split q i t i.succ = q i - t := by
  simp [split, balanced, sub_eq_add_neg]

theorem split_succ_of_ne (q : Fin n → ℝ) {i j : Fin n} (t : ℝ) (h : j ≠ i) :
    split q i t j.succ = q j := by simp [split, balanced, h]

open Filter Topology in
theorem shift_tendsto (p : Fin n → Space) (i : Fin n) (e : Space) :
    Tendsto (shift p i e) (𝓝 0) (𝓝 (duplicate p i)) := by
  refine tendsto_pi_nhds.mpr (Fin.cases ?_ fun k => ?_)
  · simp only [shift_zero, duplicate, Fin.cons_zero]
    simpa using! (continuousAt_const (y := p i) |>.add
      (continuousAt_id.smul (continuousAt_const (y := e))) :
      ContinuousAt (fun s : ℝ => p i + s • e) 0).tendsto
  · simp only [shift_succ, duplicate, Fin.cons_succ]
    exact tendsto_const_nhds

end
end Max.Hypotheses.PolyMax.Challenge.Record
