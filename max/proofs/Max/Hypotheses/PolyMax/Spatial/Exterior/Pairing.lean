import Max.Hypotheses.PolyMax.Spatial.Exterior.Recovery

/-! # Negative form on the exterior sample space

The stride s selects all frequencies for s = 1 and the even ones for
s = 2. Mixed products between different frequencies vanish. Testing
each component against its corrected conjugate gives a strictly
negative quadratic form.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

abbrev Index (d : ℕ) := Fin (d/2+1) ⊕ Fin (d/2)
def width (d k : ℕ) := (d+1-k%2)/2-k

variable {d : ℕ}

def order : Index d → ℕ
  | .inl i => i.val
  | .inr i => i.val+1

private def freq : Index d → ℝ
  | .inl i => i.val
  | .inr i => -((i.val:ℝ)+1)

private theorem distinct : Function.Injective (freq (d := d)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (Nat.cast_injective (R := ℝ) h))
  · simp only [freq] at h
    linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
  · simp only [freq] at h
    linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
  · simp only [freq, neg_inj, add_left_inj, Nat.cast_inj] at h
    exact congrArg Sum.inr (Fin.ext h)

variable {s : ℕ}

private def wave (s : ℕ) (j : Index d) (x : Space) : ℂ :=
  match j with
  | .inl i => transverse x ^ (s*i.val)
  | .inr i => conj (transverse x ^ (s*(i.val+1)))

private theorem wave_mode (s : ℕ) (j : Index d) :
    Mode (s*order j) (s*freq j) (wave s j) := by
  cases j with
  | inl i => simpa [order, freq] using! transverse_mode.pow (s*i.val)
  | inr i =>
    simpa only [order, freq, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_neg] using!
      (transverse_mode.pow (s*(i.val+1))).bar

private theorem wave_sq (s : ℕ) (j : Index d) (x : Space) (hx : ‖x‖ = 1) :
    wave s j x * conj (wave s j x) = (((1-latitude x^2)^(s*order j) : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← transverse_sq x hx, mul_pow]
  cases j with
  | inl i => simp [wave, order]
  | inr i => simp [wave, order, mul_comm]

abbrev Coeff (d s : ℕ) := (j : Index d) → Fin (width d (s*order j)) → ℂ

variable {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ} {r : ℝ}

def signal (c : Coeff d s) (j : Index d) := component (wave s j) (c j)

def amplitude (c : Coeff d s) (x : Space) := ∑ j, signal c j x

private def dual (r : ℝ) (c : Coeff d s) (j : Index d) (x : Space) :=
  conj (signal c j x) * (((correction r (s*order j)).eval (latitude x) : ℝ) : ℂ)

def pairing (r : ℝ) (c : Coeff d s) (x : Space) := amplitude c x * ∑ j, dual r c j x

private theorem signal_zero (c : Coeff d s) (j : Index d) (pos : ¬0 < width d (s*order j))
    (x : Space) : signal c j x = 0 := by
  have zero (t : ℝ) : series (c j) t = 0 :=
    sum_eq_zero fun k _ => False.elim (pos (Nat.zero_lt_of_lt k.isLt))
  simp [signal, component, zero]

private theorem off_diagonal (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    (step : 0 < s) (c : Coeff d s) (j l : Index d) (ne : l ≠ j) :
    ∑ i, (w i : ℂ) * (signal c l (p i) * dual r c j (p i)) = 0 := by
  by_cases hl : 0 < width d (s*order l)
  · by_cases hj : 0 < width d (s*order j)
    · have a := component_mode (wave_mode s l) (c l) hl
      have b := component_mode (wave_mode s j) (c j) hj
      have t := latitude_polynomial _ (correction_degree r (s*order j))
      apply (a.mul (b.bar.mul t)).zero unit h
      · unfold width at *
        omega
      · rw [add_zero, ← sub_eq_add_neg, ← mul_sub]
        exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (distinct.ne ne))
    simp [dual, signal_zero c j hj]
  simp [signal_zero c l hl]

private theorem diagonal (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    (step : 0 < s) (c : Coeff d s) :
    (∑ i, (w i : ℂ) * pairing r c (p i)).re =
      ∑ j, ∑ i, w i * ((correction r (s*order j)).eval (latitude (p i)) *
        Complex.normSq (signal c j (p i))) := by
  simp only [pairing, mul_sum]
  rw [sum_comm, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  simp only [amplitude, sum_mul, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem j (mem_univ _) (fun l _ ne =>
    off_diagonal unit h step c j l ne), Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [dual, ← mul_assoc (signal c j _), Complex.mul_conj]
  simp [mul_comm]

theorem pairing_negative (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    (hr : 1 < r) (mass : ∑ i, w i ≠ 0) (step : 0 < s) (c : Coeff d s) (ne : c ≠ 0) :
    (∑ i, w i) * (∑ i, (w i : ℂ) * pairing r c (p i)).re < 0 := by
  rw [diagonal unit h step, mul_sum]
  have neg (j : Index d) (nz : c j ≠ 0) :
      (∑ i, w i) * (∑ i, w i * ((correction r (s*order j)).eval (latitude (p i)) *
        Complex.normSq (signal c j (p i)))) < 0 := by
    have pos : 0 < width d (s*order j) := by
      by_contra bad
      exact nz (funext fun i => False.elim (bad (Nat.zero_lt_of_lt i.isLt)))
    exact component_negative unit h hr mass (wave_sq s j) (c j) nz (by unfold width at *; omega)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
  refine sum_neg' (fun l _ => ?_) ⟨j, mem_univ _, neg j hj⟩
  by_cases hz : c l = 0
  · simp [signal, component, hz, series]
  exact (neg l hz).le

theorem pairing_even (r : ℝ) (c : Coeff d 2) (x : Space) :
    pairing r c x = ((Complex.normSq (amplitude c x) * (distancePoly r).eval (latitude x) : ℝ) : ℂ) := by
  simp only [pairing, dual, correction, Nat.mul_mod_right, pow_zero, mul_one,
    ← sum_mul, ← map_sum, ← mul_assoc, amplitude, Complex.mul_conj, Complex.ofReal_mul]

end
end Max.Hypotheses.PolyMax.Spatial.Exterior
