import Mhd.Kyp.Hall.Locality.Green
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

/-!
# Exact spectral gap on the parity-balanced cycle

Use the standard additive character of the original cycle of length 2m.
The two parity constraints annihilate frequencies 0 and m. The centered
difference has squared symbol sin²(π k/m) at every frequency k.
Away from the first positive value, the squared symbol is at least
twice that value on every nonzero mode.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle Real AddChar
open scoped ComplexConjugate

variable {m : ℕ} [NeZero (2*m)]

private def coeff (f : Field m) (k : ZMod (2*m)) : ℂ :=
  ∑ i, ZMod.stdAddChar (ZMod.finEquiv _ i * k) * (f i : ℂ)

private theorem orthogonality (i j : Fin (2*m)) :
    (∑ k : ZMod (2*m), ZMod.stdAddChar (ZMod.finEquiv _ i * k) *
      conj (ZMod.stdAddChar (ZMod.finEquiv _ j * k))) =
      if i = j then ((2*m : ℕ) : ℂ) else 0 := by
  simp only [← map_neg_eq_conj, ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  by_cases h : i = j
  · simp [h, ZMod.card]
  rw [if_neg h]
  let t := ZMod.finEquiv _ i - ZMod.finEquiv _ j
  have hn : t ≠ 0 := sub_ne_zero.mpr ((ZMod.finEquiv _).injective.ne h)
  change ∑ k, ZMod.stdAddChar.mulShift t k = 0
  exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (2*m) hn)

private theorem parseval (f : Field m) :
    ∑ k : ZMod (2*m), Complex.normSq (coeff f k) = ((2*m : ℕ) : ℝ) * (f ⬝ᵥ f) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [← Complex.mul_conj, coeff, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold dotProduct
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have hs (j : Fin (2*m)) :
      (∑ k : ZMod (2*m), ZMod.stdAddChar (ZMod.finEquiv _ j * k) * (f j : ℂ) *
        (conj (ZMod.stdAddChar (ZMod.finEquiv _ i * k)) * (f i : ℂ))) =
      (if j = i then ((2*m : ℕ) : ℂ) else 0) * ((f j : ℂ) * f i) := by
    rw [← orthogonality j i, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [hs, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Complex.ofReal_mul]

private theorem translate (f : Field m) (k : ZMod (2*m)) (a : Fin (2*m)) :
    coeff (fun i => f (i+a)) k = ZMod.stdAddChar (-(ZMod.finEquiv _ a * k)) * coeff f k := by
  unfold coeff
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ ?_
  intro i
  rw [show (Equiv.addRight a) i = i + a from rfl, ← mul_assoc, ← map_add_eq_mul,
    map_add (ZMod.finEquiv (2*m)), add_mul]
  rw [show -(ZMod.finEquiv _ a * k) + (ZMod.finEquiv _ i * k + ZMod.finEquiv _ a * k) =
    ZMod.finEquiv _ i * k by abel]

private theorem coeff_C (f : Field m) (k : ZMod (2*m)) :
    coeff (C f) k = -(↑(ZMod.stdAddChar k).im * Complex.I) * coeff f k := by
  have h : coeff (C f) k =
      (coeff (fun i => f (i+1)) k - coeff (fun i => f (i+ -1)) k) / 2 := by
    unfold coeff
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [C, sub_eq_add_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_add, Complex.ofReal_neg]
    ring
  rw [h, translate, translate, map_neg (ZMod.finEquiv (2*m)), map_one, neg_mul, neg_neg, one_mul, map_neg_eq_conj]
  have hh := Complex.sub_conj (ZMod.stdAddChar k)
  push_cast at hh
  linear_combination -(coeff f k / 2) * hh


private theorem finEquiv_cast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  have he : (ZMod.finEquiv n i).val = i.val := by
    cases n
    · exact Fin.elim0 i
    · rfl
  exact (ZMod.natCast_zmod_val (ZMod.finEquiv n i)).symm.trans (by rw [he])

private theorem null_coeff {f : Field m} (hf : Balanced f) {k : ZMod (2*m)}
    (hk : 2 * k = 0) : coeff f k = 0 := by
  have he (i : Fin (2*m)) :
      ZMod.finEquiv _ i * k = ((i.val % 2 : ℕ) : ZMod (2*m)) * k := by
    rw [finEquiv_cast]
    conv_lhs => rw [← Nat.mod_add_div i.val 2]
    push_cast
    rw [add_mul, mul_comm (2 : ZMod (2*m)), mul_assoc, hk, mul_zero, add_zero]
  have hz (p : ℕ) : (∑ i : Fin (2*m), if i.val % 2 = p then (f i : ℂ) else 0) = 0 := by
    simpa [apply_ite] using congrArg Complex.ofReal (hf p)
  unfold coeff
  calc
    _ = (∑ i : Fin (2*m), if i.val % 2 = 0 then (f i : ℂ) else 0) +
        ZMod.stdAddChar k * (∑ i : Fin (2*m), if i.val % 2 = 1 then (f i : ℂ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [he i]
      rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with h | h <;> simp [h]
    _ = 0 := by rw [hz, hz, mul_zero, add_zero]


private theorem symbol_im (k : ZMod (2*m)) :
    (ZMod.stdAddChar k).im = sin (k.val * (π / m)) := by
  have h := ZMod.stdAddChar_coe (N := 2*m) (k.val : ℤ)
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h, ← Complex.exp_ofReal_mul_I_im]
  push_cast
  congr 2
  ring

omit [NeZero (2*m)] in
private theorem sine_gap (hm : 3 ≤ m) {j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    sin (j * (π/m))^2 = sin (π/m)^2 ∨ 2*sin (π/m)^2 ≤ sin (j * (π/m))^2 := by
  have hd : 0 < (m : ℝ) := by exact_mod_cast show 0 < m by omega
  have hθ : 0 < π / (m : ℝ) := div_pos pi_pos hd
  have he : (m : ℝ) * (π / m) = π := mul_div_cancel₀ π hd.ne'
  by_cases hl : j = 1
  · left
    simp [hl]
  by_cases hr : j+1 = m
  · left
    have hr' : (j:ℝ)+1 = m := by exact_mod_cast hr
    rw [show (j:ℝ)*(π/m) = π-π/m by
      linarith only [he,congrArg (fun x => x*(π/m)) hr'],
      sin_pi_sub]
  right
  -- The interior indices lie between the second frequency and its reflection.
  have hlo : 2*(π/m) ≤ (j:ℝ)*(π/m) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast show 2 ≤ j by omega) hθ.le
  have hhi : (j:ℝ)*(π/m) ≤ π - 2*(π/m) := by
    have hj' : (j:ℝ)+2 ≤ m := by exact_mod_cast show j+2 ≤ m by omega
    linarith only [he,mul_le_mul_of_nonneg_right hj' hθ.le]
  have hx : -(π/2) ≤ 2*(π/m) := by linarith only [pi_pos,hθ]
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le hx (by linarith only [hlo,hhi])
  rw [cos_two_mul] at hc
  apply le_trans (b := sin (2*(π/m))^2)
  · rw [sin_two_mul]
    linarith only [mul_nonneg hc (sq_nonneg (sin (π/m)))]
  apply pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
  by_cases hs : (j:ℝ)*(π/m) ≤ π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two hx hs hlo
  rw [← sin_pi_sub ((j:ℝ)*(π/m))]
  exact sin_le_sin_of_le_of_le_pi_div_two hx (by linarith only [hs]) (by linarith only [hhi])

private theorem symbol_gap (hm : 3 ≤ m) (k : ZMod (2*m)) (hk : 2 * k ≠ 0) :
    (ZMod.stdAddChar k).im^2 = sin (π/m)^2 ∨
      2*sin (π/m)^2 ≤ (ZMod.stdAddChar k).im^2 := by
  have h0 : k.val ≠ 0 := by
    intro h
    apply hk
    rw [← ZMod.natCast_zmod_val k, h, Nat.cast_zero, mul_zero]
  have h1 : k.val ≠ m := by
    intro h
    apply hk
    rw [← ZMod.natCast_zmod_val k, h]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2*m)
  rw [symbol_im]
  by_cases hj : k.val < m
  · exact sine_gap hm (by omega) hj
  have hd : 0 < (m : ℝ) := by exact_mod_cast show 0 < m by omega
  have ht : (k.val : ℝ) * (π / m) = ((k.val - m : ℕ) : ℝ) * (π / m) + π := by
    rw [Nat.cast_sub (le_of_not_gt hj), sub_mul, mul_div_cancel₀ π hd.ne', sub_add_cancel]
  rw [ht, sin_add_pi, neg_sq]
  exact sine_gap hm (by omega) (by have := k.val_lt; omega)


/-- The centered difference on a parity-balanced site field has a uniform
lower singular value sin(π/m). Both zero-frequency constraints are essential. -/
theorem poincare (hm : 3 ≤ m) {f : Field m} (hf : Balanced f) :
    sin (π/m)^2 * (f ⬝ᵥ f) ≤ C f ⬝ᵥ C f := by
  have bound (k : ZMod (2*m)) :
      sin (π/m)^2 * Complex.normSq (coeff f k) ≤ Complex.normSq (coeff (C f) k) := by
    by_cases hk : 2 * k = 0
    · rw [null_coeff hf hk, map_zero, mul_zero]
      exact Complex.normSq_nonneg _
    rw [coeff_C, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_I, mul_one, ← sq]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    rcases symbol_gap hm k hk with h|h <;> linarith only [h,sq_nonneg (sin (π/m))]
  have hn : (0 : ℝ) < ((2*m : ℕ) : ℝ) := by
    exact_mod_cast show 0 < 2*m by omega
  apply le_of_mul_le_mul_left _ hn
  rw [mul_left_comm, ← parseval, ← parseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => bound k

/-- Every positive singular frequency is the fundamental frequency or has
at least twice its squared value. No balance hypothesis is needed. -/
theorem second_gap (hm : 3 ≤ m) {s : ℝ} (hp : 0 < s) {f : Field m} (hf : f ≠ 0)
    (he : C (C f) = (-s^2) • f) :
    s = sin (π/m) ∨ 2*sin (π/m)^2 ≤ s^2 := by
  have hb : Balanced f := by
    intro p
    have h := balanced_centered_difference (C f) p
    rw [he] at h
    apply (mul_eq_zero.mp (show -s^2 * _ = 0 from ?_)).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero _ hp.ne'))
    simpa [Finset.mul_sum,mul_ite] using h
  obtain ⟨k,hk⟩ : ∃ k, coeff f k ≠ 0 := by
    by_contra! hz
    have h := parseval f
    simp only [hz,map_zero,Finset.sum_const_zero] at h
    have hm' : 0 < ((2*m : ℕ) : ℝ) := by exact_mod_cast show 0 < 2*m by omega
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    have hpos : 0 < f ⬝ᵥ f := Finset.sum_pos' (fun j _ => mul_self_nonneg (f j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
    exact (mul_pos hm' hpos).ne h
  have hscale : coeff ((-s^2) • f) k = ((-s^2:ℝ):ℂ) * coeff f k := by
    rw [coeff,coeff,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    ring
  -- A single nonzero Fourier coefficient identifies the eigenvalue.
  have hs : s^2 = (ZMod.stdAddChar k).im^2 := by
    have h := congrArg (fun v => coeff v k) he
    rw [coeff_C,coeff_C,hscale,← mul_assoc] at h
    have a := mul_right_cancel₀ hk h
    apply Complex.ofReal_injective
    push_cast at a ⊢
    linear_combination a - (↑(ZMod.stdAddChar k).im : ℂ)^2 * Complex.I_sq
  rcases symbol_gap hm k (fun h => hk (null_coeff hb h)) with h|h
  · left
    have hm' : (1:ℝ) < m := by exact_mod_cast show 1 < m by omega
    have hr := sin_pos_of_pos_of_lt_pi (by positivity : 0 < π/m) (div_lt_self pi_pos hm')
    exact (sq_eq_sq₀ hp.le hr.le).mp (hs.trans h)
  · exact Or.inr (hs.symm ▸ h)

end
end Mhd.Kyp.Hall.Model.Cycle
