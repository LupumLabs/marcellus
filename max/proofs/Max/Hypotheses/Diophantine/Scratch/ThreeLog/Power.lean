import Max.Arithmetic.PadicInterpolationDeterminant

/-! # Principal powers on the p-adic integers

The integral binomial deformation is a continuous character of the additive
group of exponents. Its congruence at one therefore extends to all exponents.
The argument uses the convergent Mahler expansion and density of natural
numbers. It also works at depth one for the prime two.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Power

open scoped Padic Topology
open PadicInt Filter Max.Arithmetic.PadicInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {p s : ℕ} [Fact p.Prime]

theorem continuous (hs : 0 < s) (b : ℤ_[p]) : Continuous (principalPower hs b) := by
  let a := (p : ℤ_[p]) ^ s * b
  have hn : ‖a‖ < 1 := by
    exact (norm_lt_one_iff_dvd _).mpr (dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') _)
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  have e : principalPower hs b = (mahlerSeries (fun n => a ^ n) : C(ℤ_[p], ℤ_[p])) := by
    funext z
    rw [principalPower_eq_tsum, mahlerSeries_apply ht]
    simp only [mahler_apply, smul_eq_mul, a]
  rw [e]
  exact ContinuousMap.continuous _

theorem add (hs : 0 < s) (b x y : ℤ_[p]) :
    principalPower hs b (x + y) = principalPower hs b x * principalPower hs b y := by
  have h := continuous hs b
  refine congrFun ((denseRange_natCast.prodMap denseRange_natCast).equalizer
    (h.comp (continuous_fst.add continuous_snd)) ((h.comp continuous_fst).mul
      (h.comp continuous_snd)) ?_) (x, y)
  funext ⟨m, n⟩
  simp only [Function.comp_apply, Prod.map_apply, Pi.add_apply, Pi.mul_apply,
    ← Nat.cast_add, principalPower_natCast, pow_add]

theorem zero (hs : 0 < s) (b : ℤ_[p]) : principalPower hs b 0 = 1 := by
  simpa using principalPower_natCast hs b 0

theorem unit (hs : 0 < s) (b z : ℤ_[p]) : IsUnit (principalPower hs b z) := by
  have e := add hs b z (-z)
  rw [add_neg_cancel, zero] at e
  exact (IsUnit.mul_iff.mp (e ▸ isUnit_one)).1

theorem norm_iff (V : ℕ) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ V ∣ z ↔ ‖z‖ ≤ (p : ℝ) ^ (-(V : ℤ)) := by
  rw [norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

/-- Congruence at one propagates for every continuous additive-to-multiplicative map. -/
theorem extend {V : ℕ} {f : ℤ_[p] → ℤ_[p]} (hc : Continuous f) (h₀ : f 0 = 1)
    (hm : ∀ x y, f (x + y) = f x * f y) (hu : (p : ℤ_[p]) ^ V ∣ f 1 - 1) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ V ∣ f z - 1 := by
  have nat (n : ℕ) : f n = f 1 ^ n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih => rw [Nat.cast_succ, hm, ih, pow_succ]
  rw [norm_iff]
  refine denseRange_natCast.induction_on z
    (isClosed_le (hc.sub continuous_const).norm continuous_const) ?_
  intro n
  rw [← norm_iff, nat]
  simpa only [one_pow] using hu.trans (sub_dvd_pow_sub_pow (f 1) 1 n)

theorem pivot {a : ℤ} (h : ¬(p : ℤ) ∣ a) : IsUnit (a : ℤ_[p]) := by
  by_contra bad
  exact h (norm_intCast_lt_one_iff.mp (not_isUnit_iff.mp bad))

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Power
