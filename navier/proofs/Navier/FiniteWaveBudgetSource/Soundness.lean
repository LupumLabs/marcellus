import Navier.FiniteWaveBudgetSource.Generated
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Navier.FiniteWaveBudgetSource

open Aeneas.Std Aeneas.Std.Result NavierFiniteWaveBudgetSource

/-- The real value represented by one word of the ledger. -/
noncomputable def decode (word : U64) : ℝ := (word.val : ℝ) / 1000000000000

/-- The report's scalar finite-response budget, for positive shifted poles. -/
noncomputable def eta (c sigma mu t CR y r a : ℝ) : ℝ :=
  CR * y / (c - sigma) * (1 + t / (mu - sigma)) +
    (a + CR * r / (c - sigma)) / (mu - sigma)

private abbrev widen (word : U64) : U128 := UScalar.cast .U128 word

private theorem scale_val : FINITE_WAVE_SCALE.val = 1000000000000 := by
  unfold FINITE_WAVE_SCALE
  rfl

private theorem bind_ok {α β : Type} {op : Result α} {next : α → Result β}
    {output : β} (call : (op >>= next) = .ok output) :
    ∃ value, op = .ok value ∧ next value = .ok output := by
  cases op <;> simp_all

private theorem cross_products_vals {o : FiniteWaveOperands} {left right : U128}
    (call : cross_products o = .ok (some (left, right))) :
    let cGap := o.c.val - o.sigma.val
    let muGap := o.mu.val - o.sigma.val
    left.val = o.return_bound.val * o.response_norm.val * (muGap + o.t.val) +
      1000000000000 * o.mean_error.val * cGap +
      1000000000000 * o.return_bound.val * o.full_defect.val ∧
    right.val = 1000000000000 * cGap * muGap := by
  dsimp only
  simp only [cross_products, lift, bind_tc_ok] at call
  generalize hcGap : U128.checked_sub (widen o.c) (widen o.sigma) = cChoice at call
  cases cChoice
  · cases Result.ok.inj call
  rename_i cGap
  dsimp only at call
  generalize hmuGap : U128.checked_sub (widen o.mu) (widen o.sigma) = muChoice at call
  cases muChoice
  · cases Result.ok.inj call
  rename_i muGap
  dsimp only at call
  obtain ⟨factor, hFactor, call⟩ := bind_ok call
  obtain ⟨responsePair, hResponsePair, call⟩ := bind_ok call
  obtain ⟨meanPair, hMeanPair, call⟩ := bind_ok call
  obtain ⟨defectPair, hDefectPair, call⟩ := bind_ok call
  obtain ⟨rightPair, hRightPair, call⟩ := bind_ok call
  generalize hResponse : U128.checked_mul responsePair factor = responseChoice at call
  cases responseChoice
  · cases Result.ok.inj call
  rename_i response
  dsimp only at call
  generalize hMean : U128.checked_mul meanPair cGap = meanChoice at call
  cases meanChoice
  · cases Result.ok.inj call
  rename_i mean
  dsimp only at call
  generalize hDefect : U128.checked_mul defectPair (widen o.full_defect) = defectChoice at call
  cases defectChoice
  · cases Result.ok.inj call
  rename_i defect
  dsimp only at call
  generalize hPartial : U128.checked_add response mean = partialChoice at call
  cases partialChoice
  · cases Result.ok.inj call
  rename_i partialWord
  dsimp only at call
  generalize hLeft : U128.checked_add partialWord defect = leftChoice at call
  cases leftChoice
  · cases Result.ok.inj call
  dsimp only at call
  generalize hRight : U128.checked_mul rightPair muGap = rightChoice at call
  cases rightChoice
  · cases Result.ok.inj call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok.inj call))
  have vc := U128.checked_sub_bv_spec (widen o.c) (widen o.sigma)
  have vmu := U128.checked_sub_bv_spec (widen o.mu) (widen o.sigma)
  have vf := UScalar.add_equiv muGap (widen o.t)
  have vy := UScalar.mul_equiv (widen o.return_bound) (widen o.response_norm)
  have va := UScalar.mul_equiv FINITE_WAVE_SCALE (widen o.mean_error)
  have vr := UScalar.mul_equiv FINITE_WAVE_SCALE (widen o.return_bound)
  have vd := UScalar.mul_equiv FINITE_WAVE_SCALE cGap
  have vResponse := U128.checked_mul_bv_spec responsePair factor
  have vMean := U128.checked_mul_bv_spec meanPair cGap
  have vDefect := U128.checked_mul_bv_spec defectPair (widen o.full_defect)
  have vPartial := U128.checked_add_bv_spec response mean
  have vLeft := U128.checked_add_bv_spec partialWord defect
  have vRight := U128.checked_mul_bv_spec rightPair muGap
  change UScalar.mul _ _ = .ok _ at hResponsePair hMeanPair hDefectPair hRightPair
  rw [hcGap] at vc
  rw [hmuGap] at vmu
  rw [hFactor] at vf
  rw [hResponsePair] at vy
  rw [hMeanPair] at va
  rw [hDefectPair] at vr
  rw [hRightPair] at vd
  rw [hResponse] at vResponse
  rw [hMean] at vMean
  rw [hDefect] at vDefect
  rw [hPartial] at vPartial
  rw [hLeft] at vLeft
  rw [hRight] at vRight
  simp only [vLeft.2.1, vRight.2.1, vPartial.2.1, vResponse.2.1, vMean.2.1, vDefect.2.1,
    vd.2.1, vr.2.1, va.2.1, vy.2.1, vf.2.1, vmu.2.1, vc.2.1, U64.cast_U128_val_eq,
    scale_val, and_self]

private theorem accepted_words {o : FiniteWaveOperands}
    (accepted : check_finite_wave o = .ok .Accepted) :
    o.sigma.val < o.c.val ∧ o.sigma.val < o.mu.val ∧
    (o.return_bound.val * o.response_norm.val * (o.mu.val - o.sigma.val + o.t.val) +
      1000000000000 * o.mean_error.val * (o.c.val - o.sigma.val) +
      1000000000000 * o.return_bound.val * o.full_defect.val <
      1000000000000 * (o.c.val - o.sigma.val) * (o.mu.val - o.sigma.val)) := by
  unfold check_finite_wave at accepted
  by_cases hc : o.c ≤ o.sigma
  · simp only [ge_iff_le, if_pos hc] at accepted
    cases Result.ok.inj accepted
  simp only [ge_iff_le, if_neg hc] at accepted
  by_cases hmu : o.mu ≤ o.sigma
  · simp only [if_pos hmu] at accepted
    cases Result.ok.inj accepted
  simp only [if_neg hmu] at accepted
  obtain ⟨products, called, accepted⟩ := bind_ok accepted
  cases products with
  | none => cases Result.ok.inj accepted
  | some pair =>
    obtain ⟨left, right⟩ := pair
    by_cases hlt : left < right
    · obtain ⟨leftVal, rightVal⟩ := cross_products_vals called
      refine ⟨lt_of_not_ge fun h => hc ((UScalar.le_equiv _ _).mpr h),
        lt_of_not_ge fun h => hmu ((UScalar.le_equiv _ _).mpr h), ?_⟩
      rw [← leftVal, ← rightVal]
      exact (UScalar.lt_equiv _ _).mp hlt
    · have refused : ok FiniteWaveDecision.InsufficientMargin = ok FiniteWaveDecision.Accepted := by
        change (if left < right then ok FiniteWaveDecision.Accepted else
          ok FiniteWaveDecision.InsufficientMargin) = _ at accepted
        simpa only [if_neg hlt] using accepted
      cases Result.ok.inj refused

private theorem eta_scaled {d c s m t CR y r a : ℝ} (hd : 0 < d) (hc : s < c)
    (hm : s < m) :
    eta (c / d) (s / d) (m / d) (t / d) (CR / d) (y / d) (r / d) (a / d) *
      (d * (c - s) * (m - s)) =
    CR * y * (m - s + t) + d * a * (c - s) + d * CR * r := by
  simp only [eta, ← sub_div]
  field_simp [hd.ne', (sub_pos.mpr hc).ne', (sub_pos.mpr hm).ne']
  ring

/-- Success of the generated Rust checker entails the exact real budget and both strict poles. -/
theorem check_finite_wave_sound {o : FiniteWaveOperands}
    (accepted : check_finite_wave o = .ok .Accepted) :
    decode o.sigma < min (decode o.c) (decode o.mu) ∧
      eta (decode o.c) (decode o.sigma) (decode o.mu) (decode o.t) (decode o.return_bound)
        (decode o.response_norm) (decode o.full_defect) (decode o.mean_error) < 1 := by
  obtain ⟨hc, hmu, integerComparison⟩ := accepted_words accepted
  have hc' : (o.sigma.val : ℝ) < o.c.val := Nat.cast_lt.mpr hc
  have hmu' : (o.sigma.val : ℝ) < o.mu.val := Nat.cast_lt.mpr hmu
  have hd : (0 : ℝ) < 1000000000000 := by norm_num
  constructor
  · rw [lt_min_iff]
    exact ⟨div_lt_div_of_pos_right hc' hd, div_lt_div_of_pos_right hmu' hd⟩
  · have comparison := Nat.cast_lt (α := ℝ) |>.mpr integerComparison
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hc.le,
      Nat.cast_sub hmu.le] at comparison
    have positive := mul_pos (mul_pos hd (sub_pos.mpr hc')) (sub_pos.mpr hmu')
    apply (mul_lt_mul_iff_of_pos_right positive).mp
    simpa only [decode, eta_scaled hd hc' hmu', one_mul] using comparison

end Navier.FiniteWaveBudgetSource
