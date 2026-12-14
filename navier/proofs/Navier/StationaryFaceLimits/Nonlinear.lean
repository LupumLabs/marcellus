import Navier.StationaryFaceLimits.Controls
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.StdBasis

/-! Unequal normal slopes can distinguish approaches with the same eventual signs for every
fixed homogeneous linear test on the shared input vector. -/

namespace Navier.StationaryFaceLimits

open Filter Set
open scoped Topology
open SignType (sign)
open FirstGateTransferSource (AffineFlow)

noncomputable section

private theorem exp_neg_derivative (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
  simpa using (hasDerivAt_id s).neg.exp

/-- Integrating the elementary exponential lower bound once gives a quadratic upper bound. -/
theorem exp_neg_le_quadratic {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  let gap := fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have derivative (x : ℝ) : HasDerivAt gap (-1 + x + Real.exp (-x)) x := by
    have h := (((hasDerivAt_id x).const_sub 1).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub (exp_neg_derivative x)
    apply h.congr_deriv
    norm_num
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) s)
    (fun x _ => (derivative x).continuousAt.continuousWithinAt)
    (fun x _ => (derivative x).hasDerivWithinAt)
    (fun x _ => by linarith [Real.one_sub_le_exp_neg x])
  have bound : gap 0 ≤ gap s := mono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  simp [gap] at bound
  linarith

/-- Integrating the quadratic upper bound gives the cubic lower bound. -/
theorem exp_neg_ge_cubic {s : ℝ} (hs : 0 ≤ s) :
    1 - s + s ^ 2 / 2 - s ^ 3 / 6 ≤ Real.exp (-s) := by
  let gap := fun x : ℝ => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have derivative (x : ℝ) : HasDerivAt gap (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := by
    have h := (exp_neg_derivative x).sub
      ((((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).sub
        (((hasDerivAt_id x).pow 3).div_const 6))
    apply h.congr_deriv
    norm_num
    ring
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) s)
    (fun x _ => (derivative x).continuousAt.continuousWithinAt)
    (fun x _ => (derivative x).hasDerivWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact sub_nonneg.mpr (exp_neg_le_quadratic hx.1.le))
  have bound : gap 0 ≤ gap s := mono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  simpa [gap] using bound

def nonlinearResidual (c s : ℝ) : ℝ := 2 * Real.exp (-s) - 2 + 2 * s + c * s ^ 2

theorem nonlinear_residual_margins {s : ℝ} (positive : 0 < s) (small : s ≤ 1 / 4) :
    0 < (5 / 12 : ℝ) * s ^ 2 ∧
    (5 / 12 : ℝ) * s ^ 2 ≤ nonlinearResidual (-1 / 2) s ∧
    nonlinearResidual (-3 / 2) s ≤ -(s ^ 2 / 2) ∧ -(s ^ 2 / 2) < 0 := by
  refine ⟨by positivity, ?_, ?_, neg_lt_zero.mpr (div_pos (by positivity) (by norm_num))⟩
  · unfold nonlinearResidual
    nlinarith only [exp_neg_ge_cubic positive.le,
      mul_nonneg (sq_nonneg s) (sub_nonneg.mpr small)]
  · unfold nonlinearResidual
    linarith only [exp_neg_le_quadratic positive.le]

/-- A continuous real function with nonzero value at zero has constant sign in a neighborhood. -/
private theorem eventual_sign_of_nonzero {f : ℝ → ℝ} (continuous : ContinuousAt f 0)
    (nonzero : f 0 ≠ 0) : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), sign (f s) = sign (f 0) := by
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · have tail : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), f s < 0 :=
      (continuous.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds neg)
    exact tail.mono fun _ h => (sign_neg h).trans (sign_neg neg).symm
  · have tail : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < f s :=
      (continuous.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds pos)
    exact tail.mono fun _ h => (sign_pos h).trans (sign_pos pos).symm

theorem same_eventual_quadratic_sign (a b c d : ℝ) (quad : sign c = sign d) :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      sign (a + b * s + c * s ^ 2) = sign (a + b * s + d * s ^ 2) := by
  have positive : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := eventually_mem_nhdsWithin
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      exact positive.mono fun s _ => by simp only [zero_mul, add_zero, zero_add, sign_mul, quad]
    have sides (e : ℝ) : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), sign (b + e * s) = sign b := by
      have continuous : Continuous (fun s : ℝ => b + e * s) :=
        continuous_const.add (continuous_const.mul continuous_id)
      simpa using eventual_sign_of_nonzero continuous.continuousAt (by simpa using hb)
    filter_upwards [sides c, sides d] with s h₁ h₂
    rw [show 0 + b * s + c * s ^ 2 = (b + c * s) * s by ring,
      show 0 + b * s + d * s ^ 2 = (b + d * s) * s by ring, sign_mul, sign_mul, h₁, h₂]
  · have sides (e : ℝ) : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), sign (a + b * s + e * s ^ 2) = sign a := by
      have continuous : Continuous (fun s : ℝ => a + b * s + e * s ^ 2) :=
        (continuous_const.add (continuous_const.mul continuous_id)).add
          (continuous_const.mul (continuous_id.pow 2))
      simpa using eventual_sign_of_nonzero continuous.continuousAt (by simpa using ha)
    exact (sides c).mp ((sides d).mono fun _ hd hc => hc.trans hd.symm)

def nonlinearInput (c s : ℝ) : Fin 4 → ℝ := ![-s, 1, -1 + 2 * s + c * s ^ 2, 0]

theorem nonlinear_input_linear_query (L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c s : ℝ) :
    let A := L (Pi.basisFun ℝ (Fin 4) 0)
    let B := L (Pi.basisFun ℝ (Fin 4) 1)
    let C := L (Pi.basisFun ℝ (Fin 4) 2)
    L (nonlinearInput c s) = (B - C) + (-A + 2 * C) * s + (c * C) * s ^ 2 := by
  dsimp only
  conv_lhs => rw [← (Pi.basisFun ℝ (Fin 4)).sum_repr (nonlinearInput c s)]
  simp [Fin.sum_univ_succ, nonlinearInput]
  ring

theorem eventual_linear_signs_equal (L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      sign (L (nonlinearInput (-1 / 2) s)) = sign (L (nonlinearInput (-3 / 2) s)) := by
  let b := Pi.basisFun ℝ (Fin 4)
  have quadratic : sign ((-1 / 2 : ℝ) * L (b 2)) = sign ((-3 / 2 : ℝ) * L (b 2)) := by
    rw [sign_mul, sign_mul, sign_neg (by norm_num : (-1 / 2 : ℝ) < 0),
      sign_neg (by norm_num : (-3 / 2 : ℝ) < 0)]
  have same := same_eventual_quadratic_sign (L (b 1) - L (b 2)) (-L (b 0) + 2 * L (b 2))
    _ _ quadratic
  simpa only [nonlinear_input_linear_query] using same

/-- Every fixed finite collection of linear tests agrees below a common positive cutoff. -/
theorem finite_linear_tests {ι : Type*} [Finite ι] (test : ι → (Fin 4 → ℝ) →ₗ[ℝ] ℝ) :
    ∃ d > 0, ∀ s ∈ Ioo (0 : ℝ) d, ∀ i,
      sign (test i (nonlinearInput (-1 / 2) s)) = sign (test i (nonlinearInput (-3 / 2) s)) :=
  (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (eventually_all.2 (fun i => eventual_linear_signs_equal (test i)))

def nonlinearFirst (s : ℝ) : Panel where
  left := 0
  right := 1
  axial _ := ⟨1, 1⟩
  lateral side := ⟨0, side.choose (-1) (-2)⟩
  flux := s
  normalSlope side := side.choose 0 1

def nonlinearSecondFlux (c s : ℝ) : ℝ := s * (-1 + 2 * s + c * s ^ 2)

def nonlinearPanels (c s : ℝ) : List Panel :=
  [nonlinearFirst s, constantPanel 1 3 2 2 0 0 (nonlinearSecondFlux c s), constantPanel 3 5 2 2 0 1 0]

def nonlinearLaunch (s : ℝ) : State := (0, 0, -(s * s))

private def normalAtFirstExit (s : ℝ) : ℝ := s * (2 * Real.exp (-s) - 1)

private theorem first_exit_pos {s : ℝ} (positive : 0 < s) (small : s ≤ 1 / 4) :
    0 < normalAtFirstExit s :=
  mul_pos positive (by linarith [Real.one_sub_le_exp_neg s])

theorem nonlinear_first_pass {s : ℝ} (positive : 0 < s) (small : s ≤ 1 / 4) :
    (nonlinearFirst s).Pass (nonlinearLaunch s) (Real.log 2) (1, 0, normalAtFirstExit s) := by
  let p := nonlinearFirst s
  let a : Arc := ⟨p, .below, nonlinearLaunch s, s⟩
  let b : Arc := ⟨p, .above, a.finish, Real.log 2 - s⟩
  have below : a.finish = (Real.exp s - 1, 0, 0) := by
    simp [a, p, nonlinearFirst, nonlinearLaunch, Arc.finish, Arc.stateAt, Panel.normal,
      AffineFlow.rate, AffineFlow.evolve, State.x, State.y, State.z]
  have expLog : Real.exp (Real.log 2 - s) = 2 * Real.exp (-s) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have expCancel : Real.exp s * (2 * Real.exp (-s)) = 2 := by
    rw [← mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have above : b.finish = (1, 0, normalAtFirstExit s) := by
    change (Arc.mk (nonlinearFirst s) .above a.finish (Real.log 2 - s)).stateAt (Real.log 2 - s) = _
    rw [below]
    simp [nonlinearFirst, Arc.stateAt, Panel.normal, AffineFlow.rate, AffineFlow.evolve,
      State.x, State.y, State.z, expLog, normalAtFirstExit]
    nlinarith only [expCancel]
  have logLower := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at logLower
  have logGreater : s < Real.log 2 := by linarith
  have xMid : Real.exp s - 1 ≤ (1 : ℝ) := by
    have h := (Real.exp_lt_exp.mpr logGreater).le
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  have off : (nonlinearLaunch s).z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero positive.ne' positive.ne')
  have aValid : a.Valid := by
    refine ⟨positive, le_rfl, ?_, ?_, ?_, ?_, Or.inl off⟩
    · exact (congrArg State.x below).symm ▸ xMid
    · norm_num [a, p, nonlinearFirst, nonlinearLaunch, AffineFlow.rate, State.x]
    · change 0 ≤ -(-(s * s))
      simpa only [neg_neg] using mul_nonneg positive.le positive.le
    · change 0 ≤ -(a.finish.z)
      rw [below]
      norm_num
  have bValid : b.Valid := by
    refine ⟨sub_pos.mpr logGreater, ?_, (congrArg State.x above).le, ?_, ?_, ?_, Or.inr ?_⟩
    · change 0 ≤ a.finish.x
      rw [below]
      exact sub_nonneg.mpr (Real.one_le_exp positive.le)
    · change 0 < 1 + 1 * a.finish.x
      rw [below]
      simpa [State.x] using Real.exp_pos s
    · change 0 ≤ a.finish.z
      rw [below]
    · exact (congrArg State.z above).symm ▸ (first_exit_pos positive small).le
    · exact (congrArg State.z above).symm ▸ (first_exit_pos positive small).ne'
  have pass := Panel.Pass.cross (p := p) (side := .below) rfl off aValid (congrArg State.z below)
    positive bValid (congrArg State.x above)
  have time : s + (Real.log 2 - s) = Real.log 2 := by ring
  change p.Pass (nonlinearLaunch s) (s + (Real.log 2 - s)) b.finish at pass
  rwa [time, above] at pass

private theorem second_flux_neg {s c : ℝ} (positive : 0 < s) (small : s ≤ 1 / 4)
    (cneg : c < 0) : nonlinearSecondFlux c s < 0 := by
  apply mul_neg_of_pos_of_neg positive
  have term := mul_nonpos_of_nonpos_of_nonneg cneg.le (sq_nonneg s)
  linarith only [small, term]

private theorem normal_second_end (c s : ℝ) :
    normalAtFirstExit s + nonlinearSecondFlux c s = s * nonlinearResidual c s := by
  unfold normalAtFirstExit nonlinearSecondFlux nonlinearResidual
  ring

private theorem nonlinear_passes_stay {s : ℝ} (positive : 0 < s) (small : s ≤ 1 / 4) :
    Travel (nonlinearPanels (-1 / 2) s) (nonlinearLaunch s) (Real.log 2 + 2)
      (5, 1, s * nonlinearResidual (-1 / 2) s) := by
  have margins := nonlinear_residual_margins positive small
  have zpos : 0 < s * nonlinearResidual (-1 / 2) s :=
    mul_pos positive (margins.1.trans_le margins.2.1)
  have middle := constant_stay (left := 1) (right := 3) (vm := 2) (vp := 2) (wm := 0) (wp := 0)
    (q := nonlinearSecondFlux (-1 / 2) s) (y := 0) (z := normalAtFirstExit s) (h := 1)
    .above (by norm_num) (by norm_num) (first_exit_pos positive small)
    (by simpa only [mul_one, Side.orient_above, normal_second_end] using zpos.le) (by norm_num)
  simp only [Side.choose_above, add_zero, mul_one, normal_second_end] at middle
  have last := constant_stay (left := 3) (right := 5) (vm := 2) (vp := 2) (wm := 0) (wp := 1)
    (q := 0) (y := 0) (z := s * nonlinearResidual (-1 / 2) s) (h := 1)
    .above (by norm_num) (by norm_num) zpos (by simpa using zpos.le) (by norm_num)
  have travel := Travel.cons (nonlinear_first_pass positive small) (Travel.pair middle last)
  norm_num at travel
  simpa [nonlinearPanels, neg_div] using travel

private theorem nonlinear_passes_cross {s : ℝ} (positive : 0 < s) (small : s ≤ 1 / 4) :
    Travel (nonlinearPanels (-3 / 2) s) (nonlinearLaunch s) (Real.log 2 + 2)
      (5, 0, s * nonlinearResidual (-3 / 2) s) := by
  let c : ℝ := -3 / 2
  let q := nonlinearSecondFlux c s
  let z := normalAtFirstExit s
  let h := z / (-q)
  have qneg : q < 0 := second_flux_neg positive small (by norm_num [c])
  have zpos : 0 < z := first_exit_pos positive small
  have margins := nonlinear_residual_margins positive small
  have endneg : s * nonlinearResidual c s < 0 :=
    mul_neg_of_pos_of_neg positive (margins.2.2.1.trans_lt margins.2.2.2)
  have endEq : z + q = s * nonlinearResidual c s := normal_second_end c s
  have h0 : 0 < h := div_pos zpos (neg_pos.mpr qneg)
  have h1 : h < 1 := (div_lt_iff₀ (neg_pos.mpr qneg)).2 (by linarith only [endEq, endneg])
  have first : -(q * h) = z := by
    dsimp only [h]
    field_simp [qneg.ne]
  have last : q * (1 - h) = s * nonlinearResidual c s := by
    calc
      q * (1 - h) = -(q * h) + q := by ring
      _ = s * nonlinearResidual c s := first ▸ endEq
  have middle := (constant_cross (left := 1) (right := 3) (vm := 2) (vp := 2) (wm := 0) (wp := 0)
    (q := q) (y := 0) (h := h) (k := 1 - h) .above h0 (by linarith)
    (by norm_num) (by norm_num) (by simpa using neg_pos.mpr qneg) (by simp; ring)).1
  have total : h + (1 - h) = 1 := by ring
  simp only [Side.choose_above, Side.flip_above, Side.choose_below, zero_mul, add_zero,
    total, first, last] at middle
  have lastPass := constant_stay (left := 3) (right := 5) (vm := 2) (vp := 2) (wm := 0) (wp := 1)
    (q := 0) (y := 0) (z := s * nonlinearResidual c s) (h := 1)
    .below (by norm_num) (by norm_num) (neg_pos.mpr endneg) (by simpa using (neg_pos.mpr endneg).le)
    (by norm_num)
  change (constantPanel 1 3 2 2 0 0 (nonlinearSecondFlux c s)).Pass (1, 0, normalAtFirstExit s) 1
    (3, 0, s * nonlinearResidual c s) at middle
  have travel := Travel.cons (nonlinear_first_pass positive small) (Travel.pair middle lastPass)
  norm_num at travel
  simpa [nonlinearPanels, neg_div, c] using travel

/-- The opposite nonlinear signs survive into a final zero-flux panel and give opposite
first-finish labels, with strict lateral margins and finish strictly before the deadline. -/
theorem nonlinear_labels {s : ℝ} (positive : 0 < s) (small : s ≤ 1 / 4) :
    Reaches (nonlinearPanels (-1 / 2) s) (nonlinearLaunch s) 5 3 (3 / 4) (5 / 4) .hit ∧
    Reaches (nonlinearPanels (-3 / 2) s) (nonlinearLaunch s) 5 3 (3 / 4) (5 / 4) .low := by
  have logUpper := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1)
  have clock : Real.log 2 + 2 ≤ 3 := by linarith
  exact ⟨⟨by simp [nonlinearPanels], by norm_num, _, _, nonlinear_passes_stay positive small, rfl,
    classify_hit clock (by norm_num) (by norm_num)⟩,
    ⟨by simp [nonlinearPanels], by norm_num, _, _, nonlinear_passes_cross positive small, rfl, classify_low clock (by norm_num)⟩⟩

end

end Navier.StationaryFaceLimits
