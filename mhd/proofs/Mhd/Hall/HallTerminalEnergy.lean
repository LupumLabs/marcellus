import Mhd.Joule.ChannelTrajectoryEnergy
import Mhd.Hall.NativeHallGuide
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conditional Hall terminal error from covered time integrals

The one-sided growth rate and residual work must control the same compared
trajectories. The bound uses their integrals over the whole window.
-/

namespace Mhd.HallTerminalEnergy

open Filter MeasureTheory Set

private theorem absolutelyContinuous_exp {a b : ℝ} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨upper, hupper⟩ := hf.exists_bound
  have hmap : MapsTo f (uIcc a b) (Icc (-upper) upper) := by
    intro t ht
    exact abs_le.mp (hupper t ht)
  obtain ⟨_, hK⟩ := Real.contDiff_exp.contDiffOn.exists_lipschitzOnWith
    (n := 1) one_ne_zero (convex_Icc (-upper) upper) isCompact_Icc
  change AbsolutelyContinuousOnInterval (Real.exp ∘ f) a b
  exact ChannelTrajectoryEnergy.absolutelyContinuous_comp_lipschitzOnWith
    (X := ℝ) (Y := ℝ) (f := f) (g := Real.exp) (s := Icc (-upper) upper) hf hK hmap

/-- For a squared error with one-sided growth rate `rate` and a nonnegative
residual work envelope, keep the two full-window integrals distinct. -/
theorem terminal_energy_le {a b : ℝ} (hab : a ≤ b)
    {energy rate work : ℝ → ℝ}
    (henergy : AbsolutelyContinuousOnInterval energy a b)
    (hrate : IntervalIntegrable rate volume a b)
    (hwork : IntervalIntegrable work volume a b)
    (hrate_nonneg : ∀ t ∈ Icc a b, 0 ≤ rate t)
    (hwork_nonneg : ∀ t ∈ Icc a b, 0 ≤ work t)
    (hderiv : ∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv energy t ≤ 2 * rate t * energy t + 2 * work t) :
    energy b ≤ Real.exp (2 * ∫ t in a..b, rate t) *
      (energy a + 2 * ∫ t in a..b, work t) := by
  let accumulated (t : ℝ) := ∫ s in a..t, rate s
  let weight (t : ℝ) := Real.exp (-2 * accumulated t)
  let weighted (t : ℝ) := weight t * energy t
  have hweight_ac : AbsolutelyContinuousOnInterval weight a b :=
    absolutelyContinuous_exp
      ((hrate.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul (-2))
  have hac : AbsolutelyContinuousOnInterval weighted a b := hweight_ac.fun_mul henergy
  have hweighted_deriv : deriv weighted ≤ᵐ[volume.restrict (Icc a b)] fun t => 2 * work t := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [henergy.ae_differentiableAt, hrate.ae_hasDerivAt_integral, hderiv]
      with t hdiff hintegral hd ht
    have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
    have hp := (hintegral ht' a left_mem_uIcc).const_mul (-2)
    have hq : HasDerivAt weighted
        (weight t * (-2 * rate t) * energy t + weight t * deriv energy t) t :=
      hp.exp.mul (hdiff ht').hasDerivAt
    have hweight_le : weight t ≤ 1 := by
      have hinter : 0 ≤ accumulated t := intervalIntegral.integral_nonneg ht.1
        (fun s hs => hrate_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
      change Real.exp (-2 * accumulated t) ≤ 1
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hfactor : 0 ≤ weight t := Real.exp_nonneg _
    have hsplit : deriv weighted t = weight t * (deriv energy t - 2 * rate t * energy t) := by
      rw [hq.deriv]
      ring
    rw [hsplit]
    calc
      _ ≤ weight t * (2 * work t) := mul_le_mul_of_nonneg_left
        (by linarith only [hd ht]) hfactor
      _ ≤ 2 * work t := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hweight_le (mul_nonneg zero_le_two (hwork_nonneg t ht))
  have htotal := intervalIntegral.integral_mono_ae_restrict hab
    hac.intervalIntegrable_deriv (hwork.const_mul 2) hweighted_deriv
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at htotal
  have hinitial : weighted a = energy a := by simp [weighted, weight, accumulated]
  rw [hinitial, sub_le_iff_le_add] at htotal
  change Real.exp (-2 * accumulated b) * energy b ≤ _ at htotal
  rw [show -2 * accumulated b = -(2 * accumulated b) by ring, Real.exp_neg] at htotal
  have hb := (inv_mul_le_iff₀ (Real.exp_pos (2 * accumulated b))).1 htotal
  simpa only [accumulated, mul_comm (Real.exp _), add_comm (energy a)] using hb

/-- Aligned starts and admitted growth and residual-work totals give the
terminal squared-error allowance used by the endpoint decision. -/
theorem aligned_terminal_energy_le {a b M I : ℝ} (hab : a ≤ b)
    {energy rate work : ℝ → ℝ}
    (henergy : AbsolutelyContinuousOnInterval energy a b)
    (hrate : IntervalIntegrable rate volume a b)
    (hwork : IntervalIntegrable work volume a b)
    (hrate_nonneg : ∀ t ∈ Icc a b, 0 ≤ rate t)
    (hwork_nonneg : ∀ t ∈ Icc a b, 0 ≤ work t)
    (hderiv : ∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv energy t ≤ 2 * rate t * energy t + 2 * work t)
    (haligned : energy a = 0)
    (hM : (∫ t in a..b, rate t) ≤ M) (hI : (∫ t in a..b, work t) ≤ I) :
    energy b ≤ 2 * Real.exp (2 * M) * I := by
  have h := terminal_energy_le hab henergy hrate hwork hrate_nonneg hwork_nonneg hderiv
  rw [haligned, zero_add] at h
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM zero_le_two)
  have hwork_nonneg' := intervalIntegral.integral_nonneg (μ := volume) hab hwork_nonneg
  calc
    _ ≤ _ := h
    _ ≤ Real.exp (2 * M) * (2 * I) :=
      mul_le_mul hexp (mul_le_mul_of_nonneg_left hI zero_le_two)
        (mul_nonneg zero_le_two hwork_nonneg') (Real.exp_nonneg _)
    _ = _ := by ring

section Native

open Mhd.HallAdjoint (dot hallCross)
open Mhd.HallAdjoint.Periodic (pair)
open Mhd.NativeHallGuide
open scoped BigOperators

variable {Site : Type*} [Fintype Site]

private noncomputable def gatheredCurrent (grid : Grid Site) (x : Density Site) : Density Site :=
  gatherEdges grid (current grid x)

private noncomputable def gatheredMagnetic (grid : Grid Site) (x : Density Site) : Density Site :=
  gatherEdges grid (pairing grid x)

/-- Only the comparator current remains in the quadratic growth form. -/
noncomputable def growthForm (grid : Grid Site) (k : Site → ℝ) (y e : Density Site) : ℝ :=
  -metricPair grid (gatheredCurrent grid e)
    (fun q => hallCross (k q) (gatheredCurrent grid y q) (gatheredMagnetic grid e q))

/-- Tested against the difference, the Hall tangent difference cancels
the term that contains its own gathered current in the cross product. -/
theorem native_hall_difference_work (grid : Grid Site) (k : Site → ℝ)
    (x y : Density Site) :
    metricPair grid (x - y)
      (curl grid (electricField grid k y) - curl grid (electricField grid k x)) =
      growthForm grid k y (x - y) := by
  rw [← map_sub, curl_adjoint]
  unfold electricField
  rw [← map_sub, scatter_adjoint]
  unfold growthForm metricPair pair
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  have hU : gatheredCurrent grid (x - y) q =
      gatheredCurrent grid x q - gatheredCurrent grid y q := by simp [gatheredCurrent]
  have hT : gatheredMagnetic grid (x - y) q =
      gatheredMagnetic grid x q - gatheredMagnetic grid y q := by simp [gatheredMagnetic]
  change dot (gatheredCurrent grid (x - y) q)
    (hallCross (k q) (gatheredCurrent grid y q) (gatheredMagnetic grid y q) -
      hallCross (k q) (gatheredCurrent grid x q) (gatheredMagnetic grid x q)) =
      -dot (gatheredCurrent grid (x - y) q)
        (hallCross (k q) (gatheredCurrent grid y q) (gatheredMagnetic grid (x - y) q))
  rw [hU, hT]
  dsimp only [dot, hallCross, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem metricPair_add_right (grid : Grid Site) (x u v : Density Site) :
    metricPair grid x (u + v) = metricPair grid x u + metricPair grid x v := by
  unfold metricPair pair
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [Pi.add_apply, dot, Prod.fst_add, Prod.snd_add]
  ring

private theorem metricPair_self_hasDerivAt (grid : Grid Site) {t : ℝ}
    {path : ℝ → Density Site} {tangent : Density Site}
    (h : ∀ q, HasDerivAt (fun s => path s q) (tangent q) t) :
    HasDerivAt (fun s => metricPair grid (path s) (path s))
      (2 * metricPair grid (path t) tangent) t := by
  have siteDerivative (q : Site) :
      HasDerivAt (fun s => dot (path s q) (path s q)) (2 * dot (path t q) (tangent q)) t := by
    have hx : HasDerivAt (fun s => (path s q).1) (tangent q).1 t := by
      simpa using (h q).hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun s => (path s q).2.1) (tangent q).2.1 t := by
      simpa using (h q).hasFDerivAt.snd.fst.hasDerivAt
    have hz : HasDerivAt (fun s => (path s q).2.2) (tangent q).2.2 t := by
      simpa using (h q).hasFDerivAt.snd.snd.hasDerivAt
    exact (((hx.mul hx).add (hy.mul hy)).add (hz.mul hz)).congr_deriv (by
      unfold dot
      ring)
  have sumDerivative := (HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) =>
    siteDerivative q).const_mul grid.volume
  exact sumDerivative.congr_deriv (by
    simp only [metricPair, pair, ← Finset.mul_sum]
    ring)

/-- An aligned native comparison with full-window growth and work envelopes
has a terminal squared-error budget. Bound the absolute pairing of the
actual error and forcing at each time, for example with curl-dual witnesses. -/
theorem native_aligned_terminal_energy_le (grid : Grid Site) (k : Site → ℝ)
    {a b M I : ℝ} (hab : a ≤ b) {x y forcing : ℝ → Density Site} {rate work : ℝ → ℝ}
    (henergy : AbsolutelyContinuousOnInterval
      (fun t => metricPair grid (x t - y t) (x t - y t)) a b)
    (hrate : IntervalIntegrable rate volume a b) (hwork : IntervalIntegrable work volume a b)
    (hrate_nonneg : ∀ t ∈ Icc a b, 0 ≤ rate t)
    (hwork_nonneg : ∀ t ∈ Icc a b, 0 ≤ work t)
    (hdifference : ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ q : Site,
      HasDerivAt (fun s => (x s - y s) q)
        ((curl grid (electricField grid k (y t)) -
          curl grid (electricField grid k (x t)) + forcing t) q) t)
    (hgrowth : ∀ t ∈ Icc a b,
      growthForm grid k (y t) (x t - y t) ≤ rate t * metricPair grid (x t - y t) (x t - y t))
    (hforcing : ∀ t ∈ Icc a b, |metricPair grid (x t - y t) (forcing t)| ≤ work t)
    (haligned : x a = y a)
    (hM : (∫ t in a..b, rate t) ≤ M) (hI : (∫ t in a..b, work t) ≤ I) :
    metricPair grid (x b - y b) (x b - y b) ≤ 2 * Real.exp (2 * M) * I := by
  apply aligned_terminal_energy_le hab henergy hrate hwork hrate_nonneg hwork_nonneg
    ?_ ?_ hM hI
  · filter_upwards [hdifference] with t hd ht
    rw [(metricPair_self_hasDerivAt grid (hd ht)).deriv, metricPair_add_right,
      native_hall_difference_work]
    have hWork := (le_abs_self _).trans (hforcing t ht)
    linarith only [hgrowth t ht, hWork]
  · simp [haligned, metricPair, pair, dot]

end Native

/-- info: 'Mhd.HallTerminalEnergy.native_hall_difference_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_hall_difference_work

/-- info: 'Mhd.HallTerminalEnergy.native_aligned_terminal_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_aligned_terminal_energy_le

end Mhd.HallTerminalEnergy
