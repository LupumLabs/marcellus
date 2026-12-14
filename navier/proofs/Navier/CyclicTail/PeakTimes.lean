import Navier.Analysis.AnalyticSingular
import Navier.CyclicTail.PeakRigidity
import Mathlib.Order.Interval.Set.Infinite

/-!
# Finitely many exact transient peak times

At a fixed logarithmic level above the scalar background, hitting the
level forces a nonzero fixed vector for a compact analytic family. A
strictly lower observation rules out the identically singular case.
This argument neither orders the eigenvalues nor assumes a simple one.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

theorem gram_analytic (t : ℝ) :
    AnalyticAt ℝ (fun s => adjoint (weightedFlow s) * weightedFlow s) t := by
  have flow := weightedFlow_analytic t
  let starMap : Op →L[ℝ] Op := (starL' ℝ).toContinuousLinearMap
  exact (((starMap.analyticAt _).comp flow).fun_mul flow)

variable {r c a b t₀ : ℝ}

/-- On a compact interval, every level strictly above the scalar background
and above at least one observed gain is hit only finitely many times. -/
theorem rateScore_level_finite (above : ∀ t ∈ Set.Icc a b, (r - 1) * t < c)
    (h₀ : t₀ ∈ Set.Icc a b) (low : rateScore r t₀ < c) :
    {t ∈ Set.Icc a b | rateScore r t = c}.Finite := by
  let d (t : ℝ) := Real.exp (-(19 / 20) * t)
  let u (t : ℝ) := Real.exp (c - (r - 1 / 20) * t)
  let A (t : ℝ) : Op := (u t ^ 2 - d t ^ 2)⁻¹ •
    (adjoint (weightedFlow t) * weightedFlow t - d t ^ 2 • (1 : Op))
  have gap (t : ℝ) (ht : t ∈ Set.Icc a b) : d t < u t :=
    Real.exp_lt_exp.mpr (by linarith only [above t ht])
  have nz (t : ℝ) (ht : t ∈ Set.Icc a b) : u t ^ 2 - d t ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_pow_left₀ (gap t ht) (Real.exp_pos _).le (by decide : 2 ≠ 0))).ne'
  have an : AnalyticOnNhd ℝ A (Set.Icc a b) := by
    intro t ht
    have hd : AnalyticAt ℝ d t := (analyticAt_const.fun_mul analyticAt_id).rexp
    have hu : AnalyticAt ℝ u t :=
      (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).rexp
    exact (((hu.fun_pow 2).fun_sub (hd.fun_pow 2)).inv (nz t ht)).fun_smul
      ((gram_analytic t).fun_sub ((hd.fun_pow 2).fun_smul analyticAt_const))
  have test (t : ℝ) (ht : t ∈ Set.Icc a b) (x : Lattice) :
      A t x = x ↔ (adjoint (weightedFlow t) * weightedFlow t) x = u t ^ 2 • x := by
    rw [show A t x = (u t ^ 2 - d t ^ 2)⁻¹ •
          ((adjoint (weightedFlow t) * weightedFlow t) x - d t ^ 2 • x) from rfl,
      inv_smul_eq_iff₀ (nz t ht), sub_smul, sub_left_inj]
  have reg (x : Lattice) (hx : A t₀ x = x) : x = 0 := by
    by_contra ne
    have lt : ‖weightedFlow t₀‖ < u t₀ := (Real.log_lt_iff_lt_exp (weightedFlow_pos _)).mp
      (by unfold rateScore at low; linarith only [low])
    have h := (adjoint (weightedFlow t₀) * weightedFlow t₀).le_opNorm x
    rw [(test t₀ h₀ x).mp hx, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at h
    have le := (le_of_mul_le_mul_right h (norm_pos_iff.mpr ne)).trans (norm_mul_le _ _)
    rw [adjoint.norm_map, ← sq] at le
    exact (pow_lt_pow_left₀ lt (norm_nonneg _) (by decide : 2 ≠ 0)).not_ge le
  have hc (t : ℝ) (_ : t ∈ Set.Icc a b) : IsCompactOperator (A t) :=
    (gainMap_gram_compact t 20).smul (u t ^ 2 - d t ^ 2)⁻¹
  refine (Navier.Analysis.finite_fixed_parameters isCompact_Icc isPreconnected_Icc A an hc
    h₀ reg).subset ?_
  rintro t ⟨ht, hit⟩
  have eq : ‖weightedFlow t‖ = u t := by
    unfold rateScore at hit
    unfold u
    rw [show c - (r - 1 / 20) * t = Real.log ‖weightedFlow t‖ by linarith,
      Real.exp_log (weightedFlow_pos _)]
  obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (gainMap_finite t 20 ((gap t ht).trans_eq eq.symm)).1
  refine ⟨ht, x, ne, (test t ht x).mpr ?_⟩
  rw [← eq]
  exact Module.End.mem_eigenspace_iff.mp hx

private theorem background_le_score (r t : ℝ) : (r - 1) * t ≤ rateScore r t := by
  obtain ⟨u, hu, eq⟩ := gainMap_background t 20
  have h := (gainMap t 20).le_opNorm (u 0)
  rw [(eq 0).2, hu.1 0, mul_one] at h
  have le := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at le
  change _ ≤ Real.log ‖weightedFlow t‖ at le
  unfold rateScore
  linarith only [le]

private theorem score_split (r s t : ℝ) :
    rateScore r t ≤ rateScore r s + rateScore r (t - s) := by
  have h := Real.log_le_log (weightedFlow_pos _) (weightedFlow_submul s (t - s))
  rw [add_sub_cancel, Real.log_mul (weightedFlow_pos _).ne' (weightedFlow_pos _).ne'] at h
  unfold rateScore
  linarith only [h]

/-- One strict contraction suffices at any rate. In the borderline case
where the peak gain is one, a positive winning time would force a whole
interval of winners by submultiplicativity. -/
theorem ratePeakTimes_finite {T : ℝ} (pos : 0 < T) (term : rateScore r T < 0) :
    {t | RatePeakTime r t}.Finite := by
  have hr : r < 1 := by
    by_contra! h
    exact term.not_ge ((mul_nonneg (sub_nonneg.mpr h) pos.le).trans (background_le_score r T))
  have before (t : ℝ) (ht : RatePeakTime r t) : t < T := by
    by_contra! le
    linarith only [score_split r T t, term, ht.2 _ (sub_nonneg.mpr le)]
  obtain ⟨w, _, win⟩ := ratePeakTime_exists pos term
  have nonneg : 0 ≤ logRatePeak r := by
    rw [win.value]
    simpa only [mul_zero] using (background_le_score r 0).trans (win.2 0 le_rfl)
  have finite (a : ℝ) (ha : a ≤ T)
      (gap : ∀ t ∈ Set.Icc a T, (r - 1) * t < logRatePeak r) :
      {t ∈ Set.Icc a T | rateScore r t = logRatePeak r}.Finite :=
    rateScore_level_finite gap (Set.right_mem_Icc.mpr ha) (term.trans_le nonneg)
  rcases nonneg.lt_or_eq with high | flat
  · refine (finite 0 pos.le (fun t ht =>
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.le) ht.1).trans_lt high)).subset ?_
    intro t ht
    exact ⟨⟨ht.1, (before t ht).le⟩, (RatePeakTime.value ht).symm⟩
  refine (Set.finite_singleton 0).subset ?_
  intro t ht
  change RatePeakTime r t at ht
  refine ht.1.eq_or_lt.elim Eq.symm fun htpos => False.elim ?_
  have hhalf : t / 2 < t := by linarith
  have early := before t ht
  have few := finite (t / 2) (hhalf.trans early).le (fun s hs =>
    (mul_neg_of_neg_of_pos (sub_neg.mpr hr) (by linarith only [hs.1, htpos])).trans_le nonneg)
  refine Set.Icc_infinite hhalf (few.subset ?_)
  intro s hs
  refine ⟨⟨hs.1, hs.2.trans early.le⟩, ?_⟩
  have hs₀ : 0 ≤ s := by linarith only [htpos, hs.1]
  linarith only [ht.value, flat, ht.2 s hs₀, ht.2 _ (sub_nonneg.mpr hs.2), score_split r s t]

/-- The bounded-containment form of the winning-time result. In fact the
level can be any gain above one, whether or not it is the global maximum. -/
theorem weightedFlow_level_finite {C : ℝ} (high : 1 < C)
    (bounded : BddAbove {t : ℝ | 0 ≤ t ∧ ‖weightedFlow t‖ = C}) :
    {t : ℝ | 0 ≤ t ∧ ‖weightedFlow t‖ = C}.Finite := by
  obtain ⟨T, le⟩ := bounded
  have gain := Real.log_pos high
  have gap (t : ℝ) (ht : t ∈ Set.Icc 0 (max 0 T)) :
      (1 / 20 - 1) * t < Real.log C :=
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht.1).trans_lt gain
  have low : rateScore (1 / 20) 0 < Real.log C := by
    have h : ‖weightedFlow 0‖ ≤ 1 := by
      rw [weightedFlow, zero_div, Real.exp_zero, one_smul, zero_smul, NormedSpace.exp_zero]
      exact ContinuousLinearMap.norm_id_le
    rw [rateScore, mul_zero, zero_add]
    exact Real.log_lt_log (weightedFlow_pos _) (h.trans_lt high)
  refine (rateScore_level_finite gap (Set.left_mem_Icc.mpr (le_max_left _ _)) low).subset ?_
  intro t ht
  refine ⟨⟨ht.1, (le ht).trans (le_max_right _ _)⟩, ?_⟩
  rw [rateScore, sub_self, zero_mul, zero_add, ht.2]

/-- Finiteness for the full lattice at rate 1/20 uses only the strict
terminal contraction, with no node bounds or localization package. -/
theorem peakTimes_finite (terminal : ‖weightedFlow (7 / 10)‖ < 1) :
    {t : ℝ | 0 ≤ t ∧ ‖weightedFlow t‖ = peak}.Finite := by
  obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
  have score (t : ℝ) : rateScore (1 / 20) t = Real.log ‖weightedFlow t‖ := by
    rw [rateScore, sub_self, zero_mul, zero_add]
  have term : rateScore (1 / 20) (7 / 10) < 0 := by
    rw [score]
    exact Real.log_neg (weightedFlow_pos _) terminal
  refine (ratePeakTimes_finite (by norm_num) term).subset ?_
  rintro t ⟨ht, eq⟩
  refine ⟨ht, fun s hs => ?_⟩
  rw [score, score, eq]
  exact Real.log_le_log (weightedFlow_pos _) (bound s hs)

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.rateScore_level_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.rateScore_level_finite

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_finite

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_level_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_level_finite

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.peakTimes_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.peakTimes_finite

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gram_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gram_analytic
