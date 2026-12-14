import Mhd.Hall.HallTemporalTube
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence for the native Hall equation over a full time step

A smooth scalar cutoff leaves the rate unchanged at the initial energy and
vanishes outside a bounded energy sublevel. Picard-Lindelöf applies to the
modified field on a larger time interval. Its work is still zero, so energy
conservation removes the cutoff on the entire unit slab.
-/

namespace Mhd.HallMidpoint

open Set Metric NativeHallGuide
open HallAdjoint (Triple dot hallCross)
open HallAdjoint.Periodic (pair)
open scoped NNReal

noncomputable section

/-- Solve on a larger interval to obtain two-sided derivatives at both endpoints. -/
private theorem slab_of_compact_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (a : E) :
    ∃ y : ℝ → E, y 0 = a ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (f (y t)) t := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf one_ne_zero
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  let L : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC a)⟩
  let t₀ : Icc (-1 : ℝ) 2 := ⟨0, by norm_num⟩
  have hp : IsPicardLindelof (fun _ ↦ f) t₀ a (L * 2) 0 L K := {
    lipschitzOnWith _ _ := hK.lipschitzOnWith
    continuousOn _ _ := continuousOn_const
    norm_le _ _ x _ := hC x
    mul_max_le := by norm_num [t₀] }
  obtain ⟨y, hy, hdy⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨y, hy, fun t ht ↦ ?_⟩
  have ht' : t ∈ Ioo (-1 : ℝ) 2 := ⟨lt_of_lt_of_le (by norm_num) ht.1,
    lt_of_le_of_lt ht.2 (by norm_num)⟩
  exact (hdy t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

variable {Site : Type*} [Fintype Site]

/-- The native Hall rate is a quadratic polynomial in the finite field samples. -/
theorem rate_contDiff (m : Grid Site) (k : Site → ℝ) :
    ContDiff ℝ 1 (rate m k) := by
  let J := (gatherEdges m).comp (current m)
  let P := (gatherEdges m).comp (pairing m)
  have hc : ContDiff ℝ 1 (fun u : Density Site ↦ fun q ↦ hallCross (k q) (J u q) (P u q)) := by
    apply contDiff_pi.mpr
    intro q
    have hj : ContDiff ℝ 1 (fun u ↦ J u q) :=
      (contDiff_apply ℝ Triple q).comp J.toContinuousLinearMap.contDiff
    have hp : ContDiff ℝ 1 (fun u ↦ P u q) :=
      (contDiff_apply ℝ Triple q).comp P.toContinuousLinearMap.contDiff
    unfold hallCross
    fun_prop
  exact ((curl m).toContinuousLinearMap.contDiff.comp
    ((scatter m).toContinuousLinearMap.contDiff.comp hc)).neg

private theorem pair_self_contDiff : ContDiff ℝ 1 (fun u : Density Site ↦ pair u u) := by
  unfold pair dot
  fun_prop

private theorem field_norm_le (u : Density Site) : ‖u‖ ≤ Real.sqrt (pair u u) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro q
  have hq : dot (u q) (u q) ≤ pair u u :=
    Finset.single_le_sum (f := fun i ↦ dot (u i) (u i))
      (fun _ _ ↦ add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        (mul_self_nonneg _)) (Finset.mem_univ q)
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  unfold dot at hq
  refine ⟨?_, ?_, ?_⟩ <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;>
    nlinarith [sq_nonneg (u q).1, sq_nonneg (u q).2.1, sq_nonneg (u q).2.2]

/-- Scalar rescaling preserves the zero work identity, even when the factor
depends on time through the solution. -/
theorem temporal_pair_constant {m : Grid Site} {k : Site → ℝ} {c : ℝ → ℝ}
    {y : ℝ → Density Site}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ y s q)
      ((c t • rate m k (y t)) q) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    pair (y t) (y t) = pair (y 0) (y 0) := by
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u ↦ densityL2 (y u) ^ 2) 0 s := by
    have hw : metricPair m (y s) (rate m k (y s)) = 0 := by
      simpa only [show constant (Site := Site) 0 = 0 from rfl, add_zero] using
        rate_work m k 0 (y s)
    have hz : pair (y s) (c s • rate m k (y s)) = 0 := by
      apply (mul_eq_zero.mp (show metricPair m (y s) (c s • rate m k (y s)) = 0 by
        rw [metricPair_smul_right, hw, mul_zero])).resolve_left m.volume_pos.ne'
    exact (HallTemporalTube.density_sq_deriv (hy s hs)).congr_deriv (by rw [hz, mul_zero])
  rw [← densityL2_sq, ← densityL2_sq]
  exact constant_of_has_deriv_right_zero (f := fun s ↦ densityL2 (y s) ^ 2)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (mem_Icc_of_Ico hs)).hasDerivWithinAt) t ht

/-- Every finite native grid admits a Hall orbit on the whole unit slab.
The initial field and the signed duration are unrestricted. -/
theorem temporal_exists (m : Grid Site) (k : Site → ℝ) (h : ℝ) (a : Density Site) :
    ∃ y : ℝ → Density Site, y 0 = a ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun u ↦ y u q) ((h • rate m k (y s)) q) s := by
  let c (u : Density Site) := Real.smoothTransition (pair a a + 1 - pair u u) * h
  let f (u : Density Site) := c u • rate m k u
  have hc : ContDiff ℝ 1 c :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_const.sub pair_self_contDiff)).mul contDiff_const
  have hf : ContDiff ℝ 1 f := hc.smul (rate_contDiff m k)
  have hsupport : HasCompactSupport f := by
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : Density Site) (Real.sqrt (pair a a + 1))) ?_
    intro u hu
    have he : pair a a + 1 ≤ pair u u := by
      by_contra! he
      apply hu
      rw [mem_closedBall, dist_zero_right]
      exact (field_norm_le u).trans (Real.sqrt_le_sqrt he.le)
    simp only [f, c, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr he), zero_mul,
      zero_smul]
  obtain ⟨y, hy, hdy⟩ := slab_of_compact_support hf hsupport a
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := hasDerivAt_pi.mp (hdy s hs)
  refine ⟨y, hy, fun s hs ↦ ?_⟩
  have he := temporal_pair_constant (m := m) (k := k) (c := fun t ↦ c (y t))
    (y := y) hd s hs
  rw [hy] at he
  have hscale : c (y s) = h := by
    unfold c
    rw [he, add_sub_cancel_left, Real.smoothTransition.one, one_mul]
  simpa only [f, hscale] using hd s hs

end

/-- info: 'Mhd.HallMidpoint.rate_contDiff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_contDiff

/-- info: 'Mhd.HallMidpoint.temporal_pair_constant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporal_pair_constant

/-- info: 'Mhd.HallMidpoint.temporal_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporal_exists

end Mhd.HallMidpoint
