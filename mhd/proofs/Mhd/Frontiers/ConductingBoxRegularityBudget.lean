import Mhd.Frontiers.BoxCoercivityStarContractionFastStep
import Mathlib.Analysis.Convex.Deriv

/-!
# The minimum second-derivative budget for a conducting-box mask

The budget acts on the Lipschitz constant of a continuous derivative
representative on `[0, 1]`. Zero traces and unit mass force the budget to be at
least twelve, with equality only for the normalized parabola. A boundary test
of the exact signed tensor gives a positive objective gap at that budget.
-/

namespace Mhd.Frontiers.ConductingBoxRegularityBudget

open MeasureTheory Set
open Mhd.Frontiers.BoxCoercivityStarContractionFastStep
open scoped BigOperators NNReal Topology

/-- The unit-mass parabola with both endpoint values zero. -/
noncomputable def budgetParabola (x : ℝ) : ℝ := 6 * x * (1 - x)

private theorem hasDerivAt_parabolicEnvelope (T x : ℝ) :
    HasDerivAt (fun y => (T / 2) * y * (1 - y)) (T / 2 * (1 - 2 * x)) x := by
  convert ((hasDerivAt_id' x).const_mul (T / 2)).fun_mul
    ((hasDerivAt_id' x).const_sub (1 : ℝ)) using 1 <;> (first | rfl | ring)

private theorem integral_parabolicEnvelope (T x : ℝ) :
    (∫ t in (0 : ℝ)..x, (T / 2) * t * (1 - t)) = T / 2 * (x ^ 2 / 2 - x ^ 3 / 3) := by
  let F (t : ℝ) : ℝ := T / 2 * (t ^ 2 / 2 - t ^ 3 / 3)
  have hF (t : ℝ) : HasDerivAt F ((T / 2) * t * (1 - t)) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).div_const 2).fun_sub
      (((hasDerivAt_id' t).fun_pow 3).div_const 3)).const_mul (T / 2) using 1 <;>
      (first | rfl | (dsimp [F]; ring))
  have hcont : Continuous (fun x : ℝ => (T / 2) * x * (1 - x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hcont.intervalIntegrable 0 x)]
  dsimp [F]
  ring

private theorem integral_budgetParabola (x : ℝ) :
    (∫ t in (0 : ℝ)..x, budgetParabola t) = 3 * x ^ 2 - 2 * x ^ 3 := by
  simp only [budgetParabola, ← show (12 : ℝ) / 2 = 6 by norm_num,
    integral_parabolicEnvelope]
  ring

/-- A Lipschitz derivative of budget `T` forces any zero-trace mask below the
parabolic envelope. The derivative is required only in the open interval. -/
theorem le_parabolicEnvelope {T : ℝ≥0} {w u : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (hderiv : ∀ x ∈ Ioo 0 1, HasDerivAt w (u x) x)
    (hLip : LipschitzOnWith T u (Icc 0 1)) (h0 : w 0 = 0) (h1 : w 1 = 0) :
    ∀ x ∈ Icc 0 1, w x ≤ ((T : ℝ) / 2) * x * (1 - x) := by
  let envelope (x : ℝ) := ((T : ℝ) / 2) * x * (1 - x)
  let g (x : ℝ) := w x - envelope x
  have henv : Continuous envelope := by dsimp [envelope]; fun_prop
  have hg : ContinuousOn g (Icc 0 1) := hw.sub henv.continuousOn
  have hg' (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivAt g (u x - ((T : ℝ) / 2) * (1 - 2 * x)) x :=
    (hderiv x hx).sub (hasDerivAt_parabolicEnvelope T x)
  have hconv : ConvexOn ℝ (Icc 0 1) g := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hg
    · rw [interior_Icc]
      exact fun x hx => (hg' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx y hy hxy
      have h := hLip.dist_le_mul y (Ioo_subset_Icc_self hy) x (Ioo_subset_Icc_self hx)
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
      rw [(hg' x hx).deriv, (hg' y hy).deriv]
      linarith [neg_abs_le (u y - u x)]
  intro x hx
  have hg0 : g 0 = 0 := by simp [g, envelope, h0]
  have hg1 : g 1 = 0 := by simp [g, envelope, h1]
  have hchord : g ((1 - x) • (0 : ℝ) + x • (1 : ℝ)) ≤ (1 - x) • g 0 + x • g 1 := hconv.2
    (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [hg0, hg1, add_zero, smul_eq_mul, mul_zero, zero_add, mul_one] at hchord
  exact sub_nonpos.mp hchord

/-- Unit mass forces the sharp lower budget `12`. At equality the mask
coincides with the parabola at every point of the closed unit interval. -/
theorem secondDerivativeBudget_threshold {T : ℝ≥0} {w u : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (hderiv : ∀ x ∈ Ioo 0 1, HasDerivAt w (u x) x)
    (hLip : LipschitzOnWith T u (Icc 0 1)) (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hmass : ∫ x in (0 : ℝ)..1, w x = 1) :
    12 ≤ T ∧ (T = 12 → EqOn w budgetParabola (Icc 0 1)) := by
  have hord : (0 : ℝ) ≤ 1 := zero_le_one
  have hiw := hw.intervalIntegrable_of_Icc (μ := volume) hord
  have hie (s : ℝ) : IntervalIntegrable (fun x : ℝ => (s / 2) * x * (1 - x)) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => (s / 2) * x * (1 - x))).intervalIntegrable 0 1
  have hle := le_parabolicEnvelope hw hderiv hLip h0 h1
  have h := intervalIntegral.integral_mono_on hord hiw (hie T) hle
  rw [hmass, integral_parabolicEnvelope] at h
  constructor
  · change (12 : ℝ) ≤ (T : ℝ)
    linarith
  · intro hT
    subst T
    have hp : Continuous budgetParabola := by unfold budgetParabola; fun_prop
    have hip := hp.intervalIntegrable (μ := volume) 0 1
    have hmassp : (∫ x in (0 : ℝ)..1, budgetParabola x) = 1 := by
      rw [integral_budgetParabola]
      norm_num
    have hae : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] (fun x => budgetParabola x - w x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simpa only [budgetParabola, Pi.zero_apply, NNReal.coe_ofNat,
        show (12 : ℝ) / 2 = 6 by norm_num] using sub_nonneg.mpr (hle x (Ioc_subset_Icc_self hx))
    have hzero : ∫ x in (0 : ℝ)..1, (budgetParabola x - w x) = 0 := by
      rw [intervalIntegral.integral_sub hip hiw, hmassp, hmass, sub_self]
    have hdiff := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hord hae
      (hip.sub hiw)).mp hzero
    have heq : w =ᵐ[volume.restrict (Ioc 0 1)] budgetParabola := by
      filter_upwards [hdiff] with x hx
      exact (sub_eq_zero.mp hx).symm
    exact Measure.eqOn_Ioc_of_ae_eq volume heq (hw.mono Ioc_subset_Icc_self) hp.continuousOn
      |>.of_subset_closure hw hp.continuousOn Ioc_subset_Icc_self (by
        rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)])

private theorem hasDerivAt_budgetParabola (x : ℝ) :
    HasDerivAt budgetParabola (6 - 12 * x) x := by
  have h := hasDerivAt_parabolicEnvelope 12 x
  change HasDerivAt (fun t : ℝ => 6 * t * (1 - t)) (6 - 12 * x) x
  rw [show (12 : ℝ) / 2 * (1 - 2 * x) = 6 - 12 * x by ring,
    show (12 : ℝ) / 2 = 6 by norm_num] at h
  exact h

/-- The threshold is attained by a symmetric nonnegative mask with zero traces,
unit mass, and a derivative of Lipschitz constant twelve. -/
theorem budgetParabola_feasible :
    (∀ x ∈ Icc 0 1, 0 ≤ budgetParabola x) ∧
    (∀ x, budgetParabola x = budgetParabola (1 - x)) ∧
    budgetParabola 0 = 0 ∧ budgetParabola 1 = 0 ∧
    (∫ x in (0 : ℝ)..1, budgetParabola x) = 1 ∧
    (∀ x, HasDerivAt budgetParabola (6 - 12 * x) x) ∧
    LipschitzWith 12 (fun x : ℝ => 6 - 12 * x) := by
  refine ⟨?_, ?_, by simp [budgetParabola], by simp [budgetParabola], ?_,
    hasDerivAt_budgetParabola, ?_⟩
  · intro x hx
    exact mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2)
  · intro x
    unfold budgetParabola
    ring
  · rw [integral_budgetParabola]
    norm_num
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show (6 - 12 * x) - (6 - 12 * y) = -12 * (x - y) by ring,
      abs_mul]
    norm_num

/-- The entrywise norm of the full signed conducting-box tensor for the parabola. -/
noncomputable def parabolaTensorNorm (sy sz : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i, |boxTensor sy sz q.1 q.2.1 q.2.2 (3 * q.1 ^ 2 - 2 * q.1 ^ 3)
    (budgetParabola q.1) (budgetParabola q.2.1) (budgetParabola q.2.2)
    (6 - 12 * q.2.1) (6 - 12 * q.2.2) i|

/-- At the report's rational probe, the `(+,+)` signed tensor of the threshold
mask has exactly this full 36-entry norm. -/
theorem parabolaTensorNorm_probe :
    parabolaTensorNorm 1 1 (1 / 4, 0, 3 / 8) = 11839 / 1024 := by
  simp only [parabolaTensorNorm, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three,
    boxTensor, boxPhi, boxPhiDeriv, boxPsi, boxPsiDeriv, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num [budgetParabola]

private theorem continuous_parabolaTensorNorm (sy sz : ℝ) :
    Continuous (parabolaTensorNorm sy sz) := by
  have hΦ (i : Fin 4) : Continuous (fun t : ℝ => boxPhi t (3 * t ^ 2 - 2 * t ^ 3) i) := by
    fin_cases i <;> simp [boxPhi] <;> fun_prop
  have hΦ' (i : Fin 4) : Continuous (fun t : ℝ => boxPhiDeriv t (budgetParabola t) i) := by
    fin_cases i <;> simp [boxPhiDeriv, budgetParabola] <;> fun_prop
  have hΨ (i : Fin 3) : Continuous (fun t : ℝ => boxPsi t (budgetParabola t) i) := by
    fin_cases i <;> simp [boxPsi, budgetParabola] <;> fun_prop
  have hΨ' (i : Fin 3) : Continuous (fun t : ℝ => boxPsiDeriv (6 - 12 * t) i) := by
    fin_cases i <;> simp [boxPsiDeriv] <;> fun_prop
  have hx : Continuous (fun q : ℝ × ℝ × ℝ => q.1) := continuous_fst
  have hy : Continuous (fun q : ℝ × ℝ × ℝ => q.2.1) := continuous_fst.comp continuous_snd
  have hz : Continuous (fun q : ℝ × ℝ × ℝ => q.2.2) := continuous_snd.comp continuous_snd
  unfold parabolaTensorNorm
  apply continuous_finsetSum
  intro i _
  unfold boxTensor
  have hrow₁ := (((hΦ' i.1).comp hx).mul ((hΨ i.2.1).comp hy)).mul ((hΨ i.2.2).comp hz)
  have hrow₂ := (((hΦ i.1).comp hx).mul ((hΨ' i.2.1).comp hy)).mul ((hΨ i.2.2).comp hz)
  have hrow₃ := (((hΦ i.1).comp hx).mul ((hΨ i.2.1).comp hy)).mul ((hΨ' i.2.2).comp hz)
  exact ((hrow₁.add (continuous_const.mul hrow₂)).add (continuous_const.mul hrow₃)).abs

/-- A bound almost everywhere in the open cube also bounds the boundary probe,
because this polynomial mask has a continuous tensor norm. -/
theorem parabolaTensorNorm_le_of_ae_bound {R : ℝ}
    (hR : ∀ᵐ q ∂volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
      parabolaTensorNorm 1 1 q ≤ R) :
    11839 / 1024 ≤ R := by
  let cube := Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  have hopen : IsOpen cube := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hcont := continuous_parabolaTensorNorm 1 1
  have heq : (fun q => max (parabolaTensorNorm 1 1 q) R) =ᵐ[volume.restrict cube]
      (fun _ => R) := by
    filter_upwards [hR] with q hq
    exact max_eq_right hq
  have hon := Measure.eqOn_open_of_ae_eq heq hopen
    (hcont.max continuous_const).continuousOn continuous_const.continuousOn
  have hsubset : cube ⊆ {q | parabolaTensorNorm 1 1 q ≤ R} := by
    intro q hq
    exact (le_max_left _ _).trans_eq (hon hq)
  have hclosed := closure_minimal hsubset (isClosed_le hcont continuous_const)
  have hprobe : (1 / 4, 0, 3 / 8) ∈ closure cube := by
    simp only [cube, closure_prod_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    norm_num [Set.mem_prod, Set.mem_Icc]
  exact parabolaTensorNorm_probe ▸ hclosed hprobe

/-- At the threshold, an almost-everywhere objective bound must exceed any
reference value at most `10499/1000` by at least `136003/128000`. The hypothesis
uses only the `(+,+)` row of the exact objective, with the same mask in each slot. -/
theorem secondDerivativeBudget_gap_at_twelve {w u : ℝ → ℝ} {R ρ : ℝ}
    (hw : ContinuousOn w (Icc 0 1))
    (hderiv : ∀ x ∈ Ioo 0 1, HasDerivAt w (u x) x)
    (hLip : LipschitzOnWith 12 u (Icc 0 1)) (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hmass : ∫ x in (0 : ℝ)..1, w x = 1)
    (hR : ∀ᵐ q ∂volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
      (∑ i, |boxTensor 1 1 q.1 q.2.1 q.2.2 (∫ t in (0 : ℝ)..q.1, w t)
        (w q.1) (w q.2.1) (w q.2.2) (u q.2.1) (u q.2.2) i|) ≤ R)
    (hρ : ρ ≤ 10499 / 1000) : 136003 / 128000 ≤ R - ρ := by
  have heq := (secondDerivativeBudget_threshold hw hderiv hLip h0 h1 hmass).2 rfl
  have hu (x : ℝ) (hx : x ∈ Ioo 0 1) : u x = 6 - 12 * x := by
    have hlocal : w =ᶠ[𝓝 x] budgetParabola :=
      Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun _ ht => heq ht
    exact (hderiv x hx).unique ((hasDerivAt_budgetParabola x).congr_of_eventuallyEq hlocal)
  have hF (x : ℝ) (hx : x ∈ Ioo 0 1) : (∫ t in (0 : ℝ)..x, w t) = 3 * x ^ 2 - 2 * x ^ 3 := by
    rw [← integral_budgetParabola]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.1.le] at ht
    exact heq ⟨ht.1, ht.2.trans hx.2.le⟩
  have hLower : 11839 / 1024 ≤ R := parabolaTensorNorm_le_of_ae_bound <| by
    filter_upwards [hR, ae_restrict_mem (measurableSet_Ioo.prod
      (measurableSet_Ioo.prod measurableSet_Ioo))] with q hq hmem
    rcases hmem with ⟨hx, hy, hz⟩
    unfold parabolaTensorNorm
    rw [← hF _ hx, ← heq (Ioo_subset_Icc_self hx), ← heq (Ioo_subset_Icc_self hy),
      ← heq (Ioo_subset_Icc_self hz), ← hu _ hy, ← hu _ hz]
    exact hq
  linarith only [hLower, hρ]

end Mhd.Frontiers.ConductingBoxRegularityBudget
