import Navier.Semantics.FreeSurfaceHilbertTimeRegularization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Weak time energy identities for a bounded Hilbert inclusion. -/

namespace Navier.Semantics.FreeSurfaceHilbertWeakEnergy

open Set Filter MeasureTheory FreeSurfaceHilbertTimeRegularization
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {W X : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private theorem continuousOn_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (memLp_const C).mono' (hf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem integral_norm_sq_toLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    (∫ t, ‖f t‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  let scalar := hf.norm.toLp (fun t => ‖f t‖)
  have scalarNorm : ‖scalar‖ = ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
  calc
    _ = inner ℝ scalar scalar := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.norm.coeFn_toLp] with t ht
      rw [ht]
      change ‖f t‖ ^ 2 = ‖f t‖ * ‖f t‖
      ring
    _ = ‖hf.toLp f‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, scalarNorm]

theorem formPivot_apply (I : W →L[ℝ] X) (v w : W) :
    formPivot I v w = inner ℝ (I v) (I w) :=
  pivot_apply I _ _

theorem formPivot_norm_le (I : W →L[ℝ] X) (v : W) : ‖formPivot I v‖ ≤ ‖I‖ ^ 2 * ‖v‖ := by
  calc
    ‖formPivot I v‖ ≤ ‖I‖ * ‖I v‖ := pivot_norm_le I (I v)
    _ ≤ ‖I‖ * (‖I‖ * ‖v‖) := mul_le_mul_of_nonneg_left (I.le_opNorm v) (norm_nonneg I)
    _ = _ := by ring

theorem dual_action_young (r : StrongDual ℝ W) (v : W) :
    2 * |r v| ≤ ‖v‖ ^ 2 + ‖r‖ ^ 2 := by
  have bound : |r v| ≤ ‖r‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using r.le_opNorm v
  nlinarith [sq_nonneg (‖v‖ - ‖r‖)]

theorem classical_energy_derivative (I : W →L[ℝ] X) (v : ℝ → W) (v' : W)
    (g : StrongDual ℝ W) (t : ℝ) (hv : HasDerivAt v v' t)
    (hg : formPivot I v' = g) :
    HasDerivAt (fun s => ‖I (v s)‖ ^ 2) (2 * g (v t)) t := by
  have derivative := ((I).hasFDerivAt.comp_hasDerivAt t hv).norm_sq
  change HasDerivAt (fun s => ‖I (v s)‖ ^ 2)
    (2 * inner ℝ (I (v t)) (I v')) t at derivative
  have pairing : inner ℝ (I (v t)) (I v') = g (v t) := by
    rw [← hg, formPivot_apply, real_inner_comm]
  simpa only [pairing] using derivative

theorem classical_energy_identity (I : W →L[ℝ] X) {a b s t : ℝ}
    (v dv : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot I (dv x) = g x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖I (v t)‖ ^ 2 - ‖I (v s)‖ ^ 2 =
      2 * ∫ x in s..t, g x (v x) := by
  have vc : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have action := hg.clm_apply vc
  have subinterval : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => classical_energy_derivative I v (dv x) (g x) x
      (hv x (subinterval hx)) (graph x (subinterval hx)))
    (((action.mono subinterval).const_mul 2).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at result
  exact result.symm

theorem classical_energy_variation_bound (I : W →L[ℝ] X) {a b s t : ℝ}
    (v dv : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot I (dv x) = g x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |‖I (v t)‖ ^ 2 - ‖I (v s)‖ ^ 2| ≤
      ∫ x in Icc a b, (‖v x‖ ^ 2 + ‖g x‖ ^ 2) := by
  have vc : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  let f : ℝ → ℝ := fun x => ‖v x‖ ^ 2 + ‖g x‖ ^ 2
  have fc : ContinuousOn f (Icc a b) := (vc.norm.pow 2).add (hg.norm.pow 2)
  have fi : IntegrableOn f (Icc a b) := fc.integrableOn_Icc
  have subset : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  have pointwise : ∀ x, ‖2 * g x (v x)‖ ≤ f x := by
    intro x
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      using dual_action_young (g x) (v x)
  calc
    _ = ‖∫ x in s..t, 2 * g x (v x)‖ := by
      rw [intervalIntegral.integral_const_mul, ← classical_energy_identity I v dv g hv hg graph hs ht]
      rfl
    _ = ‖∫ x in uIoc s t, 2 * g x (v x)‖ :=
      intervalIntegral.norm_integral_eq_norm_integral_uIoc _
    _ ≤ ∫ x in uIoc s t, f x :=
      norm_integral_le_of_norm_le (fi.mono_set subset) (ae_of_all _ pointwise)
    _ ≤ ∫ x in Icc a b, f x :=
      setIntegral_mono_set fi (ae_of_all _ (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (ae_of_all _ subset)

theorem classical_interval_trace_bound (I : W →L[ℝ] X) {a b t : ℝ} (hab : a < b)
    (v dv : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot I (dv x) = g x) (ht : t ∈ Icc a b) :
    ‖I (v t)‖ ^ 2 ≤
      (‖I‖ ^ 2 * (b - a)⁻¹ + 1) * (∫ x in Icc a b, ‖v x‖ ^ 2) +
        ∫ x in Icc a b, ‖g x‖ ^ 2 := by
  have vc : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  let J := ∫ x in Icc a b, (‖v x‖ ^ 2 + ‖g x‖ ^ 2)
  have base : ∀ s ∈ Icc a b, ‖I (v t)‖ ^ 2 ≤ ‖I‖ ^ 2 * ‖v s‖ ^ 2 + J := by
    intro s hs
    have variation := classical_energy_variation_bound I v dv g hv hg graph hs ht
    have bounded := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg I) (norm_nonneg (v s)))).2 (I.le_opNorm (v s))
    rw [mul_pow] at bounded
    have sign := le_abs_self (‖I (v t)‖ ^ 2 - ‖I (v s)‖ ^ 2)
    linarith
  have averaged := setIntegral_mono_on
    (integrableOn_const (μ := volume) (C := ‖I (v t)‖ ^ 2)
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    ((((vc.norm.pow 2).const_mul (‖I‖ ^ 2)).add_const J).integrableOn_Icc) measurableSet_Icc base
  rw [setIntegral_const, integral_add ((vc.norm.pow 2).const_mul (‖I‖ ^ 2)).integrableOn_Icc
      (integrableOn_const (μ := volume) (C := J)
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)),
    setIntegral_const, integral_const_mul, Real.volume_real_Icc_of_le hab.le, smul_eq_mul, smul_eq_mul] at averaged
  have split : J = (∫ x in Icc a b, ‖v x‖ ^ 2) + ∫ x in Icc a b, ‖g x‖ ^ 2 :=
    integral_add (vc.norm.pow 2).integrableOn_Icc (hg.norm.pow 2).integrableOn_Icc
  rw [split] at averaged
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
  calc
    (b - a) * ‖I (v t)‖ ^ 2 ≤ _ := averaged
    _ = (b - a) * ((‖I‖ ^ 2 * (b - a)⁻¹ + 1) * (∫ x in Icc a b, ‖v x‖ ^ 2) +
        ∫ x in Icc a b, ‖g x‖ ^ 2) := by field_simp [ne_of_gt (sub_pos.mpr hab)]; ring

theorem continuous_representative_unique (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b)
    (u : ℝ → W) (U V : ℝ → X)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => I (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => I (u t)) :
    EqOn U V (Icc a b) :=
  MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume hab.ne (aeU.trans aeV.symm) hU hV

abbrev dualEvaluation :
    StrongDual ℝ W →L[ℝ] W →L[ℝ] ℝ := ContinuousLinearMap.id ℝ _

theorem dual_action_memL1 (μ : Measure ℝ)
    (u : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) : MemLp (fun t => g t (u t)) 1 μ := by
  simpa only [dualEvaluation, ContinuousLinearMap.id_apply] using
    (dualEvaluation (W := W)).memLp_of_bilin 1 hg hu

theorem dual_action_integrable (μ : Measure ℝ)
    (u : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) : Integrable (fun t => g t (u t)) μ :=
  memLp_one_iff_integrable.mp (dual_action_memL1 μ u g hu hg)

private theorem dual_action_toLp (μ : Measure ℝ)
    (u : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    (dualEvaluation (W := W)).holderL μ 2 2 1 (hg.toLp g) (hu.toLp u) =
      (dual_action_memL1 μ u g hu hg).toLp (fun t => g t (u t)) := by
  apply Lp.ext
  have holder := (dualEvaluation (W := W)).coeFn_holder (r := 1) (hg.toLp g) (hu.toLp u)
  filter_upwards [holder, hg.coeFn_toLp, hu.coeFn_toLp,
    (dual_action_memL1 μ u g hu hg).coeFn_toLp] with t hB hg' hu' ha
  change ((dualEvaluation (W := W)).holder 1 (hg.toLp g) (hu.toLp u)) t = _
  rw [hB, hg', hu', ha]
  rfl

private theorem bilinear_tendsto {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : ℕ → E} {g : ℕ → F} {f0 : E} {g0 : F}
    (hf : Tendsto f atTop (𝓝 f0)) (hg : Tendsto g atTop (𝓝 g0)) :
    Tendsto (fun n => B (f n) (g n)) atTop (𝓝 (B f0 g0)) :=
  (B.continuous₂.tendsto _).comp (hf.prodMk_nhds hg)

theorem dual_action_L1_tendsto (μ : Measure ℝ)
    (v : ℕ → ℝ → W) (h : ℕ → ℝ → StrongDual ℝ W)
    (u : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (hv : ∀ n, MemLp (v n) 2 μ) (hh : ∀ n, MemLp (h n) 2 μ)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (ch : Tendsto (fun n => eLpNorm (h n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun t => h n t (v n t) - g t (u t)) 1 μ) atTop (𝓝 0) := by
  have vLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u hu).mpr cv
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' h hh g hg).mpr ch
  have products : Tendsto
      (fun n => (dualEvaluation (W := W)).holderL μ 2 2 1 ((hh n).toLp (h n)) ((hv n).toLp (v n)))
      atTop (𝓝 ((dualEvaluation (W := W)).holderL μ 2 2 1 (hg.toLp g) (hu.toLp u))) :=
    bilinear_tendsto ((dualEvaluation (W := W)).holderL μ 2 2 1) hLp vLp
  have sequenceEq :
      (fun n => (dualEvaluation (W := W)).holderL μ 2 2 1 ((hh n).toLp (h n)) ((hv n).toLp (v n))) =
      (fun n => (dual_action_memL1 μ (v n) (h n) (hv n) (hh n)).toLp
        (fun t => h n t (v n t))) := by
    funext n
    exact dual_action_toLp μ (v n) (h n) (hv n) (hh n)
  rw [sequenceEq, dual_action_toLp μ u g hu hg] at products
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n t => h n t (v n t))
    (fun n => dual_action_memL1 μ (v n) (h n) (hv n) (hh n))
    (fun t => g t (u t)) (dual_action_memL1 μ u g hu hg)).mp products

private theorem setIntegral_toLp {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 1 μ)
    (S : Set ℝ) : (∫ t in S, hf.toLp f t ∂μ) = ∫ t in S, f t ∂μ :=
  integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp)

theorem interval_integral_restrict {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (f : ℝ → ℝ) :
    (∫ x in s..t, f x) = (∫ x in Ioc s t, f x ∂timeMeasure a b) -
      ∫ x in Ioc t s, f x ∂timeMeasure a b := by
  have restrict : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b →
      (timeMeasure a b).restrict (Ioc x y) = volume.restrict (Ioc x y) := by
    intro x y hx hy
    have subset : Ioc x y ⊆ Icc a b := fun z hz => ⟨hx.1.trans hz.1.le, hz.2.trans hy.2⟩
    rw [timeMeasure, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr subset]
  unfold intervalIntegral
  rw [restrict hs ht, restrict ht hs]

theorem interval_integral_tendsto_of_L1 {a b s t : ℝ}
    (f : ℕ → ℝ → ℝ) (f0 : ℝ → ℝ)
    (hf : ∀ n, MemLp (f n) 1 (timeMeasure a b))
    (hf0 : MemLp f0 1 (timeMeasure a b))
    (converges : Tendsto (fun n => eLpNorm (f n - f0) 1 (timeMeasure a b)) atTop (𝓝 0))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Tendsto (fun n => ∫ x in s..t, f n x) atTop (𝓝 (∫ x in s..t, f0 x)) := by
  have inLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f0 hf0).mpr converges
  have left := ((continuous_setIntegral (μ := timeMeasure a b) (E := ℝ) (Ioc s t)).tendsto _).comp inLp
  have right := ((continuous_setIntegral (μ := timeMeasure a b) (E := ℝ) (Ioc t s)).tendsto _).comp inLp
  simpa only [Function.comp_apply, setIntegral_toLp, ← interval_integral_restrict hs ht]
    using left.sub right

private theorem norm_le_of_graph_square {A x y z : ℝ} (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (bound : z ^ 2 ≤ A * x ^ 2 + y ^ 2) :
    z ≤ (A + 1) * (x + y) := by
  have A_le : A ≤ (A + 1) ^ 2 := by nlinarith
  have one_le : 1 ≤ (A + 1) ^ 2 := by nlinarith
  apply (sq_le_sq₀ hz (mul_nonneg (by linarith) (add_nonneg hx hy))).mp
  calc
    z ^ 2 ≤ A * x ^ 2 + y ^ 2 := bound
    _ ≤ (A + 1) ^ 2 * x ^ 2 + (A + 1) ^ 2 * y ^ 2 := by
      have first := mul_le_mul_of_nonneg_right A_le (sq_nonneg x)
      have second := mul_le_mul_of_nonneg_right one_le (sq_nonneg y)
      nlinarith
    _ = (A + 1) ^ 2 * (x ^ 2 + y ^ 2) := by ring
    _ ≤ (A + 1) ^ 2 * (x + y) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx hy]) (sq_nonneg _)
    _ = ((A + 1) * (x + y)) ^ 2 := by ring

theorem graph_uniformCauchy_of_L2Cauchy (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b)
    (v dv : ℕ → ℝ → W) (h : ℕ → ℝ → StrongDual ℝ W)
    (derivative : ∀ n t, t ∈ Icc a b → HasDerivAt (v n) (dv n t) t)
    (continuousDual : ∀ n, ContinuousOn (h n) (Icc a b))
    (graph : ∀ n t, t ∈ Icc a b → formPivot I (dv n t) = h n t)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hh : ∀ n, MemLp (h n) 2 (timeMeasure a b))
    (cv : CauchySeq (fun n => (hv n).toLp (v n)))
    (ch : CauchySeq (fun n => (hh n).toLp (h n))) :
    UniformCauchySeqOn (fun n t => I (v n t)) atTop (Icc a b) := by
  let A : ℝ := ‖I‖ ^ 2 * (b - a)⁻¹ + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 < A + 1 := by linarith
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro epsilon positive
  let delta : ℝ := epsilon / (2 * (A + 1))
  have deltaPositive : 0 < delta := div_pos positive (mul_pos (by norm_num) hB)
  obtain ⟨Nv, boundV⟩ := Metric.cauchySeq_iff.mp cv delta deltaPositive
  obtain ⟨Nh, boundH⟩ := Metric.cauchySeq_iff.mp ch delta deltaPositive
  refine ⟨max Nv Nh, ?_⟩
  intro m hm n hn t ht
  have vsmall : ‖(hv m).toLp (v m) - (hv n).toLp (v n)‖ < delta := by
    simpa only [dist_eq_norm] using boundV m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have hsmall : ‖(hh m).toLp (h m) - (hh n).toLp (h n)‖ < delta := by
    simpa only [dist_eq_norm] using boundH m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  have trace := classical_interval_trace_bound I hab
    (fun x => v m x - v n x) (fun x => dv m x - dv n x) (fun x => h m x - h n x)
    (fun x hx => (derivative m x hx).sub (derivative n x hx))
    ((continuousDual m).sub (continuousDual n))
    (fun x hx => by rw [map_sub, graph m x hx, graph n x hx]) ht
  have integralV : (∫ x in Icc a b, ‖v m x - v n x‖ ^ 2) =
      ‖(hv m).toLp (v m) - (hv n).toLp (v n)‖ ^ 2 := by
    change (∫ x, ‖(v m - v n) x‖ ^ 2 ∂timeMeasure a b) =
      ‖((hv m).sub (hv n)).toLp (v m - v n)‖ ^ 2
    exact integral_norm_sq_toLp ((hv m).sub (hv n))
  have integralH : (∫ x in Icc a b, ‖h m x - h n x‖ ^ 2) =
      ‖(hh m).toLp (h m) - (hh n).toLp (h n)‖ ^ 2 := by
    change (∫ x, ‖(h m - h n) x‖ ^ 2 ∂timeMeasure a b) =
      ‖((hh m).sub (hh n)).toLp (h m - h n)‖ ^ 2
    exact integral_norm_sq_toLp ((hh m).sub (hh n))
  rw [integralV, integralH] at trace
  have bound := norm_le_of_graph_square hA (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) trace
  rw [map_sub, ← dist_eq_norm] at bound
  calc
    dist (I (v m t)) (I (v n t)) ≤ _ := bound
    _ < (A + 1) * (delta + delta) := mul_lt_mul_of_pos_left (add_lt_add vsmall hsmall) hB
    _ = epsilon := by dsimp [delta]; field_simp [ne_of_gt hB]; ring

theorem uniform_limit_of_graph_approximation [CompleteSpace X] (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b)
    (v dv : ℕ → ℝ → W) (h : ℕ → ℝ → StrongDual ℝ W)
    (u : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (derivative : ∀ n t, t ∈ Icc a b → HasDerivAt (v n) (dv n t) t)
    (continuousDual : ∀ n, ContinuousOn (h n) (Icc a b))
    (graph : ∀ n t, t ∈ Icc a b → formPivot I (dv n t) = h n t)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hh : ∀ n, MemLp (h n) 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0))
    (ch : Tendsto (fun n => eLpNorm (h n - g) 2 (timeMeasure a b)) atTop (𝓝 0)) :
    ∃ U : ℝ → X, ContinuousOn U (Icc a b) ∧
      TendstoUniformlyOn (fun n t => I (v n t)) U atTop (Icc a b) := by
  have vLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u hu).mpr cv
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' h hh g hg).mpr ch
  have cauchy := graph_uniformCauchy_of_L2Cauchy I hab v dv h derivative continuousDual graph hv hh
    vLp.cauchySeq hLp.cauchySeq
  choose limit pointwise using fun t : Icc a b =>
    cauchySeq_tendsto_of_complete (cauchy.cauchySeq t.property)
  let U : ℝ → X := fun t => if ht : t ∈ Icc a b then limit ⟨t, ht⟩ else 0
  have uniform : TendstoUniformlyOn (fun n t => I (v n t)) U atTop (Icc a b) :=
    cauchy.tendstoUniformlyOn_of_tendsto (fun t ht => by simpa only [U, dif_pos ht] using pointwise ⟨t, ht⟩)
  refine ⟨U, uniform.continuousOn ?_, uniform⟩
  apply Filter.Frequently.of_forall
  intro n
  exact (I).continuous.comp_continuousOn
    (fun t ht => (derivative n t ht).continuousAt.continuousWithinAt)

theorem uniform_limit_ae_of_L2 (I : W →L[ℝ] X) {a b : ℝ}
    (v : ℕ → ℝ → W) (u : ℝ → W) (U : ℝ → X)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b))
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0))
    (uniform : TendstoUniformlyOn (fun n t => I (v n t)) U atTop (Icc a b)) :
    U =ᵐ[timeMeasure a b] fun t => I (u t) := by
  have measurableV : ∀ n, AEStronglyMeasurable (fun t => I (v n t)) (timeMeasure a b) :=
    fun n => (I).continuous.comp_aestronglyMeasurable (hv n).1
  have measurableU : AEStronglyMeasurable (fun t => I (u t)) (timeMeasure a b) :=
    (I).continuous.comp_aestronglyMeasurable hu.1
  have bound : ∀ n, eLpNorm ((fun t => I (v n t)) -
      (fun t => I (u t))) 2 (timeMeasure a b) ≤
        ENNReal.ofReal ‖I‖ * eLpNorm (v n - u) 2 (timeMeasure a b) := by
    intro n
    calc
      _ ≤ eLpNorm (fun t => ‖I‖ • (v n t - u t)) 2 (timeMeasure a b) := by
        apply eLpNorm_mono_ae
        filter_upwards [] with t
        change ‖I (v n t) - I (u t)‖ ≤ ‖‖I‖ • (v n t - u t)‖
        rw [← map_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg I)]
        exact I.le_opNorm _
      _ = _ := by
        change eLpNorm (‖I‖ • (v n - u)) 2 (timeMeasure a b) = _
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg I)]
  have upper : Tendsto (fun n => ENNReal.ofReal ‖I‖ *
      eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul cv (Or.inr ENNReal.ofReal_ne_top)
  have inL2 : Tendsto (fun n => eLpNorm ((fun t => I (v n t)) -
      (fun t => I (u t))) 2 (timeMeasure a b)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun _ => bot_le) bound
  have inMeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    measurableV measurableU inL2
  have pointwise : ∀ᵐ t ∂(timeMeasure a b),
      Tendsto (fun n => I (v n t)) atTop (𝓝 (U t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact uniform.tendsto_at ht
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae measurableV pointwise) inMeasure

theorem energy_representative_of_graph_approximation [CompleteSpace X] (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b)
    (v dv : ℕ → ℝ → W) (h : ℕ → ℝ → StrongDual ℝ W)
    (u : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (derivative : ∀ n t, t ∈ Icc a b → HasDerivAt (v n) (dv n t) t)
    (continuousDual : ∀ n, ContinuousOn (h n) (Icc a b))
    (graph : ∀ n t, t ∈ Icc a b → formPivot I (dv n t) = h n t)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hh : ∀ n, MemLp (h n) 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0))
    (ch : Tendsto (fun n => eLpNorm (h n - g) 2 (timeMeasure a b)) atTop (𝓝 0)) :
    ∃ U : ℝ → X, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => I (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, g x (u x)) ∧
      (∀ V : ℝ → X, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => I (u t)) → EqOn V U (Icc a b)) := by
  obtain ⟨U, continuousU, uniform⟩ := uniform_limit_of_graph_approximation I hab v dv h u g
    derivative continuousDual graph hv hh hu hg cv ch
  have aeU := uniform_limit_ae_of_L2 I v u U hv hu cv uniform
  refine ⟨U, continuousU, aeU, ?_, ?_⟩
  · intro s hs t ht
    have left := (uniform.tendsto_at ht).norm.pow 2 |>.sub ((uniform.tendsto_at hs).norm.pow 2)
    have action := dual_action_L1_tendsto (timeMeasure a b) v h u g hv hh hu hg cv ch
    have integral := interval_integral_tendsto_of_L1 (fun n x => h n x (v n x)) (fun x => g x (u x))
      (fun n => dual_action_memL1 (timeMeasure a b) (v n) (h n) (hv n) (hh n))
      (dual_action_memL1 (timeMeasure a b) u g hu hg) action hs ht
    have right := (tendsto_const_nhds (x := (2 : ℝ))).mul integral
    have identities : (fun n => ‖I (v n t)‖ ^ 2 - ‖I (v n s)‖ ^ 2) =
        (fun n => 2 * ∫ x in s..t, h n x (v n x)) := by
      funext n
      exact classical_energy_identity I (v n) (dv n) (h n) (derivative n) (continuousDual n) (graph n) hs ht
    rw [identities] at left
    exact tendsto_nhds_unique left right
  · intro V continuousV aeV
    exact continuous_representative_unique I hab u V U continuousV continuousU aeV aeU

theorem weak_energy_representative [CompleteSpace W] [CompleteSpace X] (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b)
    {u : ℝ → W} {g : ℝ → StrongDual ℝ W}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative I a b u g) :
    ∃ U : ℝ → X, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => I (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, g x (u x)) ∧
      (∀ V : ℝ → X, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => I (u t)) → EqOn V U (Icc a b)) := by
  obtain ⟨v, h, smoothV, smoothH, graph, cv, ch⟩ := exists_graph_approximation I hab hu hg weak
  exact energy_representative_of_graph_approximation I hab v (fun n => deriv (v n)) h u g
    (fun n _ _ => ((smoothV n).differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (fun n => (smoothH n).continuous.continuousOn) graph
    (fun n => continuousOn_memL2 (smoothV n).continuous.continuousOn)
    (fun n => continuousOn_memL2 (smoothH n).continuous.continuousOn) hu hg cv ch

end
end Navier.Semantics.FreeSurfaceHilbertWeakEnergy
