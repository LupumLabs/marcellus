import Navier.Semantics.FreeSurfaceWeightedSquareBand
import Navier.Semantics.FreeSurfacePhysicalFourierWeakGradient
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A constructed continuous physical slope from the distinct s=2 weighted state. -/

namespace Navier.Semantics.FreeSurfaceWeightedPointSlope

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace
open FreeSurfaceWeightedSquareBand FreeSurfacePhysicalFourier
open scoped Topology ENNReal BigOperators RealInnerProductSpace BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev SlopeField := Horizontal →ᵇ SlopeVector

theorem gradient_norm_sq (i : Index) (a : PhaseVector) (x : Horizontal) :
    ‖gradient i.1 a x‖ ^ 2 = waveNumber (frequency i) ^ 2 * (height i.1 (rotate a) x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, gradient_inner, waveNumber_sq]
  simp only [waveSquare, frequency_wavevector]
  ring

theorem gradient_norm_le (i : Index) (a : PhaseVector) (x : Horizontal) :
    ‖gradient i.1 a x‖ ≤ Real.sqrt 2 * waveNumber (frequency i) * ‖a‖ := by
  have κ := waveNumber_pos (frequency i)
  have heightBound := height_bound i.1 (rotate a) x
  rw [rotate_norm] at heightBound
  have squares := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr heightBound
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at squares
  have product := mul_le_mul_of_nonneg_left squares (sq_nonneg (waveNumber (frequency i)))
  rw [← gradient_norm_sq] at product
  have target : (Real.sqrt 2 * waveNumber (frequency i) * ‖a‖) ^ 2 =
      waveNumber (frequency i) ^ 2 * (2 * ‖a‖ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (product.trans_eq target.symm)

def modeField (i : Index) : PhaseVector →L[ℝ] SlopeField :=
  ({ toFun := fun a => BoundedContinuousFunction.ofNormedAddCommGroup
       (gradient i.1 a) (gradient_continuous _ _) (Real.sqrt 2 * waveNumber (frequency i) * ‖a‖)
       (gradient_norm_le i a)
     map_add' := fun a b => by
       apply BoundedContinuousFunction.ext
       intro x
       exact congrFun (gradient_add i.1 a b) x
     map_smul' := fun c a => by
       apply BoundedContinuousFunction.ext
       intro x
       exact congrFun (gradient_smul i.1 c a) x } : PhaseVector →ₗ[ℝ] SlopeField).mkContinuous
    (Real.sqrt 2 * waveNumber (frequency i)) (fun a =>
      (BoundedContinuousFunction.norm_le (by have := waveNumber_pos (frequency i); positivity)).mpr
        (gradient_norm_le i a))

theorem modeField_apply (i : Index) (a : PhaseVector) (x : Horizontal) :
    modeField i a x = gradient i.1 a x := rfl

theorem modeField_norm_sq_le (i : Index) (a : PhaseVector) :
    ‖modeField i a‖ ^ 2 ≤ 2 * waveNumber (frequency i) ^ 2 * ‖a‖ ^ 2 := by
  have κ := waveNumber_pos (frequency i)
  have bound : ‖modeField i a‖ ≤ Real.sqrt 2 * waveNumber (frequency i) * ‖a‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (gradient_norm_le i a)
  have squares := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bound
  simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using squares

def heightCoefficient (p : Point) (i : Index) : State p →L[ℝ] PhaseVector :=
  (physicalHeight p (frequency i)).comp (coordinate p i)

theorem heightCoefficient_apply (p : Point) (i : Index) (z : State p) :
    heightCoefficient p i z = physicalHeight p (frequency i) (physicalCoordinate p z i) := rfl

def term (p : Point) (z : State p) (i : Index) : SlopeField := modeField i (heightCoefficient p i z)

theorem term_add (p : Point) (x y : State p) (i : Index) : term p (x + y) i = term p x i + term p y i := by
  simp only [term, map_add]

theorem term_smul (p : Point) (c : ℝ) (z : State p) (i : Index) : term p (c • z) i = c • term p z i := by
  simp only [term, map_smul]

def modeFactor (p : Point) (i : Index) : ℝ :=
  2 / (p.1.surfaceTension * (1 + waveSquare (frequency i)) ^ 2)

def tailFactor (p : Point) (R : ℕ) : ℝ := 4 / (p.1.surfaceTension * (1 + (R : ℝ) ^ 2))

theorem modeFactor_nonnegative (p : Point) (i : Index) : 0 ≤ modeFactor p i := by
  have := tension_pos p
  unfold modeFactor
  positivity

theorem tailFactor_nonnegative (p : Point) (R : ℕ) : 0 ≤ tailFactor p R := by
  have := tension_pos p
  unfold tailFactor
  positivity

theorem modeFactor_eq (p : Point) (i : Index) : modeFactor p i = (2 / p.1.surfaceTension) * latticeWeight i := by
  unfold modeFactor latticeWeight
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

theorem weighted_height_le_scaled (p : Point) (z : State p) (i : Index) :
    weight i ^ 2 * restoringWeight p (frequency i) * ‖heightCoefficient p i z‖ ^ 2 ≤ ‖z.scaled i‖ ^ 2 := by
  have surface : restoringWeight p (frequency i) * ‖heightCoefficient p i z‖ ^ 2 ≤
      ‖physicalCoordinate p z i‖ ^ 2 := by
    have energy := physical_state_norm_sq p (frequency i) (physicalCoordinate p z i)
    change ‖physicalCoordinate p z i‖ ^ 2 =
      ‖velocity p (frequency i) (physicalCoordinate p z i)‖ ^ 2 +
        restoringWeight p (frequency i) * ‖heightCoefficient p i z‖ ^ 2 at energy
    nlinarith [sq_nonneg ‖velocity p (frequency i) (physicalCoordinate p z i)‖]
  calc
    _ = weight i ^ 2 * (restoringWeight p (frequency i) * ‖heightCoefficient p i z‖ ^ 2) := by ring
    _ ≤ weight i ^ 2 * ‖physicalCoordinate p z i‖ ^ 2 := mul_le_mul_of_nonneg_left surface (sq_nonneg _)
    _ = ‖z.scaled i‖ ^ 2 := weighted_coordinate_norm_sq p z i

theorem term_norm_sq_le (p : Point) (z : State p) (i : Index) :
    ‖term p z i‖ ^ 2 ≤ modeFactor p i * ‖z.scaled i‖ ^ 2 := by
  have γ := tension_pos p
  have κ := waveNumber_pos (frequency i)
  have w := weight_pos i
  have restoring : p.1.surfaceTension * waveNumber (frequency i) ^ 2 ≤ restoringWeight p (frequency i) := by
    have positive := mul_nonneg (p.2.density).le (gravity_pos p).le
    unfold restoringWeight
    linarith
  have scaled := weighted_height_le_scaled p z i
  have modal := modeField_norm_sq_le i (heightCoefficient p i z)
  have surface : p.1.surfaceTension * ‖term p z i‖ ^ 2 ≤
      2 * (restoringWeight p (frequency i) * ‖heightCoefficient p i z‖ ^ 2) := by
    calc
      _ ≤ p.1.surfaceTension * (2 * waveNumber (frequency i) ^ 2 * ‖heightCoefficient p i z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left modal γ.le
      _ = (2 * ‖heightCoefficient p i z‖ ^ 2) * (p.1.surfaceTension * waveNumber (frequency i) ^ 2) := by ring
      _ ≤ (2 * ‖heightCoefficient p i z‖ ^ 2) * restoringWeight p (frequency i) :=
        mul_le_mul_of_nonneg_left restoring (by positivity)
      _ = _ := by ring
  have product := mul_le_mul_of_nonneg_left surface (sq_nonneg (weight i))
  change ‖term p z i‖ ^ 2 ≤ 2 / (p.1.surfaceTension * weight i ^ 2) * ‖z.scaled i‖ ^ 2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos γ (sq_pos_of_pos w))).mpr
  nlinarith

theorem finite_factor_tail_le (p : Point) (R : ℕ) (s : Finset Index)
    (outside : ∀ i ∈ s, i ∉ squareBand R) : ∑ i ∈ s, modeFactor p i ≤ tailFactor p R := by
  have γ := tension_pos p
  calc
    _ = (2 / p.1.surfaceTension) * ∑ i ∈ s, latticeWeight i := by simp_rw [modeFactor_eq]; rw [Finset.mul_sum]
    _ ≤ (2 / p.1.surfaceTension) * reciprocal R :=
      mul_le_mul_of_nonneg_left (finite_lattice_tail_le R s outside) (by positivity)
    _ = tailFactor p R := by
      unfold reciprocal tailFactor
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem finite_norm_sum_sq_le (p : Point) (z : State p) (R : ℕ) (s : Finset Index)
    (outside : ∀ i ∈ s, i ∉ squareBand R) :
    (∑ i ∈ s, ‖term p z i‖) ^ 2 ≤ tailFactor p R * ‖z‖ ^ 2 := by
  have cauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => ‖term p z i‖) (f := modeFactor p) (g := fun i => ‖z.scaled i‖ ^ 2)
    (fun i _ => modeFactor_nonnegative p i) (fun i _ => sq_nonneg _) (fun i _ => term_norm_sq_le p z i)
  have energy : ∑ i ∈ s, ‖z.scaled i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← scaled_norm z, FreeSurfaceGlobalStateSpace.lp2_norm_sq]
    exact Summable.sum_le_tsum s (fun i _ => sq_nonneg _) (FreeSurfaceGlobalStateSpace.lp2_summable z.scaled)
  exact cauchy.trans (mul_le_mul (finite_factor_tail_le p R s outside) energy
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (tailFactor_nonnegative p R))

theorem finite_norm_sum_le (p : Point) (z : State p) (R : ℕ) (s : Finset Index)
    (outside : ∀ i ∈ s, i ∉ squareBand R) :
    ∑ i ∈ s, ‖term p z i‖ ≤ Real.sqrt (tailFactor p R) * ‖z‖ := by
  have squares := finite_norm_sum_sq_le p z R s outside
  have identity : (Real.sqrt (tailFactor p R) * ‖z‖) ^ 2 = tailFactor p R * ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (tailFactor_nonnegative p R)]
  exact (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).mp
    (squares.trans_eq identity.symm)

theorem term_norm_summable (p : Point) (z : State p) : Summable (fun i => ‖term p z i‖) := by
  apply summable_of_sum_le (fun i => norm_nonneg (term p z i))
  intro s
  exact finite_norm_sum_le p z 0 s (fun i _ => by rw [squareBand_zero]; simp)

theorem term_summable (p : Point) (z : State p) : Summable (term p z) := (term_norm_summable p z).of_norm

theorem norm_tsum_term_le (p : Point) (z : State p) :
    ‖∑' i, term p z i‖ ≤ Real.sqrt (tailFactor p 0) * ‖z‖ := by
  apply (norm_tsum_le_tsum_norm (term_norm_summable p z)).trans
  apply Real.tsum_le_of_sum_le (f := fun i : Index => ‖term p z i‖) (fun i => norm_nonneg _)
  intro s
  exact finite_norm_sum_le p z 0 s (fun i _ => by rw [squareBand_zero]; simp)

/-- Its values are constructed by absolute convergence in the uniform norm. -/
def pointSlope (p : Point) : State p →L[ℝ] SlopeField :=
  ({ toFun := fun z => ∑' i, term p z i
     map_add' := fun x y => by
       simp_rw [term_add]
       exact (term_summable p x).tsum_add (term_summable p y)
     map_smul' := fun c z => by
       simp_rw [term_smul]
       exact (term_summable p z).tsum_const_smul c } : State p →ₗ[ℝ] SlopeField).mkContinuous
    (Real.sqrt (tailFactor p 0)) (norm_tsum_term_le p)

theorem pointSlope_hasSum (p : Point) (z : State p) : HasSum (term p z) (pointSlope p z) :=
  (term_summable p z).hasSum

theorem pointSlope_apply (p : Point) (z : State p) (x : Horizontal) :
    pointSlope p z x = ∑' i, gradient i.1 (heightCoefficient p i z) x := by
  exact (BoundedContinuousFunction.evalCLM ℝ x).map_tsum (term_summable p z)

theorem term_truncate (p : Point) (s : Finset Index) (z : State p) (i : Index) :
    term p (truncate s z) i = if i ∈ s then term p z i else 0 := by
  unfold term
  change modeField i (physicalHeight p (frequency i) (erase p (truncate s z) i)) = _
  rw [erase_truncate, FreeSurfaceGlobalStateSpace.truncate_apply]
  by_cases inside : i ∈ s <;> simp [inside, heightCoefficient_apply, erase_apply]

theorem pointSlope_truncate (p : Point) (s : Finset Index) (z : State p) :
    pointSlope p (truncate s z) = ∑ i ∈ s, term p z i := by
  change (∑' i, term p (truncate s z) i) = _
  calc
    _ = ∑ i ∈ s, term p (truncate s z) i := tsum_eq_sum (fun i hi => by rw [term_truncate, if_neg hi])
    _ = _ := Finset.sum_congr rfl (fun i hi => by rw [term_truncate, if_pos hi])

theorem pointSlope_finite (p : Point) (s : Finset Index) (z : State p) (x : Horizontal) :
    pointSlope p (truncate s z) x = finiteGradient p s (erase p z) x := by
  change (BoundedContinuousFunction.evalCLM ℝ x) (pointSlope p (truncate s z)) = _
  rw [pointSlope_truncate, map_sum]
  change (∑ i ∈ s, gradient i.1 (heightCoefficient p i z) x) = _
  have h := congrFun (finiteGradient_eq_sum p s (erase p z)) x
  simpa only [Finset.sum_apply, heightCoefficient_apply, erase_apply] using h.symm

theorem term_sub (p : Point) (x y : State p) (i : Index) : term p (x - y) i = term p x i - term p y i := by
  simp only [term, map_sub]

theorem pointSlope_norm_le_of_zero_head (p : Point) (z : State p) (R : ℕ)
    (zero : ∀ i ∈ squareBand R, term p z i = 0) :
    ‖pointSlope p z‖ ≤ Real.sqrt (tailFactor p R) * ‖z‖ := by
  apply (norm_tsum_le_tsum_norm (term_norm_summable p z)).trans
  apply Real.tsum_le_of_sum_le (f := fun i : Index => ‖term p z i‖) (fun i => norm_nonneg _)
  intro s
  calc
    _ = ∑ i ∈ s \ squareBand R, ‖term p z i‖ := by
      symm
      apply Finset.sum_subset Finset.sdiff_subset
      intro i inside absent
      have head : i ∈ squareBand R := by
        simpa only [Finset.mem_sdiff, inside, true_and, not_not] using absent
      rw [zero i head, norm_zero]
    _ ≤ _ := finite_norm_sum_le p z R (s \ squareBand R)
      (fun _ inside => (Finset.mem_sdiff.mp inside).2)

theorem uniform_tail_sq (p : Point) (z : State p) (R : ℕ) :
    ‖pointSlope p z - pointSlope p (truncate (squareBand R) z)‖ ^ 2 ≤
      tailFactor p R * ‖z - truncate (squareBand R) z‖ ^ 2 := by
  rw [← map_sub]
  have bound := pointSlope_norm_le_of_zero_head p (z - truncate (squareBand R) z) R (by
    intro i inside
    rw [term_sub, term_truncate, if_pos inside, sub_self])
  have squares := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bound
  simpa only [mul_pow, Real.sq_sqrt (tailFactor_nonnegative p R)] using squares

theorem weighted_tail_norm_sq_le (p : Point) (z : State p) (s : Finset Index) :
    ‖z - truncate s z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have bound := FreeSurfaceGlobalStateSpace.norm_tail_sq_le z.scaled s
    (FreeSurfaceGlobalStateSpace.lp2_summable z.scaled) (fun _ => le_rfl)
  rw [← FreeSurfaceGlobalStateSpace.lp2_norm_sq] at bound
  exact bound.trans (sub_le_self _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem uniform_tail_sq_total (p : Point) (z : State p) (R : ℕ) :
    ‖pointSlope p z - pointSlope p (truncate (squareBand R) z)‖ ^ 2 ≤ tailFactor p R * ‖z‖ ^ 2 :=
  (uniform_tail_sq p z R).trans (mul_le_mul_of_nonneg_left
    (weighted_tail_norm_sq_le p z (squareBand R)) (tailFactor_nonnegative p R))

def slopeToL2 : SlopeField →L[ℝ] SlopeL2 :=
  ({ toFun := fun f => toL2 f f.continuous
     map_add' := fun f g => toL2_add f g f.continuous g.continuous
     map_smul' := fun c f => toL2_smul c f f.continuous } : SlopeField →ₗ[ℝ] SlopeL2).mkContinuous 1 (fun f => by
    have bound := Lp.norm_le_of_ae_bound (f := toL2 f f.continuous) (C := ‖f‖) (norm_nonneg _) (by
      filter_upwards [toL2_ae f f.continuous] with x hx
      rw [hx]
      exact f.norm_coe_le_norm x)
    change ‖toL2 f f.continuous‖ ≤ 1 * ‖f‖
    simpa [measureUnivNNReal] using bound)

theorem slopeToL2_term (p : Point) (z : State p) (i : Index) :
    slopeToL2 (term p z i) = gradientL2 i (heightCoefficient p i z) := rfl

theorem pointSlope_toL2 (p : Point) (z : State p) :
    slopeToL2 (pointSlope p z) = slopeL2 p (erase p z) := by
  have physical := slopeL2_hasSum p (erase p z)
  change HasSum (fun i => gradientL2 i (heightCoefficient p i z)) (slopeL2 p (erase p z)) at physical
  have constructed := (pointSlope_hasSum p z).mapL slopeToL2
  simp only [slopeToL2_term] at constructed
  exact constructed.unique physical

theorem pointSlope_ae (p : Point) (z : State p) :
    (pointSlope p z : Horizontal → SlopeVector) =ᵐ[area] (slopeL2 p (erase p z)) := by
  have h := toL2_ae (pointSlope p z) (pointSlope p z).continuous
  change (slopeToL2 (pointSlope p z) : Horizontal → SlopeVector) =ᵐ[area] pointSlope p z at h
  rw [pointSlope_toL2] at h
  exact h.symm

theorem pointSlope_is_weakGradient (p : Point) (z : State p) :
    IsPeriodicWeakGradient (heightL2 p (erase p z)) (slopeToL2 (pointSlope p z)) := by
  rw [pointSlope_toL2]
  exact slopeL2_is_weakGradient p (erase p z)

theorem gradient_periodic (k : Wavevector) (a : PhaseVector) (j : Fin 2) (x : Horizontal) :
    gradient k a (x + period • Pi.single j 1) = gradient k a x := by
  apply PiLp.ext
  intro l
  simp only [gradient_apply, FreeSurfaceHorizontalRealization.slope_eq_height, height_periodic]

theorem pointSlope_periodic (p : Point) (z : State p) (j : Fin 2) (x : Horizontal) :
    pointSlope p z (x + period • Pi.single j 1) = pointSlope p z x := by
  simp only [pointSlope_apply, gradient_periodic]

theorem square_heads_converge (p : Point) (z : State p) :
    Tendsto (fun R => pointSlope p (truncate (squareBand R) z)) atTop (𝓝 (pointSlope p z)) := by
  have h := (pointSlope_hasSum p z).comp squareBand_cofinal
  exact h.congr' (Eventually.of_forall (fun R => (pointSlope_truncate p (squareBand R) z).symm))

theorem square_heads_uniform (p : Point) (z : State p) :
    TendstoUniformly (fun R x => finiteGradient p (squareBand R) (erase p z) x) (pointSlope p z) atTop := by
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (square_heads_converge p z)
  have same : (fun R => (pointSlope p (truncate (squareBand R) z) : Horizontal → SlopeVector)) =
      (fun R x => finiteGradient p (squareBand R) (erase p z) x) := by
    funext R x
    exact pointSlope_finite p (squareBand R) z x
  rw [same] at h
  exact h

theorem gradient_uniformContinuous (k : Wavevector) (a : PhaseVector) :
    UniformContinuous (gradient k a) := by
  have angleUniform : UniformContinuous (angle k) := by
    let L : Horizontal →L[ℝ] ℝ :=
      (k 0 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2) +
        (k 1 : ℝ) • ContinuousLinearMap.proj (1 : Fin 2)
    exact L.uniformContinuous
  have sinUniform := Real.lipschitzWith_sin.uniformContinuous.comp angleUniform
  have cosUniform := Real.lipschitzWith_cos.uniformContinuous.comp angleUniform
  have body := (sinUniform.const_mul' (-a 0)).add (cosUniform.const_mul' (a 1))
  apply (PiLp.uniformContinuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply uniformContinuous_pi.mpr
  intro j
  fin_cases j
  · simpa [gradient, FreeSurfaceHorizontalRealization.slope, directionFactor, angle,
      Pi.smul_apply, smul_eq_mul] using
      body.const_mul' (Real.sqrt 2 * (k 0 : ℝ))
  · simpa [gradient, FreeSurfaceHorizontalRealization.slope, directionFactor, angle,
      Pi.smul_apply, smul_eq_mul] using
      body.const_mul' (Real.sqrt 2 * (k 1 : ℝ))

theorem finiteGradient_uniformContinuous (p : Point) (s : Finset Index)
    (x : FreeSurfaceGlobalStateSpace.State p) : UniformContinuous (finiteGradient p s x) := by
  rw [finiteGradient_eq_sum]
  classical
  induction s using Finset.induction_on with
  | empty => exact uniformContinuous_const
  | @insert i s absent ih =>
    rw [Finset.sum_insert absent]
    exact (gradient_uniformContinuous _ _).add ih

theorem pointSlope_uniformContinuous (p : Point) (z : State p) :
    UniformContinuous (pointSlope p z : Horizontal → SlopeVector) := by
  apply (square_heads_uniform p z).uniformContinuous
  exact (Eventually.of_forall (fun R => finiteGradient_uniformContinuous p (squareBand R) (erase p z))).frequently

theorem pointSlope_weak_gradient_integral (p : Point) (z : State p) (test : PeriodicTest) (j : Fin 2) :
    (∫ x, heightL2 p (erase p z) x * test.coordinateDerivative j x ∂area) =
      -(∫ x, pointSlope p z x j * test.value x ∂area) := by
  rw [weak_gradient_integral p (erase p z) test j]
  congr 1
  apply integral_congr_ae
  filter_upwards [pointSlope_ae p z] with x hx
  rw [hx]

theorem tailFactor_parameter_floor (p : FreeSurfaceHilbert.AdmittedPoint) (R : ℕ) :
    tailFactor (FreeSurfaceHilbert.toPositivePoint p) R ≤ 800 / (199 * (1 + (R : ℝ) ^ 2)) := by
  have γ := tension_pos (FreeSurfaceHilbert.toPositivePoint p)
  have lower := p.2.surfaceTension.1
  have multiplied := mul_le_mul_of_nonneg_right lower (by positivity : 0 ≤ 1 + (R : ℝ) ^ 2)
  norm_num [FreeSurfacePhysical.lower] at multiplied
  unfold tailFactor
  change 4 / (p.1.surfaceTension * (1 + (R : ℝ) ^ 2)) ≤ _
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- A physical parameter appears in the cutoff; positivity alone gives no universal floor. -/
theorem uniform_tail_cutoff (p : Point) (z : State p) (R : ℕ) (E ε : ℝ)
    (radius_nonnegative : 0 ≤ ε) (energy : ‖z‖ ^ 2 ≤ E)
    (cutoff : 4 * E ≤ p.1.surfaceTension * (1 + (R : ℝ) ^ 2) * ε ^ 2) :
    ‖pointSlope p z - pointSlope p (truncate (squareBand R) z)‖ ≤ ε := by
  have γ := tension_pos p
  have bound := (uniform_tail_sq_total p z R).trans
    (mul_le_mul_of_nonneg_left energy (tailFactor_nonnegative p R))
  have target : tailFactor p R * E ≤ ε ^ 2 := by
    unfold tailFactor
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using cutoff)
  exact (sq_le_sq₀ (norm_nonneg _) radius_nonnegative).mp (bound.trans target)

/-- The native profile recovers its original rational cutoff unchanged. -/
theorem uniform_tail_cutoff_admitted (p : FreeSurfaceHilbert.AdmittedPoint)
    (z : State (FreeSurfaceHilbert.toPositivePoint p)) (R : ℕ) (E ε : ℝ)
    (radius_nonnegative : 0 ≤ ε) (energy : ‖z‖ ^ 2 ≤ E)
    (cutoff : 800 * E ≤ 199 * (1 + (R : ℝ) ^ 2) * ε ^ 2) :
    ‖pointSlope (FreeSurfaceHilbert.toPositivePoint p) z -
      pointSlope (FreeSurfaceHilbert.toPositivePoint p) (truncate (squareBand R) z)‖ ≤ ε := by
  have E_nonnegative : 0 ≤ E := le_trans (sq_nonneg _) energy
  have bound := (uniform_tail_sq_total (FreeSurfaceHilbert.toPositivePoint p) z R).trans
    (mul_le_mul (tailFactor_parameter_floor p R) energy (sq_nonneg _) (by positivity))
  have target : 800 / (199 * (1 + (R : ℝ) ^ 2)) * E ≤ ε ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using cutoff)
  exact (sq_le_sq₀ (norm_nonneg _) radius_nonnegative).mp (bound.trans target)

end
end Navier.Semantics.FreeSurfaceWeightedPointSlope
