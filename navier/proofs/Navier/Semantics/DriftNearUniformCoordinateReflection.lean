import Navier.Semantics.DriftNearUniformCoordinate

/-! Extend the normalized half-interval to a Dirichlet interval by reflection.
The odd first-order coefficient is continuous because the surface is fixed. -/

namespace Navier.Semantics.DriftNearUniformCoordinate

open Set Filter
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 250000

noncomputable section

/-- The unique original depth selected by the normalized coordinate on [0,1]. -/
def originalDepth (h : ℝ) (K : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Function.invFunOn (coordinate h K t) (Icc 0 h) x

section Inverse

variable {h κ B : ℝ} {K : ℝ → ℝ → ℝ} (depth : 0 < h) (positive : 0 < κ)
variable (continuous : Continuous (Function.uncurry K))
variable (band : ∀ t y, K t y ∈ Icc κ B)

include depth positive continuous band in
theorem originalDepth_mem (t x : ℝ) (inside : x ∈ Icc 0 1) :
    originalDepth h K t x ∈ Icc 0 h :=
  Function.invFunOn_mem ((coordinate_bijOn depth positive continuous band t).surjOn inside)

include depth positive continuous band in
theorem coordinate_originalDepth (t x : ℝ) (inside : x ∈ Icc 0 1) :
    coordinate h K t (originalDepth h K t x) = x :=
  (coordinate_bijOn depth positive continuous band t).surjOn.rightInvOn_invFunOn inside

include depth positive continuous band in
theorem originalDepth_coordinate (t y : ℝ) (inside : y ∈ Icc 0 h) :
    originalDepth h K t (coordinate h K t y) = y :=
  (coordinate_bijOn depth positive continuous band t).injOn.leftInvOn_invFunOn inside

include depth positive continuous band in
theorem originalDepth_surface (t : ℝ) : originalDepth h K t 0 = 0 := by
  simpa only [coordinate_surface] using
    originalDepth_coordinate depth positive continuous band t 0 ⟨le_rfl, depth.le⟩

include depth positive continuous band in
/-- The inverse depends continuously on both the original time and normalized depth. -/
theorem originalDepth_continuous :
    ContinuousOn (Function.uncurry (originalDepth h K)) (univ ×ˢ Icc 0 1) := by
  intro p hp
  apply Metric.continuousWithinAt_iff.mpr
  intro ε epsilon
  have Bpos : 0 < B := positive.trans_le ((band p.1 0).1.trans (band p.1 0).2)
  let c := B * h / κ
  have cpos : 0 < c := div_pos (mul_pos Bpos depth) positive
  let difference (q : ℝ × ℝ) := q.2 - coordinate h K q.1 (originalDepth h K p.1 p.2)
  have diffCont : Continuous difference := continuous_snd.sub
    ((coordinate_continuous depth positive continuous band).comp
      (continuous_fst.prodMk continuous_const))
  have diffZero : difference p = 0 :=
    sub_eq_zero.mpr (coordinate_originalDepth depth positive continuous band p.1 p.2 hp.2).symm
  obtain ⟨δ, delta, estimate⟩ :=
    Metric.continuousAt_iff.mp diffCont.continuousAt (ε / c) (div_pos epsilon cpos)
  refine ⟨δ, delta, ?_⟩
  intro q hq nearby
  have localEstimate := estimate nearby
  rw [diffZero, Real.dist_eq, sub_zero] at localEstimate
  have fit := inverse_bound depth positive continuous band q.1
    (originalDepth h K p.1 p.2) (originalDepth h K q.1 q.2)
  rw [coordinate_originalDepth depth positive continuous band q.1 q.2 hq.2] at fit
  rw [Real.dist_eq]
  exact fit.trans_lt (by
    change c * |difference q| < ε
    rw [mul_comm, ← lt_div_iff₀ cpos]
    exact localEstimate)

end Inverse

/-- Even reflection of the principal coefficient at the actual mapped depth. -/
def reflectedDiffusivity (h : ℝ) (K : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  diffusivity h K t (originalDepth h K t |x|)

/-- Even reflection of the original volume forcing at the actual mapped depth. -/
def reflectedForcing (h : ℝ) (K F : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  F t (originalDepth h K t |x|)

/-- Odd reflection of minus the coordinate rate. The two evaluations at
zero depth cancel, and the fixed-surface rate there is zero. -/
def reflectedDrift (h : ℝ) (K : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  rate h K t (originalDepth h K t (max 0 (-x))) -
    rate h K t (originalDepth h K t (max 0 x))

@[simp] theorem reflectedDiffusivity_even (h : ℝ) (K : ℝ → ℝ → ℝ) (t x : ℝ) :
    reflectedDiffusivity h K t (-x) = reflectedDiffusivity h K t x := by
  simp [reflectedDiffusivity]

@[simp] theorem reflectedForcing_even (h : ℝ) (K F : ℝ → ℝ → ℝ) (t x : ℝ) :
    reflectedForcing h K F t (-x) = reflectedForcing h K F t x := by
  simp [reflectedForcing]

@[simp] theorem reflectedDrift_odd (h : ℝ) (K : ℝ → ℝ → ℝ) (t x : ℝ) :
    reflectedDrift h K t (-x) = -reflectedDrift h K t x := by
  simp [reflectedDrift, neg_sub]

section Reflection

variable {h κ B : ℝ} {K : ℝ → ℝ → ℝ} (depth : 0 < h) (positive : 0 < κ)
variable (continuous : Continuous (Function.uncurry K))
variable (band : ∀ t y, K t y ∈ Icc κ B)

include depth positive continuous band in
private theorem at_original_depth_continuous (G : ℝ → ℝ → ℝ)
    (cont : Continuous (Function.uncurry G)) :
    ContinuousOn (fun p : ℝ × ℝ => G p.1 (originalDepth h K p.1 p.2)) (univ ×ˢ Icc 0 1) :=
  cont.comp_continuousOn (continuous_fst.continuousOn.prodMk
    (originalDepth_continuous depth positive continuous band))

private theorem abs_fits {x : ℝ} (inside : x ∈ Icc (-1) 1) : |x| ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, abs_le.mpr inside⟩

include depth positive continuous band in
private theorem reflected_through (G : ℝ → ℝ → ℝ) (cont : Continuous (Function.uncurry G))
    (g : ℝ → ℝ) (continuousG : Continuous g) (fits : MapsTo g (Icc (-1 : ℝ) 1) (Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ => G p.1 (originalDepth h K p.1 (g p.2)))
      ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
  have shape : Continuous (fun p : ℝ × ℝ => (p.1, g p.2)) :=
    continuous_fst.prodMk (continuousG.comp continuous_snd)
  have shapeFit : MapsTo (fun p : ℝ × ℝ => (p.1, g p.2)) (univ ×ˢ Icc (-1) 1)
      (univ ×ˢ Icc 0 1) := fun p hp => ⟨mem_univ _, fits hp.2⟩
  exact (at_original_depth_continuous depth positive continuous band G cont).comp
    shape.continuousOn shapeFit

include depth positive continuous band in
theorem reflectedDiffusivity_continuous :
    ContinuousOn (Function.uncurry (reflectedDiffusivity h K)) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
  reflected_through depth positive continuous band (diffusivity h K)
    (diffusivity_continuous depth positive continuous band) (fun x => |x|) continuous_abs
    (fun _ => abs_fits)

include depth positive continuous band in
theorem reflectedDiffusivity_lower (t x : ℝ) :
    κ ^ 2 / (B * h ^ 2) ≤ reflectedDiffusivity h K t x :=
  diffusivity_lower depth positive continuous band t (originalDepth h K t |x|)

include depth positive continuous band in
theorem reflectedForcing_continuous (F : ℝ → ℝ → ℝ) (forcing : Continuous (Function.uncurry F)) :
    ContinuousOn (Function.uncurry (reflectedForcing h K F)) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
  reflected_through depth positive continuous band F forcing (fun x => |x|) continuous_abs
    (fun _ => abs_fits)

include depth positive continuous band in
private theorem reflected_difference_continuous (G : ℝ → ℝ → ℝ)
    (cont : Continuous (Function.uncurry G)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      G p.1 (originalDepth h K p.1 (max 0 (-p.2))) -
        G p.1 (originalDepth h K p.1 (max 0 p.2)))
      ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
  have leftFit : MapsTo (fun x : ℝ => max 0 (-x)) (Icc (-1) 1) (Icc 0 1) := by
    intro x hx
    have upper : -x ≤ 1 := by linarith only [hx.1]
    exact ⟨le_max_left _ _, max_le zero_le_one upper⟩
  have rightFit : MapsTo (fun x : ℝ => max 0 x) (Icc (-1) 1) (Icc 0 1) :=
    fun _ hx => ⟨le_max_left _ _, max_le zero_le_one hx.2⟩
  have left := reflected_through depth positive continuous band G cont
    (fun x => max 0 (-x)) (continuous_const.max continuous_neg) leftFit
  have right := reflected_through depth positive continuous band G cont
    (fun x => max 0 x) (continuous_const.max continuous_id) rightFit
  exact left.sub right

include depth positive band in
theorem reflectedDrift_continuous (smooth : ContDiff ℝ ∞ (Function.uncurry K)) :
    ContinuousOn (Function.uncurry (reflectedDrift h K)) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
  reflected_difference_continuous depth positive smooth.continuous band (rate h K)
    (rate_continuous depth positive smooth band)

include depth positive continuous band in
/-- At an original point all three reflected coefficients are the ones
from the pullback differential identity. -/
theorem reflected_at_coordinate (F : ℝ → ℝ → ℝ) (t y : ℝ) (inside : y ∈ Icc 0 h) :
    let x := coordinate h K t y
    reflectedDiffusivity h K t x = diffusivity h K t y ∧
    reflectedDrift h K t x = -rate h K t y ∧
    reflectedForcing h K F t x = F t y := by
  have nonneg := ((coordinate_bijOn depth positive continuous band t).mapsTo inside).1
  have atDepth := originalDepth_coordinate depth positive continuous band t y inside
  simp only [reflectedDiffusivity, reflectedForcing, reflectedDrift, abs_of_nonneg nonneg,
    max_eq_left (neg_nonpos.mpr nonneg), max_eq_right nonneg, atDepth,
    originalDepth_surface depth positive continuous band, rate_surface, zero_sub, and_self]

include depth positive continuous band in
/-- The two new Dirichlet corners use the same forcing value as the original bed. -/
theorem reflected_forcing_initial_beds (F : ℝ → ℝ → ℝ) :
    reflectedForcing h K F 0 (-1) = F 0 h ∧ reflectedForcing h K F 0 1 = F 0 h := by
  have atBed := originalDepth_coordinate depth positive continuous band 0 h ⟨depth.le, le_rfl⟩
  rw [coordinate_bed depth positive continuous band] at atBed
  simp [reflectedForcing, atBed]

include depth positive continuous band in
/-- The actual ramp lift forcing satisfies both initial Dirichlet conditions. -/
theorem ramp_forcing_initial_beds (T qEnd : ℝ) :
    reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 (-1) = 0 ∧
    reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 1 = 0 := by
  have contact := reflected_forcing_initial_beds depth positive continuous band
    (DriftNearUniformRampLift.liftForcing h T qEnd K)
  rw [DriftNearUniformRampLift.liftForcing_initial_bed] at contact
  exact contact

include depth positive continuous band in
theorem pullback_reflected_equation (F Zt Zx Zxx : ℝ → ℝ → ℝ) (t y : ℝ) (inside : y ∈ Icc 0 h)
    (normalized : HasDerivAt (Zx t) (Zxx t (coordinate h K t y)) (coordinate h K t y))
    (equation : let x := coordinate h K t y
      Zt t x = reflectedDiffusivity h K t x * Zxx t x + reflectedDrift h K t x * Zx t x +
        reflectedForcing h K F t x) :
    HasDerivAt (DriftNearUniformPDE.flux K (pullbackSlope h K Zx) t)
      (pullbackRate h K Zt Zx t y - F t y) y := by
  obtain ⟨coefficient, drift, forcing⟩ := reflected_at_coordinate depth positive continuous band F t y inside
  dsimp only at equation
  rw [coefficient, drift, forcing, neg_mul, ← sub_eq_add_neg] at equation
  exact pullback_equation positive continuous band t y normalized equation

include depth positive continuous band in
theorem pullback_zero_data (Z : ℝ → ℝ → ℝ) (T : ℝ)
    (initial : ∀ x ∈ Icc (-1 : ℝ) 1, Z 0 x = 0) (bed : ∀ t ∈ Icc 0 T, Z t 1 = 0) :
    (∀ y ∈ Icc 0 h, pullback h K Z 0 y = 0) ∧
    (∀ t ∈ Icc 0 T, pullback h K Z t h = 0) := by
  constructor
  · intro y inside
    have fit := (coordinate_bijOn depth positive continuous band 0).mapsTo inside
    exact initial _ ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans fit.1, fit.2⟩
  · intro t time
    simpa only [pullback, coordinate_bed depth positive continuous band] using bed t time

end Reflection

/-- Evenness of the doubled solution forces the physical Neumann slope to vanish.
Only a spatial derivative at the interior reflection point is needed. -/
theorem pullback_surface_of_even (h : ℝ) (K Z Zx : ℝ → ℝ → ℝ) (t : ℝ)
    (even : ∀ x ∈ Icc (-1) 1, Z t (-x) = Z t x)
    (derivative : HasDerivAt (Z t) (Zx t 0) 0) :
    pullbackSlope h K Zx t 0 = 0 := by
  have reversed : HasDerivAt (Z t) (Zx t 0) (-(0 : ℝ)) := by simpa only [neg_zero] using derivative
  have derivativeReversed := reversed.comp 0 (hasDerivAt_id' (0 : ℝ)).neg
  have range : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), x ∈ Icc (-1) 1 :=
    Icc_mem_nhds (by norm_num) zero_lt_one
  have same : Z t =ᶠ[𝓝 (0 : ℝ)] (Z t ∘ fun x => -x) :=
    range.mono fun x hx => (even x hx).symm
  have sign := ((derivativeReversed.congr_of_eventuallyEq same).unique derivative)
  have zero : Zx t 0 = 0 := by linarith only [sign]
  simp [pullbackSlope, pullback, zero]

end
end Navier.Semantics.DriftNearUniformCoordinate

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.originalDepth_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.originalDepth_continuous
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.reflectedDiffusivity_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.reflectedDiffusivity_lower
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.reflectedDrift_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.reflectedDrift_continuous
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.pullback_reflected_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.pullback_reflected_equation
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.reflected_at_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.reflected_at_coordinate
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.pullback_surface_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.pullback_surface_of_even
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.ramp_forcing_initial_beds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.ramp_forcing_initial_beds
