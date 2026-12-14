import Navier.Semantics.DriftNearUniformPDE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The original flux has a homogeneous Neumann condition at an absorbing
bed. Exponential damping and a nonnegative convex cutoff apply the mixed
maximum principle with a bounded zeroth-order coefficient. -/

namespace Navier.Semantics.DriftNearUniformPDE

open Set Filter
open DriftDepthMonotone (slab_nonpos_mixed)
open DriftNearUniformPhysical (cumulative)
open DriftShearBound (profileMoment)
open scoped Topology

set_option autoImplicit false

noncomputable section

private theorem positive_pow_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ (n + 2))
      ((↑(n + 2) : ℝ) * (max x 0) ^ (n + 1)) x := by
  have power (z : ℝ) : HasDerivAt (fun y : ℝ => y ^ (n + 2))
      ((↑(n + 2) : ℝ) * z ^ (n + 1)) z := by
    simpa only [show n + 2 - 1 = n + 1 by omega] using hasDerivAt_pow (n + 2) z
  have zeroPower : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
  rcases lt_trichotomy x 0 with neg | eq | pos
  · rw [max_eq_right neg.le, zeroPower, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds neg] with y hy
    rw [max_eq_right hy.le, zero_pow (by omega : n + 2 ≠ 0)]
  · subst x
    rw [max_self, zeroPower, mul_zero]
    have fromRight : HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (n + 2)) 0 (Ici 0) 0 := by
      have deriv : HasDerivAt (fun y : ℝ => y ^ (n + 2)) 0 0 := by
        simpa only [zeroPower, mul_zero] using power 0
      apply deriv.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro y hy
      rw [max_eq_left hy]
    have fromLeft : HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (n + 2)) 0 (Iic 0) 0 := by
      apply (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr_of_mem _ self_mem_Iic
      intro y hy
      rw [max_eq_right hy, zero_pow (by omega : n + 2 ≠ 0)]
    have whole := fromLeft.union fromRight
    rw [Iic_union_Ici] at whole
    exact whole.hasDerivAt univ_mem
  · rw [max_eq_left pos.le]
    refine (power x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds pos] with y hy
    rw [max_eq_left hy.le]

private theorem cube_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ 3) (3 * (max x 0) ^ 2) x := by
  simpa using positive_pow_derivative 1 x

private theorem square_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max x 0) x := by
  simpa using positive_pow_derivative 0 x

/-- A bounded reaction is compatible with the mixed maximum principle.
The positive-part cube has two derivatives even where the flux changes sign. -/
private theorem mixed_reaction_nonpos {h T rate : ℝ} {V Vt Vy Vyy a b : ℝ → ℝ → ℝ}
    (depth : 0 < h)
    (continuous : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (initial : ∀ y ∈ Icc 0 h, V 0 y ≤ 0)
    (surface : ∀ t ∈ Icc 0 T, V t 0 ≤ 0)
    (bed : ∀ t ∈ Ioc 0 T, HasDerivWithinAt (V t) 0 (Icc 0 h) h)
    (timeDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
      HasDerivWithinAt (fun s => V s y) (Vt t y) (Icc 0 t) t)
    (depthDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (V t) (Vy t y) y)
    (depthSecond : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Vy t) (Vyy t y) y)
    (equation : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
      0 ≤ a t y ∧ b t y ≤ rate ∧ Vt t y = a t y * Vyy t y + b t y * V t y) :
    ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, V t y ≤ 0 := by
  let weight (t : ℝ) := Real.exp (-rate * t)
  let F (t y : ℝ) := weight t * V t y
  let Ft (t y : ℝ) := weight t * (Vt t y - rate * V t y)
  let Fy (t y : ℝ) := weight t * Vy t y
  let Fyy (t y : ℝ) := weight t * Vyy t y
  let P (t y : ℝ) := max (F t y) 0
  let D (t y : ℝ) := P t y ^ 3
  let Dt (t y : ℝ) := 3 * P t y ^ 2 * Ft t y
  let Dy (t y : ℝ) := 3 * P t y ^ 2 * Fy t y
  let Dyy (t y : ℝ) := 6 * P t y * (Fy t y) ^ 2 + 3 * P t y ^ 2 * Fyy t y
  have weightPos (t : ℝ) : 0 < weight t := Real.exp_pos _
  have weightDeriv (t : ℝ) : HasDerivAt weight (-rate * weight t) t := by
    simpa only [weight, id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id' t).const_mul (-rate)).exp)
  have cont : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc 0 T ×ˢ Icc 0 h) := by
    have weightCont : Continuous (fun p : ℝ × ℝ => weight p.1) :=
      Real.continuous_exp.comp (continuous_fst.const_mul (-rate))
    exact (continuous_max.comp_continuousOn
      ((weightCont.continuousOn.mul continuous).prodMk continuousOn_const)).pow 3
  have cutoff t y (nonpositive : V t y ≤ 0) : D t y = 0 := by
    have sign : F t y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (weightPos t).le nonpositive
    simp [D, P, max_eq_right sign]
  have smoothDepth (t : ℝ) (ht : t ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioo 0 h) :
      HasDerivAt (F t) (Fy t y) y := (depthDeriv t ht y hy).const_mul (weight t)
  have sign := slab_nonpos_mixed (D := D) (Dt := Dt) (Dy := Dy) (Dyy := Dyy)
    (a := a) depth cont
    (fun y hy => (cutoff 0 y (initial y hy)).le)
    (fun t ht => (cutoff t 0 (surface t ht)).le) ?_ ?_ ?_ ?_ ?_
  · intro t ht y hy
    by_contra! positive
    have raised : 0 < P t y := (mul_pos (weightPos t) positive).trans_le (le_max_left _ _)
    exact (not_lt_of_ge (sign t ht y hy)) (pow_pos raised 3)
  · intro t ht
    have dF : HasDerivWithinAt (F t) 0 (Icc 0 h) h := by
      simpa only [mul_zero] using (bed t ht).const_mul (weight t)
    refine ⟨0, le_rfl, ?_⟩
    simpa only [D, P, Function.comp_def, mul_zero] using
      (cube_derivative (F t h)).comp_hasDerivWithinAt h dF
  · intro t ht y hy
    have dF : HasDerivWithinAt (fun s => F s y) (Ft t y) (Icc 0 t) t := by
      refine ((weightDeriv t).hasDerivWithinAt.fun_mul (timeDeriv t ht y hy)).congr_deriv ?_
      dsimp only [F, Ft]
      ring
    exact (cube_derivative (F t y)).comp_hasDerivWithinAt t dF
  · intro t ht y hy
    exact (cube_derivative (F t y)).comp y (smoothDepth t ht y hy)
  · intro t ht y hy
    have first := (square_derivative (F t y)).comp y (smoothDepth t ht y hy)
    have second : HasDerivAt (Fy t) (Fyy t y) y := (depthSecond t ht y hy).const_mul (weight t)
    refine ((first.const_mul 3).fun_mul second).congr_deriv ?_
    dsimp only [Dyy, P, Function.comp_def]
    ring
  · intro t ht y hy
    obtain ⟨nonneg, bounded, motion⟩ := equation t ht y hy
    refine ⟨nonneg, ?_⟩
    by_cases below : F t y ≤ 0
    · simp [Dt, Dyy, P, max_eq_right below]
    have vpos : 0 < V t y := (mul_pos_iff_of_pos_left (weightPos t)).mp (lt_of_not_ge below)
    have reaction : (b t y - rate) * V t y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bounded) vpos.le
    have damped : Ft t y ≤ a t y * Fyy t y := by
      dsimp only [Ft, Fyy]
      rw [motion]
      calc
        _ = weight t * (a t y * Vyy t y + (b t y - rate) * V t y) := by ring
        _ ≤ weight t * (a t y * Vyy t y) :=
          mul_le_mul_of_nonneg_left (add_le_of_nonpos_right reaction) (weightPos t).le
        _ = _ := by ring
    have cutNonneg : 0 ≤ P t y := le_max_right _ _
    have convex : 0 ≤ 6 * P t y * (Fy t y) ^ 2 := by positivity
    calc
      Dt t y ≤ 3 * P t y ^ 2 * (a t y * Fyy t y) :=
        mul_le_mul_of_nonneg_left damped (by positivity)
      _ = a t y * (3 * P t y ^ 2 * Fyy t y) := by ring
      _ ≤ a t y * Dyy t y := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left convex) nonneg

/-- The shared mixed derivative is the time derivative of the depth slope
and the depth derivative of the velocity rate. -/
structure SmoothFluxEvolution (h T : ℝ) (Ut Uy K Kt Uty : ℝ → ℝ → ℝ) : Prop where
  timeK : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
    HasDerivWithinAt (fun s => K s y) (Kt t y) (Icc 0 T) t
  timeUy : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
    HasDerivWithinAt (fun s => Uy s y) (Uty t y) (Icc 0 T) t
  depthUt : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Ut t) (Uty t y) y

/-- The actual diffusion flux stays nonpositive at every point of the
closed slab. Positive diffusivity is needed only in the interior. -/
theorem flux_nonpos {h T rate : ℝ} {U Ut Uy K Kt Uty : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    (derivatives : SmoothFluxEvolution h T Ut Uy K Kt Uty)
    (depth : 0 < h) (horizon : 0 ≤ T) (forcing : ∀ t ∈ Ioc 0 T, 0 ≤ q t)
    (positive : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 < K t y)
    (growth : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, Kt t y / K t y ≤ rate) :
    ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, flux K Uy t y ≤ 0 := by
  let Vt (t y : ℝ) := Kt t y * Uy t y + K t y * Uty t y
  refine mixed_reaction_nonpos (rate := rate) (Vt := Vt) (Vy := Ut) (Vyy := Uty)
    (a := K) (b := fun t y => Kt t y / K t y) depth solution.continuousFlux
    (fun y hy => (initial_flux_zero solution depth horizon hy).le) ?_
    (fun _ ht => flux_bed_derivative solution depth ht) ?_ solution.equation derivatives.depthUt ?_
  · intro t ht
    rcases ht.1.eq_or_lt with start | after
    · subst t
      exact (initial_flux_zero solution depth horizon ⟨le_rfl, depth.le⟩).le
    · rw [solution.surface t ⟨after, ht.2⟩]
      exact neg_nonpos.mpr (forcing t ⟨after, ht.2⟩)
  · intro t ht y hy
    exact ((derivatives.timeK t ht y hy).fun_mul (derivatives.timeUy t ht y hy)).mono
      (Icc_subset_Icc_right ht.2)
  · intro t ht y hy
    have k := positive t ht y hy
    exact ⟨k.le, growth t ht y hy, by
      unfold Vt flux
      field_simp [k.ne']
      ring⟩

/-- Sign of the original flux gives depth antitonicity, and the zero bed
value then gives nonnegativity of the same velocity profile. -/
theorem nonnegative_and_antitone {h T rate : ℝ} {U Ut Uy K Kt Uty : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    (derivatives : SmoothFluxEvolution h T Ut Uy K Kt Uty)
    (depth : 0 < h) (horizon : 0 ≤ T) (forcing : ∀ t ∈ Ioc 0 T, 0 ≤ q t)
    (positive : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 < K t y)
    (growth : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, Kt t y / K t y ≤ rate) :
    ∀ t ∈ Icc 0 T, (∀ y ∈ Icc 0 h, 0 ≤ U t y) ∧ AntitoneOn (U t) (Icc 0 h) := by
  have fluxBound := flux_nonpos solution derivatives depth horizon forcing positive growth
  intro t ht
  have antitone : AntitoneOn (U t) (Icc 0 h) := by
    rcases ht.1.eq_or_lt with start | after
    · subst t
      intro y hy z hz _
      rw [solution.initial y hy, solution.initial z hz]
    · have continuity : ContinuousOn (U t) (Icc 0 h) :=
        solution.velocity.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hy => ⟨ht, hy⟩)
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := Uy t) (convex_Icc _ _) continuity
      · intro y hy
        exact (solution.depthDeriv t ht y (interior_subset hy)).mono interior_subset
      · intro y hy
        rw [interior_Icc] at hy
        exact nonpos_of_mul_nonpos_right (fluxBound t ht y ⟨hy.1.le, hy.2.le⟩)
          (positive t ⟨after, ht.2⟩ y hy)
  refine ⟨?_, antitone⟩
  intro y hy
  rw [← solution.bed t ht]
  exact antitone hy ⟨depth.le, le_rfl⟩ hy.2

/-- The scaled one-percent ramp follows directly from the strong physical
PDE and its shared mixed derivative. No velocity sign data are supplied. -/
theorem scaled_one_percent_ramp_of_pde {rate : ℝ} {U Ut Uy K Kt Uty : ℝ → ℝ → ℝ}
    (solution : SmoothConservative 2 (71 / 64) U Ut Uy K (fun t => 2 * t / (71 / 64)))
    (derivatives : SmoothFluxEvolution 2 (71 / 64) Ut Uy K Kt Uty)
    (elliptic : ∀ t ∈ Ioc 0 (71 / 64), ∀ y ∈ Ioo 0 2, 198 / 25 ≤ K t y)
    (growth : ∀ t ∈ Ioc 0 (71 / 64), ∀ y ∈ Ioo 0 2, Kt t y / K t y ≤ rate) :
    ∀ t ∈ Icc 0 (71 / 64), cumulative U t 2 ≤ 50 / 99 ∧
      profileMoment 2 (U t) ≤ 1250 / 9801 ∧ profileMoment 2 (U t) < 23 / 64 := by
  have profile := to_physical solution (by norm_num) (by norm_num)
  have flags := nonnegative_and_antitone solution derivatives (by norm_num) (by norm_num)
    (fun t ht => div_nonneg (mul_nonneg (by norm_num) ht.1.le) (by norm_num))
    (fun t ht y hy => (by norm_num : (0 : ℝ) < 198 / 25).trans_le (elliptic t ht y hy)) growth
  exact DriftNearUniformPhysical.scaled_one_percent_ramp_whole_window profile elliptic
    (fun t ht => (flags t ht).1) (fun t ht => (flags t ht).2)

end
end Navier.Semantics.DriftNearUniformPDE

/-- info: 'Navier.Semantics.DriftNearUniformPDE.flux_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPDE.flux_nonpos

/-- info: 'Navier.Semantics.DriftNearUniformPDE.nonnegative_and_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPDE.nonnegative_and_antitone

/-- info: 'Navier.Semantics.DriftNearUniformPDE.scaled_one_percent_ramp_of_pde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPDE.scaled_one_percent_ramp_of_pde
