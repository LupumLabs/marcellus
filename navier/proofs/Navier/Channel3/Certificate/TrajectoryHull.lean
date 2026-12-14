import Navier.Channel3.Certificate.TrajectoryPolynomial

/-! Whole-interval witnesses from finite controls on the source carrier. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectoryHull

open FaceTable PressureGraph WallOperators TrajectoryPath TrajectoryAlgebra TrajectoryPolynomial
noncomputable section

theorem squared_hull {ι κ : Type*} [Fintype ι] [Fintype κ] (weight : ι → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (total : ∑ i, weight i = 1)
    (values : ι → κ → ℝ) (bound : ℝ) (controls : ∀ i, ∑ j, values i j^2 ≤ bound) :
    (∑ j, (∑ i, weight i*values i j)^2) ≤ bound := by
  have each (j : κ) : (∑ i, weight i*values i j)^2 ≤ ∑ i, weight i*values i j^2 := by
    have first (i : ι) : Real.sqrt (weight i)*(Real.sqrt (weight i)*values i j) = weight i*values i j := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (nonnegative i)]
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (weight i)) (fun i => Real.sqrt (weight i)*values i j)
    simp only [first, mul_pow, Real.sq_sqrt (nonnegative _), total, one_mul] at cs
    exact cs
  calc
    _ ≤ ∑ j, ∑ i, weight i*values i j^2 := sum_le_sum (fun j _ => each j)
    _ = ∑ i, weight i*(∑ j, values i j^2) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i, weight i*bound := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (controls i) (nonnegative i))
    _ = bound := by rw [← sum_mul, total, one_mul]

theorem eval2_squared {ι : Type*} [Fintype ι] (v : Fin 3 → ι → ℝ) (s bound : ℝ)
    (inside : s ∈ Set.Icc (0 : ℝ) 1) (controls : ∀ i, ∑ j, v i j^2 ≤ bound) :
    (∑ j, eval2 v s j^2) ≤ bound := by
  simp only [eval2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact squared_hull (weights2 s) (weights2_nonnegative s inside) (weights2_sum s) v bound controls

theorem eval4_squared {ι : Type*} [Fintype ι] (v : Fin 5 → ι → ℝ) (s bound : ℝ)
    (inside : s ∈ Set.Icc (0 : ℝ) 1) (controls : ∀ i, ∑ j, v i j^2 ≤ bound) :
    (∑ j, eval4 v s j^2) ≤ bound := by
  simp only [eval4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact squared_hull (weights4 s) (weights4_nonnegative s inside) (weights4_sum s) v bound controls

theorem scaled_counted (grid : ChannelLayout3) (u : Field grid) (q bound : ℝ)
    (positive : 0<q) (nonnegative : 0≤bound)
    (squares : squaredNorm grid (q • u) ≤ q^2*bound^2) : countedNorm grid u ≤ bound := by
  have upper := counted_le_of_squared grid (q • u) (q*bound) (mul_nonneg positive.le nonnegative)
    (by simpa only [mul_pow] using squares)
  rw [counted_smul, abs_of_pos positive] at upper
  exact (mul_le_mul_iff_right₀ positive).mp upper

theorem normalized_inside (t0 t2 t : ℝ) (order : t0<t2) (inside : t ∈ Set.Icc t0 t2) :
    (t-t0)/(t2-t0) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := sub_pos.mpr order
  exact ⟨div_nonneg (sub_nonneg.mpr inside.1) h.le, (div_le_one h).mpr (sub_le_sub_right inside.2 t0)⟩

theorem link_add (grid : ChannelLayout3) (x y : Field grid) (boundary : CenteredSelectors.Boundary grid) :
    linkMatrix grid (x+y) boundary = linkMatrix grid x boundary+linkMatrix grid y boundary := by
  cases boundary <;> funext row column <;>
    simp only [linkMatrix, Pi.add_apply, Pi.zero_apply] <;> ring

theorem link_scale (grid : ChannelLayout3) (a : ℝ) (x : Field grid) (boundary : CenteredSelectors.Boundary grid) :
    linkMatrix grid (a • x) boundary = a • linkMatrix grid x boundary := by
  cases boundary <;> funext row column <;>
    simp only [linkMatrix, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] <;> ring

theorem matrix_add (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (x y : Field grid) : strainMatrix grid admitted c (x+y) = strainMatrix grid admitted c x+strainMatrix grid admitted c y := by
  have cuts (boundary : CenteredSelectors.Boundary grid) :
      cutMatrix grid (x+y) boundary = cutMatrix grid x boundary+cutMatrix grid y boundary := by
    cases boundary <;> funext row column <;> simp only [cutMatrix, Pi.add_apply, Pi.zero_apply] <;> ring
  funext row column
  simp only [strainMatrix, link_add, cuts, Pi.add_apply, mul_add, sum_add_distrib]
  ring

theorem matrix_scale (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (a : ℝ) (x : Field grid) : strainMatrix grid admitted c (a • x) = a • strainMatrix grid admitted c x := by
  have cuts (boundary : CenteredSelectors.Boundary grid) :
      cutMatrix grid (a • x) boundary = a • cutMatrix grid x boundary := by
    cases boundary <;> funext row column <;> simp only [cutMatrix, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] <;> ring
  funext row column
  simp only [strainMatrix, link_scale, cuts, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← mul_sum]
  ring

theorem offMass_add (grid : ChannelLayout3) (x y : Coefficients grid) (row : Faces grid) :
    offMass grid (x+y) row ≤ offMass grid x row+offMass grid y row := by
  unfold offMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro column _
  by_cases same : row=column
  · simp [offPart, same]
  · simpa only [offPart, same, if_false, Pi.add_apply] using abs_add_le (x row column) (y row column)

theorem offMass_scale (grid : ChannelLayout3) (x : Coefficients grid) (row : Faces grid)
    (a : ℝ) (nonnegative : 0≤a) : offMass grid (a • x) row = a*offMass grid x row := by
  simp only [offMass, mul_sum]
  apply sum_congr rfl
  intro column _
  by_cases same : row=column
  · simp [offPart, same]
  · simp only [offPart, same, if_false, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg nonnegative]

theorem penalty_add (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (x y : Field grid) (row : Faces grid) :
    streamingPenalty grid admitted c (x+y) row ≤ streamingPenalty grid admitted c x row+streamingPenalty grid admitted c y row := by
  have bound := sum_le_sum (fun (direction : Fin 3) (_ : direction ∈ univ) =>
    mul_le_mul_of_nonneg_left
      (sum_le_sum (fun (origin : Faces grid) (_ : origin ∈ univ) => offMass_add grid
        (linkMatrix grid x (CenteredSelectors.selected grid admitted origin (SourceBridge.axisOf direction) true))
        (linkMatrix grid y (CenteredSelectors.selected grid admitted origin (SourceBridge.axisOf direction) true)) row))
      (NNReal.coe_nonneg (c (SourceBridge.axisOf direction))))
  simp only [sum_add_distrib, mul_add, mul_sum] at bound
  simp only [streamingPenalty, link_add, matrix_add, Pi.add_apply]
  linarith

theorem penalty_scale (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (a : ℝ) (nonnegative : 0≤a) (x : Field grid) (row : Faces grid) :
    streamingPenalty grid admitted c (a • x) row = a*streamingPenalty grid admitted c x row := by
  simp only [streamingPenalty, link_scale, matrix_scale, offMass_scale grid _ row a nonnegative,
    Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← mul_sum]
  ring

theorem penalty_eval2 (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (v : Fin 3 → Field grid) (s bound : ℝ) (inside : s ∈ Set.Icc (0 : ℝ) 1)
    (rows : ∀ i row, streamingPenalty grid admitted c (v i) row ≤ bound) (row : Faces grid) :
    streamingPenalty grid admitted c (eval2 v s) row ≤ bound := by
  have h0 := weights2_nonnegative s inside 0
  have h1 := weights2_nonnegative s inside 1
  have h2 := weights2_nonnegative s inside 2
  have upper := (penalty_add grid admitted c
    (weights2 s 0 • v 0+weights2 s 1 • v 1) (weights2 s 2 • v 2) row).trans
    (add_le_add (penalty_add grid admitted c (weights2 s 0 • v 0) (weights2 s 1 • v 1) row) le_rfl)
  rw [penalty_scale _ _ _ _ h0, penalty_scale _ _ _ _ h1, penalty_scale _ _ _ _ h2] at upper
  have scalar := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (rows 0 row) h0) (mul_le_mul_of_nonneg_left (rows 1 row) h1))
    (mul_le_mul_of_nonneg_left (rows 2 row) h2)
  have total := weights2_sum s
  rw [Fin.sum_univ_three] at total
  have expression : eval2 v s = weights2 s 0 • v 0+weights2 s 1 • v 1+weights2 s 2 • v 2 := by
    simp only [eval2, Fin.sum_univ_three]
  rw [expression]
  exact upper.trans (scalar.trans_eq (by rw [← add_mul, ← add_mul, total, one_mul]))

theorem gamma_of_rows (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (v : Field grid) (bound : ℝ) (nonnegative : 0≤bound)
    (rows : ∀ row, streamingPenalty grid admitted c v row ≤ bound) :
    (streamingGamma grid admitted c v : ℝ) ≤ bound := by
  change streamingGamma grid admitted c v ≤ ⟨bound,nonnegative⟩
  apply Finset.sup_le
  intro row _
  exact Real.toNNReal_le_iff_le_coe.mpr (rows row)

theorem kappa_bound (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) (k : ℝ) (nonnegative : 0≤k)
    (squared : 4*activeSquared grid c ≤ k^2) : kappa grid c ≤ k := by
  exact (sq_le_sq₀ (kappa_nonnegative grid c) nonnegative).mp (by rw [kappa_squared]; exact squared)

variable (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
  (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
  (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid) (p0 p1 p2 : Cells grid → ℝ)
  (first : t0<t1) (second : t1<t2)
  (R W L gamma k : ℝ) (R0 : 0≤R) (W0 : 0≤W) (L0 : 0≤L) (gamma0 : 0≤gamma) (k0 : 0≤k)
  (k_squared : 4*activeSquared grid c ≤ k^2)
  (raw : ∀ i, squaredNorm grid (residualControls grid admitted c rate (t2-t0) (denominator t0 t1 t2)
    (controls t0 t1 t2 u0 u1 u2) (controls t0 t1 t2 p0 p1 p2) i) ≤ residualDenominator t0 t1 t2^2*R^2)
  (velocity : ∀ i, squaredNorm grid (controls t0 t1 t2 u0 u1 u2 i) ≤ denominator t0 t1 t2^2*W^2)
  (divergence : ∀ i, Navier.Semantics.PressureBounds.squareSum
    (divergenceMap grid admitted c (controls t0 t1 t2 u0 u1 u2 i)) ≤
      denominator t0 t1 t2^2*PressureGap.ell grid c*L^2)
  (strain : ∀ i row, streamingPenalty grid admitted c (controls t0 t1 t2 u0 u1 u2 i) row ≤ denominator t0 t1 t2*gamma)

def quadraticBounds : TrajectorySlab.Bounds grid admitted c positive rate t0 t2
    (TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2) (quadraticDot grid t0 t1 t2 u0 u1 u2)
    (fun _ => 0) (fun t => -gradientMap grid admitted c (pressureCurve grid t0 t1 t2 p0 p1 p2 t)) where
  R := R
  W := W
  lift := L
  gamma := gamma
  forcing := 0
  k := k
  R_nonnegative := R0
  W_nonnegative := W0
  lift_nonnegative := L0
  gamma_nonnegative := gamma0
  forcing_nonnegative := le_rfl
  k_upper := kappa_bound grid c k k0 k_squared
  raw t inside := by
    have normalized := normalized_inside t0 t2 t (first.trans second) inside
    apply scaled_counted grid _ (residualDenominator t0 t1 t2) R
      (residualDenominator_positive t0 t1 t2 first second) R0
    rw [quadratic_raw_numerator grid admitted c rate t0 t1 t2 u0 u1 u2 p0 p1 p2 first second t]
    exact eval4_squared _ _ _ normalized raw
  velocity t inside := by
    have normalized := normalized_inside t0 t2 t (first.trans second) inside
    apply scaled_counted grid _ (denominator t0 t1 t2) W (denominator_positive t0 t1 t2 first second) W0
    rw [quadratic_controls grid t0 t1 t2 u0 u1 u2 first second t]
    exact eval2_squared _ _ _ normalized velocity
  divergence t inside := by
    have normalized := normalized_inside t0 t2 t (first.trans second) inside
    have qpos := denominator_positive t0 t1 t2 first second
    have bound := eval2_squared (fun i => divergenceMap grid admitted c (controls t0 t1 t2 u0 u1 u2 i))
      ((t-t0)/(t2-t0)) (denominator t0 t1 t2^2*PressureGap.ell grid c*L^2) normalized divergence
    have commutation : eval2 (fun i => divergenceMap grid admitted c (controls t0 t1 t2 u0 u1 u2 i)) ((t-t0)/(t2-t0)) =
        divergenceMap grid admitted c (denominator t0 t1 t2 • TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2 t) := by
      rw [quadratic_controls grid t0 t1 t2 u0 u1 u2 first second t]
      simp only [eval2, map_sum, map_smul]
    rw [commutation, map_smul] at bound
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum] at bound
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos qpos)).mp
    simpa only [Navier.Semantics.PressureBounds.squareSum, mul_assoc] using bound
  strain t inside := by
    have normalized := normalized_inside t0 t2 t (first.trans second) inside
    apply gamma_of_rows grid admitted c _ gamma gamma0
    intro row
    have upper := penalty_eval2 grid admitted c (controls t0 t1 t2 u0 u1 u2)
      ((t-t0)/(t2-t0)) (denominator t0 t1 t2*gamma) normalized strain row
    rw [← quadratic_controls grid t0 t1 t2 u0 u1 u2 first second t,
      penalty_scale grid admitted c _ (denominator_positive t0 t1 t2 first second).le] at upper
    exact (mul_le_mul_iff_right₀ (denominator_positive t0 t1 t2 first second)).mp upper
  force t _ := by
    rw [gradient_force_zero grid admitted c positive, counted_zero]

include first second R0 W0 L0 gamma0 k0 k_squared raw velocity divergence strain in
 theorem quadratic_slab_radius (u : ℝ → Field grid)
    (reference : TrajectorySlab.Reference grid admitted c positive rate t0 t2 (fun _ => 0) u)
    (radius : ℝ)
    (initial : countedNorm grid (TrajectorySlab.error grid admitted c positive u (TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2) t0) ≤ radius) :
    ∀ t ∈ Set.Icc t0 t2, countedNorm grid
      (TrajectorySlab.error grid admitted c positive u (TrajectoryPath.quadratic grid t0 t1 t2 u0 u1 u2) t) ≤
      TrajectorySlab.propagate radius (gamma+k*L-WallGap.lambdaL grid rate)
        (R+(WallGap.delta grid rate+2*k*W)*L) (t-t0) := by
  let bounds := quadraticBounds grid admitted c positive rate t0 t1 t2 u0 u1 u2 p0 p1 p2 first second
    R W L gamma k R0 W0 L0 gamma0 k0 k_squared raw velocity divergence strain
  have consumer := TrajectorySlab.slab_radius reference (TrajectorySlab.quadratic_curve grid t0 t1 t2 u0 u1 u2)
    bounds radius initial
  simpa only [TrajectorySlab.Bounds.growth, TrajectorySlab.Bounds.eta, TrajectorySlab.Bounds.epsilon,
    bounds, quadraticBounds, add_zero] using consumer

theorem lerp_squared {ι : Type*} [Fintype ι] (a b : ι → ℝ) (s bound : ℝ)
    (inside : s ∈ Set.Icc (0 : ℝ) 1) (first : ∑ i, a i^2 ≤ bound) (last : ∑ i, b i^2 ≤ bound) :
    (∑ i, lerp a b s i^2) ≤ bound := by
  have wp : ∀ i : Fin 2, 0≤(![1-s,s] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · simpa using inside.2
    · simpa using inside.1
  have vc : ∀ i : Fin 2, (∑ j, (![a,b] : Fin 2 → ι → ℝ) i j^2) ≤ bound := by
    intro i
    fin_cases i
    · simpa using first
    · simpa using last
  have result := squared_hull (fun i : Fin 2 => ![1-s,s] i) wp (by simp [Fin.sum_univ_two]) ![a,b] bound vc
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lerp, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using result

theorem penalty_lerp (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (a b : Field grid) (s bound : ℝ) (inside : s ∈ Set.Icc (0 : ℝ) 1)
    (first : ∀ row, streamingPenalty grid admitted c a row ≤ bound)
    (last : ∀ row, streamingPenalty grid admitted c b row ≤ bound) (row : Faces grid) :
    streamingPenalty grid admitted c (lerp a b s) row ≤ bound := by
  have h0 : 0≤1-s := sub_nonneg.mpr inside.2
  have upper := penalty_add grid admitted c ((1-s) • a) (s • b) row
  rw [penalty_scale _ _ _ _ h0, penalty_scale _ _ _ _ inside.1] at upper
  exact upper.trans ((add_le_add (mul_le_mul_of_nonneg_left (first row) h0)
    (mul_le_mul_of_nonneg_left (last row) inside.1)).trans_eq (by ring))

def affineBounds (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (t0 t1 : ℝ) (u0 u1 : Field grid) (p0 p1 : Cells grid → ℝ) (order : t0<t1)
    (R W L gamma k : ℝ) (R0 : 0≤R) (W0 : 0≤W) (L0 : 0≤L) (gamma0 : 0≤gamma) (k0 : 0≤k)
    (k_squared : 4*activeSquared grid c ≤ k^2)
    (raw : ∀ i, squaredNorm grid (affineResidualControls grid admitted c rate (t1-t0) u0 u1 p0 p1 i) ≤ (2*(t1-t0))^2*R^2)
    (velocity0 : squaredNorm grid u0 ≤ W^2) (velocity1 : squaredNorm grid u1 ≤ W^2)
    (divergence0 : Navier.Semantics.PressureBounds.squareSum (divergenceMap grid admitted c u0) ≤ PressureGap.ell grid c*L^2)
    (divergence1 : Navier.Semantics.PressureBounds.squareSum (divergenceMap grid admitted c u1) ≤ PressureGap.ell grid c*L^2)
    (strain0 : ∀ row, streamingPenalty grid admitted c u0 row ≤ gamma)
    (strain1 : ∀ row, streamingPenalty grid admitted c u1 row ≤ gamma) :
    TrajectorySlab.Bounds grid admitted c positive rate t0 t1 (affine grid t0 t1 u0 u1)
      (fun _ => affineDot grid t0 t1 u0 u1) (fun _ => 0)
      (fun t => -gradientMap grid admitted c (lerp p0 p1 ((t-t0)/(t1-t0)))) where
  R := R
  W := W
  lift := L
  gamma := gamma
  forcing := 0
  k := k
  R_nonnegative := R0
  W_nonnegative := W0
  lift_nonnegative := L0
  gamma_nonnegative := gamma0
  forcing_nonnegative := le_rfl
  k_upper := kappa_bound grid c k k0 k_squared
  raw t inside := by
    have normalized := normalized_inside t0 t1 t order inside
    apply scaled_counted grid _ (2*(t1-t0)) R (by have := sub_pos.mpr order; positivity) R0
    rw [affine_raw_numerator grid admitted c rate t0 t1 u0 u1 p0 p1 order t]
    exact eval2_squared _ _ _ normalized raw
  velocity t inside := by
    apply counted_le_of_squared grid _ W W0
    rw [affine_as_lerp]
    exact lerp_squared u0 u1 _ _ (normalized_inside t0 t1 t order inside) velocity0 velocity1
  divergence t inside := by
    rw [affine_as_lerp]
    change (∑ cell, (divergenceMap grid admitted c (lerp u0 u1 ((t-t0)/(t1-t0)))) cell^2) ≤ _
    have commute : divergenceMap grid admitted c (lerp u0 u1 ((t-t0)/(t1-t0))) =
        lerp (divergenceMap grid admitted c u0) (divergenceMap grid admitted c u1) ((t-t0)/(t1-t0)) := by
      simp only [lerp, map_add, map_smul]
    rw [commute]
    exact lerp_squared _ _ _ _ (normalized_inside t0 t1 t order inside) divergence0 divergence1
  strain t inside := by
    rw [affine_as_lerp]
    exact gamma_of_rows grid admitted c _ gamma gamma0
      (penalty_lerp grid admitted c u0 u1 _ gamma (normalized_inside t0 t1 t order inside) strain0 strain1)
  force t _ := by rw [gradient_force_zero grid admitted c positive, counted_zero]

theorem gap_admission (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (ell0 : ℝ) (ell0_positive : 0<ell0)
    (x : ell0*(nx grid : ℝ)^2 ≤ 16*(c .X : ℝ)^2)
    (z : ell0*(nz grid : ℝ)^2 ≤ 16*(c .Z : ℝ)^2)
    (y : 2≤ny grid → ell0*(ny grid : ℝ)^2 ≤ 4*(c .Y : ℝ)^2) :
    0<ell0 ∧ ell0≤PressureGap.ell grid c := by
  have px : 0<(nx grid : ℝ) := by exact_mod_cast (show 0<nx grid by have := admitted.nx_min; omega)
  have py : 0<(ny grid : ℝ) := by exact_mod_cast (show 0<ny grid by have := admitted.ny_min; omega)
  have pz : 0<(nz grid : ℝ) := by exact_mod_cast (show 0<nz grid by have := admitted.nz_min; omega)
  have hx : ell0≤PressureGap.ellX grid c := (le_div_iff₀ (sq_pos_of_pos px)).mpr x
  have hz : ell0≤PressureGap.ellZ grid c := (le_div_iff₀ (sq_pos_of_pos pz)).mpr z
  refine ⟨ell0_positive, ?_⟩
  unfold PressureGap.ell
  split_ifs with thin
  · exact le_min hx hz
  · have thick : 2≤ny grid := by have := admitted.ny_min; omega
    exact le_min hx (le_min ((le_div_iff₀ (sq_pos_of_pos py)).mpr (y thick)) hz)

theorem divergence_lower_gap (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (ell0 q L : ℝ) (ell0_positive : 0<ell0)
    (x : ell0*(nx grid : ℝ)^2 ≤ 16*(c .X : ℝ)^2)
    (z : ell0*(nz grid : ℝ)^2 ≤ 16*(c .Z : ℝ)^2)
    (y : 2≤ny grid → ell0*(ny grid : ℝ)^2 ≤ 4*(c .Y : ℝ)^2)
    (u : Field grid)
    (bound : Navier.Semantics.PressureBounds.squareSum (divergenceMap grid admitted c u) ≤ q^2*ell0*L^2) :
    Navier.Semantics.PressureBounds.squareSum (divergenceMap grid admitted c u) ≤ q^2*PressureGap.ell grid c*L^2 := by
  have lower := (gap_admission grid admitted c ell0 ell0_positive x z y).2
  exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lower (sq_nonneg q)) (sq_nonneg L))

theorem split4_squared {ι : Type*} [Fintype ι] (v : Fin 5 → ι → ℝ) (s bound : ℝ)
    (inside : s ∈ Set.Icc (0 : ℝ) 1)
    (left : ∀ i, ∑ j, left4 v i j^2 ≤ bound) (right : ∀ i, ∑ j, right4 v i j^2 ≤ bound) :
    (∑ j, eval4 v s j^2) ≤ bound := by
  rcases split_coordinate s inside with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
  · rw [← left4_value]
    exact eval4_squared _ _ _ hz left
  · rw [← right4_value]
    exact eval4_squared _ _ _ hz right

theorem split2_squared {ι : Type*} [Fintype ι] (v : Fin 3 → ι → ℝ) (s bound : ℝ)
    (inside : s ∈ Set.Icc (0 : ℝ) 1)
    (left : ∀ i, ∑ j, left2 v i j^2 ≤ bound) (right : ∀ i, ∑ j, right2 v i j^2 ≤ bound) :
    (∑ j, eval2 v s j^2) ≤ bound := by
  rcases split_coordinate s inside with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
  · rw [← left2_value]
    exact eval2_squared _ _ _ hz left
  · rw [← right2_value]
    exact eval2_squared _ _ _ hz right

end
end Navier.Channel3.Certificate.TrajectoryHull
