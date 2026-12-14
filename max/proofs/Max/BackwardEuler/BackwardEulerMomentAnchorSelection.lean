import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative selection of an opposite-ray moment anchor -/

namespace Max.BackwardEulerMomentAnchorSelection

open Metric Set
open scoped BigOperators

set_option autoImplicit false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- A coordinate bounded on a pool is bounded on its whole hull. A ball in
that hull controls the coordinate on arbitrary displacements. -/
theorem coordinate_bound_of_pool_ball {J : Type*} (pool : J → E) (c : E →ₗ[ℝ] ℝ)
    {ρ : ℝ} (radius : 0 < ρ) (ball : closedBall (0 : E) ρ ⊆ convexHull ℝ (range pool))
    (bounded : ∀ j, |c (pool j)| ≤ 2) (z : E) : |c z| ≤ (2 / ρ) * ‖z‖ := by
  have inBox : convexHull ℝ (range pool) ⊆ c ⁻¹' Icc (-2 : ℝ) 2 :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; exact abs_le.mp (bounded j))
      ((convex_Icc (-2 : ℝ) 2).linear_preimage c)
  by_cases zero : z = 0
  · simp [zero]
  have zn : 0 < ‖z‖ := norm_pos_iff.mpr zero
  have inBall : (ρ / ‖z‖) • z ∈ closedBall (0 : E) ρ := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos radius zn), div_mul_cancel₀ _ zn.ne']
  have scaled : |c ((ρ / ‖z‖) • z)| ≤ 2 := abs_le.mpr (inBox (ball inBall))
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (div_pos radius zn)] at scaled
  have bound : ρ * |c z| ≤ 2 * ‖z‖ := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ zn] at scaled
  calc
    |c z| ≤ 2 * ‖z‖ / ρ := (le_div_iff₀ radius).mpr (by rwa [mul_comm (|c z|)])
    _ = _ := by ring

/-- The chosen singleton anchors and one point on the opposite ray. -/
def rayAnchors (basis : Fin m → E) (s : ℝ) : Fin (m + 1) → E :=
  Fin.cons (-(s • ∑ i, basis i)) basis

private def firstMass (s : ℝ) (t : Fin m → ℝ) : ℝ :=
  (1 - ∑ i, t i) / (1 + (m : ℝ) * s)

private def rayMass (s : ℝ) (t : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (firstMass s t) (fun i => t i + s * firstMass s t)

private theorem rayMass_sum {s : ℝ} (positive : 0 < s) (t : Fin m → ℝ) :
    ∑ i, rayMass s t i = 1 := by
  have denom : 0 < 1 + (m : ℝ) * s := by positivity
  simp only [rayMass, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold firstMass
  field_simp [denom.ne']
  ring

private theorem rayMass_mean (s : ℝ) (t : Fin m → ℝ) (basis : Fin m → E) :
    ∑ i, rayMass s t i • rayAnchors basis s i = ∑ i, t i • basis i := by
  simp only [rayMass, rayAnchors, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    add_smul, Finset.sum_add_distrib, smul_neg, smul_smul, ← Finset.smul_sum]
  rw [mul_comm (firstMass s t) s]
  abel

private theorem rayMass_nonneg {s : ℝ} (positive : 0 < s) {t : Fin m → ℝ}
    (small : ∀ i, |t i| ≤ s / (2 * (1 + (m : ℝ) * s))) : ∀ k, 0 ≤ rayMass s t k := by
  let A : ℝ := 1 + (m : ℝ) * s
  have denom : 0 < A := by dsimp [A]; positivity
  have total : ∑ i, t i ≤ (m : ℝ) * (s / (2 * A)) := by
    calc
      _ ≤ ∑ _ : Fin m, s / (2 * A) := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (small i)
      _ = _ := by simp [nsmul_eq_mul]
  have half : (m : ℝ) * (s / (2 * A)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * A)]
    dsimp [A]
    linarith
  have first : 1 / (2 * A) ≤ firstMass s t := by
    change 1 / (2 * A) ≤ (1 - ∑ i, t i) / A
    have lower : (1 / 2 : ℝ) ≤ 1 - ∑ i, t i := by linarith only [total.trans half]
    calc
      1 / (2 * A) = (1 / 2) / A := (div_div (1 : ℝ) 2 A).symm
      _ ≤ _ := div_le_div_of_nonneg_right lower denom.le
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · exact (by positivity : (0 : ℝ) ≤ 1 / (2 * A)).trans first
  · have coordinate := (abs_le.mp (small i)).1
    have added := mul_le_mul_of_nonneg_left first positive.le
    change 0 ≤ t i + s * firstMass s t
    linarith only [coordinate, added, show s * (1 / (2 * A)) = s / (2 * A) by ring]

/-- A basis with coordinate norms at most `2 / ρ`, completed by a point of
positive opposite-ray scale, gives a simplex with an explicit centered ball. -/
theorem closedBall_subset_rayAnchors (basis : Fin m → E) (coordinate : E → Fin m → ℝ)
    (reconstruct : ∀ z, ∑ i, coordinate z i • basis i = z) {ρ s : ℝ}
    (radius : 0 < ρ) (positive : 0 < s)
    (bounded : ∀ z i, |coordinate z i| ≤ (2 / ρ) * ‖z‖) :
    closedBall (0 : E) (ρ * s / (4 * (1 + (m : ℝ) * s))) ⊆
      convexHull ℝ (range (rayAnchors basis s)) := by
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have small (i : Fin m) : |coordinate z i| ≤ s / (2 * (1 + (m : ℝ) * s)) := by
    calc
      _ ≤ (2 / ρ) * ‖z‖ := bounded z i
      _ ≤ (2 / ρ) * (ρ * s / (4 * (1 + (m : ℝ) * s))) := by gcongr
      _ = _ := by field_simp; ring
  exact mem_convexHull_of_exists_fintype (rayMass s (coordinate z)) (rayAnchors basis s)
    (rayMass_nonneg positive small) (rayMass_sum positive _)
    (fun i => mem_range_self i) ((rayMass_mean s _ basis).trans (reconstruct z))

/-- A ray scale of at least `ρ / (m * R)` gives a radius expressed only in
the inner and outer sizes of the fitted pool. -/
theorem ray_radius_lower {ρ s R : ℝ} (hm : 0 < m) (radius : 0 < ρ) (outer : 0 < R)
    (positive : 0 < s) (scale : ρ / ((m : ℝ) * R) ≤ s) :
    ρ ^ 2 / (4 * (m : ℝ) * (R + ρ)) ≤ ρ * s / (4 * (1 + (m : ℝ) * s)) := by
  have hdim : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hscale := (div_le_iff₀ (by positivity : 0 < (m : ℝ) * R)).mp scale
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4 * ρ by positivity)]

/-- The pool ball furnishes an initial feasible scale from the sum of the
chosen columns, even before reducing the opposite anchor's support. -/
theorem opposite_ray_start {J : Type*} (pool : J → E) (basis : Fin m → E) (hm : 0 < m)
    {ρ R : ℝ} (radius : 0 < ρ) (outer : 0 < R)
    (ball : closedBall (0 : E) ρ ⊆ convexHull ℝ (range pool)) (bounded : ∀ i, ‖basis i‖ ≤ R) :
    -((ρ / ((m : ℝ) * R)) • ∑ i, basis i) ∈ convexHull ℝ (range pool) := by
  have dim : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have scale : 0 < ρ / ((m : ℝ) * R) := by positivity
  have total : ‖∑ i, basis i‖ ≤ (m : ℝ) * R := by
    calc
      _ ≤ ∑ i, ‖basis i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, R := Finset.sum_le_sum fun i _ => bounded i
      _ = _ := by simp [nsmul_eq_mul]
  apply ball
  rw [mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos scale]
  calc
    _ ≤ (ρ / ((m : ℝ) * R)) * ((m : ℝ) * R) := mul_le_mul_of_nonneg_left total scale.le
    _ = _ := div_mul_cancel₀ _ (mul_pos dim outer).ne'

/-- A basis with bounded pool coordinates and a feasible opposite-ray point
at the initial scale or beyond gives the fitted simplex radius. -/
theorem closedBall_subset_rayAnchors_of_pool {J : Type*} (pool : J → E) (basis : Fin m → E)
    (coordinate : Fin m → E →ₗ[ℝ] ℝ) (reconstruct : ∀ z, ∑ i, coordinate i z • basis i = z)
    (hm : 0 < m) {ρ s R : ℝ} (radius : 0 < ρ) (outer : 0 < R)
    (ball : closedBall (0 : E) ρ ⊆ convexHull ℝ (range pool))
    (fitted : ∀ j i, |coordinate i (pool j)| ≤ 2) (scale : ρ / ((m : ℝ) * R) ≤ s) :
    closedBall (0 : E) (ρ ^ 2 / (4 * (m : ℝ) * (R + ρ))) ⊆
      convexHull ℝ (range (rayAnchors basis s)) := by
  have dim : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have positive : 0 < s := (by positivity : 0 < ρ / ((m : ℝ) * R)).trans_le scale
  exact (closedBall_subset_closedBall (ray_radius_lower hm radius outer positive scale)).trans
    (closedBall_subset_rayAnchors basis (fun z i => coordinate i z) reconstruct radius positive
      (fun z i => coordinate_bound_of_pool_ball pool (coordinate i) radius ball (fun j => fitted j i) z))

section SparseRepresentation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {J : Type*}

/-- A law on the finite pool whose center is the opposite-ray point. -/
structure RayRepresentation (pool : J → Fin m → K) (ray : Fin m → K) where
  scale : K
  support : Finset J
  mass : J → K
  positive : ∀ j ∈ support, 0 < mass j
  total : ∑ j ∈ support, mass j = 1
  opposite : (∑ j ∈ support, mass j • pool j) + scale • ray = 0

private theorem exists_ray_direction [Fintype J] (pool : J → Fin m → K) {ray : Fin m → K}
    (nonzero : ray ≠ 0) (many : m < Fintype.card J) :
    ∃ slope : K, ∃ delta : J → K, 0 ≤ slope ∧ delta ≠ 0 ∧ (∑ j, delta j = 0) ∧
      (∑ j, delta j • pool j) + slope • ray = 0 := by
  let equations : Option J → (Fin m → K) × K
    | none => (ray, 0)
    | some j => (pool j, 1)
  have dependent : ¬ LinearIndependent K equations := by
    intro independent
    have cards : Fintype.card J + 1 ≤ m + 1 := by
      simpa [Module.finrank_prod] using independent.fintype_card_le_finrank
    omega
  obtain ⟨direction, null, j, notAllZero⟩ := Fintype.not_linearIndependent_iff.mp dependent
  let v : J → K := fun i => direction (some i)
  let d := direction none
  have massZero : ∑ i, v i = 0 := by
    simpa [equations, v, Fintype.sum_option, Prod.snd_sum, Prod.smul_snd, Prod.snd_add]
      using congrArg Prod.snd null
  have meanZero : (∑ i, v i • pool i) + d • ray = 0 := by
    simpa [equations, v, d, Fintype.sum_option, Prod.fst_sum, Prod.smul_fst, Prod.fst_add, add_comm]
      using congrArg Prod.fst null
  have directionNonzero : v ≠ 0 := by
    intro zero
    have rayZero : d • ray = 0 := by simpa [zero] using meanZero
    have slopeZero := (smul_eq_zero.mp rayZero).resolve_right nonzero
    apply notAllZero
    cases j with
    | none => exact slopeZero
    | some j => exact congrFun zero j
  by_cases forward : 0 ≤ d
  · exact ⟨d, v, forward, directionNonzero, massZero, meanZero⟩
  · refine ⟨-d, -v, by linarith, neg_ne_zero.mpr directionNonzero, ?_, ?_⟩
    · simpa [Pi.neg_apply, ← Finset.sum_neg_distrib] using congrArg Neg.neg massZero
    · simpa [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_add, add_comm]
        using congrArg Neg.neg meanZero

private theorem RayRepresentation.smaller_support {pool : J → Fin m → K} {ray : Fin m → K}
    (law : RayRepresentation pool ray) (nonzero : ray ≠ 0) (many : m < law.support.card) :
    ∃ next : RayRepresentation pool ray, law.scale ≤ next.scale ∧ next.support.card < law.support.card := by
  classical
  let S := law.support
  obtain ⟨slope, step, forward, nontrivial, sumZero, meanZero⟩ :=
    exists_ray_direction (fun i : S => pool i) nonzero (by simpa [S] using many)
  let d (i : J) : K := if hi : i ∈ S then step ⟨i, hi⟩ else 0
  have read (i : S) : d i = step i := by simp [d, i.property]
  have sumStep : ∑ j ∈ S, d j = 0 := by
    rw [← Finset.sum_attach S, Finset.attach_eq_univ]
    simpa only [read] using sumZero
  have meanStep : (∑ j ∈ S, d j • pool j) + slope • ray = 0 := by
    rw [← Finset.sum_attach S, Finset.attach_eq_univ]
    simpa only [read] using meanZero
  let dropping := S.filter fun i => d i < 0
  have canDrop : dropping.Nonempty := by
    by_contra empty
    have nonneg (i : S) : 0 ≤ step i := by
      apply le_of_not_gt
      intro negative
      exact empty ⟨i, Finset.mem_filter.mpr ⟨i.property, (read i).symm ▸ negative⟩⟩
    apply nontrivial
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp sumZero i (Finset.mem_univ i)
  let ratio (j : J) := law.mass j / -d j
  obtain ⟨cut, hc, least⟩ := dropping.exists_min_image ratio canDrop
  obtain ⟨cutIn, cutNegative⟩ := Finset.mem_filter.mp hc
  have timePos : 0 < ratio cut := div_pos (law.positive cut cutIn) (neg_pos.mpr cutNegative)
  let nextMass (j : J) := law.mass j + ratio cut * d j
  have nonneg (j : J) (hj : j ∈ S) : 0 ≤ nextMass j := by
    by_cases decreasing : d j < 0
    · have smaller := least j (Finset.mem_filter.mpr ⟨hj, decreasing⟩)
      have limit := (le_div_iff₀ (neg_pos.mpr decreasing)).mp smaller
      dsimp [nextMass]
      linarith only [limit, show ratio cut * -d j = -(ratio cut * d j) by ring]
    · exact add_nonneg (law.positive j hj).le (mul_nonneg timePos.le (le_of_not_gt decreasing))
  have zero : nextMass cut = 0 := by
    have cancel : ratio cut * -d cut = law.mass cut := div_mul_cancel₀ _ (neg_pos.mpr cutNegative).ne'
    dsimp [nextMass]
    linarith only [cancel, show ratio cut * -d cut = -(ratio cut * d cut) by ring]
  let nextSupport := S.filter fun i => 0 < nextMass i
  have sameTotal : ∑ j ∈ S, nextMass j = 1 := by
    simp only [nextMass, Finset.sum_add_distrib, ← Finset.mul_sum, sumStep, mul_zero, add_zero, S, law.total]
  have sameMean : (∑ j ∈ S, nextMass j • pool j) + (law.scale + ratio cut * slope) • ray = 0 := by
    calc
      _ = ((∑ j ∈ S, law.mass j • pool j) + law.scale • ray) +
          ratio cut • ((∑ j ∈ S, d j • pool j) + slope • ray) := by
        simp only [nextMass, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
        abel
      _ = 0 := by rw [show _ + law.scale • ray = 0 from law.opposite, meanStep, smul_zero, add_zero]
  have removed (j : J) (hin : j ∈ S) (hout : j ∉ nextSupport) : nextMass j = 0 :=
    le_antisymm (le_of_not_gt (fun positive => hout (Finset.mem_filter.mpr ⟨hin, positive⟩))) (nonneg j hin)
  have sub : nextSupport ⊆ S := Finset.filter_subset _ _
  refine ⟨⟨law.scale + ratio cut * slope, nextSupport, nextMass,
      fun _ hi => (Finset.mem_filter.mp hi).2, ?_, ?_⟩,
    le_add_of_nonneg_right (mul_nonneg timePos.le forward), ?_⟩
  · rw [Finset.sum_subset sub removed]
    exact sameTotal
  · rw [Finset.sum_subset sub (fun j hin hout => by rw [removed j hin hout, zero_smul])]
    exact sameMean
  · have out : cut ∉ nextSupport := fun h => (Finset.mem_filter.mp h).2.ne' zero
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨cut, cutIn, out⟩)

/-- Keeping the ray variable in the equality system allows one fewer support
node than an unrestricted convex representation. The ray scale may increase. -/
theorem RayRepresentation.exists_sparse {pool : J → Fin m → K} {ray : Fin m → K}
    (law : RayRepresentation pool ray) (nonzero : ray ≠ 0) :
    ∃ sparse : RayRepresentation pool ray, law.scale ≤ sparse.scale ∧ sparse.support.card ≤ m := by
  classical
  let feasible (k : ℕ) := ∃ rep : RayRepresentation pool ray,
    law.scale ≤ rep.scale ∧ rep.support.card = k
  have initiated : ∃ k, feasible k := ⟨law.support.card, law, le_rfl, rfl⟩
  obtain ⟨rep, scale, size⟩ := Nat.find_spec initiated
  refine ⟨rep, scale, le_of_not_gt fun many => ?_⟩
  obtain ⟨smaller, more, less⟩ := rep.smaller_support nonzero many
  exact (Nat.not_lt_of_ge (Nat.find_min' initiated ⟨smaller, scale.trans more, rfl⟩)) (size ▸ less)

/-- The opposite-ray law and `m` singleton anchors use at most `2m` pool nodes. -/
theorem RayRepresentation.exists_sparse_union [DecidableEq J] {pool : J → Fin m → K}
    {ray : Fin m → K} (law : RayRepresentation pool ray) (nonzero : ray ≠ 0) (basis : Finset J)
    (few : basis.card ≤ m) :
    ∃ sparse : RayRepresentation pool ray, law.scale ≤ sparse.scale ∧ sparse.support.card ≤ m ∧
      (basis ∪ sparse.support).card ≤ 2 * m := by
  obtain ⟨sparse, raised, size⟩ := law.exists_sparse nonzero
  exact ⟨sparse, raised, size,
    (Finset.card_union_le _ _).trans (by simpa [two_mul] using Nat.add_le_add few size)⟩

end SparseRepresentation

/-- A fitted rational column in the Euclidean metric used by replay. -/
def fittedColumn (point : Fin m → ℚ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => (point i : ℝ))

/-- Reduce a feasible rational opposite-ray law and preserve an explicit
interior ball on the resulting union of at most `2m` fitted pool nodes. -/
theorem exists_sparse_fitted_hull {J : Type*} [DecidableEq J] (pool : J → Fin m → ℚ)
    (basis : Fin m → J) (law : RayRepresentation pool (∑ i, pool (basis i)))
    (nonzero : (∑ i, pool (basis i)) ≠ 0) (hm : 0 < m) {ρ R : ℝ}
    (radius : 0 < ρ) (outer : 0 < R)
    (ball : closedBall (0 : EuclideanSpace ℝ (Fin m)) ρ ⊆ convexHull ℝ (range (fittedColumn ∘ pool)))
    (coordinate : Fin m → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ)
    (reconstruct : ∀ z, ∑ i, coordinate i z • fittedColumn (pool (basis i)) = z)
    (fitted : ∀ j i, |coordinate i (fittedColumn (pool j))| ≤ 2)
    (start : ρ / ((m : ℝ) * R) ≤ (law.scale : ℝ)) :
    ∃ support : Finset J, support.card ≤ 2 * m ∧
      closedBall (0 : EuclideanSpace ℝ (Fin m)) (ρ ^ 2 / (4 * (m : ℝ) * (R + ρ))) ⊆
        convexHull ℝ ((fittedColumn ∘ pool) '' (support : Set J)) := by
  let singletons := Finset.univ.image basis
  have count : singletons.card ≤ m := by
    simpa [singletons] using Finset.card_image_le (s := Finset.univ) (f := basis)
  obtain ⟨rep, raised, _, size⟩ := law.exists_sparse_union nonzero singletons count
  let support := singletons ∪ rep.support
  let point := fittedColumn ∘ pool
  let z (i : Fin m) := point (basis i)
  have scale : ρ / ((m : ℝ) * R) ≤ (rep.scale : ℝ) := start.trans (by exact_mod_cast raised)
  have opposite : (∑ j ∈ rep.support, (rep.mass j : ℝ) • point j) = -((rep.scale : ℝ) • ∑ i, z i) := by
    ext i
    have equation := congrFun rep.opposite i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at equation
    have realEquation : (∑ j ∈ rep.support, (rep.mass j : ℝ) * (pool j i : ℝ)) +
        (rep.scale : ℝ) * (∑ k, (pool (basis k) i : ℝ)) = 0 := by exact_mod_cast equation
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, fittedColumn, PiLp.toLp_apply, Function.comp_apply, point, z]
      using eq_neg_of_add_eq_zero_left realEquation
  have contains := closedBall_subset_rayAnchors_of_pool point z coordinate reconstruct hm radius outer
    ball fitted scale
  refine ⟨support, size, contains.trans (convexHull_min ?_ (convex_convexHull ℝ _))⟩
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [rayAnchors, Fin.cons_zero, ← opposite]
    apply (convex_convexHull ℝ _).sum_mem
    · intro j inSupport
      exact_mod_cast (rep.positive j inSupport).le
    · exact_mod_cast rep.total
    · intro j inSupport
      exact subset_convexHull ℝ _ ⟨j, Finset.mem_union_right _ inSupport, rfl⟩
  · exact subset_convexHull ℝ _ ⟨basis k, Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ k)), rfl⟩

/-- info: 'Max.BackwardEulerMomentAnchorSelection.closedBall_subset_rayAnchors_of_pool' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedBall_subset_rayAnchors_of_pool

/-- info: 'Max.BackwardEulerMomentAnchorSelection.RayRepresentation.exists_sparse_union' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RayRepresentation.exists_sparse_union

/-- info: 'Max.BackwardEulerMomentAnchorSelection.exists_sparse_fitted_hull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sparse_fitted_hull

end

end Max.BackwardEulerMomentAnchorSelection
