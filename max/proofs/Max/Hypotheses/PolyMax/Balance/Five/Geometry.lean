import Max.Hypotheses.Electrostatics.Coulomb
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Module

/-! # Squared distances at an isolated off-span equilibrium

The vector of squared distances at any other point lies in the span
of the base vector and the first derivatives. When this representation
is unique, a projective distance profile has at most two realizations.
-/

namespace Max.Hypotheses.PolyMax.Balance.Five

open Electrostatics EuclideanGeometry AffineSubspace Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def square (p : ι → V) (x : V) (i : ι) := dist x (p i) ^ 2

/-- First variations and a common rescaling of squared distances. -/
def lift (p : ι → V) (x : V) : V × ℝ →ₗ[ℝ] (ι → ℝ) where
  toFun z i := ⟪x - p i, z.1⟫ + z.2 * square p x i
  map_add' := by intros; ext; simp [inner_add_right]; ring
  map_smul' := by intros; ext; simp [real_inner_smul_right]; ring

/-- Express the constant row as a first variation. -/
theorem normal [FiniteDimensional ℝ V] {p : ι → V} {x : V}
    (off : x ∉ affineSpan ℝ (Set.range p)) : ∃ u : V, ∀ i, ⟪x - p i, u⟫ = 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, fun i => isEmptyElim i⟩
  let A := affineSpan ℝ (Set.range p)
  let z : V := orthogonalProjection A x
  have hz : z ∈ A := (orthogonalProjection A x).property
  have ne : x - z ≠ 0 := sub_ne_zero.mpr (fun e => off (e.symm ▸ hz))
  have orth : x - z ∈ A.directionᗮ := vsub_orthogonalProjection_mem_direction_orthogonal A x
  refine ⟨(‖x - z‖ ^ 2)⁻¹ • (x - z), fun i => ?_⟩
  have h : ⟪z - p i, x - z⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp orth _
      (vsub_mem_direction hz (mem_affineSpan ℝ (Set.mem_range_self i)))
  rw [real_inner_smul_right, ← sub_add_sub_cancel x z (p i), inner_add_left, h,
    real_inner_self_eq_norm_sq, add_zero, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))]

def shift (x u y : V) := (2 : ℝ) • (y - x) + (‖y - x‖ ^ 2) • u

variable {p : ι → V} {x y u : V}

theorem expansion (hu : ∀ i, ⟪x - p i, u⟫ = 1) (y : V) :
    lift p x (shift x u y, 1) = square p y := by
  funext i
  change ⟪x - p i, shift x u y⟫ + 1 * dist x (p i) ^ 2 = dist y (p i) ^ 2
  rw [shift, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, dist_eq_norm,
    dist_eq_norm, ← sub_add_sub_cancel y x (p i), norm_add_sq_real, real_inner_comm (y - x)]
  ring

theorem square_mem (hu : ∀ i, ⟪x - p i, u⟫ = 1) (y : V) :
    square p y ∈ LinearMap.range (lift p x) :=
  ⟨_, expansion hu y⟩

variable [Fintype ι] {q : ι → ℝ}

/-- A displacement matrix, applied to arbitrary coefficients. -/
def combine (p : ι → V) (x : V) : (ι → ℝ) →ₗ[ℝ] V where
  toFun r := ∑ i, r i • (x - p i)
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul, Finset.smul_sum]

theorem combine_zero (hy : Exceptional p q y) (x : V) :
    combine p x (weight p q y) = 0 := by
  obtain ⟨_, mass, moment⟩ := (exceptional_iff ..).mp hy
  change ∑ i, weight p q y i • (x - p i) = 0
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mass, moment,
    zero_smul, sub_zero]

/-- Displacements span as soon as the first variations of distances
separate velocities. -/
theorem combine_surjective [FiniteDimensional ℝ V]
    (inj : ∀ v, lift p x (v, 0) = 0 → v = 0) :
    Function.Surjective (combine p x) := by
  classical
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro v hv
  apply inj
  funext i
  have site : x - p i ∈ LinearMap.range (combine p x) := by
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    simp [combine]
  simpa [lift] using (Submodule.mem_orthogonal _ _).mp hv _ site

omit [Fintype ι] in
/-- A single projective squared-distance profile has at most two
realizations, as soon as the lift at the base point is injective. -/
theorem fiber_pair (hu : ∀ i, ⟪x - p i, u⟫ = 1) (inj : Function.Injective (lift p x))
    (j : ι) (y : V) :
    ∃ z : V, ∀ w : V, ∀ c : ℝ, square p w = c • square p y → w = y ∨ w = z := by
  let s : Sphere V := ⟨p j, dist y (p j)⟩
  refine ⟨s.secondInter y u, ?_⟩
  intro w c h
  have e : (shift x u w, (1 : ℝ)) = c • (shift x u y, (1 : ℝ)) :=
    inj (by rw [map_smul, expansion hu, expansion hu, h])
  have hc : c = 1 := by simpa using (congrArg Prod.snd e).symm
  rw [hc, one_smul] at h e
  have eq := (Prod.mk.inj e).1
  have line : w ∈ mk' y (ℝ ∙ u) := by
    rw [mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    refine ⟨(‖y - x‖ ^ 2 - ‖w - x‖ ^ 2) / 2, ?_⟩
    unfold shift at eq
    calc
      _ = (w - y) + (1 / 2 : ℝ) •
          (((2 : ℝ) • (y - x) + (‖y - x‖ ^ 2) • u) -
            ((2 : ℝ) • (w - x) + (‖w - x‖ ^ 2) • u)) := by module
      _ = w - y := by rw [eq, sub_self, smul_zero, add_zero]
  have hs : y ∈ s := mem_sphere.mpr rfl
  exact (s.eq_or_eq_secondInter_of_mem_mk'_span_singleton_iff_mem hs line).mpr
    (mem_sphere.mpr ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (congrFun h j)))

end
end Max.Hypotheses.PolyMax.Balance.Five
