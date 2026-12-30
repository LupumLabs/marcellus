import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Energy cost of removing a family of one-index factors

Use orthogonal projections on the ordinary real coordinate space. Their
cost on all coordinate vectors is exactly their dimension. The same
maps will be applied to one tensor index at a time.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Projector

open Finset Submodule

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

abbrev Transform (I : Type*) := (I → ℝ) →ₗ[ℝ] I → ℝ
abbrev Euclid (I : Type*) := EuclideanSpace ℝ I

variable {I : Type*} [Fintype I] {r : ℕ}

def energy (f : I → ℝ) := ∑ i, f i ^ 2

def project (V : Submodule ℝ (Euclid I)) : Transform I :=
  let e := EuclideanSpace.equiv I ℝ
  e.toLinearMap.comp (V.starProjection.toLinearMap.comp e.symm.toLinearMap)

theorem norm (x : Euclid I) : energy x.ofLp = ‖x‖^2 := by
  simp [EuclideanSpace.norm_sq_eq,energy]

theorem projected (V : Submodule ℝ (Euclid I)) (f : I → ℝ) :
    energy (project V f) = ‖V.starProjection (WithLp.toLp 2 f)‖^2 :=
  norm _

theorem pythagoras (V : Submodule ℝ (Euclid I)) (f : I → ℝ) :
    energy f = energy (project V f) + energy (project Vᗮ f) := by
  rw [projected,projected,← norm_sq_eq_add_norm_sq_starProjection]
  exact norm (WithLp.toLp 2 f)

def space (u : Fin r → I → ℝ) : Submodule ℝ (Euclid I) :=
  Submodule.span ℝ (Set.range fun j => (WithLp.toLp 2 (u j) : Euclid I))

omit [Fintype I] in
theorem size (u : Fin r → I → ℝ) : Module.finrank ℝ (space u) ≤ r := by
  exact (finrank_range_le_card (R := ℝ) (M := Euclid I)
    (fun j => WithLp.toLp 2 (u j))).trans_eq (Fintype.card_fin r)

theorem kill (u : Fin r → I → ℝ) (j : Fin r) : project (space u)ᗮ (u j) = 0 := by
  have mem : (WithLp.toLp 2 (u j) : Euclid I) ∈ space u :=
    subset_span (Set.mem_range_self j)
  change ((space u)ᗮ.starProjection (WithLp.toLp 2 (u j))).ofLp = 0
  rw [starProjection_orthogonal_apply_eq_zero mem]
  rfl

variable [DecidableEq I]

theorem point (V : Submodule ℝ (Euclid I)) (i : I) :
    energy (project V (Pi.single i 1)) =
      ∑ j, ((stdOrthonormalBasis ℝ V j).val i)^2 := by
  rw [projected,PiLp.toLp_single,starProjection_apply,← Submodule.coe_norm,
    ← (stdOrthonormalBasis ℝ V).sum_sq_inner_left]
  apply sum_congr rfl
  intro j _
  rw [inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪EuclideanSpace.single i (1:ℝ),_⟫^2 = _
  rw [EuclideanSpace.inner_single_left,map_one,one_mul]

theorem cost (V : Submodule ℝ (Euclid I)) :
    ∑ i, energy (project V (Pi.single i 1)) = (Module.finrank ℝ V : ℝ) := by
  simp_rw [point]
  rw [sum_comm]
  have e (j) : ∑ i, ((stdOrthonormalBasis ℝ V j).val i)^2 = 1 := by
    have eq := norm (stdOrthonormalBasis ℝ V j).val
    rw [← Submodule.coe_norm,OrthonormalBasis.norm_eq_one,one_pow] at eq
    exact eq
  simp [e]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Projector
