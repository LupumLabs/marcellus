import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticDerivative
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPolar

/-! # The physical third derivative and its dimensionless tensor

Polarization in the last two slots identifies every mixed component
of the third derivative. Orthogonal changes of frame act on the
directions alone and preserve the local weights.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticOrder

open Electrostatics Conditioned SplitScale NormedSpace BranchCuspImplicit
open BranchQuarticTensor BranchQuarticLine BranchQuarticNormal HeightMomentFrame
open BranchQuarticDerivative Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem symmetric (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (z v w : Space) :
    T p q x z w v = T p q x z v w := by
  have eq : (fun t : ℝ => H p q (x+t • z) w v) =ᶠ[𝓝 (0:ℝ)]
      fun t => H p q (x+t • z) v w := by
    filter_upwards [(BranchFlatRayAxis.along off q z).2] with t ht
    exact BranchCuspQuartic.symmetric ht q v w
  exact (along off q z w v).unique ((along off q z v w).congr_of_eventuallyEq eq)

/-- Site-to-centre unit directions. -/
def directions (p : Fin n → Space) (x : Space) := fun i => normalize (x-p i)

theorem unit (off : ∀ i, x ≠ p i) (i : Fin n) : ‖directions p x i‖ = 1 :=
  norm_normalize (sub_ne_zero.mpr (off i))

theorem directions_eq (U : Frame) (p : Fin n → Space) (x : Space) :
    directions (U ∘ p) (U x) = U ∘ directions p x := by
  funext i
  simp only [directions,Function.comp_apply,NormedSpace.normalize,← map_sub,U.norm_map,map_smul]

def raw (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  fun i => q i / dist x (p i)^5

theorem physical (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a z v w : Space) :
    ⟪a,T p q x z v w⟫ = 6 * form (directions p x) (raw p q x) a z v w := by
  have eq := pair (directions p x) (raw p q x) a z v w 1 1
  rw [one_smul,one_smul] at eq
  have d (y) : ⟪a,T p q x z y y⟫ =
      6 * form (directions p x) (raw p q x) a z y y := diagonal off q z y a
  have h := d (v+w)
  rw [map_add (T p q x z),add_apply,map_add,map_add,symmetric off q z v w,eq,
    inner_add_right,inner_add_right,inner_add_right,d,d] at h
  linarith only [h]

theorem taylor (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) :
    T p q x v v v = (6:ℝ) • BranchQuarticField.third p q x v := by
  apply ext_inner_left ℝ
  intro a
  rw [physical off,real_inner_smul_right,BranchQuarticField.third,projection]
  rfl

variable [NeZero n]

/-- Taylor weights rescaled by squared gap and unsigned slope. -/
def weights (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  (gap p x ^ 2 / slope p q x) • raw p q x

theorem weights_eq (U : Frame) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    weights (U ∘ p) q (U x) = weights p q x := by
  funext i
  simp only [weights,Pi.smul_apply,raw,Function.comp_apply,U.isometry.dist_eq,gap_eq,slope_eq]

theorem normalized (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a z v w : Space) :
    6 * form (directions p x) (weights p q x) a z v w =
      (gap p x ^ 2 / slope p q x) * ⟪a,T p q x z v w⟫ := by
  rw [physical off]
  simp only [form,weights,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem component (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (r : ℝ) (a : Fin 3) (v : Space) :
    form (directions p x) (r • weights p q x) (BranchBinarySlice.basis a) v v v =
      r * response p q x v a := by
  have h := normalized off q (BranchBinarySlice.basis a) v v v
  rw [taylor off,real_inner_smul_right,BranchHarmonicPeak.basis_inner] at h
  have e : form (directions p x) (weights p q x) (BranchBinarySlice.basis a) v v v =
      response p q x v a := by
    rw [response,PiLp.smul_apply,smul_eq_mul]
    linarith only [h]
  rw [← e]
  simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticOrder
