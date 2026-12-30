import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveProjected
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatIdeal
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Common polynomial coordinates for a full sample

Every coordinate of a polynomial chart has absolute coefficient sum
at most three. There is no restriction on its degree or injectivity.
In particular, the identity chart samples the whole unit box and a
one-parameter polynomial arc may be evaluated by ignoring two inputs.
The estimates are uniform for every finite sample of the unit box.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMap

open MvPolynomial Finset BranchFormShear BranchFlatCost BranchFlatMoment
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space}

theorem mass (P : Form) (v : ι → Space) :
    Cost v (fun i => eval (v i) P) (size P) := by
  simp only [eval_eq',size]
  apply BranchJetRank.finite
  intro d _
  simpa only [mon,mul_one] using
    (BranchFlatIdeal.monomial v (fun j => d j)).scale (coeff d P)

structure Chart where
  map : Fin 3 → Form
  short : ∀ j, size (map j) ≤ 3

def Chart.atPoint (F : Chart) (w : Space) : Space :=
  WithLp.toLp 2 fun j => eval w (F.map j)

def Chart.point (F : Chart) (c : Space) (r : ℝ) (w : Space) := c + r • F.atPoint w

def standard : Chart where
  map j := X j
  short j := by norm_num [size,support_X,coeff_X_same]

theorem usual (w : Space) : standard.atPoint w = w := by
  ext j
  change eval w (X j) = w j
  rw [eval_X]

theorem compose (F : Chart) (w : Space) (P : Form) :
    eval w (bind₁ F.map P) = eval (F.atPoint w) P :=
  eval₂Hom_bind₁ (RingHom.id ℝ) _ _ _

theorem map_cost (F : Chart) (v : ι → Space) (j : Fin 3) :
    Cost v (fun i => F.atPoint (v i) j) 3 :=
  (mass (F.map j) v).mono (F.short j)

theorem norm (F : Chart) (box : UnitBox v) (i : ι) : ‖F.atPoint (v i)‖ ≤ 6 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  apply (sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (by
    rw [Real.norm_eq_abs]
    exact (map_cost F v j).point box i : ‖F.atPoint (v i) j‖ ≤ 3) 2)).trans
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMap
