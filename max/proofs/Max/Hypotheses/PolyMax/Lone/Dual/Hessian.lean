import Max.Hypotheses.PolyMax.Lone.Dual.Form
import Max.Hypotheses.PolyMax.Challenge.Differential

/-! # Inversion at a site scales the Hessian

Sites are in space, indexed by any finite type. At a point that is not a
site the second derivative of the potential on a pair of directions is
`Dual.form` (`Dual.hessian_form`).

Let the sites be indexed by `Option ι`, x an equilibrium at distance r
from the site of index `none`, and C the potential at x. The second
derivative of the potential of the inverted charges of `Dual.dual`, at
the image of x and on the turned directions, is r⁹ times the second
derivative of the original potential at x (`Dual.dual_hessian`). So the
image of x has a nondegenerate Hessian exactly when x has
(`Dual.dual_nondegenerate`), and for a subspace that holds the
displacement of x from the centre, the second derivative at the image is
negative on its nonzero directions exactly when the one at x is
(`Dual.dual_negative`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Challenge Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- At a point that is not a site, the second derivative of the potential on a pair of
directions is the form. -/
theorem hessian_form {κ : Type*} [Fintype κ] {s : κ → Space} {t : κ → ℝ} {x : Space}
    (away : ∀ i, x ≠ s i) (a b : Space) :
    iteratedFDeriv ℝ 2 (Kelvin.potential s t) x ![a, b] = form s t x a b := by
  let A : Space →L[ℝ] Space →L[ℝ] ℝ := -innerSL ℝ
  have h : fderiv ℝ (Kelvin.potential s t) =ᶠ[𝓝 x] A ∘ field s t :=
    (eventually_all.mpr fun j => eventually_ne_nhds (away j)).mono fun _ hy =>
      fderiv_kelvin_potential hy t
  have e : iteratedFDeriv ℝ 2 (Kelvin.potential s t) x ![a, b] =
      -inner ℝ (jacobian s t x a) b := by
    rw [iteratedFDeriv_two_apply,h.fderiv_eq,
      (A.hasFDerivAt.comp x (hasStrictFDerivAt_field away).hasFDerivAt).fderiv]
    rfl
  rw [e,jacobian_apply,sum_inner,form,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,weight]
  ring

variable {p : Option ι → Space} {q : Option ι → ℝ} {x : Space} {C : ℝ}

/-- Let x be an equilibrium at distance r from the centre and C the potential at x. The
second derivative of the potential of the inverted charges with the charge −C at the centre,
at the image of x and on the turned directions, is r⁹ times the second derivative of the
original potential at x. -/
theorem dual_hessian (hp : Function.Injective p) (hx : Equilibrium p q x)
    (hU : Kelvin.potential p q x = C) (a b : Space) :
    iteratedFDeriv ℝ 2 (Kelvin.potential (correctedSites p) (correctedCharges p q C))
        (inversion (p none) 1 x) ![turn (p none) x a, turn (p none) x b] =
      dist x (p none) ^ 9 * iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, b] := by
  rw [hessian_form (dual hp hx hU).1.1,hessian_form hx.1,dual_form hp hx hU]

/-- Let x be an equilibrium and C the potential at x. The image of x has a nondegenerate
Hessian for the inverted charges with the charge −C at the centre exactly when x has one for
the original charges. -/
theorem dual_nondegenerate (hp : Function.Injective p) (hx : Equilibrium p q x)
    (hU : Kelvin.potential p q x = C) :
    HasNondegenerateHessianAt (Kelvin.potential (correctedSites p) (correctedCharges p q C))
        (inversion (p none) 1 x) ↔
      HasNondegenerateHessianAt (Kelvin.potential p q) x := by
  have away := (dual hp hx hU).1.1
  unfold HasNondegenerateHessianAt
  simp only [hessian_form away,hessian_form hx.1]
  exact dual_regular hp hx hU

/-- Let x be an equilibrium and C the potential at x, and let S be a subspace that holds the
displacement of x from the centre. The second derivative of the potential of the inverted
charges at the image of x is negative on every nonzero direction of S exactly when the second
derivative of the original potential at x is. -/
theorem dual_negative (hp : Function.Injective p) (hx : Equilibrium p q x)
    (hU : Kelvin.potential p q x = C) {S : Submodule ℝ Space} (hS : x - p none ∈ S) :
    (∀ b ∈ S, b ≠ 0 → iteratedFDeriv ℝ 2
        (Kelvin.potential (correctedSites p) (correctedCharges p q C))
          (inversion (p none) 1 x) ![b, b] < 0) ↔
      ∀ a ∈ S, a ≠ 0 → iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a] < 0 := by
  have away := (dual hp hx hU).1.1
  simp only [hessian_form away,hessian_form hx.1]
  exact dual_crest hp hx hU hS

end
end Max.Hypotheses.PolyMax.Lone.Dual
