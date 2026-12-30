import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Geometry
import Max.Hypotheses.PolyMax.MarkedSite.Projection
import Max.Hypotheses.Electrostatics.SevenPhysical

/-! # Complex charges on a generalized circle

The affine and second-moment relations are the same as in
`Electrostatics.SevenSystem`. Instead of normalizing the inverse
cube weights directly, normalize their products with the respective
squared distances. Cubing recovers the weights up to known factors.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Electrostatics.SevenSystem
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A maximal line or circle of sites together with the charge test
that every section obtained at the boundary must pass. -/
structure ChargedRound (p : ι → Space) (q : ι → ℝ) (A : Finset ι) : Prop where
  four : 4 ≤ A.card
  round : Round p A
  maximal : ∀ B, A ⊆ B → Round p B → B = A
  balance : ∃ w ∈ relations p, (∀ i, w i ≠ 0 ↔ i ∈ A) ∧
    ∃ z : ι → ℂ, (∀ i, z i ^ 3 = (q i : ℂ) ^ 2 * w i) ∧ ∑ i, z i = 0

namespace Freezing

variable {κ : Type*} [Fintype κ] {p : ι → Space} {q : ι → ℝ}
  {r : Key κ → ℂ} {u : ι → ℂ}

private theorem moments_of_real {w : ι → ℝ} (total : ∑ i, w i = 0)
    (first : ∀ x, ∑ i, w i * ⟪x,p i⟫ = 0) (second : ∑ i, w i * ‖p i‖^2 = 0) :
    w ∈ zeroRelations p := by
  refine ⟨mem_moments.mpr ⟨total,?_⟩,fun x => ?_⟩
  · apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sum]
    simp only [real_inner_smul_right,first]
  simp only [dist_eq_norm,norm_sub_sq_real,mul_sub,mul_add,
    mul_left_comm (w _) (2:ℝ),Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,first,total,second,zero_mul,mul_zero,sub_zero,add_zero]

private theorem moments_of_complex (bal : Balance p u)
    (moment : ∑ i, u i * (‖p i‖^2 : ℝ) = 0) : u ∈ relations p := by
  constructor
  · apply moments_of_real (p := p) (w := fun i => (u i).re)
    · simpa [Complex.re_sum] using congrArg Complex.re bal.1
    · intro x
      simpa [Complex.re_sum] using congrArg Complex.re (bal.2 x)
    · simpa [Complex.re_sum,-Complex.ofReal_pow] using congrArg Complex.re moment
  · apply moments_of_real (p := p) (w := fun i => (u i).im)
    · simpa [Complex.im_sum] using congrArg Complex.im bal.1
    · intro x
      simpa [Complex.im_sum] using congrArg Complex.im (bal.2 x)
    · simpa [Complex.im_sum,-Complex.ofReal_pow] using congrArg Complex.im moment

variable (e : OrthonormalBasis κ ℝ Space)

/-- Solutions on the cone at potential zero. -/
def Sheet (p : ι → Space) (q : ι → ℝ) (r : Key κ → ℂ) (u : ι → ℂ) : Prop :=
  Lift e p (fun i => (q i : ℂ)^2) 2 3 r u ∧ Cuts p True True r u

variable {e}

theorem Sheet.ne (h : Sheet e p q r u) (hq : ∀ i, q i ≠ 0) (i : ι) :
    gap e r (p i) ≠ 0 :=
  h.1.gap_ne (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq i))) (by decide)

/-- Cube-root variables, proportional to the individual potential contributions. -/
def residues (e : OrthonormalBasis κ ℝ Space) (p : ι → Space)
    (r : Key κ → ℂ) (u : ι → ℂ) (i : ι) : ℂ :=
  u i * gap e r (p i)

theorem Sheet.cube (h : Sheet e p q r u) (i : ι) :
    residues e p r u i ^ 3 = (q i : ℂ)^2 * u i := by
  rw [residues,← h.1.power i]
  ring

theorem Sheet.sum (h : Sheet e p q r u) : ∑ i, residues e p r u i = 0 := by
  have inner : ∑ i, u i * (∑ s, r (some (some s)) * (⟪e s,p i⟫ : ℂ)) = 0 := by
    simp only [Finset.mul_sum,mul_left_comm (u _) (r _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,h.1.balance.2,mul_zero,Finset.sum_const_zero]
  simp only [residues,gap,mul_sub,mul_add,mul_left_comm (u _) (r none),
    mul_left_comm (u _) (2:ℂ),Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,h.1.balance.1,h.2.2 trivial,inner,
    zero_mul,mul_zero,add_zero,sub_zero]

theorem Sheet.scale (h : Sheet e p q r u) (c : ℂ) (i : ι) :
    (c * residues e p r u i) ^ 2 * gap e r (p i) = c ^ 2 * (q i : ℂ)^2 := by
  rw [residues,← h.1.power i]
  ring

theorem Sheet.residues_ne (h : Sheet e p q r u) (hq : ∀ i, q i ≠ 0) (i : ι) :
    residues e p r u i ≠ 0 := by
  intro eq
  have bad := h.scale 1 i
  simp [eq] at bad
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hq i)) bad.symm

theorem Sheet.recover (h : Sheet e p q r u) (hq : ∀ i, q i ≠ 0) (c : ℂ) :
    (fun i => (c * residues e p r u i)^3 / (q i : ℂ)^2) ∈ relations p := by
  have eq : (fun i => (c * residues e p r u i)^3 / (q i : ℂ)^2) = c^3 • u := by
    funext i
    rw [mul_pow,h.cube,Pi.smul_apply,smul_eq_mul]
    field_simp [hq]
  rw [eq]
  exact (relations p).smul_mem _ (moments_of_complex h.1.balance (h.2.2 trivial))

end Freezing
end
end Max.Hypotheses.PolyMax.MarkedSite
