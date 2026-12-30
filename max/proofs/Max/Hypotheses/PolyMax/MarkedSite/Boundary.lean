import Max.Hypotheses.PolyMax.MarkedSite.Geometry
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Excluding a zero of the marked distance after homogenization

At such a point all nonzero limiting weights would be supported on
the same quadratic zero set. Their two moments give an affine dependence,
contradicting the marked site condition.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Homogeneous coefficient, constant term and coordinates of the center. -/
abbrev Key (κ : Type*) := Option (Option κ)

variable [Fintype κ] (e : OrthonormalBasis κ ℝ V)

/-- With first coefficient one and constant term ‖x‖² this gives squared
distance to x. Here all coefficients are independent complex variables. -/
def gap (r : Key κ → ℂ) (y : V) : ℂ :=
  r none * (‖y‖^2 : ℝ) + r (some none) -
    2 * ∑ s, r (some (some s)) * (⟪e s,y⟫ : ℂ)

theorem gap_smul (r : Key κ → ℂ) (y : V) (c : ℂ) :
    gap e (c • r) y = c * gap e r y := by
  simp only [gap,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

variable {p : ι → V} {j : ι} {r : Key κ → ℂ}

private theorem zero_coords [FiniteDimensional ℝ V] (h : General p j) {A : Finset ι}
    (mark : j ∈ A) (dep : ¬ AffineIndependent ℝ (fun i : A => p i))
    (d : Key κ → ℝ) (zero : ∀ i ∈ A, d none * ‖p i‖^2 + d (some none) -
      2 * ∑ s, d (some (some s)) * ⟪e s,p i⟫ = 0) (k : Key κ) : d k = 0 := by
  classical
  let v := ∑ s, d (some (some s)) • e s
  have eq : ∀ i ∈ A, d none * ‖p i‖^2 + d (some none) - 2 * ⟪v,p i⟫ = 0 := by
    simpa only [v,sum_inner,real_inner_smul_left] using zero
  obtain ⟨ha,ht,hv⟩ := h.rigid mark dep eq
  rcases k with _|(_|k)
  · exact ha
  · exact ht
  · have er := congrArg (fun w => ⟪w,e k⟫) hv
    simpa [v,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp e.orthonormal] using er

theorem gap_rigid [FiniteDimensional ℝ V] (h : General p j) {A : Finset ι}
    (mark : j ∈ A) (dep : ¬ AffineIndependent ℝ (fun i : A => p i))
    (zero : ∀ i ∈ A, gap e r (p i) = 0) : r = 0 := by
  funext k
  apply Complex.ext
  · exact zero_coords e h mark dep (fun s => (r s).re) (fun i hi =>
      by simpa [gap,Complex.re_sum,-Complex.ofReal_pow] using congrArg Complex.re (zero i hi)) k
  · exact zero_coords e h mark dep (fun s => (r s).im) (fun i hi =>
      by simpa [gap,Complex.im_sum,-Complex.ofReal_pow] using congrArg Complex.im (zero i hi)) k

variable [Fintype ι]

/-- The complexified affine relations. Testing against real vectors
keeps the description independent of coordinates. -/
def Balance (p : ι → V) (u : ι → ℂ) : Prop :=
  (∑ i, u i) = 0 ∧ ∀ y : V, ∑ i, u i * (⟪y,p i⟫ : ℂ) = 0

private theorem vanish {A : Finset ι} (ind : AffineIndependent ℝ (fun i : A => p i))
    (w : ι → ℝ) (tot : ∑ i, w i = 0) (mom : ∀ y : V, ∑ i, w i * ⟪y,p i⟫ = 0)
    (sup : ∀ i, i ∉ A → w i = 0) : ∀ i, w i = 0 := by
  have s : ∑ i ∈ A, w i = 0 :=
    (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => sup i hi).trans tot
  have m : ∑ i ∈ A, w i • p i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by rw [sup i hi,zero_smul])]
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sum]
    simp only [real_inner_smul_right,mom]
  intro i
  by_cases hi : i ∈ A
  · exact affineIndependent_iff.mp ind A.attach (fun j => w j) ((Finset.sum_attach A w).trans s)
      ((Finset.sum_attach A (fun j => w j • p j)).trans m) ⟨i,hi⟩ (Finset.mem_attach ..)
  exact sup i hi

theorem Balance.dependent {A : Finset ι} {u : ι → ℂ} (hu : Balance p u) (nz : u ≠ 0)
    (sup : ∀ i, i ∉ A → u i = 0) : ¬ AffineIndependent ℝ (fun i : A => p i) := by
  intro ind
  apply nz
  funext i
  apply Complex.ext
  · exact vanish ind (fun j => (u j).re) (by simpa [Complex.re_sum] using congrArg Complex.re hu.1)
      (fun y => by simpa [Complex.re_sum] using congrArg Complex.re (hu.2 y))
      (fun j hj => by rw [sup j hj,Complex.zero_re]) i
  · exact vanish ind (fun j => (u j).im) (by simpa [Complex.im_sum] using congrArg Complex.im hu.1)
      (fun y => by simpa [Complex.im_sum] using congrArg Complex.im (hu.2 y))
      (fun j hj => by rw [sup j hj,Complex.zero_im]) i

/-- The weight and distance powers are homogeneous separately. -/
def Contact (p : ι → V) (c : ι → ℂ) (k l : ℕ) (j : ι)
    (r : Key κ → ℂ) (u : ι → ℂ) : Prop :=
  Balance p u ∧ ∀ i, c j * (u i ^ k * gap e r (p i) ^ l) =
    c i * (u j ^ k * gap e r (p j) ^ l)

variable {c : ι → ℂ} {k l : ℕ} {u : ι → ℂ}

/-- At a zero of the marked distance all nonzero weights are
supported on zero distances. -/
theorem Contact.support (sol : Contact e p c k l j r u) (active : c j ≠ 0)
    (hl : 0 < l) (eq : gap e r (p j) = 0) (i) (ne : u i ≠ 0) :
    gap e r (p i) = 0 := by
  by_contra nonzero
  have vanish := sol.2 i
  rw [eq,zero_pow hl.ne',mul_zero,mul_zero] at vanish
  exact mul_ne_zero active (mul_ne_zero (pow_ne_zero _ ne) (pow_ne_zero _ nonzero)) vanish

theorem marked_ne [FiniteDimensional ℝ V] (h : General p j) (active : c j ≠ 0)
    (hl : 0 < l) (hr : r ≠ 0) (hu : u ≠ 0) (sol : Contact e p c k l j r u) :
    gap e r (p j) ≠ 0 := by
  classical
  intro eq
  let A := Finset.univ.filter fun i => gap e r (p i) = 0
  have mem (i) : i ∈ A ↔ gap e r (p i) = 0 := by simp [A]
  have sup (i) (hi : i ∉ A) : u i = 0 := by
    by_contra ne
    exact hi ((mem i).mpr (sol.support e active hl eq i ne))
  exact hr (gap_rigid e h ((mem j).mpr eq) (sol.1.dependent hu sup) fun i => (mem i).mp)

end
end Max.Hypotheses.PolyMax.MarkedSite
