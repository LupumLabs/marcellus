import Max.Hypotheses.PolyMax.Basic
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-! # Generalized sphere equations and proportional distance profiles

The coefficient triple (a,b,c) denotes a‖x‖²+⟪b,x⟫+c. It is zero
exactly when its value vanishes identically. Nonzero equations are
compared up to nonzero real factors. For a ratio pair the coefficient
of the first squared distance is normalized to one. A repeated site
or zero ratio is permitted in the formulas, with nontriviality proved
separately for distinct sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusForm

open EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Form := ℝ × Space × ℝ

def value (A : Form) (x : Space) := A.1 * ‖x‖^2 + ⟪A.2.1,x⟫ + A.2.2

def Same (A B : Form) := ∃ s : ℝ, s ≠ 0 ∧ A = s • B

def Distinct (A B : Form) := A ≠ 0 ∧ B ≠ 0 ∧ ¬Same A B

def ratio (p q : Space) (s : ℝ) : Form :=
  (1-s, (2:ℝ) • (s • q - p), ‖p‖^2 - s * ‖q‖^2)

variable {A B : Form} {s : ℝ} {p q x y : Space}

theorem scale (s : ℝ) (A : Form) (x : Space) : value (s • A) x = s * value A x := by
  simp only [value,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  ring

theorem zero_iff (A : Form) : (∀ x, value A x = 0) ↔ A = 0 := by
  constructor
  · intro h
    have c : A.2.2 = 0 := by simpa [value] using h 0
    have a : A.1 = 0 := by
      let e : Space := EuclideanSpace.single 0 1
      have unit : ‖e‖ = 1 := by simp [e]
      have u := h e
      have v := h (-e)
      rw [value,unit] at u
      rw [value,norm_neg,unit,inner_neg_right] at v
      linarith
    have b : A.2.1 = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      simpa [value,a,c] using h A.2.1
    exact Prod.ext a (Prod.ext b c)
  rintro rfl x
  simp [value]

theorem same_zeros (h : Same A B) (x : Space) : value A x = 0 ↔ value B x = 0 := by
  obtain ⟨s,ne,rfl⟩ := h
  rw [scale,mul_eq_zero,or_iff_right ne]

theorem ratio_value (p q : Space) (s : ℝ) (x : Space) :
    value (ratio p q s) x = dist x p ^ 2 - s * dist x q ^ 2 := by
  simp only [value,ratio,real_inner_smul_left,inner_sub_left,dist_eq_norm,norm_sub_sq_real]
  rw [real_inner_comm x p,real_inner_comm x q]
  ring

theorem ratio_test (p q : Space) (d : ℝ) (x : Space) (hd : 0 ≤ d) :
    value (ratio p q (d^2)) x = 0 ↔ dist x p = d * dist x q := by
  rw [ratio_value,sub_eq_zero,← mul_pow]
  exact sq_eq_sq₀ dist_nonneg (mul_nonneg hd dist_nonneg)

theorem ratio_ne (pq : p ≠ q) (s : ℝ) : ratio p q s ≠ 0 := by
  intro eq
  have h := (zero_iff _).mpr eq q
  rw [ratio_value,dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
  exact (pow_ne_zero _ (dist_ne_zero.mpr pq.symm)) h

def inv (v : Space) := inversion (0:Space) 1 v

theorem inv_eq (v : Space) : inv v = (‖v‖^2)⁻¹ • v := by
  simp [inv,inversion]

theorem involutive (v : Space) : inv (inv v) = v :=
  inversion_inversion _ one_ne_zero _

theorem inv_zero (v : Space) : inv v = 0 ↔ v = 0 := inversion_eq_center one_ne_zero

def normal (A : Form) (x : Space) := (2*A.1) • x + A.2.1

theorem shift (A : Form) (x v : Space) :
    value A (x+v) = value A x + A.1 * ‖v‖^2 + ⟪normal A x,v⟫ := by
  rw [value,value,norm_add_sq_real,inner_add_right,normal,inner_add_left,
    real_inner_smul_left]
  ring

theorem plane (first : value A x = 0) (second : value A y = 0) (ne : y ≠ x) :
    ⟪normal A x,inv (y-x)⟫ = -A.1 := by
  have h := shift A x (y-x)
  rw [add_sub_cancel,first,second] at h
  rw [inv_eq,real_inner_smul_right,inv_mul_eq_div,div_eq_iff
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)))]
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusForm
