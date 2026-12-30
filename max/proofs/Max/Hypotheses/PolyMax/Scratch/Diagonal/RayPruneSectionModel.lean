import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExterior

/-! # The signed model and its exact physical error on a sphere

Collapse the inner labels to one central monopole and retain
the sum of the exterior Jacobians. Both are added with signs
before testing the model. The only unsigned payment below is
the sum of the radial error terms, with no field-value floor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionModel

open Electrostatics RayPruneSectionRadii RayPruneSectionJet RayPruneSectionExterior
open Metric (sphere)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c x y a : Space} {R : ℝ}

def part (c : Space) (R : ℝ) (a : Space) :=
  if 2 * dist c a ≤ R then isotropic R else jet c a c

def model (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) :=
  ∑ i, q i • part c R (p i)

def linear (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) :=
  ∑ i, q i • jet c (p i) x

def bill (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) :=
  ∑ i, |q i| * rate c R (p i)

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (rp : 0 < R) :
    0 ≤ bill p q c R :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (nn rp _ _)

theorem compare (rp : 0 < R) (sep : Split c R a) (hx : x ∈ sphere c R) (v : Space) :
    ‖jet c a x v - part c R a v‖ ≤ 1104 * R * rate c R a * ‖v‖ := by
  unfold part
  split
  · exact (inside rp (by assumption) hx v).trans
      (by have := nn rp c a; gcongr; norm_num)
  exact outside rp (sep.resolve_left (by assumption)) hx v

theorem cost {F : Fin n → Space} {b : Fin n → ℝ} {C : ℝ}
    (q : Fin n → ℝ) (h : ∀ i, ‖F i‖ ≤ C * b i) :
    ‖∑ i, q i • F i‖ ≤ C * ∑ i, |q i| * b i := by
  refine (norm_sum_le ..).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_smul,Real.norm_eq_abs,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem error (rp : 0 < R) (sep : ∀ i, Split c R (p i)) (hx : x ∈ sphere c R)
    (q : Fin n → ℝ) (v : Space) :
    ‖linear p q c x v - model p q c R v‖ ≤ 1104 * R * bill p q c R * ‖v‖ := by
  have h (i) : ‖jet c (p i) x v - part c R (p i) v‖ ≤
      1104 * R * ‖v‖ * rate c R (p i) := (compare rp (sep i) hx v).trans_eq (by ring)
  have le := cost q h
  simp only [smul_sub,Finset.sum_sub_distrib] at le
  simp only [linear,model,sum_apply,smul_apply,bill]
  exact le.trans_eq (by ring)

theorem field_eq (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    field p q x = ∑ i, q i • atom (p i) x := by
  simp [field,weight,atom,smul_smul,div_eq_mul_inv]

theorem chord (rp : 0 < R) (sep : ∀ i, Split c R (p i)) (hx : x ∈ sphere c R)
    (hy : y ∈ sphere c R) (q : Fin n → ℝ) :
    ‖field p q y - field p q x - linear p q c x (y-x)‖ ≤
      3168 * bill p q c R * ‖y-x‖^2 := by
  have h (i) : ‖atom (p i) y - atom (p i) x - jet c (p i) x (y-x)‖ ≤
      3168 * ‖y-x‖^2 * rate c R (p i) := (remainder rp (sep i) hx hy).trans_eq (by ring)
  have le := cost q h
  simp only [smul_sub,Finset.sum_sub_distrib] at le
  simp only [field_eq,linear,sum_apply,smul_apply,bill]
  exact le.trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionModel
