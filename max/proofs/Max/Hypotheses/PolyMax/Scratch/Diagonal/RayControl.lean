import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAtom
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLines
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBudget

/-! # Paying for direction changes by radial projections

The scalar inequality is imposed only on the actual chart normal.
A uniform bound on the explicit source coefficients suffices for all
covectors but is not required. Vanishing tangents and field components
transverse to the normal incur no artificial lower bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayControl

open Electrostatics RaySurface RayAtlas RayIntegral RayVolume RayAdjugate
open RayArea RayBudget
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {B : ℝ} {x : Space}
  {f : Plane → Space} {a : Plane}

abbrev Covector := Space →ₗ[ℝ] ℝ

def Pays (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (B : ℝ) (L : Covector) : Prop :=
  |L (action (fderiv ℝ (field p q) x) (field p q x)) / (field p q x 0)^3| ≤
    B * ∑ i, |L (x-p i) / dist x (p i)^3|

def tangent (f : Plane → Space) (a : Plane) : Covector :=
  normal (fderiv ℝ f a fst) (fderiv ℝ f a snd)

theorem sufficient (off : ∀ i, x ≠ p i) (cap : ∀ i, |RayAtom.coeff p q x i| ≤ B)
    (L : Covector) : Pays p q x B L := by
  unfold Pays
  rw [RayAtom.expand off,map_sum,Finset.sum_div,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (cap i) (abs_nonneg _))
  rw [← abs_mul,RayAtom.coeff]
  exact le_of_eq (congrArg abs (by ring))

theorem determinant (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a) :
    (fderiv ℝ (bearing p q ∘ f) a).det =
      tangent f a (action (fderiv ℝ (field p q) (f a)) (field p q (f a))) /
        (field p q (f a) 0)^3 := by
  apply (eq_div_iff (pow_ne_zero _ h.2.ne')).mpr
  rw [mul_comm,← directional h hf,transfer (trace_fderiv_field h.1.1 q)]
  rfl

theorem radial (off : f a ≠ x) (hf : ContDiffAt ℝ 1 f a) :
    |tangent f a (f a-x) / dist (f a) x^3| ≤
      ∑ k, |(fderiv ℝ (RayRadial.view x k ∘ f) a).det| := by
  change |triple _ _ _ / _| ≤ _
  rw [RayRadial.angular off hf]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (RayRadial.component off k)

abbrev Index (n : ℕ) := Fin n × Fin 3

def eye (p : Fin n → Space) (i : Index n) := RayRadial.view (p i.1) i.2

theorem bound (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a)
    (b : 0 ≤ B) (ok : Pays p q (f a) B (tangent f a)) :
    |(fderiv ℝ (bearing p q ∘ f) a).det| ≤
      B * ∑ i, |(fderiv ℝ (eye p i ∘ f) a).det| := by
  rw [determinant h hf,Fintype.sum_prod_type]
  exact ok.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => radial (h.1.1 i) hf) b)

theorem estimate (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a) (b : 0 ≤ B)
    (ok : bearing p q (f a) ∈ square → Pays p q (f a) B (tangent f a)) :
    density (bearing p q ∘ f) a * window (bearing p q (f a)) ≤
      ENNReal.ofReal B * ∑ i, density (eye p i ∘ f) a := by
  unfold window
  by_cases inside : bearing p q (f a) ∈ square
  · rw [Set.indicator_of_mem inside,Pi.one_apply,mul_one]
    have e := ENNReal.ofReal_le_ofReal (bound h hf b (ok inside))
    rwa [ENNReal.ofReal_mul b,ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at e
  simp [inside]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayControl
