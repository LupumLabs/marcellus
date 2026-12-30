import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSupport

/-! # At most two positions over a line on a physical sphere

The signed model is the inner net monopole plus the actual exterior
field derivative at the centre. The scalar sufficient test ignores
any cancellation of exterior matrices. The line may be tangent,
and even a constant field target is allowed. No regularity at the
contacts is needed for the two-position conclusion.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSection

open Electrostatics RayPruneSectionRadii RayPruneSectionJet RayPruneSectionModel
open RayPruneSectionSupport Finset Set
open Metric (sphere)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {R : ℝ}

def net (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) :=
  ∑ i, if 2 * dist c (p i) ≤ R then q i else 0

def outer (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) :=
  ∑ i, if 2 * dist c (p i) ≤ R then 0 else q i • jet c (p i) c

def load (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) :=
  ∑ i, if 2 * dist c (p i) ≤ R then 0 else |q i| / dist c (p i)^3

theorem split (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) (v : Space) :
    model p q c R v = (net p q c R / R^3) • v + outer p q c R v := by
  rw [model,net,outer,sum_div,Finset.sum_smul,_root_.sum_apply,
    _root_.sum_apply,← sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 2 * dist c (p i) ≤ R
  · simp [part,h,isotropic,smul_smul,div_eq_mul_inv]
  simp [part,h]

theorem symmetric (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) (u v : Space) :
    ⟪outer p q c R u,v⟫ = ⟪u,outer p q c R v⟫ := by
  rw [outer,_root_.sum_apply,_root_.sum_apply,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · simp
  rw [smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,identity,identity,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,show c-p i = -(p i-c) by abel,
    inner_neg_left,inner_neg_right,real_inner_comm u (p i-c)]
  ring

theorem price (q : Fin n → ℝ) (rp : 0 < R)
    (sep : ∀ i, Split c R (p i)) (v : Space) :
    ‖outer p q c R v‖ ≤ 4 * load p q c R * ‖v‖ := by
  rw [outer,_root_.sum_apply,load,mul_sum,sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : 2 * dist c (p i) ≤ R
  · simp [h]
  have dp : 0 < dist c (p i) := by linarith only [rp,(sep i).resolve_left h]
  rw [if_neg h,if_neg h,smul_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (RayPruneSectionExterior.estimate dp v)
    (abs_nonneg _)).trans_eq (by ring)

theorem dominant (rp : 0 < R) (sep : ∀ i, Split c R (p i))
    (dom : 8192 * R * bill p q c R + 4 * load p q c R < |net p q c R| / R^3) :
    Layout p q c R := by
  refine ⟨rp,sep,fun v nv => ?_⟩
  have low := norm_sub_norm_le ((net p q c R / R^3) • v) (-(outer p q c R v))
  rw [sub_neg_eq_add,← split,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos
    (pow_pos rp 3),norm_neg] at low
  linarith only [low,price q rp sep v,mul_lt_mul_of_pos_right dom (norm_pos_iff.mpr nv)]

theorem two (h : Layout p q c R) (a b : Space) :
    (sphere c R ∩ field p q ⁻¹' (Set.range fun t : ℝ => a + t • b)).encard ≤ 2 := by
  apply RayExpose.line (supports h) a b
  rintro y ⟨on,t,eq⟩
  exact ⟨on,t,eq.symm⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSection
