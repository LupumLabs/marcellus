import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSource

/-! # A monopole and an exterior field

At one separated observation, replace all near sources by a common
monopole and freeze the far group at the centre. The unsigned reference
slope is the sum of the inner mass divided by radius cubed and the
exterior slope. The two groups can have either sign and can be empty.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSplit

open Electrostatics Conditioned Conditioned.WeakSite HeightAnnulusSource Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}
  {A : Finset (Fin n)} {ε : ℝ}

def inside (A : Finset (Fin n)) (q : Fin n → ℝ) (i : Fin n) := if i ∈ A then q i else 0

def outside (A : Finset (Fin n)) (q : Fin n → ℝ) (i : Fin n) := if i ∈ A then 0 else q i

def monopole (A : Finset (Fin n)) (q : Fin n → ℝ) := ∑ i, inside A q i

def mass (A : Finset (Fin n)) (q : Fin n → ℝ) := ∑ i, |inside A q i|

def farSlope (A : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :=
  slope p (outside A q) c

def force (A : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :=
  field p (outside A q) c

def linear (A : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :=
  jacobian p (outside A q) c

def ref (A : Finset (Fin n)) (p : Fin n → Space) (c x : Space) (i : Fin n) :=
  if i ∈ A then x-c else c-p i

structure Split (A : Finset (Fin n)) (p : Fin n → Space) (c x : Space) (ε : ℝ) : Prop where
  pos : 0 < dist x c
  ep : 0 < ε
  tiny : 8*ε ≤ 1
  near : ∀ i ∈ A, dist c (p i) ≤ ε * dist x c
  far : ∀ i ∉ A, dist x c ≤ ε * dist c (p i)

theorem Split.positive (h : Split A p c x ε) (i : Fin n) :
    0 < ‖ref A p c x i‖ := by
  rw [ref]
  split
  · rw [← dist_eq_norm]
    exact h.pos
  rename_i out
  rw [← dist_eq_norm]
  exact pos_of_mul_pos_right (h.pos.trans_le (h.far i out)) h.ep.le

theorem Split.move (h : Split A p c x ε) (i : Fin n) :
    dist (ref A p c x i) (x-p i) ≤ ε * ‖ref A p c x i‖ := by
  rw [ref]
  split
  · rename_i mem
    rw [dist_sub_left,← dist_eq_norm]
    exact h.near i mem
  rename_i out
  rw [dist_sub_right,← dist_eq_norm,dist_comm c x]
  exact h.far i out

theorem cost (q : Fin n → ℝ) (A : Finset (Fin n)) (p : Fin n → Space) (c x : Space) :
    ∑ i, |q i| / ‖ref A p c x i‖^3 = mass A q / dist x c^3 + farSlope A p q c := by
  rw [mass,sum_div,farSlope,Conditioned.slope,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : i ∈ A <;> simp [ref,inside,outside,a,dist_eq_norm]

theorem Split.compare (h : Split A p c x ε) (q : Fin n → ℝ) :
    mass A q / dist x c^3 + farSlope A p q c ≤ 8 * slope p q x := by
  rw [← cost q A p c x,Conditioned.slope,mul_sum]
  apply sum_le_sum
  intro i _
  let z := ref A p c x i
  have pos : 0 < ‖z‖ := h.positive i
  have mv : dist z (x-p i) ≤ ε * ‖z‖ := h.move i
  have half : ‖z‖ ≤ 2*dist x (p i) ∧ dist x (p i) ≤ 2*‖z‖ := by
    have hi := dist_triangle (x-p i) z 0
    have lo := dist_triangle z (x-p i) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (x-p i) z] at hi
    rw [dist_zero_right,dist_zero_right] at lo
    rw [dist_eq_norm]
    constructor <;> linarith only [hi,lo,mv,pos,mul_le_mul_of_nonneg_right h.tiny pos.le]
  have pp : 0 < dist x (p i) := by linarith [half.1]
  change |q i| / ‖z‖^3 ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp.le half.2 3) (abs_nonneg (q i))]

theorem monopole_le (A : Finset (Fin n)) (q : Fin n → ℝ) : |monopole A q| ≤ mass A q :=
  abs_sum_le_sum_abs _ _

theorem mass_nonneg (A : Finset (Fin n)) (q : Fin n → ℝ) : 0 ≤ mass A q :=
  (abs_nonneg _).trans (monopole_le A q)

theorem farSlope_nonneg (A : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :
    0 ≤ farSlope A p q c := by
  unfold farSlope Conditioned.slope
  positivity

theorem field_eq (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :
    field p q c = ∑ i, source (q i) (c-p i) := by
  simp only [field,weight,dist_eq_norm,source]

theorem jacobian_eq (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :
    jacobian p q c = ∑ i, derivative (q i) (c-p i) := by
  simp only [jacobian,weight,dist_eq_norm,derivative]

theorem source_sum (A : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) :
    ∑ i, source (q i) (ref A p c x i) = source (monopole A q) (x-c) + force A p q c := by
  rw [force,field_eq,monopole,source,sum_div,Finset.sum_smul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : i ∈ A <;> simp [source,ref,inside,outside,a]

theorem derivative_sum (A : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) :
    ∑ i, derivative (q i) (ref A p c x i) =
      derivative (monopole A q) (x-c) + linear A p q c := by
  have eq : derivative (monopole A q) (x-c) = ∑ i, derivative (inside A q i) (x-c) := by
    ext z : 1
    simp only [derivative_apply,monopole,mul_sum,sum_div,sum_mul,Finset.sum_smul,
      sum_sub_distrib,_root_.sum_apply]
  rw [linear,jacobian_eq,eq,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ext z : 1
  by_cases a : i ∈ A <;> simp [derivative_apply,ref,inside,outside,a]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSplit
