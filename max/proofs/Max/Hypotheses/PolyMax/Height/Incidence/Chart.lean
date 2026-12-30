import Max.Hypotheses.PolyMax.Height.Incidence.Basic

/-! # A rational map to positions and squared strengths

The contribution `v i` determines the displacement by division by
`w i`. Its squared length cubed equals `w i ^ 4 * q i ^ 2`. This
removes every square root while retaining a full-dimensional output.
-/

namespace Max.Hypotheses.PolyMax.Height.Incidence

open Electrostatics Finset MvPolynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n]

def source (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (s : Slot n) : ℝ :=
  s.2.elim (Electrostatics.weight p q x s.1) fun k =>
    if s.1 = 0 then x k else Electrostatics.weight p q x s.1 * (x - p s.1) k

def numerator (s : Slot n) : Poly (Slot n) :=
  s.2.elim (Z s.1 ^ 3) fun k => X (0,some k) * w s.1 - v s.1 k

def denominator (s : Slot n) : Poly (Slot n) := s.2.elim (w s.1 ^ 4) fun _ => w s.1

def stride (s : Slot n) : ℕ := s.2.elim 2 fun _ => 1

variable {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem source_w (i : Fin n) :
    value (w i) (source p q x) = Electrostatics.weight p q x i := by rw [w,value_X]; rfl

theorem source_v (hx : Equilibrium p q x) (i : Fin n) (k : Fin 3) :
    value (v i k) (source p q x) = Electrostatics.weight p q x i * (x-p i) k := by
  by_cases hi : i = 0
  · subst i
    have balance : ∑ j, Electrostatics.weight p q x j * (x - p j) k = 0 := by
      simpa [field] using congrArg (fun y : Space => y k) hx.2
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin n))] at balance
    rw [v,if_pos rfl,value_neg,value_sum,eq_neg_of_add_eq_zero_left balance]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp [source,(mem_erase.mp hj).1]
  simp [v,hi,source]

theorem source_Z (hx : Equilibrium p q x) (i : Fin n) :
    value (Z i) (source p q x) = Electrostatics.weight p q x i ^ 2 * dist x (p i) ^ 2 := by
  simp only [Z,value_sum,value_pow,source_v hx,mul_pow,← Finset.mul_sum]
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simp

theorem denominator_ne (hx : Equilibrium p q x) (nz : ∀ i, q i ≠ 0) (s : Slot n) :
    value (denominator s) (source p q x) ≠ 0 := by
  have h (i) : value (w i) (source p q x) ≠ 0 := by
    rw [source_w]
    exact div_ne_zero (nz i) (pow_ne_zero _ (dist_ne_zero.mpr (hx.1 i)))
  obtain ⟨i,_|k⟩ := s
  · exact (value_pow (w i) 4 (source p q x)).trans_ne (pow_ne_zero 4 (h i))
  exact h i

theorem recover (hx : Equilibrium p q x) (s : Slot n) :
    value (numerator s) (source p q x) =
      value (denominator s) (source p q x) * parameters p q s ^ stride s := by
  obtain ⟨i,_|k⟩ := s
  · change value (Z i ^ 3) _ = value (w i ^ 4) _ * q i ^ 2
    rw [value_pow,source_Z hx,value_pow,source_w]
    have eq : Electrostatics.weight p q x i * dist x (p i)^3 = q i :=
      div_mul_cancel₀ _ (pow_ne_zero _ (dist_ne_zero.mpr (hx.1 i)))
    calc
      _ = Electrostatics.weight p q x i ^ 4 *
          (Electrostatics.weight p q x i * dist x (p i)^3)^2 := by ring
      _ = _ := by rw [eq]
  · change value (X (0,some k) * w i - v i k) _ = value (w i) _ * p i k ^ 1
    rw [value_sub,value_mul,value_X,source_w,source_v hx,pow_one]
    change x k * _ - _ * (x k - p i k) = _
    ring

end
end Max.Hypotheses.PolyMax.Height.Incidence
