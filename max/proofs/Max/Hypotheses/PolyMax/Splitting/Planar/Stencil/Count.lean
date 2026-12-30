import Max.Hypotheses.PolyMax.Splitting.Planar.Stencil.Signs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Counting successful quadrants with one sign vector -/

namespace Max.Hypotheses.PolyMax.Stencil

set_option autoImplicit false
noncomputable section

variable {K : ℕ}

private def flip (j : ℕ) : Equiv.Perm (Signs K) where
  toFun σ i := if i.val = j then !(σ i) else σ i
  invFun σ i := if i.val = j then !(σ i) else σ i
  left_inv σ := by ext i; by_cases hi : i.val = j <;> simp [hi]
  right_inv σ := by ext i; by_cases hi : i.val = j <;> simp [hi]

private theorem flip_same (σ : Signs K) {d : ℕ} (hp : 0 < d) (hd : d < K + 2) :
    sign (flip d σ) d = -sign σ d := by
  rw [sign,sign,dif_pos ⟨hp,hd⟩,dif_pos ⟨hp,hd⟩]
  cases ht : σ ⟨d,hd⟩ <;> simp [flip,side,ht]

private theorem flip_other (σ : Signs K) {d j : ℕ} (ne : d ≠ j) :
    sign (flip j σ) d = sign σ d := by
  unfold sign
  split <;> simp [flip,ne]

private theorem bisect {A : Type*} [Fintype A] (e : Equiv.Perm A)
    (f g : A → ℕ) (h : ∀ a, f a + f (e a) = g a) :
    2 * ∑ a, f a = ∑ a, g a := by
  rw [two_mul]
  calc
    _ = (∑ a, f a) + ∑ a, f (e a) := by rw [Equiv.sum_comp e f]
    _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => h a

private theorem either {x : ℝ} (hx : x ≠ 0) :
    (if x < 0 then 1 else 0 : ℕ) + (if -x < 0 then 1 else 0) = 1 := by
  rcases hx.lt_or_gt with h | h
  · simp [h,not_lt.mpr h.le]
  simp [h,not_lt.mpr h.le]

/-- Orders k, r, L determine which two signs the tests can use.
b and c include the signs of the two leading coefficients. -/
structure Test (K : ℕ) where
  k : ℕ
  r : ℕ
  L : ℕ
  s : ℕ
  b : ℝ
  c : ℝ
  pos : 0 < k
  k_lt : k < L
  r_lt : r < L
  r_ne : r ≠ k
  L_le : L ≤ K+1
  b_ne : b ≠ 0
  c_ne : c ≠ 0

namespace Test

variable (P : Test K)

def horizontal (σ : Signs K) (ε : Bool) : ℝ :=
  sign σ P.k * side ε ^ P.k

def vertical (σ : Signs K) (ε η : Bool) : ℝ :=
  P.c * sign σ P.L * (P.b * (if P.r < P.k then side ε ^ P.r else sign σ P.r) * side η ^ P.s)

def wins (σ : Signs K) (ε η : Bool) : Prop :=
  P.horizontal σ ε < 0 ∧ P.vertical σ ε η < 0

private theorem horizontal_count (ε : Bool) :
    2 * (∑ σ : Signs K, if P.horizontal σ ε < 0 then 1 else 0 : ℕ) =
      Fintype.card (Signs K) := by
  suffices h : 2 * (∑ σ : Signs K, if P.horizontal σ ε < 0 then 1 else 0 : ℕ) =
      ∑ _ : Signs K, (1 : ℕ) by simpa using h
  refine bisect (flip P.k) _ _ fun σ => ?_
  rw [horizontal,horizontal,flip_same _ P.pos (by have := P.k_lt; have := P.L_le; omega),
    neg_mul]
  exact either (mul_ne_zero (sign_ne _ _) (pow_ne_zero _ (side_ne _)))

open scoped Classical

private theorem vertical_count (ε η : Bool) :
    2 * (∑ σ : Signs K, if P.wins σ ε η then 1 else 0 : ℕ) =
      ∑ σ : Signs K, if P.horizontal σ ε < 0 then 1 else 0 := by
  refine bisect (flip P.L) _ _ fun σ => ?_
  have a : P.horizontal (flip P.L σ) ε = P.horizontal σ ε := by
    rw [horizontal,horizontal,flip_other _ P.k_lt.ne]
  have b : P.vertical (flip P.L σ) ε η = -P.vertical σ ε η := by
    rw [vertical,vertical,flip_other _ P.r_lt.ne,flip_same _ (P.pos.trans P.k_lt)
      (Nat.lt_succ_of_le P.L_le),mul_neg,neg_mul]
  have nz : P.vertical σ ε η ≠ 0 := by
    unfold vertical
    exact mul_ne_zero (mul_ne_zero P.c_ne (sign_ne _ _))
      (mul_ne_zero (mul_ne_zero P.b_ne (by
        split
        · exact pow_ne_zero _ (side_ne _)
        exact sign_ne _ _)) (pow_ne_zero _ (side_ne _)))
  by_cases h : P.horizontal σ ε < 0
  · simpa [wins,a,b,h] using either nz
  simp [wins,a,h]

private theorem quadrant (ε η : Bool) :
    4 * (∑ σ : Signs K, if P.wins σ ε η then 1 else 0 : ℕ) = Fintype.card (Signs K) := by
  rw [show 4 = 2 * 2 by rfl, mul_assoc,P.vertical_count,P.horizontal_count]

/-- Every point contributes one success on average, even if both or
neither of its two y intervals succeeds for a given x interval. -/
theorem mean :
    (∑ σ : Signs K, ∑ z : Bool × Bool, if P.wins σ z.1 z.2 then 1 else 0 : ℕ) =
      Fintype.card (Signs K) := by
  rw [Finset.sum_comm]
  have h := congrArg (fun g : Bool × Bool → ℕ => ∑ z, g z)
    (funext fun z : Bool × Bool => P.quadrant z.1 z.2)
  simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool,smul_eq_mul] at h
  omega

theorem select {ι : Type*} [Fintype ι] (T : ι → Test K) :
    ∃ σ : Signs K, Fintype.card ι ≤
      Fintype.card {x : ι × Bool × Bool // (T x.1).wins σ x.2.1 x.2.2} := by
  by_contra! fail
  have lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => fail σ)
  suffices eq : (∑ σ : Signs K, Fintype.card {x : ι × Bool × Bool //
      (T x.1).wins σ x.2.1 x.2.2}) = ∑ _ : Signs K, Fintype.card ι from lt.ne eq
  calc
    _ = ∑ σ : Signs K, ∑ x : ι × Bool × Bool,
        if (T x.1).wins σ x.2.1 x.2.2 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
    _ = _ := by
      simp only [Fintype.sum_prod_type (α₁ := ι)]
      rw [Finset.sum_comm]
      simp only [mean,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]

end Test
end
end Max.Hypotheses.PolyMax.Stencil
