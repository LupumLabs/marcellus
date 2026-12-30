import Max.Hypotheses.PolyMax.Projective.Derivative
import Max.Hypotheses.PolyMax.Projective.Isolation.Order
import Max.Hypotheses.PolyMax.Projective.Moments.Test

/-! # From full inverse-power moments to the ordered system

The construction uses a positive real monic polynomial of degree 2a.
Each upper root gives a normalized complex slot. Repeated roots give
additional equations, in particular a zero slope. No restriction on the
real exponent or ordering of the nodes is needed for this direction.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Finset Polynomial
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {a n : ℕ} {Q : ℝ[X]} {x α : ℝ} {z : ℂ} {y : Fin a → ℂ}
  {t c : Fin (n+1) → ℝ}

theorem root_power (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (I : Finset (Fin a)) (same : ∀ i ∈ I, y i = z) :
    (X - C (root x z)) ^ I.card ∣ Q.map Complex.ofRealHom := by
  rw [hq,reconstruct,prod_mul_distrib]
  apply dvd_mul_of_dvd_left
  refine dvd_trans ?_ (prod_dvd_prod_of_subset I univ (fun i => X - C (root x (y i)))
    (subset_univ _))
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ fun i hi => by rw [same i hi]

/-- A repeated factor forces every lower coefficient of the frozen row to vanish. -/
theorem Vanish.lower (mom : Vanish t c α Q a) (size : Q.natDegree = 2*a)
    (pos : ∀ v, 0 < Q.eval v) (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (upper : ∀ i, 0 < (y i).im) (hz : 0 < z.im)
    (I : Finset (Fin a)) (same : ∀ i ∈ I, y i = z) {m : ℕ} (lt : m < I.card) :
    moment (fun j => t j - x) (weights (fun j => t j - x) c (fun _ => 2*(α-1)) y) z m = 0 := by
  have power := (pow_dvd_pow _ (show m+1 ≤ I.card from lt)).trans (root_power hq I same)
  have vanish := mom.test size pos hq upper hz power
    (P := (X - C (x : ℂ))^m) (by simp)
  refine Eq.trans (sum_congr rfl fun j _ => ?_) vanish
  rw [div_pow,div_mul_div_comm,eval_pow,eval_sub,eval_X,eval_C,Complex.ofReal_sub,
    pow_succ']

theorem Vanish.multiplicity_le (mom : Vanish t c α Q a) (size : Q.natDegree = 2*a)
    (pos : ∀ v, 0 < Q.eval v) (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (upper : ∀ i, 0 < (y i).im) (hz : 0 < z.im) {l : ℕ}
    (ord : Order (fun j => t j - x) (weights (fun j => t j - x) c (fun _ => 2*(α-1)) y) z l) :
    (univ.filter fun i => y i = z).card ≤ l := by
  exact le_of_not_gt fun lt => ord.2 (mom.lower size pos hq upper hz _
    (fun _ hi => (mem_filter.mp hi).2) lt)

/-- Equal upper slots imply a vanishing slope in addition to the row
equations, by a degree-one numerator over the squared factor. -/
theorem Vanish.repeated (mom : Vanish t c α Q a) (size : Q.natDegree = 2*a)
    (pos : ∀ v, 0 < Q.eval v) (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (upper : ∀ i, 0 < (y i).im) {i h : Fin a} (ne : i ≠ h) (eq : y i = y h) :
    slope (fun j => t j - x) (weights (fun j => t j - x) c (fun _ => 2*(α-1)) y) y i = 0 := by
  have power := root_power (z := y i) hq {i,h} (by simp [eq])
  rw [card_pair ne] at power
  have vanish := mom.test size pos hq upper (upper i) power
    (P := X - C (x : ℂ)) (by simp)
  simpa only [slope,cross,eval_sub,eval_X,eval_C,Complex.ofReal_sub,neg_div,
    sum_neg_distrib,neg_eq_zero,pow_two] using vanish

theorem Vanish.ordered (mom : Vanish t c α Q a) (size : Q.natDegree = 2*a)
    (pos : ∀ v, 0 < Q.eval v) (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (upper : ∀ i, 0 < (y i).im) :
    system (fun j => t j - x) c (fun _ => 2*(α-1)) y = 0 := by
  funext i
  have power := root_power (z := y i) hq {i} (by simp)
  rw [card_singleton] at power
  have vanish := mom.test size pos hq upper (upper i) power (P := 1) (by simp)
  simpa only [system,row,eval_one,mul_one,pow_one,Pi.zero_apply] using vanish

/-- The upper slots reconstruct Q up to permutation by `eq_of_perm`.
The construction retains every multiplicity. -/
theorem slots (monic : Q.Monic) (size : Q.natDegree = 2*a)
    (pos : ∀ x, 0 < Q.eval x) (mom : Vanish t c α Q a) :
    ∃ y : Fin a → ℂ, (∀ i, 0 < (y i).im) ∧ NoPole (fun j => t j - t 0) y ∧
      system (fun j => t j - t 0) c (fun _ => 2*(α-1)) y = 0 ∧
      Q.map Complex.ofRealHom = reconstruct (t 0) y ∧
      (Q.Separable → Function.Injective y) ∧
      ∀ i h, i ≠ h → y i = y h →
        slope (fun j => t j - t 0) (weights (fun j => t j - t 0) c (fun _ => 2*(α-1)) y) y i = 0 := by
  obtain ⟨y,upper,hq,inj⟩ := coordinates (t 0) monic size pos
  exact ⟨y,upper,fun i _ => form_ne (upper i) _,mom.ordered size pos hq upper,hq,inj,
    fun _ _ => mom.repeated size pos hq upper⟩

end
end Max.Hypotheses.PolyMax.Projective.Moments
