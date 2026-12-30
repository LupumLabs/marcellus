import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMate

/-! # Exact recognition of proportional distance profiles

Whenever a generalized sphere vanishes on the observations, replacing
a site by its partner multiplies all squared distances by the same
factor. Conversely, above the degree-two chart price every other site
with a proportional profile is that partner. No positive lower bound
on distances, no separation of coefficients and no choice of charges
enter this equivalence. Off-site assumptions give a positive ratio.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusStretch

open HeightApolloniusForm HeightApolloniusTransfer HeightApolloniusMate
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def stretch (A : Form) (p : Space) :=
  1 - 4*A.1*value A p / ‖normal A p‖^2

variable {A : Form} {x p q : Space} {S : Set Space} {K : ℕ} {s : ℝ}

theorem distance (hx : value A x = 0) (p : Space) :
    dist x (mate A p)^2 = stretch A p * dist x p^2 := by
  by_cases nz : normal A p = 0
  · simp [mate,stretch,nz]
  have hn := norm_ne_zero_iff.mpr nz
  have h := shift A p (x-p)
  rw [add_sub_cancel,hx] at h
  rw [mate,dist_eq_norm,sub_sub_eq_add_sub,add_sub_right_comm,norm_add_sq_real,
    real_inner_smul_right,real_inner_comm,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    stretch,dist_eq_norm]
  field_simp
  linear_combination -4 * value A p * h

theorem identify (price : Limited S K) (many : K < S.encard) (na : A ≠ 0)
    (ha : Holds S A) (pq : p ≠ q) (hd : ∀ x ∈ S, dist x p^2 = s * dist x q^2) :
    mate A q = p := by
  have h : Holds S (ratio p q s) := fun x hx => by rw [ratio_value,hd x hx,sub_self]
  exact (invariant (unique price many na (ratio_ne pq s) ha h) q).trans (from_second pq s)

theorem iff_ratio (price : Limited S K) (many : K < S.encard) (na : A ≠ 0)
    (ha : Holds S A) (pq : p ≠ q) (x : Space) (hx : x ∈ S) (xp : x ≠ p) :
    (∃ d : ℝ, 0 < d ∧ ∀ y ∈ S, dist y p = d*dist y q) ↔ mate A q = p := by
  constructor
  · rintro ⟨d,_,hd⟩
    exact identify price many na ha pq (s := d^2) fun y hy => by rw [hd y hy,mul_pow]
  rintro rfl
  have pos : 0 < stretch A q := by
    apply pos_of_mul_pos_left _ (sq_nonneg (dist x q))
    rw [← distance (ha x hx)]
    exact sq_pos_of_ne_zero (dist_ne_zero.mpr xp)
  refine ⟨Real.sqrt (stretch A q),Real.sqrt_pos.mpr pos,fun y hy => ?_⟩
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [mul_pow,Real.sq_sqrt pos.le,distance (ha y hy)]

theorem partner (price : Limited S K) (many : K < S.encard) (two : 1 < S.encard)
    (na : A ≠ 0) (ha : Holds S A) (pq : p ≠ q) :
    (∃ d : ℝ, 0 < d ∧ ∀ y ∈ S, dist y p = d*dist y q) ↔ mate A q = p := by
  obtain ⟨x,hx,xp⟩ := Set.exists_ne_of_one_lt_encard two p
  exact iff_ratio price many na ha pq x hx xp

theorem matching (price : Limited S K) (many : K < S.encard)
    {r : Space} {t : ℝ} (pq : p ≠ q) (rq : r ≠ q)
    (left : ∀ x ∈ S, dist x p^2 = s * dist x q^2)
    (right : ∀ x ∈ S, dist x r^2 = t * dist x q^2) : p = r := by
  have ha : Holds S (ratio p q s) := fun x hx => by rw [ratio_value,left x hx,sub_self]
  exact (from_second pq s).symm.trans (identify price many (ratio_ne pq s) ha rq right)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusStretch
