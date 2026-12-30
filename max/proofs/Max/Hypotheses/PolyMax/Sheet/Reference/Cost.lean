import Max.Hypotheses.PolyMax.Sheet.Packing.Weight
import Max.Hypotheses.PolyMax.Sheet.Coordinates

/-! # A pair of distance comparisons for each test site

The two factors use the same pair of signs. A disagreement costs at
least one for every reference label, even when some distances between
sites vanish. On the positive sheet both factors admit geometric bounds.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Reference

open Finset Packing

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E : Finset (Fin n)} {p : Fin n → Space} {j : Fin n}
    {a : Fin n → ℝ} {h : Fin n → Fin n} {t : ℝ} {x : Space} {s : Signs n}

def phase (s : Signs n) (h : Fin n → Fin n) (i : Fin n) : ℝ :=
  polarity (s (h i)) * polarity (s i)

def factor (p : Fin n → Space) (h : Fin n → Fin n) (t : ℝ) (x : Space)
    (s : Signs n) (i l : Fin n) :=
  (phase s h i * d p t x (h i) / d p t x i - 1)^6 *
    (dist (p i) (p l) * dist (p (h i)) (p l) * phase s h i /
      (d p t x i * d p t x (h i)) - 1)^6

def mass (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (a : Fin n → ℝ)
    (t : ℝ) (x : Space) := ∑ l ∈ Eᶜ, weight p j a t x l

def cost (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (a : Fin n → ℝ)
    (h : Fin n → Fin n) (t : ℝ) (x : Space) (s : Signs n) :=
  ∑ i ∈ E, ∑ l ∈ Eᶜ, weight p j a t x l * factor p h t x s i l

private theorem factor_large (ht : 0 < t) {i : Fin n} (ne : s (h i) ≠ s i) (l : Fin n) :
    1 ≤ factor p h t x s i l := by
  have six {b : ℝ} (hb : b ≤ 0) : 1 ≤ (b - 1)^6 := by
    have le : 1 ≤ |b - 1| := (by linarith : 1 ≤ -(b-1)).trans (neg_le_abs _)
    rw [← (show Even 6 from ⟨3,rfl⟩).pow_abs]
    simpa using pow_le_pow_left₀ zero_le_one le 6
  have hn : phase s h i ≤ 0 := by
    unfold phase
    cases e : s (h i) <;> cases f : s i <;> simp [e,f] at ne <;> norm_num [polarity]
  have hp (u) : 0 < d p t x u := d_pos ht u
  exact one_le_mul_of_one_le_of_one_le
    (six (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn (hp _).le) (hp _).le))
    (six (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg dist_nonneg dist_nonneg) hn)
      (mul_pos (hp i) (hp _)).le))

theorem agreement (ht : 0 < t) (accept : cost p j E a h t x s < mass p j E a t x)
    (i : Fin n) (hi : i ∈ E) : s (h i) = s i := by
  by_contra ne
  apply accept.not_ge
  unfold mass cost
  refine (sum_le_sum (s := Eᶜ) (g := fun l => weight p j a t x l * factor p h t x s i l)
    fun l _ => le_mul_of_one_le_right (weight_nonneg _) (factor_large ht ne l)).trans ?_
  exact single_le_sum (f := fun i => ∑ l ∈ Eᶜ, weight p j a t x l * factor p h t x s i l)
    (fun i _ => sum_nonneg fun l _ => mul_nonneg (weight_nonneg _) (by unfold factor; positivity)) hi

private theorem comparison {u v w R S r : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < r) (hw : r ≤ w) (hS : 0 ≤ S)
    (lo : u ≤ w + R) (lo' : v ≤ w + S) (hi : R ≤ u + w) (hi' : S ≤ v + w) :
    |R * S / (u * v) - 1| ≤ (w / r)^2 * (r / u + r / v + r^2 / (u * v)) := by
  have pw := hr.trans_le hw
  have base : |R * S / (u * v) - 1| ≤ w / u + w / v + w^2 / (u * v) := by
    apply abs_le.mpr
    constructor
    · field_simp
      linarith only [mul_le_mul_of_nonneg_left lo' hu.le, mul_le_mul_of_nonneg_right lo hS,
        mul_le_mul_of_nonneg_left hi' pw.le]
    field_simp
    linarith only [mul_le_mul hi hi' hS (add_pos hu pw).le]
  refine base.trans ?_
  have cmp (y : ℝ) (hy : 0 < y) : w / y ≤ (w / r)^2 * (r / y) := by
    field_simp
    exact hw
  rw [mul_add,mul_add,show (w / r)^2 * (r^2 / (u * v)) = w^2 / (u * v) by field_simp]
  exact add_le_add_left (add_le_add (cmp _ hu) (cmp _ hv)) _

private theorem factor_small (ht : 0 < t) {k : Fin n}
    (least : ∀ l, d p t x k ≤ d p t x l) (hs : ∀ i, s i = true) (i l : Fin n) :
    factor p h t x s i l ≤
      ((‖p i - p (h i)‖ / d p t x i)^6 *
        (d p t x k / d p t x i + d p t x k / d p t x (h i) +
          d p t x k ^ 2 / (d p t x i * d p t x (h i)))^6) *
        (d p t x l / d p t x k)^12 := by
  let r := d p t x
  have hp (u) : 0 < r u := d_pos ht u
  have ri := hp i
  have near : |r (h i) / r i - 1| ≤ ‖p i - p (h i)‖ / r i := by
    have l₁ : r i ≤ r (h i) + dist (p i) (p (h i)) := d_triangle ht _ _
    have l₂ : r (h i) ≤ r i + dist (p (h i)) (p i) := d_triangle ht _ _
    rw [dist_comm] at l₂
    rw [← dist_eq_norm]
    apply abs_le.mpr
    constructor <;> field_simp <;> linarith
  have hi (u) : dist (p u) (p l) ≤ r u + r l :=
    (dist_triangle_left _ _ _).trans (add_le_add (d_dist ht u) (d_dist ht l))
  have far := comparison ri (hp (h i)) (hp k) (least l) dist_nonneg
    (d_triangle ht i l) (d_triangle ht (h i) l) (hi i) (hi (h i))
  have six {u v : ℝ} (le : |u| ≤ v) : u^6 ≤ v^6 := by
    rw [← (show Even 6 from ⟨3,rfl⟩).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) le _
  have he : phase s h i = 1 := by simp [phase,hs,polarity]
  rw [factor,he,one_mul,mul_one]
  refine (mul_le_mul (six near) (six far) (by positivity) (by positivity)).trans ?_
  rw [mul_pow ((d p t x l / d p t x k)^2), ← pow_mul]
  exact le_of_eq (by rw [mul_comm ((d p t x l / d p t x k)^(2*6)), ← mul_assoc])

/-- One small block suffices on the positive sheet. The nearest label
is used in the bounds but does not enter the polynomial test. -/
theorem accepts (ht : 0 < t) (hj : j ∉ E) (hs : ∀ i, s i = true) {k : Fin n}
    (least : ∀ l, d p t x k ≤ d p t x l) {C : ℝ} (hc : 1 ≤ C)
    (moment : (∑ l ∈ Eᶜ, weight p j a t x l * d p t x l ^ 12) ≤
      C * d p t x k ^ 12 * ∑ l ∈ Eᶜ, weight p j a t x l)
    (small : (∑ i ∈ E, (‖p i - p (h i)‖ / d p t x i)^6 *
      (d p t x k / d p t x i + d p t x k / d p t x (h i) +
        d p t x k ^ 2 / (d p t x i * d p t x (h i)))^6) ≤ 1 / (2 * C)) :
    cost p j E a h t x s < mass p j E a t x := by
  let r := d p t x
  let B (i) := (‖p i - p (h i)‖ / r i)^6 *
    (r k / r i + r k / r (h i) + r k ^ 2 / (r i * r (h i)))^6
  have mp : 0 < mass p j E a t x := sum_pos'
    (fun i _ => weight_nonneg i) ⟨j,mem_compl.mpr hj,weight_pos ht j (by simp)⟩
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have hk : 0 < r k := d_pos ht k
  have key : (∑ l ∈ Eᶜ, weight p j a t x l * (r l / r k)^12) ≤ C * mass p j E a t x := by
    simp_rw [div_pow, ← mul_div_assoc]
    rw [← sum_div, div_le_iff₀ (pow_pos hk _)]
    refine moment.trans (le_of_eq ?_)
    exact mul_right_comm _ _ _
  have row (i) : (∑ l ∈ Eᶜ, weight p j a t x l * factor p h t x s i l) ≤
      B i * (C * mass p j E a t x) := by
    have hb : 0 ≤ B i := by unfold B; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left key hb)
    rw [mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [mul_left_comm (B i)]
    exact mul_le_mul_of_nonneg_left (factor_small ht least hs i l) (weight_nonneg _)
  have le := sum_le_sum (s := E) fun i _ => row i
  rw [← sum_mul] at le
  refine (le.trans (mul_le_mul_of_nonneg_right small (mul_pos cp mp).le)).trans_lt ?_
  field_simp
  linarith

end
end Max.Hypotheses.PolyMax.Sheet.Reference
