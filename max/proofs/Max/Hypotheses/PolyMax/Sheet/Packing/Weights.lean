import Max.Hypotheses.PolyMax.Sheet.Packing.Distribution
import Max.Hypotheses.PolyMax.Sheet.Packing.Weight
import Max.Hypotheses.PolyMax.Sheet.Packing.Greedy

/-! # A rational weighted twelfth moment

At the reference labels, the scale factor prevents very large crowds of
close sites from swamping a nearest site. Use the compressed geometry
also for this estimate. Above any given threshold, the two insertion
scales force separation in the compressed ball.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {t r : ℝ} {j : Fin n}
  {a : Fin n → ℝ} {T : Finset (Fin n)}

private def factor (j : Fin n) (a : Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) :=
  if i = j then (1 : ℝ) else min 1 (a i / u i)

private theorem factor_unit (ok : Net p T j T a) (ht : 0 < t) {i} (hi : i ∈ T) :
    0 < factor j a (d p t x) i ∧ factor j a (d p t x) i ≤ 1 := by
  unfold factor
  split
  · exact ⟨one_pos, le_rfl⟩
  · rename_i ne
    exact ⟨lt_min one_pos (div_pos (ok.pos i hi ne) (d_pos ht i)), min_le_left _ _⟩

private theorem scale_separation (ok : Net p T j T a) (ht : 0 < t)
    (hr : 0 < r) (low : ∀ i, r ≤ d p t x i)
    {s : ℝ} (hs : 0 < s) (i l : Fin n) (hi : i ∈ T) (hl : l ∈ T)
    (ne : i ≠ l) (ord : d p t x i ≤ d p t x l)
    (large : ∀ k ∈ ({i,l} : Finset (Fin n)),
      s ≤ r / d p t x k * factor j a (d p t x) k) :
    s / 8 ≤ dist (shrink p t x r i) (shrink p t x r l) := by
  let u := d p t x
  have pos (k) : 0 < u k := d_pos ht k
  let ρ := s * u i ^ 2 / r
  have act (k) (hk : k ∈ ({i,l} : Finset (Fin n))) (le : u i ≤ u k) : Active j a ρ k := by
    by_cases eq : k = j
    · exact Or.inl eq
    have up : s ≤ r / u k * (a k / u k) := by
      apply (large k hk).trans
      exact mul_le_mul_of_nonneg_left (by simp [factor, eq, u]) (div_pos hr (pos k)).le
    have pk := pos k
    right
    apply le_trans (b := s * u k ^ 2 / r)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos i).le le 2) hs.le) hr.le
    field_simp at up ⊢
    linarith only [up]
  have pi := pos i
  have bound : s ≤ r / u i :=
    (large i (by simp)).trans
      (mul_le_of_le_one_right (div_pos hr pi).le (factor_unit (x := x) ok ht hi).2)
  have small : ρ ≤ 2 * u i := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ pi).mp bound) pi.le
    unfold ρ
    exact (div_le_iff₀ hr).mpr (by linarith only [h, mul_pos pi hr])
  have rho : 0 ≤ ρ := by unfold ρ; positivity
  have sep := shrink_sep ht hr low i l rho
    (ok.sep i hi l hl ne ρ (act i (by simp) le_rfl) (act l (by simp) ord)) small
  have eq : ρ / u i * (r / u i) = s := by unfold ρ; field_simp
  rw [show ρ / d p t x i * (r / d p t x i) = s from eq] at sep
  linarith only [sep]

private theorem moment_upper (ok : Net p T j T a) (ht : 0 < t)
    (hr : 0 < r) (low : ∀ i, r ≤ d p t x i) :
    r ^ 4 * (∑ i ∈ T, weight p j a t x i * d p t x i ^ 12) ≤ 16 * capacity := by
  let u := d p t x
  let z (i : Fin n) := r / u i * factor j a u i
  have pos (i) : 0 < u i := d_pos ht i
  have unit (i) (hi : i ∈ T) : 0 < z i ∧ z i ≤ 1 := by
    have fac := factor_unit (x := x) ok ht hi
    exact ⟨mul_pos (div_pos hr (pos i)) fac.1, mul_le_one₀
      ((div_le_one (pos i)).mpr (low i)) fac.1.le fac.2⟩
  rw [Finset.mul_sum]
  refine le_trans ?_ (fourth z capacity_pos T unit ?_)
  · apply sum_le_sum
    intro i hi
    have pi := pos i
    rw [weight, show Soft.square p t x i = u i ^ 2 from (d_sq ht i).symm]
    let f := if i = j then (1 : ℝ) else (a i ^ 2 / (u i ^ 2 + a i ^ 2)) ^ 2
    have h : f ≤ factor j a u i ^ 4 := by
      unfold f factor
      split
      · simp
      · rename_i ne
        have ap := ok.pos i hi ne
        rw [min_def]
        split
        · rw [one_pow]
          exact pow_le_one₀ (by positivity)
            ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _)))
        · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, div_pow (a i) (u i)]
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left (sq_nonneg (a i)) (sq_pos_of_pos pi)
              (le_add_of_nonneg_right (sq_nonneg (a i)))) _
    change r ^ 4 * (1 / (u i ^ 2) ^ 8 * f * u i ^ 12) ≤ (r / u i * factor j a u i) ^ 4
    rw [mul_pow, div_pow]
    field_simp
    exact h
  · intro A sub s hs us high
    refine packed A (shrink p t x r) hs us (fun i _ => shrink_le_one ht hr i) ?_
    have sep (i) (hi : i ∈ A) (l) (hl : l ∈ A) (ne : i ≠ l) (ord : u i ≤ u l) :=
      scale_separation ok ht hr low hs i l (sub hi) (sub hl) ne ord (by
        intro k hk
        apply high
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption)
    intro i hi l hl ne
    rcases le_total (u i) (u l) with ord | ord
    · exact sep i hi l hl ne ord
    rw [dist_comm]
    exact sep l hl i hi ne.symm ord

private theorem moment_lower (ok : Net p T j T a) (ht : 0 < t)
    {k : Fin n} (hk : k ∈ T) :
    1 ≤ (2 : ℝ) ^ 16 * 25 * d p t x k ^ 16 * ∑ i ∈ T, weight p j a t x i := by
  let r := d p t x k
  have hr : 0 < r := d_pos ht k
  obtain ⟨i, hi, act, close⟩ := ok.cover k hk r ⟨k, hk, by simpa using hr.le⟩
  let u := d p t x i
  have hu : 0 < u := d_pos ht i
  have upper : u ≤ 2 * r := by
    have h : u ≤ r + dist (p i) (p k) := d_triangle ht _ _
    rw [dist_comm] at h
    linarith
  have ratio : 1 / 25 ≤ (if i = j then (1 : ℝ) else (a i ^ 2 / (u ^ 2 + a i ^ 2)) ^ 2) := by
    split
    · norm_num
    · rename_i ne
      have ha : r ≤ a i := act.resolve_left ne
      have u2 := pow_le_pow_left₀ hu.le (upper.trans (by linarith : 2 * r ≤ 2 * a i)) 2
      have one : 1 / 5 ≤ a i ^ 2 / (u ^ 2 + a i ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [u2]
      rw [show (1 : ℝ) / 25 = (1 / 5 : ℝ) ^ 2 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) one 2
  have wi : 1 ≤ (2 : ℝ) ^ 16 * 25 * r ^ 16 * weight p j a t x i := by
    rw [weight, show Soft.square p t x i = u ^ 2 from (d_sq ht i).symm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ratio (by positivity)) (by positivity))
    have pow := pow_le_pow_left₀ hu.le upper 16
    field_simp
    linarith only [pow]
  exact wi.trans (mul_le_mul_of_nonneg_left (single_le_sum
    (fun l _ => weight_nonneg l) hi) (by positivity))

/-- A family chosen before x and t. Its rational weights have a uniformly
bounded normalized twelfth moment on every reference set containing a nearest site. -/
def Weights (C : ℝ) : Prop :=
  ∀ {n : ℕ} (p : Fin n → Space), Function.Injective p →
    ∀ (T : Finset (Fin n)) (j : Fin n), j ∈ T → ∃ a : Fin n → ℝ,
      (∀ i ∈ T, i ≠ j → 0 < a i) ∧ ∀ (x : Space) (t : ℝ), 0 < t →
        ∀ k ∈ T, (∀ i, d p t x k ≤ d p t x i) →
          ∑ i ∈ T, weight p j a t x i * d p t x i ^ 12 ≤
            C * d p t x k ^ 12 * ∑ i ∈ T, weight p j a t x i

theorem weights_explicit : Weights (16 * capacity * 2 ^ 16 * 25) := by
  intro n p inj T j hj
  obtain ⟨a, ok⟩ := greedy inj hj
  refine ⟨a, ok.pos, ?_⟩
  intro x t ht k hk low
  have hr : 0 < d p t x k := d_pos ht k
  have up := moment_upper ok ht hr low
  have lo := moment_lower (x := x) ok ht hk
  apply le_of_mul_le_mul_left _ (pow_pos hr 4)
  refine up.trans ?_
  have le := mul_le_mul_of_nonneg_left lo (show 0 ≤ 16 * capacity from
    mul_nonneg (by norm_num) capacity_pos.le)
  linarith only [le]

theorem weights : ∃ C : ℝ, 1 ≤ C ∧ Weights C :=
  ⟨_,by norm_num [capacity],weights_explicit⟩

end
end Max.Hypotheses.PolyMax.Sheet.Packing
