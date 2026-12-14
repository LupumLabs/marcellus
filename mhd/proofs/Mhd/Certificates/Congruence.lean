import Mhd.Certificates.PositiveDefinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Strict weighted diagonal dominance after an integer change of coordinates.
The same witness can be used for many coefficients, checking each one separately. -/

namespace Mhd.Certificates.Congruence

abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ

variable {n : ℕ}

/-- An upper triangular change of basis with nonzero diagonal and positive weights. -/
def valid (P : Mat n) (d : Fin n → ℤ) : Bool :=
  decide (∀ i, P i i ≠ 0 ∧ 0 < d i ∧ ∀ j, j < i → P i j = 0)

/-- Compute PᵀaP, reading only the upper triangle of a. -/
def transform (P a : Mat n) : Mat n := fun i j =>
  ∑ k, P k i * ∑ l, a (min k l) (max k l) * P l j

private def entry (b : Mat n) (i j : Fin n) : ℤ :=
  if i = j then b i j else -|b i j|

/-- Compare each weighted diagonal term with the sum of weighted absolute
off-diagonal terms. Only strict dominance suffices. -/
def dominates (P : Mat n) (d : Fin n → ℤ) (a : Mat n) : Bool :=
  decide (∀ i, 0 < ∑ j, entry (transform P a) i j * d j)

private noncomputable def act (P : Mat n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, P i j * x j

private theorem onto (P : Mat n) (hdiag : ∀ i, P i i ≠ 0)
    (htri : ∀ i j, j < i → P i j = 0) : Function.Surjective (act P) := by
  induction n with
  | zero => exact fun _ => ⟨0, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := ih (fun i j => P i.succ j.succ) (fun i => hdiag i.succ)
      (fun i j h => htri _ _ (Fin.succ_lt_succ_iff.mpr h)) (x ∘ Fin.succ)
    let r := ∑ j : Fin n, (P 0 j.succ : ℝ) * y j
    refine ⟨Fin.cons ((x 0 - r) / (P 0 0 : ℝ)) y, funext (Fin.cases ?_ ?_)⟩
    · have h : (P 0 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hdiag 0)
      simp only [act, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_div_cancel₀ _ h]
      exact sub_add_cancel _ r
    · intro i
      simp only [act, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        htri i.succ 0 (Fin.succ_pos _), Int.cast_zero, zero_mul, zero_add]
      exact congrFun hy i

private theorem transform_symm (P a : Mat n) (i j : Fin n) :
    transform P a i j = transform P a j i := by
  simp only [transform, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [min_comm l k, max_comm l k]
  ring

private theorem transform_quad (P a : Mat n) (x : Fin n → ℝ) :
    PositiveDefinite.quad a (act P x) = ∑ i, ∑ j, (transform P a i j : ℝ) * x i * x j := by
  rw [Finset.sum_comm]
  simp only [PositiveDefinite.quad, act, transform, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, Finset.mul_sum]
  simp_rw [← Fintype.sum_prod_type' (α₁ := Fin n) (α₂ := Fin n)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ij _
  apply Finset.sum_congr rfl
  intro kl _
  ring

private theorem sum_pairs (f g : Fin n → Fin n → ℝ)
    (h : ∀ i j, f i j + f j i ≤ g i j + g j i) :
    (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j := by
  have pair (u : Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, (u i j + u j i)) = 2 * ∑ i, ∑ j, u i j := by
    simp only [Finset.sum_add_distrib, two_mul]
    rw [Finset.sum_comm (f := fun i j => u j i)]
  apply le_of_mul_le_mul_left _ (zero_lt_two' ℝ)
  rw [← pair, ← pair]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

private theorem cross_bound (b u v : ℝ) :
    -|b| * u ^ 2 + -|b| * v ^ 2 ≤ b * u * v + b * v * u := by
  apply sub_nonneg.mp
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    convert! mul_nonneg hb (sq_nonneg (u + v)) using 1
    ring
  · rw [abs_of_nonpos hb]
    convert! mul_nonneg (neg_nonneg.mpr hb) (sq_nonneg (u - v)) using 1
    ring

private theorem dominant_pos (b : Mat n) (h : ∀ i j, b i j = b j i)
    (d : Fin n → ℤ) (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < ∑ j, entry b i j * d j)
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, (b i j : ℝ) * x i * x j := by
  have hp (i : Fin n) : (0 : ℝ) < d i := Int.cast_pos.mpr (hd i)
  let y (i : Fin n) := x i / (d i : ℝ)
  have hy (i : Fin n) : (d i : ℝ) * y i = x i := mul_div_cancel₀ _ (hp i).ne'
  have weight (i : Fin n) : 0 < ((∑ j, entry b i j * d j : ℤ) : ℝ) * d i :=
    mul_pos (Int.cast_pos.mpr (hr i)) (hp i)
  have lower : 0 < ∑ i, ((∑ j, entry b i j * d j : ℤ) : ℝ) * d i * y i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hn : y i ≠ 0 := fun hz => hi (by rw [← hy i, hz, mul_zero]; rfl)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (weight j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (weight i) (sq_pos_of_ne_zero hn)⟩
  apply lt_of_lt_of_le lower
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  apply sum_pairs
  intro i j
  have pair : (entry b i j : ℝ) * y i ^ 2 + (entry b j i : ℝ) * y j ^ 2 ≤
      (b i j : ℝ) * y i * y j + (b j i : ℝ) * y j * y i := by
    by_cases he : i = j
    · subst j
      simp only [entry, if_true, sq, mul_assoc, le_refl]
    · simp only [entry, if_neg he, if_neg (Ne.symm he), Int.cast_neg, Int.cast_abs, h j i]
      exact cross_bound _ _ _
  rw [← hy i, ← hy j]
  convert! mul_le_mul_of_nonneg_left pair (mul_pos (hp i) (hp j)).le using 1 <;> ring

/-- Weighted dominance under an invertible upper triangular congruence suffices
for the upper-triangle positive definiteness check in any dimension. -/
theorem sound {P : Mat n} {d : Fin n → ℤ} {a : Mat n}
    (hp : valid P d = true) (hd : dominates P d a = true) :
    PositiveDefinite.check a = true := by
  rw [valid, decide_eq_true_eq] at hp
  rw [dominates, decide_eq_true_eq] at hd
  apply PositiveDefinite.check_iff.mpr
  intro x hx
  obtain ⟨y, rfl⟩ := onto P (fun i => (hp i).1) (fun i => (hp i).2.2) x
  have hy : y ≠ 0 := fun hz => hx (by ext i; simp [act, hz])
  rw [transform_quad]
  exact dominant_pos _ (transform_symm P a) d (fun i => (hp i).2.1) hd y hy

end Mhd.Certificates.Congruence
