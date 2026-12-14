import Max.Remeshing.RemeshingProjectionCycle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Matrix.Mul

/-! # Order certificates for closed projection words

Let `T` be a real square matrix with nonnegative entries and `p` a weight vector with
`T *ᵥ p ≤ p` and `Tᵀ *ᵥ p ≤ p` entrywise. A weighted Cauchy-Schwarz inequality in each row bounds
`(p ⬝ᵥ (x - T *ᵥ x)) ^ 2` by `∑ j, p j ^ 2` times `∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2`, for
positive weights or for a contraction `T`. Stepwise inequalities for nonnegative steps pass to
the product of the steps. If step `k` of a word sends frame `k` to combinations of frame `k + 1`
with step matrix `A k`, the last frame is the first, and the first frame is orthonormal, the word
acts on coordinates in the first frame by the product of the steps. Suppose also that the steps
have nonnegative entries and satisfy both stepwise inequalities for weights `p k`, that the last
weights equal the first, that the read has inner product `p 0 j` with member `j` of the first
frame, and that the input lies in the span of the first frame. Then the absolute signed read of
the word is at most the norm of `∑ j, p 0 j • φ 0 j` times the root of twice the loss. With a
projector that commutes with every target and fixes the read, the same bound holds for inputs
whose image under the projector lies in the span of the first frame.
-/

namespace Max.RemeshingProjectionOrder

open RemeshingProjectionCycle Matrix
open scoped InnerProductSpace

set_option autoImplicit false

section Core

variable {ι : Type*} [Fintype ι]

/-- A matrix with nonnegative entries is monotone on vectors. -/
theorem mulVec_mono {M : Matrix ι ι ℝ} (nonneg : ∀ i j, 0 ≤ M i j) {u v : ι → ℝ} (le : u ≤ v) :
    M *ᵥ u ≤ M *ᵥ v := fun i =>
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (nonneg i j)

/-- A matrix with nonnegative entries sends nonnegative vectors to nonnegative vectors. -/
theorem mulVec_nonneg {M : Matrix ι ι ℝ} (nonneg : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : 0 ≤ v) :
    0 ≤ M *ᵥ v := by
  simpa using mulVec_mono nonneg hv

private theorem transpose_apply_sum (M : Matrix ι ι ℝ) (v : ι → ℝ) (j : ι) :
    (Mᵀ *ᵥ v) j = ∑ i, M i j * v i := rfl

/-- If `T` has nonnegative entries, `0 ≤ p`, `T *ᵥ p ≤ p`, and `x` vanishes where `p` does,
then `∑ i, (T *ᵥ x) i ^ 2 ≤ ∑ j, (Tᵀ *ᵥ p) j * (x j ^ 2 / p j)`. -/
theorem sq_mulVec_le (T : Matrix ι ι ℝ) (p x : ι → ℝ) (nonneg : ∀ i j, 0 ≤ T i j)
    (weights : 0 ≤ p) (forward : T *ᵥ p ≤ p) (support : ∀ j, p j = 0 → x j = 0) :
    ∑ i, (T *ᵥ x) i ^ 2 ≤ ∑ j, (Tᵀ *ᵥ p) j * (x j ^ 2 / p j) := by
  have row (i : ι) : (T *ᵥ x) i ^ 2 ≤ p i * ∑ j, T i j * (x j ^ 2 / p j) := by
    have g0 : 0 ≤ ∑ j, T i j * (x j ^ 2 / p j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (nonneg i j) (div_nonneg (sq_nonneg _) (weights j))
    have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun j => T i j * x j) (f := fun j => T i j * p j)
      (g := fun j => T i j * (x j ^ 2 / p j))
      (fun j _ => mul_nonneg (nonneg i j) (weights j))
      (fun j _ => mul_nonneg (nonneg i j) (div_nonneg (sq_nonneg _) (weights j)))
      (fun j _ => by
        rcases eq_or_ne (p j) 0 with h | h
        · simp [support j h]
        · refine le_of_eq ?_
          field_simp)
    calc
      (T *ᵥ x) i ^ 2 = (∑ j, T i j * x j) ^ 2 := rfl
      _ ≤ (∑ j, T i j * p j) * ∑ j, T i j * (x j ^ 2 / p j) := cs
      _ ≤ p i * ∑ j, T i j * (x j ^ 2 / p j) := mul_le_mul_of_nonneg_right (forward i) g0
  calc
    ∑ i, (T *ᵥ x) i ^ 2 ≤ ∑ i, p i * ∑ j, T i j * (x j ^ 2 / p j) :=
      Finset.sum_le_sum fun i _ => row i
    _ = ∑ j, (Tᵀ *ᵥ p) j * (x j ^ 2 / p j) := by
      simp only [transpose_apply_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- If `T` has nonnegative entries, `0 ≤ p`, `T *ᵥ p ≤ p`, `Tᵀ *ᵥ p ≤ p`, and `x` vanishes
where `p` does, then the squared read `p ⬝ᵥ (x - T *ᵥ x)` is at most `∑ j, p j ^ 2` times
`∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2`. -/
theorem read_sq_le_of_support (T : Matrix ι ι ℝ) (p x : ι → ℝ) (nonneg : ∀ i j, 0 ≤ T i j)
    (weights : 0 ≤ p) (forward : T *ᵥ p ≤ p) (backward : Tᵀ *ᵥ p ≤ p)
    (support : ∀ j, p j = 0 → x j = 0) :
    (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (∑ j, p j ^ 2) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) := by
  set b := Tᵀ *ᵥ p with hb
  have b0 : 0 ≤ b := mulVec_nonneg (fun i j => nonneg j i) weights
  have read : p ⬝ᵥ (x - T *ᵥ x) = ∑ j, (p j - b j) * x j := by
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, ← hb]
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun j => (p j - b j) * x j) (f := fun j => (p j - b j) * p j)
    (g := fun j => (p j - b j) * (x j ^ 2 / p j))
    (fun j _ => mul_nonneg (sub_nonneg.mpr (backward j)) (weights j))
    (fun j _ => mul_nonneg (sub_nonneg.mpr (backward j)) (div_nonneg (sq_nonneg _) (weights j)))
    (fun j _ => by
      rcases eq_or_ne (p j) 0 with h | h
      · simp [support j h]
      · refine le_of_eq ?_
        field_simp)
  have f_le : ∑ j, (p j - b j) * p j ≤ ∑ j, p j ^ 2 :=
    Finset.sum_le_sum fun j _ => by nlinarith [mul_nonneg (b0 j) (weights j)]
  have g0 : 0 ≤ ∑ j, (p j - b j) * (x j ^ 2 / p j) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (backward j)) (div_nonneg (sq_nonneg _) (weights j))
  have g_eq : ∑ j, (p j - b j) * (x j ^ 2 / p j) =
      ∑ j, x j ^ 2 - ∑ j, b j * (x j ^ 2 / p j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne (p j) 0 with h | h
    · simp [support j h]
    · field_simp
  have schur := sq_mulVec_le T p x nonneg weights forward support
  rw [read]
  calc
    _ ≤ (∑ j, (p j - b j) * p j) * ∑ j, (p j - b j) * (x j ^ 2 / p j) := cs
    _ ≤ (∑ j, p j ^ 2) * ∑ j, (p j - b j) * (x j ^ 2 / p j) :=
      mul_le_mul_of_nonneg_right f_le g0
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [g_eq]; linarith)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- If `T` has nonnegative entries, every `p j` is positive, `T *ᵥ p ≤ p`, and `Tᵀ *ᵥ p ≤ p`,
then the squared read `p ⬝ᵥ (x - T *ᵥ x)` is at most `∑ j, p j ^ 2` times
`∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2`. -/
theorem read_sq_le_of_order (T : Matrix ι ι ℝ) (p x : ι → ℝ) (nonneg : ∀ i j, 0 ≤ T i j)
    (positive : ∀ j, 0 < p j) (forward : T *ᵥ p ≤ p) (backward : Tᵀ *ᵥ p ≤ p) :
    (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (∑ j, p j ^ 2) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) :=
  read_sq_le_of_support T p x nonneg (fun j => (positive j).le) forward backward
    (fun j h => absurd h (positive j).ne')

private theorem read_sq_le_of_nonneg (T : Matrix ι ι ℝ) (p x : ι → ℝ)
    (nonneg : ∀ i j, 0 ≤ T i j) (weights : 0 ≤ p) (forward : T *ᵥ p ≤ p)
    (backward : Tᵀ *ᵥ p ≤ p) (contraction : ∀ y, ∑ i, (T *ᵥ y) i ^ 2 ≤ ∑ i, y i ^ 2) :
    (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (∑ j, p j ^ 2) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : ι → ℝ, y = fun j => if p j = 0 then 0 else x j := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, z = fun j => if p j = 0 then x j else 0 := ⟨_, rfl⟩
  have split : x = y + z := by
    ext j
    by_cases h : p j = 0 <;> simp [hy, hz, h]
  have row (i j : ι) (hi : p i = 0) (hj : p j ≠ 0) : T i j = 0 := by
    have terms (k : ι) (_ : k ∈ Finset.univ) : 0 ≤ T i k * p k :=
      mul_nonneg (nonneg i k) (weights k)
    have total : ∑ k, T i k * p k = 0 :=
      le_antisymm ((forward i).trans_eq hi) (Finset.sum_nonneg terms)
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg terms).mp total j
      (Finset.mem_univ j))).resolve_right hj
  have column (i j : ι) (hi : p i ≠ 0) (hj : p j = 0) : T i j = 0 := by
    have terms (k : ι) (_ : k ∈ Finset.univ) : 0 ≤ T k j * p k :=
      mul_nonneg (nonneg k j) (weights k)
    have total : ∑ k, T k j * p k = 0 :=
      le_antisymm ((backward j).trans_eq hj) (Finset.sum_nonneg terms)
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg terms).mp total i
      (Finset.mem_univ i))).resolve_right hi
  have Ty (i : ι) (hi : p i = 0) : (T *ᵥ y) i = 0 := Finset.sum_eq_zero fun j _ => by
    by_cases hj : p j = 0
    · simp [hy, hj]
    · simp [row i j hi hj]
  have Tz (i : ι) (hi : p i ≠ 0) : (T *ᵥ z) i = 0 := Finset.sum_eq_zero fun j _ => by
    by_cases hj : p j = 0
    · simp [column i j hi hj]
    · simp [hz, hj]
  have image : ∑ i, (T *ᵥ x) i ^ 2 = ∑ i, (T *ᵥ y) i ^ 2 + ∑ i, (T *ᵥ z) i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [split, mulVec_add, Pi.add_apply]
    by_cases hi : p i = 0
    · rw [Ty i hi]
      ring
    · rw [Tz i hi]
      ring
  have input : ∑ j, x j ^ 2 = ∑ j, y j ^ 2 + ∑ j, z j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : p j = 0 <;> simp [hy, hz, h]
  have read : p ⬝ᵥ (x - T *ᵥ x) = p ⬝ᵥ (y - T *ᵥ y) := by
    have pz : p ⬝ᵥ z = 0 := Finset.sum_eq_zero fun j _ => by
      by_cases h : p j = 0 <;> simp [hz, h]
    have pTz : p ⬝ᵥ (T *ᵥ z) = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases h : p i = 0
      · simp [h]
      · simp [Tz i h]
    rw [split, mulVec_add, dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_add, pz,
      pTz]
    ring
  have core := read_sq_le_of_support T p y nonneg weights forward backward
    (fun j h => by simp [hy, h])
  have shrink := contraction z
  rw [read]
  exact core.trans (mul_le_mul_of_nonneg_left (by rw [image, input]; linarith)
    (Finset.sum_nonneg fun j _ => sq_nonneg _))

private theorem sum_sq_eq_dotProduct (v : ι → ℝ) : ∑ i, v i ^ 2 = v ⬝ᵥ v := by
  simp [dotProduct, sq]

/-- If `T` has nonnegative entries, `T *ᵥ p ≤ p`, `Tᵀ *ᵥ p ≤ p`, and
`∑ i, (T *ᵥ y) i ^ 2 ≤ ∑ i, y i ^ 2` for every `y`, then the squared read
`p ⬝ᵥ (x - T *ᵥ x)` is at most `∑ j, p j ^ 2` times `∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2`. The
weights may have any signs. -/
theorem read_sq_le_of_contraction (T : Matrix ι ι ℝ) (p x : ι → ℝ)
    (nonneg : ∀ i j, 0 ≤ T i j) (forward : T *ᵥ p ≤ p) (backward : Tᵀ *ᵥ p ≤ p)
    (contraction : ∀ y, ∑ i, (T *ᵥ y) i ^ 2 ≤ ∑ i, y i ^ 2) :
    (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (∑ j, p j ^ 2) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) := by
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun j => max (-p j) 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, u = fun j => max (p j) 0 := ⟨_, rfl⟩
  have pu : p = u - v := by
    ext j
    simp only [hu, hv, Pi.sub_apply]
    rcases le_total 0 (p j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have v0 : 0 ≤ v := fun j => by simp [hv]
  have u0 : 0 ≤ u := fun j => by simp [hu]
  have grow (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (le : M *ᵥ p ≤ p) : v ≤ M *ᵥ v := by
    intro i
    have h := le i
    rw [pu, mulVec_sub] at h
    simp only [Pi.sub_apply] at h
    rcases le_total 0 (p i) with hp | hp
    · have : v i = 0 := by simp [hv, hp]
      rw [this]
      exact mulVec_nonneg hM v0 i
    · have : u i = 0 := by simp [hu, hp]
      have image : (0 : ℝ) ≤ (M *ᵥ u) i := mulVec_nonneg hM u0 i
      linarith
  have fixed : T *ᵥ v = v := by
    have pair : v ⬝ᵥ v ≤ v ⬝ᵥ (T *ᵥ v) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (grow T nonneg forward i) (v0 i)
    have shrink := contraction v
    rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct] at shrink
    have energy : (T *ᵥ v - v) ⬝ᵥ (T *ᵥ v - v) ≤ 0 := by
      have expand : (T *ᵥ v - v) ⬝ᵥ (T *ᵥ v - v) =
          (T *ᵥ v) ⬝ᵥ (T *ᵥ v) - 2 * (v ⬝ᵥ (T *ᵥ v)) + v ⬝ᵥ v := by
        simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (T *ᵥ v) v]
        ring
      linarith
    have zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp
      (le_antisymm energy (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    ext i
    have h := zero i (Finset.mem_univ i)
    simp only [Pi.sub_apply, mul_self_eq_zero, sub_eq_zero] at h
    exact h
  have fixedT : Tᵀ *ᵥ v = v := by
    set w := Tᵀ *ᵥ v with hw
    have link : v ⬝ᵥ (T *ᵥ w) = w ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ← hw]
    have cross : v ⬝ᵥ w = v ⬝ᵥ v := by
      rw [hw, dotProduct_mulVec, vecMul_transpose, fixed]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (T *ᵥ w)
    have shrink := contraction w
    rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct] at shrink cs
    change (v ⬝ᵥ (T *ᵥ w)) ^ 2 ≤ _ at cs
    rw [link] at cs
    have ww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have vv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have small : w ⬝ᵥ w ≤ v ⬝ᵥ v := by
      by_contra! large
      nlinarith [mul_le_mul_of_nonneg_left shrink vv]
    have energy : (w - v) ⬝ᵥ (w - v) ≤ 0 := by
      have expand : (w - v) ⬝ᵥ (w - v) = w ⬝ᵥ w - 2 * (v ⬝ᵥ w) + v ⬝ᵥ v := by
        simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm w v]
        ring
      linarith
    have zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp
      (le_antisymm energy (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    ext i
    have h := zero i (Finset.mem_univ i)
    simp only [Pi.sub_apply, mul_self_eq_zero, sub_eq_zero] at h
    exact h
  have up : u = p + v := by rw [pu]; abel
  have forward' : T *ᵥ u ≤ u := by
    rw [up, mulVec_add, fixed]
    exact add_le_add_left forward v
  have backward' : Tᵀ *ᵥ u ≤ u := by
    rw [up, mulVec_add, fixedT]
    exact add_le_add_left backward v
  have read : p ⬝ᵥ (x - T *ᵥ x) = u ⬝ᵥ (x - T *ᵥ x) := by
    have silent : v ⬝ᵥ (x - T *ᵥ x) = 0 := by
      rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, fixedT, sub_self]
    rw [pu, sub_dotProduct, silent, sub_zero]
  have norm : ∑ j, u j ^ 2 ≤ ∑ j, p j ^ 2 := Finset.sum_le_sum fun j _ => by
    simp only [hu]
    rcases le_total 0 (p j) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (p j)]
  rw [read]
  exact (read_sq_le_of_nonneg T u x nonneg u0 forward' backward' contraction).trans
    (mul_le_mul_of_nonneg_right norm (by linarith [contraction x]))

end Core

section Steps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the first `n` steps, the latest step on the left. -/
def stepProduct (A : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | n + 1 => A n * stepProduct A n

/-- If each of the first `n` steps `A k` has nonnegative entries and satisfies
`A k *ᵥ p k ≤ p (k + 1)` and `(A k)ᵀ *ᵥ p (k + 1) ≤ p k`, then their product `T` has
nonnegative entries, `T *ᵥ p 0 ≤ p n`, and `Tᵀ *ᵥ p n ≤ p 0`. -/
theorem order_of_steps (A : ℕ → Matrix ι ι ℝ) (p : ℕ → ι → ℝ) (n : ℕ)
    (nonneg : ∀ k < n, ∀ i j, 0 ≤ A k i j)
    (forward : ∀ k < n, A k *ᵥ p k ≤ p (k + 1))
    (backward : ∀ k < n, (A k)ᵀ *ᵥ p (k + 1) ≤ p k) :
    (∀ i j, 0 ≤ stepProduct A n i j) ∧ stepProduct A n *ᵥ p 0 ≤ p n ∧
      (stepProduct A n)ᵀ *ᵥ p n ≤ p 0 := by
  induction n with
  | zero =>
    refine ⟨fun i j => ?_, by simp [stepProduct], by simp [stepProduct]⟩
    simp only [stepProduct, one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    obtain ⟨S0, Sf, Sb⟩ := ih (fun k hk => nonneg k (by omega))
      (fun k hk => forward k (by omega)) (fun k hk => backward k (by omega))
    have An := nonneg n (by omega)
    refine ⟨fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (An i k) (S0 k j), ?_, ?_⟩
    · change (A n * stepProduct A n) *ᵥ p 0 ≤ p (n + 1)
      rw [← mulVec_mulVec]
      exact (mulVec_mono An Sf).trans (forward n (by omega))
    · change (A n * stepProduct A n)ᵀ *ᵥ p (n + 1) ≤ p 0
      rw [transpose_mul, ← mulVec_mulVec]
      exact (mulVec_mono (fun i j => S0 j i) (backward n (by omega))).trans Sb

/-- If each of the first `n` steps has nonnegative entries and satisfies the forward and
backward inequalities for `p`, `p n = p 0`, and every `p 0 j` is positive, then the product `T`
of the steps bounds the squared read `p 0 ⬝ᵥ (x - T *ᵥ x)` by `∑ j, p 0 j ^ 2` times
`∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2`. -/
theorem read_sq_le_of_steps (A : ℕ → Matrix ι ι ℝ) (p : ℕ → ι → ℝ) (n : ℕ) (x : ι → ℝ)
    (nonneg : ∀ k < n, ∀ i j, 0 ≤ A k i j)
    (forward : ∀ k < n, A k *ᵥ p k ≤ p (k + 1))
    (backward : ∀ k < n, (A k)ᵀ *ᵥ p (k + 1) ≤ p k)
    (periodic : p n = p 0) (positive : ∀ j, 0 < p 0 j) :
    (p 0 ⬝ᵥ (x - stepProduct A n *ᵥ x)) ^ 2 ≤
      (∑ j, p 0 j ^ 2) * (∑ j, x j ^ 2 - ∑ i, (stepProduct A n *ᵥ x) i ^ 2) := by
  obtain ⟨T0, Tf, Tb⟩ := order_of_steps A p n nonneg forward backward
  rw [periodic] at Tf Tb
  exact read_sq_le_of_order _ (p 0) x T0 positive Tf Tb

end Steps

section Frames

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι]

/-- If a linear map sends `φ j` to `∑ i, M i j • ψ i` for every `j`, it sends the combination
of `φ` with coefficients `c` to the combination of `ψ` with coefficients `M *ᵥ c`. -/
theorem map_combination (L : H →ₗ[ℝ] H) (φ ψ : ι → H) (M : Matrix ι ι ℝ)
    (image : ∀ j, L (φ j) = ∑ i, M i j • ψ i) (c : ι → ℝ) :
    L (∑ j, c j • φ j) = ∑ i, (M *ᵥ c) i • ψ i := by
  simp only [map_sum, map_smul, image, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulVec, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- For an orthonormal family, the squared norm of a combination is the sum of the squared
coefficients. -/
theorem norm_combination_sq {φ : ι → H} (orthonormal : Orthonormal ℝ φ) (c : ι → ℝ) :
    ‖∑ j, c j • φ j‖ ^ 2 = ∑ j, c j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, orthonormal.inner_sum]
  simp [sq]

/-- Let `φ` be orthonormal and let the word send each `φ j` to `∑ i, T i j • φ i`. For every
read `g` and coefficients `c`, the signed read of the combination `x` of `φ` with coefficients
`c` is `∑ j, ⟪g, φ j⟫_ℝ * ((T *ᵥ c) j - c j)`, and twice its loss is
`∑ j, c j ^ 2 - ∑ i, (T *ᵥ c) i ^ 2`. -/
theorem closed_coordinates (w : List (Projection H)) (φ : ι → H) (T : Matrix ι ι ℝ) (g : H)
    (orthonormal : Orthonormal ℝ φ) (returns : ∀ j, wordMap w (φ j) = ∑ i, T i j • φ i)
    (c : ι → ℝ) :
    ⟪g, wordMap w (∑ j, c j • φ j) - ∑ j, c j • φ j⟫_ℝ =
        ∑ j, ⟪g, φ j⟫_ℝ * ((T *ᵥ c) j - c j) ∧
      2 * loss w (∑ j, c j • φ j) = ∑ j, c j ^ 2 - ∑ i, (T *ᵥ c) i ^ 2 := by
  have image := map_combination (wordMap w) φ φ T returns c
  refine ⟨?_, ?_⟩
  · rw [image, inner_sub_right, inner_sum, inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right]
    ring
  · rw [word_loss, image, norm_combination_sq orthonormal, norm_combination_sq orthonormal]

/-- Let `φ` be orthonormal, let the word send each `φ j` to `∑ i, T i j • φ i`, let `T` have
nonnegative entries with `T *ᵥ p ≤ p` and `Tᵀ *ᵥ p ≤ p`, let `⟪g, φ j⟫_ℝ = p j` for every `j`,
and let `x` lie in the span of `φ`. Then the absolute signed read of `g` is at most the norm of
`∑ j, p j • φ j` times the root of twice the loss. -/
theorem closed_read_le_of_return (w : List (Projection H)) (φ : ι → H) (T : Matrix ι ι ℝ)
    (p : ι → ℝ) (g x : H) (orthonormal : Orthonormal ℝ φ)
    (returns : ∀ j, wordMap w (φ j) = ∑ i, T i j • φ i)
    (nonneg : ∀ i j, 0 ≤ T i j) (forward : T *ᵥ p ≤ p) (backward : Tᵀ *ᵥ p ≤ p)
    (read : ∀ j, ⟪g, φ j⟫_ℝ = p j) (start : x ∈ Submodule.span ℝ (Set.range φ)) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ ‖∑ j, p j • φ j‖ * Real.sqrt (2 * loss w x) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp start
  obtain ⟨readEq, energy⟩ := closed_coordinates w φ T g orthonormal returns c
  have image := map_combination (wordMap w) φ φ T returns
  have contraction (d : ι → ℝ) : ∑ i, (T *ᵥ d) i ^ 2 ≤ ∑ i, d i ^ 2 := by
    rw [← norm_combination_sq orthonormal, ← norm_combination_sq orthonormal, ← image]
    exact wordMap_sq_contraction w _
  have core := read_sq_le_of_contraction T p c nonneg forward backward contraction
  have flip : ⟪g, wordMap w (∑ j, c j • φ j) - ∑ j, c j • φ j⟫_ℝ = -(p ⬝ᵥ (c - T *ᵥ c)) := by
    rw [readEq, dotProduct_sub, dotProduct, dotProduct, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [read]
    ring
  have normEq : ‖∑ j, p j • φ j‖ = Real.sqrt (∑ j, p j ^ 2) := by
    rw [← norm_combination_sq orthonormal, Real.sqrt_sq (norm_nonneg _)]
  rw [flip, abs_neg, normEq, energy,
    ← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt core

variable [DecidableEq ι]

/-- If step `k` of the word sends `φ k j` to `∑ i, A k i j • φ (k + 1) i` for every `k` below
the word length and every `j`, then the first `n` steps send `φ 0 j` to
`∑ i, stepProduct A n i j • φ n i`, for `n` up to the word length. -/
theorem wordMap_take_frame (w : List (Projection H)) (φ : ℕ → ι → H) (A : ℕ → Matrix ι ι ℝ)
    (transport : ∀ k (hk : k < w.length) j, w[k] (φ k j) = ∑ i, A k i j • φ (k + 1) i) :
    ∀ n ≤ w.length, ∀ j, wordMap (w.take n) (φ 0 j) = ∑ i, stepProduct A n i j • φ n i
  | 0, _, j => by
    simp [stepProduct, one_apply, ite_smul, Finset.sum_ite_eq']
  | n + 1, hn, j => by
    have hn' : n < w.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hn', Option.toList_some, wordMap_append,
      wordMap_single, wordMap_take_frame w φ A transport n (by omega) j]
    exact map_combination (w[n]).toLinearMap (φ n) (φ (n + 1)) (A n) (transport n hn')
      (fun i => stepProduct A n i j)

/-- Let the frame `φ 0` be orthonormal and `φ w.length = φ 0`. Let step `k` of the word send
`φ k j` to `∑ i, A k i j • φ (k + 1) i`, and let `A k` have nonnegative entries with
`A k *ᵥ p k ≤ p (k + 1)` and `(A k)ᵀ *ᵥ p (k + 1) ≤ p k`, for every `k` below the word length.
Let `p w.length = p 0`, let `⟪g, φ 0 j⟫_ℝ = p 0 j` for every `j`, and let `x` lie in the span of
`φ 0`. Then the absolute signed read of `g` is at most the norm of `∑ j, p 0 j • φ 0 j` times the
root of twice the loss. The weights may have any signs. -/
theorem closed_read_le_of_order (w : List (Projection H)) (φ : ℕ → ι → H)
    (A : ℕ → Matrix ι ι ℝ) (p : ℕ → ι → ℝ) (g x : H)
    (orthonormal : Orthonormal ℝ (φ 0)) (closed : φ w.length = φ 0)
    (transport : ∀ k (hk : k < w.length) j, w[k] (φ k j) = ∑ i, A k i j • φ (k + 1) i)
    (nonneg : ∀ k < w.length, ∀ i j, 0 ≤ A k i j)
    (forward : ∀ k < w.length, A k *ᵥ p k ≤ p (k + 1))
    (backward : ∀ k < w.length, (A k)ᵀ *ᵥ p (k + 1) ≤ p k)
    (periodic : p w.length = p 0) (read : ∀ j, ⟪g, φ 0 j⟫_ℝ = p 0 j)
    (start : x ∈ Submodule.span ℝ (Set.range (φ 0))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ ‖∑ j, p 0 j • φ 0 j‖ * Real.sqrt (2 * loss w x) := by
  obtain ⟨T0, Tf, Tb⟩ := order_of_steps A p w.length nonneg forward backward
  rw [periodic] at Tf Tb
  have returns (j : ι) :
      wordMap w (φ 0 j) = ∑ i, stepProduct A w.length i j • φ 0 i := by
    have h := wordMap_take_frame w φ A transport w.length le_rfl j
    rwa [List.take_length, closed] at h
  exact closed_read_le_of_return w (φ 0) _ (p 0) g x orthonormal returns T0 Tf Tb read start

end Frames

section CrossGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*}

/-- The cross Gram matrix with entries `⟪ψ i, φ j⟫_ℝ`. -/
def crossGram (ψ φ : ι → H) : Matrix ι ι ℝ := Matrix.of fun i j => ⟪ψ i, φ j⟫_ℝ

@[simp] theorem crossGram_apply (ψ φ : ι → H) (i j : ι) : crossGram ψ φ i j = ⟪ψ i, φ j⟫_ℝ :=
  rfl

variable [Fintype ι]

/-- If `ψ` is orthonormal, `P` fixes every `ψ i`, and `P (φ j)` lies in the span of `ψ`, then
`P (φ j) = ∑ i, ⟪ψ i, φ j⟫_ℝ • ψ i`. -/
theorem transport_of_frame (P : Projection H) (ψ φ : ι → H) (orthonormal : Orthonormal ℝ ψ)
    (fixes : ∀ i, P (ψ i) = ψ i) (j : ι)
    (into : P (φ j) ∈ Submodule.span ℝ (Set.range ψ)) :
    P (φ j) = ∑ i, crossGram ψ φ i j • ψ i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp into
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crossGram_apply, ← fixes i, P.symmetric, ← hc, orthonormal.inner_right_fintype]

/-- The projector onto the span of an orthonormal family. -/
noncomputable def frameProjection (ψ : ι → H) (orthonormal : Orthonormal ℝ ψ) : Projection H where
  toLinearMap :=
    { toFun := fun x => ∑ i, ⟪ψ i, x⟫_ℝ • ψ i
      map_add' := fun x y => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [real_inner_smul_right, Finset.smul_sum, smul_smul, RingHom.id_apply] }
  symmetric := fun x y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (ψ i) x]; ring
  idempotent := fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, orthonormal.inner_right_fintype]

theorem frameProjection_apply (ψ : ι → H) (orthonormal : Orthonormal ℝ ψ) (x : H) :
    frameProjection ψ orthonormal x = ∑ i, ⟪ψ i, x⟫_ℝ • ψ i := rfl

/-- The projector onto the span of an orthonormal family fixes every member of the family. -/
theorem frameProjection_self (ψ : ι → H) (orthonormal : Orthonormal ℝ ψ) (i : ι) :
    frameProjection ψ orthonormal (ψ i) = ψ i := by
  classical
  rw [frameProjection_apply, Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, orthonormal.1 i, one_pow, one_smul]
  · intro l _ hl
    rw [orthonormal.2 hl, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The projector onto the span of an orthonormal family maps into that span. -/
theorem frameProjection_mem (ψ : ι → H) (orthonormal : Orthonormal ℝ ψ) (x : H) :
    frameProjection ψ orthonormal x ∈ Submodule.span ℝ (Set.range ψ) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The projector onto the span of an orthonormal family `ψ` sends `φ j` to
`∑ i, ⟪ψ i, φ j⟫_ℝ • ψ i`. -/
theorem frameProjection_transport (ψ φ : ι → H) (orthonormal : Orthonormal ℝ ψ) (j : ι) :
    frameProjection ψ orthonormal (φ j) = ∑ i, crossGram ψ φ i j • ψ i := rfl

variable [DecidableEq ι]

/-- Let the frames `φ k`, for `k` up to the word length, be orthonormal, and `φ w.length = φ 0`.
For every `k` below the word length let step `k` of the word fix every `φ (k + 1) i` and send
every `φ k j` into the span of `φ (k + 1)`, and let the cross Gram matrix
`A k = crossGram (φ (k + 1)) (φ k)` have nonnegative entries with `A k *ᵥ p k ≤ p (k + 1)` and
`(A k)ᵀ *ᵥ p (k + 1) ≤ p k`. Let `p w.length = p 0`, let `⟪g, φ 0 j⟫_ℝ = p 0 j` for every `j`,
and let `x` lie in the span of `φ 0`. Then the absolute signed read of `g` is at most the norm
of `∑ j, p 0 j • φ 0 j` times the root of twice the loss. -/
theorem closed_read_le_of_frames (w : List (Projection H)) (φ : ℕ → ι → H) (p : ℕ → ι → ℝ)
    (g x : H) (orthonormal : ∀ k ≤ w.length, Orthonormal ℝ (φ k)) (closed : φ w.length = φ 0)
    (fixes : ∀ k (hk : k < w.length) i, w[k] (φ (k + 1) i) = φ (k + 1) i)
    (into : ∀ k (hk : k < w.length) j,
      w[k] (φ k j) ∈ Submodule.span ℝ (Set.range (φ (k + 1))))
    (nonneg : ∀ k < w.length, ∀ i j, 0 ≤ crossGram (φ (k + 1)) (φ k) i j)
    (forward : ∀ k < w.length, crossGram (φ (k + 1)) (φ k) *ᵥ p k ≤ p (k + 1))
    (backward : ∀ k < w.length, (crossGram (φ (k + 1)) (φ k))ᵀ *ᵥ p (k + 1) ≤ p k)
    (periodic : p w.length = p 0) (read : ∀ j, ⟪g, φ 0 j⟫_ℝ = p 0 j)
    (start : x ∈ Submodule.span ℝ (Set.range (φ 0))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ ‖∑ j, p 0 j • φ 0 j‖ * Real.sqrt (2 * loss w x) :=
  closed_read_le_of_order w φ (fun k => crossGram (φ (k + 1)) (φ k)) p g x
    (orthonormal 0 (Nat.zero_le _)) closed
    (fun k hk j => transport_of_frame w[k] (φ (k + 1)) (φ k) (orthonormal (k + 1) hk)
      (fixes k hk) j (into k hk j))
    nonneg forward backward periodic read start

end CrossGram

section Commuting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `Q` commutes with every target, it commutes with the word. -/
theorem wordMap_commute (Q : Projection H) (w : List (Projection H))
    (commute : ∀ p ∈ w, ∀ y, Q (p y) = p (Q y)) (x : H) :
    Q (wordMap w x) = wordMap w (Q x) := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    rw [wordMap_cons, wordMap_cons, ih (fun q hq => commute q (List.mem_cons_of_mem _ hq)),
      commute p List.mem_cons_self]

/-- If the projector `Q` commutes with every target, the loss of `Q x` is at most the loss of
`x`. -/
theorem loss_le_of_commuting (Q : Projection H) (w : List (Projection H))
    (commute : ∀ p ∈ w, ∀ y, Q (p y) = p (Q y)) (x : H) : loss w (Q x) ≤ loss w x := by
  have outer : wordMap w (x - Q x) = wordMap w x - Q (wordMap w x) := by
    rw [map_sub, wordMap_commute Q w commute]
  have split := Q.pythagoras x
  have image := Q.pythagoras (wordMap w x)
  have rest := wordMap_sq_contraction w (x - Q x)
  rw [outer] at rest
  have whole := word_loss w x
  have part := word_loss w (Q x)
  rw [← wordMap_commute Q w commute] at part
  nlinarith

/-- If the projector `Q` commutes with every target, `Q g = g`, `0 ≤ K`, and the absolute signed
read of `g` from `Q x` is at most `K` times the root of twice the loss of `Q x`, then the
absolute signed read of `g` from `x` is at most `K` times the root of twice the loss of `x`. -/
theorem read_le_of_commuting (Q : Projection H) (w : List (Projection H)) (g x : H) (K : ℝ)
    (nonneg : 0 ≤ K) (commute : ∀ p ∈ w, ∀ y, Q (p y) = p (Q y)) (fixed : Q g = g)
    (bound : |⟪g, wordMap w (Q x) - Q x⟫_ℝ| ≤ K * Real.sqrt (2 * loss w (Q x))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ K * Real.sqrt (2 * loss w x) := by
  have seen : ⟪g, wordMap w x - x⟫_ℝ = ⟪g, wordMap w (Q x) - Q x⟫_ℝ := by
    rw [← fixed, Q.symmetric, map_sub, wordMap_commute Q w commute, fixed]
  rw [seen]
  refine bound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) nonneg)
  linarith [loss_le_of_commuting Q w commute x]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The hypotheses of `closed_read_le_of_order` with `Q x` in place of `x`, together with a
projector `Q` that commutes with every target and fixes `g`, give the same bound for `x`. -/
theorem closed_read_le_of_order_commuting (w : List (Projection H)) (φ : ℕ → ι → H)
    (A : ℕ → Matrix ι ι ℝ) (p : ℕ → ι → ℝ) (Q : Projection H) (g x : H)
    (orthonormal : Orthonormal ℝ (φ 0)) (closed : φ w.length = φ 0)
    (transport : ∀ k (hk : k < w.length) j, w[k] (φ k j) = ∑ i, A k i j • φ (k + 1) i)
    (nonneg : ∀ k < w.length, ∀ i j, 0 ≤ A k i j)
    (forward : ∀ k < w.length, A k *ᵥ p k ≤ p (k + 1))
    (backward : ∀ k < w.length, (A k)ᵀ *ᵥ p (k + 1) ≤ p k)
    (periodic : p w.length = p 0) (read : ∀ j, ⟪g, φ 0 j⟫_ℝ = p 0 j)
    (commute : ∀ q ∈ w, ∀ y, Q (q y) = q (Q y)) (fixed : Q g = g)
    (start : Q x ∈ Submodule.span ℝ (Set.range (φ 0))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ ‖∑ j, p 0 j • φ 0 j‖ * Real.sqrt (2 * loss w x) :=
  read_le_of_commuting Q w g x _ (norm_nonneg _) commute fixed
    (closed_read_le_of_order w φ A p g (Q x) orthonormal closed transport nonneg forward backward
      periodic read start)

end Commuting

end Max.RemeshingProjectionOrder

/-- info: 'Max.RemeshingProjectionOrder.read_sq_le_of_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrder.read_sq_le_of_order

/-- info: 'Max.RemeshingProjectionOrder.read_sq_le_of_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrder.read_sq_le_of_contraction

/-- info: 'Max.RemeshingProjectionOrder.order_of_steps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrder.order_of_steps

/-- info: 'Max.RemeshingProjectionOrder.closed_read_le_of_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrder.closed_read_le_of_order

/-- info: 'Max.RemeshingProjectionOrder.closed_read_le_of_frames' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrder.closed_read_le_of_frames

/-- info: 'Max.RemeshingProjectionOrder.closed_read_le_of_order_commuting' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionOrder.closed_read_le_of_order_commuting
