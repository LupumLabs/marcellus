import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Energy of two balanced sequences of moment densities

The spherical inputs are explicit. The operator preserves the layers,
its matrix coefficients come from the square of the projection kernel,
and the mixed pairing is nonnegative. On layer ℓ the retained rows are
indexed by a basis of degree at most m - ℓ. Their total comes from
Parseval and constancy of the diagonal of that smaller projection.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rows can use a different adapted orthonormal basis on each layer.
The mixed pairing is separate from positivity on each diagonal block. -/
structure KernelLayers (m : ℕ) (r α : ℝ) (μ ν : ℕ → E) (B : E →ₗ[ℝ] E) : Prop where
  radius : 0 ≤ r
  balance : ∀ ℓ ∈ Icc 1 (2*m), μ ℓ = -(r ^ ℓ) • ν ℓ
  constant : inner ℝ (μ 0) (B (ν 0)) = α * (1 - α)
  mixed : 0 ≤ inner ℝ (∑ i ∈ Icc 0 (2*m), μ i) (B (∑ i ∈ Icc 0 (2*m), ν i))
  orthogonal : ∀ i ≤ 2*m, ∀ j ≤ 2*m, i ≠ j → inner ℝ (μ i) (B (ν j)) = 0
  rows : ∀ ℓ ∈ Icc 1 (2*m), ∃ c : ℕ → ℕ → ℝ,
    ((m : ℝ) + 1)^2 * inner ℝ (ν ℓ) (B (ν ℓ)) =
      ∑ i ∈ range ((m+1)^2), ∑ j ∈ range ((m+1)^2), c i j ^ 2 ∧
    (ℓ ≤ m → (↑(m-ℓ) + (1 : ℝ))^2 * ‖ν ℓ‖^2 =
      ∑ i ∈ range ((m-ℓ+1)^2), ∑ j ∈ range ((m+1)^2), c i j ^ 2)

variable {m ℓ b L : ℕ} {r α : ℝ} {μ ν : ℕ → E} {B : E →ₗ[ℝ] E}

private theorem diagonal_sum {s : Finset ℕ} {u v : ℕ → E}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (u i) (v j) = 0) :
    inner ℝ (∑ i ∈ s, u i) (∑ j ∈ s, v j) = ∑ i ∈ s, inner ℝ (u i) (v i) := by
  rw [sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum]
  exact sum_eq_single_of_mem i hi fun j hj ne => h i hi j hj ne.symm

/-- Only the constant mode can offset the negative contribution from
the balanced positive degrees. No division by either mass is needed. -/
theorem KernelLayers.mass_bound (h : KernelLayers m r α μ ν B) :
    ∑ ℓ ∈ Icc 1 (2*m), r^ℓ * inner ℝ (ν ℓ) (B (ν ℓ)) ≤ α * (1 - α) := by
  have cross := h.mixed
  rw [map_sum, diagonal_sum (u := μ) (v := fun i => B (ν i))
    (fun i hi j hj => h.orthogonal i (mem_Icc.mp hi).2 j (mem_Icc.mp hj).2)] at cross
  have split : Icc 0 (2*m) = insert 0 (Icc 1 (2*m)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [split, sum_insert (by simp), h.constant] at cross
  have eq : ∑ ℓ ∈ Icc 1 (2*m), inner ℝ (μ ℓ) (B (ν ℓ)) =
      -∑ ℓ ∈ Icc 1 (2*m), r^ℓ * inner ℝ (ν ℓ) (B (ν ℓ)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by rw [h.balance i hi, real_inner_smul_left, neg_mul]
  rw [eq, ← sub_eq_add_neg] at cross
  exact sub_nonneg.mp cross

theorem KernelLayers.layer_nonneg (h : KernelLayers m r α μ ν B) (hl : ℓ ∈ Icc 1 (2*m)) :
    0 ≤ inner ℝ (ν ℓ) (B (ν ℓ)) := by
  obtain ⟨c, eq, _⟩ := h.rows ℓ hl
  apply nonneg_of_mul_nonneg_right _ (show 0 < ((m : ℝ) + 1)^2 by positivity)
  rw [eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Discard all rows after the smaller projection. -/
theorem KernelLayers.retained (h : KernelLayers m r α μ ν B) (hl : ℓ ∈ Icc 1 m) :
    (↑(m-ℓ) + (1 : ℝ))^2 * ‖ν ℓ‖^2 ≤
      ((m : ℝ) + 1)^2 * inner ℝ (ν ℓ) (B (ν ℓ)) := by
  obtain ⟨c, eq, low⟩ := h.rows ℓ (Icc_subset_Icc_right (by omega) hl)
  rw [eq, low (mem_Icc.mp hl).2]
  exact sum_le_sum_of_subset_of_nonneg
    (range_mono (pow_le_pow_left₀ (Nat.zero_le _) (by omega) 2))
    fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- A fixed fraction of the rows up to degree b suffices. -/
theorem KernelLayers.band (h : KernelLayers m r α μ ν B) (hb : b ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (width : c * (m + 1 : ℝ) ≤ ↑(m-b) + (1 : ℝ)) :
    c^2 * (∑ ℓ ∈ Icc 1 b, r^ℓ * ‖ν ℓ‖^2) ≤ α * (1 - α) := by
  have sub : Icc 1 b ⊆ Icc 1 (2*m) := Icc_subset_Icc_right (by omega)
  apply le_trans _ (le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg (pow_nonneg h.radius _) (h.layer_nonneg hi))) h.mass_bound)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.radius _)
  apply (mul_le_mul_iff_right₀ (show 0 < ((m : ℝ) + 1)^2 by positivity)).mp
  have hi' := (mem_Icc.mp hi).2
  have le : c * (m + 1 : ℝ) ≤ ↑(m-i) + (1 : ℝ) :=
    width.trans (by gcongr)
  rw [← mul_assoc, mul_comm _ (c^2), ← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le 2)
    (sq_nonneg _)).trans (h.retained (Icc_subset_Icc_right hb hi))

/-- Bound (2) is uniform even as one of the masses tends to zero. -/
theorem uniform_energy (h : KernelLayers m r α μ ν B) :
    ∑ ℓ ∈ Icc 1 (2*m/3), r^ℓ * ‖ν ℓ‖^2 ≤ 9 := by
  have hb : 2*m/3 ≤ m := by omega
  have hw : (1/3 : ℝ) * (m + 1 : ℝ) ≤ ↑(m-2*m/3) + (1 : ℝ) := by
    rw [Nat.cast_sub hb]
    have hn : (3 : ℝ) * ↑(2*m/3) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show 3*(2*m/3) ≤ 2*m by omega)
    linarith
  linarith only [h.band hb (by norm_num) hw, sq_nonneg (α - 1/2)]

/-- The smaller band used in the reflection argument for square-positive residuals. -/
theorem small_band_energy (h : KernelLayers m r α μ ν B) (hb : 3*b ≤ m) :
    ∑ ℓ ∈ Icc 1 b, r^ℓ * ‖ν ℓ‖^2 ≤ 9/16 := by
  have le : b ≤ m := by omega
  have hw : (2/3 : ℝ) * (m + 1 : ℝ) ≤ ↑(m-b) + (1 : ℝ) := by
    rw [Nat.cast_sub le]
    have hn : (3 : ℝ) * b ≤ m := by exact_mod_cast hb
    linarith
  linarith only [h.band le (by norm_num) hw, sq_nonneg (α - 1/2)]

/-- Orthogonality turns the norm of an outer band into a sum of
squares. One power of the radius gives the inner energy, the other
gives decay at the starting degree of the band. -/
theorem KernelLayers.outer_band (h : KernelLayers m r α μ ν B) (hr : r ≤ 1)
    (hb : b ≤ 2*m) (orth : ∀ i ∈ Icc (L+1) b, ∀ j ∈ Icc (L+1) b,
      i ≠ j → inner ℝ (μ i) (μ j) = 0) :
    ‖∑ i ∈ Icc (L+1) b, μ i‖^2 ≤ r^L * ∑ i ∈ Icc 1 b, r^i * ‖ν i‖^2 := by
  have sub : Icc (L+1) b ⊆ Icc 1 b := Icc_subset_Icc (by omega) le_rfl
  rw [← real_inner_self_eq_norm_sq, diagonal_sum orth]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => mul_nonneg (pow_nonneg h.radius i) (sq_nonneg _))) (pow_nonneg h.radius L))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := (mem_Icc.mp hi).1
  rw [real_inner_self_eq_norm_sq, h.balance i (Icc_subset_Icc_right hb (sub hi)),
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg h.radius _), mul_pow,
    sq (r^i), mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.radius hr (by omega))
    (mul_nonneg (pow_nonneg h.radius i) (sq_nonneg _))

theorem tail_decay (h : KernelLayers m r α μ ν B) (hr : r ≤ 1) (hb : b ≤ 2*m/3)
    (orth : ∀ i ∈ Icc (L+1) b, ∀ j ∈ Icc (L+1) b, i ≠ j → inner ℝ (μ i) (μ j) = 0) :
    ‖∑ i ∈ Icc (L+1) b, μ i‖ ≤ 3 * √(r^L) := by
  have hp := pow_nonneg h.radius L
  have en := (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hb)
    (fun i _ _ => mul_nonneg (pow_nonneg h.radius i) (sq_nonneg _))).trans (uniform_energy h)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hp, mul_comm]
  exact (h.outer_band hr (by omega) orth).trans
    (mul_le_mul_of_nonneg_left (en.trans_eq (by norm_num)) hp)

/-- With atomic inner data the mixed sign follows from positivity of the
outer form on the squares of the individual kernel sections. -/
theorem mixed_of_squares {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (psd : ∀ p, 0 ≤ A p p)
    {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → V} {u : ι → E}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (atoms : ∑ ℓ ∈ Icc 0 (2*m), ν ℓ = ∑ i ∈ s, w i • u i)
    (sections : ∀ i ∈ s, ((m : ℝ) + 1)^2 *
      inner ℝ (∑ ℓ ∈ Icc 0 (2*m), μ ℓ) (B (u i)) = A (p i) (p i)) :
    0 ≤ inner ℝ (∑ ℓ ∈ Icc 0 (2*m), μ ℓ) (B (∑ ℓ ∈ Icc 0 (2*m), ν ℓ)) := by
  rw [atoms, map_sum, inner_sum]
  refine sum_nonneg fun i hi => ?_
  rw [map_smul, real_inner_smul_right]
  refine mul_nonneg (hw i hi) (nonneg_of_mul_nonneg_right ?_
    (show 0 < ((m : ℝ) + 1)^2 by positivity))
  rw [sections i hi]
  exact psd _

/-- Norm of the low part including the constant layer. -/
theorem low_norm (h : KernelLayers m r α μ ν B) (hr : r ≤ 1) (hL : L ≤ 2*m/3)
    (h0 : ‖μ 0‖ ≤ 1)
    (orth : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L, i ≠ j → inner ℝ (μ i) (μ j) = 0) :
    ‖∑ i ∈ Icc 0 L, μ i‖ ≤ √10 := by
  have sub : Icc 1 L ⊆ Icc 0 L := Icc_subset_Icc (by decide) le_rfl
  have pair := fun i hi j hj => orth i (sub hi) j (sub hj)
  have bound := h.outer_band (L := 0) hr (b := L) (by omega) pair
  have en := (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hL)
    (fun i _ _ => mul_nonneg (pow_nonneg h.radius i) (sq_nonneg _))).trans (uniform_energy h)
  rw [pow_zero, one_mul, ← real_inner_self_eq_norm_sq, diagonal_sum pair] at bound
  have split : Icc 0 L = insert 0 (Icc 1 L) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq, diagonal_sum orth, split,
    sum_insert (by simp), real_inner_self_eq_norm_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h0 2, bound.trans en]

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
