import Max.Arithmetic.DyadicJetPairFull
import Max.Arithmetic.DyadicJetPairShift
import Max.Arithmetic.DyadicPencilIndex
import Max.Arithmetic.DyadicReflection
import Mathlib.Algebra.BigOperators.Intervals

/-!. Restricting x to multiples of 2^d costs at least the row
scaling. The proof uses ordinary integer columns throughout. -/

namespace Max.Arithmetic.DyadicBlock

open DyadicExchange DyadicJetPair Finset
open Matrix hiding col

set_option autoImplicit false

noncomputable section

variable {g U : ℤ} {n k : ℕ}

/-- Use only with a finite-index proof, supplied by the grid for g ≠ 0 and U > 1. -/
def blockDepth (n : ℕ) (g U : ℤ) : ℕ :=
  padicValNat 2 (Nat.card ((Index n → ℤ) ⧸ A n g U))

private lemma index_depth (n : ℕ) (hg : g ≠ 0) (hu : 1 < U) :
    depth (Nat.card ((Index n → ℤ) ⧸ A n g U) : ℤ) = blockDepth n g U := by
  simp [depth, blockDepth, A_full n hg hu]

theorem bound_iff (hg : g ≠ 0) (hu : 1 < U) :
    Bound n (unit g U) k ↔ k ≤ blockDepth n g U := by
  have hm := DyadicPencil.minors_iff (fun p : ℕ × ℕ => col n g U p.1 p.2) ((2 : ℤ)^k)
  rw [← ENat.coe_le_coe, ← index_depth n hg hu, depth_eq, ← pow_dvd_iff_le_emultiplicity]
  refine Iff.trans ?_ hm
  constructor
  · intro h p
    rw [← det_transpose]
    exact h (fun j => (p j).1) (fun j => (p j).2)
  · intro h x z
    rw [← det_transpose]
    exact h (fun j => (x j, z j))

/-- The restriction is on the abscissa only. -/
def restricted (n d : ℕ) (g U : ℤ) :=
  Submodule.span ℤ (Set.range fun p : ℕ × ℕ => col n g U (2 ^ d * p.1) p.2)

lemma degree_sum (n d : ℕ) :
    ∑ i : Index n, d * i.1.val = d * (3 * n.choose 2) := by
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

/-- Exact index before dropping the odd factors. -/
theorem restricted_index (n d : ℕ) (g U : ℤ) :
    Nat.card ((Index n → ℤ) ⧸ restricted n d g U) =
      Nat.card ((Index n → ℤ) ⧸ A n (g ^ (2 ^ d : ℕ)) U) * 2 ^ (d * (3 * n.choose 2)) := by
  let D := diagonal (fun i : Index n => (2 : ℤ) ^ (d * i.1.val))
  have he : restricted n d g U = (A n (g ^ (2 ^ d : ℕ)) U).map D.toLin' := by
    rw [A, Submodule.map_span, ← Set.range_comp, restricted]
    congr 2
    funext p i
    simp only [Function.comp_apply, toLin'_apply, D, mulVec_diagonal, col, unit, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_mul, mul_assoc]
  rw [he]
  change (Submodule.map _ _).toAddSubgroup.index = _
  rw [DyadicReflection.index_map, LinearMap.det_toLin', det_diagonal,
    prod_pow_eq_pow_sum, degree_sum, Int.natAbs_pow]
  rfl

theorem restricted_depth (n d : ℕ) (hg : g ≠ 0) (hu : 1 < U) :
    depth (Nat.card ((Index n → ℤ) ⧸ restricted n d g U) : ℤ) =
      ((blockDepth n (g ^ (2 ^ d : ℕ)) U + d * (3 * n.choose 2) : ℕ) : ℕ∞) := by
  rw [restricted_index, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, depth_mul,
    index_depth n (pow_ne_zero _ hg) hu, ENat.coe_add]
  exact congrArg (_ + ·) ((depth_iff _ _).mpr ⟨1, odd_one, (mul_one _).symm⟩)

private def leftAxis (n : ℕ) : (Index n → ℤ) →ₗ[ℤ] (PairIndex n → ℤ) where
  toFun v i := (0 : ℤ) ^ i.2.1.val * v (i.1, i.2.2)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

private def rightAxis (n : ℕ) : (Index n → ℤ) →ₗ[ℤ] (PairIndex n → ℤ) where
  toFun v i := (0 : ℤ) ^ i.1.val * v i.2
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

private lemma cost (n : ℕ) : 3 * n ^ 2 = n * 3 + 2 * (3 * n.choose 2) := by
  rw [Nat.choose_two_right, ← sum_range_id, ← mul_assoc, mul_comm 2,
    mul_assoc, mul_comm 2, sum_range_id_mul_two]
  cases n <;> simp
  ring

/-- Squaring the slope cannot decrease the depth of any complete block. -/
theorem adjacent (n : ℕ) (hg : Odd g) (hu : 1 < U) :
    blockDepth n g U ≤ blockDepth n (g ^ 2) U := by
  have hne : g ≠ 0 := by obtain ⟨a, ha⟩ := hg; omega
  have h := DyadicReflection.bound (A n g U) (restricted n 1 g U) (H n g U)
    (col n g U) (pair n g U) (t n g) (F n g) (leftAxis n) (rightAxis n)
    rfl (by simp [restricted]) rfl (H_full n hne hu) (t_col n g U) (F_pair n g U)
    (by intro x z; ext; simp [leftAxis, col, pair, mul_left_comm, mul_assoc])
    (by intro x z; ext; simp [rightAxis, col, pair, mul_assoc])
    (odd_t_det n hg)
  rw [depth_F_det n hg, cost, index_depth n hne hu, restricted_depth n 1 hne hu,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_one, one_mul] at h
  norm_cast at h
  omega

theorem iterate (n d : ℕ) (hg : Odd g) (hu : 1 < U) :
    blockDepth n g U ≤ blockDepth n (g ^ (2 ^ d : ℕ)) U := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_mul]
    exact ih.trans (adjacent n hg.pow hu)

end
end Max.Arithmetic.DyadicBlock
