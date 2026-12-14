import Max.Generated.MaxArithClosureSource
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A packed row times a packed column over the binary field. -/

namespace Max.Arithmetic.BinaryDot

open Aeneas Aeneas.Std Result MaxArithClosureSource Finset

set_option autoImplicit false

def bit (x : U128) (i : ℕ) : ZMod 2 := (x.val.testBit i).toNat

private def fold : ℕ → U128 → U128
  | 0, x => x
  | k + 1, x => fold k (x ^^^ ⟨x.bv.ushiftRight (2 ^ k)⟩)

private lemma step (x : U128) (i k : ℕ) :
    bit (x ^^^ ⟨x.bv.ushiftRight k⟩) i = bit x i + bit x (k + i) := by
  unfold bit
  rw [UScalar.val_xor, Nat.testBit_xor]
  change ((x.val.testBit i ^^ (x.val >>> k).testBit i).toNat : ZMod 2) = _
  rw [Nat.testBit_shiftRight]
  cases x.val.testBit i <;> cases x.val.testBit (k + i) <;> decide

private lemma fold_sum (k : ℕ) (x : U128) :
    bit (fold k x) 0 = ∑ i ∈ range (2 ^ k), bit x i := by
  induction k generalizing x with
  | zero => simp [fold]
  | succ k ih => simp only [fold, ih, step, sum_add_distrib, pow_succ, mul_two, sum_range_add]

private lemma low (x : U128) :
    (((x &&& 1#u128 != 0#u128).toNat : ℕ) : ZMod 2) = bit x 0 := by
  have h : (x &&& 1#u128 != 0#u128) = x.val.testBit 0 := by
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_zero, bne_iff_ne, decide_eq_true_eq, ne_eq,
      UScalar.eq_equiv, UScalar.val_and]
    change ¬ (x.val &&& 1) = 0 ↔ x.val % 2 = 1
    rw [Nat.and_one_is_mod]
    omega
  rw [h]
  rfl

/-- All seven shifts are in range. A zero output is a successful product. -/
theorem spec (x y : U128) :
    ∃ b, dyadic.binary_dot x y = ok b ∧
      (b.toNat : ZMod 2) = ∑ i ∈ range 128, bit x i * bit y i := by
  refine ⟨fold 7 (x &&& y) &&& 1#u128 != 0#u128, rfl, ?_⟩
  rw [low, fold_sum]
  apply sum_congr rfl
  intro i _
  unfold bit
  rw [UScalar.val_and, Nat.testBit_and]
  cases x.val.testBit i <;> cases y.val.testBit i <;> decide

#print axioms spec

variable {n : ℕ}

/-- A row is encoded by the residues of its entries. Padding is zero. -/
def Packs (w : U128) (v : Fin n → ℤ) : Prop :=
  n ≤ 128 ∧ (∀ i, bit w i.val = (v i : ZMod 2)) ∧
    ∀ i, n ≤ i → i < 128 → bit w i = 0

/-- The inverse columns are untrusted. Only the multiplication table is checked. -/
def InverseCheck (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ row col : Fin n → U128, (∀ i, Packs (row i) (A i)) ∧
    ∀ i j, dyadic.binary_dot (row i) (col j) = ok (decide (i = j))

private lemma dot_eq {a : Fin n → ℤ} {x : U128} (h : Packs x a) (y : U128) :
    (∑ i ∈ range 128, bit x i * bit y i) =
      ∑ i : Fin n, (a i : ZMod 2) * bit y i.val := by
  rw [← sum_subset (range_mono h.1) (fun i hi hj => by
    rw [h.2.2 i (not_lt.mp (mt mem_range.mpr hj)) (mem_range.mp hi), zero_mul])]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [h.2.1]

theorem InverseCheck.odd {A : Matrix (Fin n) (Fin n) ℤ} (h : InverseCheck A) :
    Odd A.det := by
  obtain ⟨row, col, hrow, check⟩ := h
  let φ := Int.castRingHom (ZMod 2)
  let B := Matrix.of fun i j : Fin n => bit (col j) i.val
  have inv : φ.mapMatrix A * B = 1 := by
    ext i j
    obtain ⟨b, hb, eq⟩ := spec (row i) (col j)
    rw [check] at hb
    cases hb
    rw [dot_eq (hrow i)] at eq
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ t, (A i t : ZMod 2) * bit (col j) t.val) = _
    rw [← eq]
    by_cases e : i = j <;> simp [e]
  have hd := congrArg Matrix.det inv
  rw [Matrix.det_mul, ← RingHom.map_det, Matrix.det_one] at hd
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  intro he
  have hz : φ A.det = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A.det 2).mpr he
  simp [hz] at hd

#print axioms InverseCheck.odd

end Max.Arithmetic.BinaryDot
