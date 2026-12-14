import Max.Arithmetic.DyadicBlockCertificate
import Mathlib.LinearAlgebra.Matrix.Block

/-!. At depth thirteen the order-four block for slope 81 still
dominates the one for slope 9, but misses the affine separator by two bits. -/

namespace Max.Arithmetic.DyadicThirteen

open DyadicBlock DyadicEvaluation DyadicExchange DyadicFrontier InterpolationJetRank

set_option autoImplicit false

private inductive Case where
  | nine
  | eightyOne

private def slope : Case → ℤ
  | .nine => 9
  | .eightyOne => 81

/-- The same permutation makes both row transformations lower unitriangular. -/
private def order : Fin 12 → Index 4 :=
  ![(0,0),(1,0),(2,0),(3,0),(3,1),(3,2),(2,1),(0,1),(1,1),(2,2),(1,2),(0,2)]

private lemma complete : Function.Bijective order := by constructor <;> decide +kernel

private def scales : Case → Fin 12 → ℕ
  | .nine => ![0,0,1,1,6,9,13,13,13,15,18,21]
  | .eightyOne => ![0,0,1,1,7,11,13,13,14,18,24,24]

/-- Integral elimination on the 12 by 3 evaluation box. Each row is
recorded modulo one bit beyond its scale to retain the witness parity. -/
private def H (c : Case) : Square 12 :=
  let tail : Fin 8 → Fin 12 → ℤ := match c with
    | .nine =>
      ![![0, 16, -8, -17, 1, 0, 0, 0, 0, 0, 0, 0],
        ![0, -512, -128, 145, 46, 1, 0, 0, 0, 0, 0, 0],
        ![0, -4096, 3071, -6206, -6432, 2422, 1, 0, 0, 0, 0, 0],
        ![-1, -4584, -6848, -5344, 1024, 224, 2464, 1, 0, 0, 0, 0],
        ![0, -1, 2792, -3656, -7824, 2104, -7376, 0, 1, 0, 0, 0],
        ![0, 6146, 79, -22952, 28992, 15064, 25472, 0, -6146, 1, 0, 0],
        ![0, 83713, 197272, 189008, -66784, -143152, -237024, 0, 178430, -68792, 1, 0],
        ![8193, 1388264, -1928832, -1321024, -1910784, 912448, 937152, -8194,
          498944, 367616, -2083816, 1]]
    | .eightyOne =>
      ![![0, 32, -16, -97, 1, 0, 0, 0, 0, 0, 0, 0],
        ![0, -2048, -512, 33, -1314, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, -1, 6260, -3232, -4004, 1, 0, 0, 0, 0, 0],
        ![-1, 7216, -3031, -7572, 1440, -7100, 1879, 1, 0, 0, 0, 0],
        ![0, -1, -3751, -4404, 9056, -10844, 10967, 0, 1, 0, 0, 0],
        ![0, -82592, 102897, -84376, 194432, -178920, -70642, 0, 213664, 1, 0, 0],
        ![0, 3448833, 1494096, 5338688, 4031616, 14847552, 9068288, 0, 4939774, 10540208, 1, 0],
        ![8193, -7436848, 7436544, -553472, 884736, -8605184, -3521792, -8194,
          3404800, -2863872, 12027440, 1]]
  Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    tail 0, tail 1, tail 2, tail 3, tail 4, tail 5, tail 6, tail 7]

private lemma odd_H (c : Case) : Odd (H c).det := by
  have hl : ∀ i j, i < j → H c i j = 0 := by cases c <;> decide +kernel
  have hd : ∀ i, H c i i = 1 := by cases c <;> decide +kernel
  rw [Matrix.det_of_lowerTriangular _ (fun i j h => hl i j h)]
  simp [hd]

private lemma box (c : Case) : ∀ i (x : Fin 12) (z : Fin 3),
    (2 : ℤ)^scales c i ∣ ∑ r, H c i r * entry (slope c) 8193 x 0 z (asRow (order r)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  cases c <;> decide +kernel

private def points : Case → Fin 12 → ℕ × ℕ
  | .nine => ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(0,1),(1,1),(2,1),(7,0),(3,1)]
  | .eightyOne => ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(1,1),(0,1),(2,1),(7,0),(6,0),(3,1)]

private def minor (c : Case) : Square 12 :=
  sampleAt (slope c) 8193 order (fun i => (points c i).1) (fun i => (points c i).2)

private def bits (c : Case) : Square 12 :=
  Matrix.of fun i j => ((H c * minor c) i j / 2^scales c i) % 2

private lemma odd_bits (c : Case) : Odd (bits c).det := by
  have hl : ∀ i j, j < i → bits c i j = 0 := by
    simp only [bits, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    cases c <;> decide +kernel
  have hd : ∀ i, bits c i i = 1 := by
    simp only [bits, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    cases c <;> decide +kernel
  rw [Matrix.det_of_upperTriangular (fun i j h => hl i j h)]
  simp [hd]

private lemma witness (c : Case) :
    depth (minor c).det = ((∑ i, scales c i : ℕ) : ℕ∞) := by
  apply depth_of_normalized_minor _ _ _ _ (odd_H c) (odd_bits c)
  simp only [bits, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  cases c <;> decide +kernel

private lemma sharp (c : Case) (k : ℕ) :
    Bound 4 (unit (slope c) 8193) k ↔ k ≤ ∑ i, scales c i :=
  sharp_iff complete (witness c) (box_bound _ _ order _ _ (odd_H c) (box c))

variable {U : ℤ}

/-- The powers of any perturbation of depth thirteen give the same residue
classes as the powers of 8193 at every requested determinant precision. -/
private lemma transfer (c : Case) (hu : depth (U - 1) = 13) (k : ℕ) :
    Bound 4 (unit (slope c) U) k ↔ k ≤ ∑ i, scales c i := by
  rw [← sharp]
  have hv : depth (8193 - 1) = ((13 : ℕ) : ℕ∞) :=
    (depth_iff _ _).mpr ⟨1, odd_one, by decide⟩
  have hg : Odd (slope c) := by cases c <;> decide
  apply DyadicBlock.congr
  intro x q
  unfold unit
  rw [DyadicLinearCoset.powers (by decide : 2 ≤ 13) hu hg.pow,
    DyadicLinearCoset.powers (by decide : 2 ≤ 13) hv hg.pow]

theorem nine_iff (hu : depth (U - 1) = 13) (k : ℕ) :
    Bound 4 (unit 9 U) k ↔ k ≤ 110 := by
  simpa [slope, scales, Fin.sum_univ_succ] using transfer .nine hu k

theorem eighty_one_iff (hu : depth (U - 1) = 13) (k : ℕ) :
    Bound 4 (unit 81 U) k ↔ k ≤ 126 := by
  simpa [slope, scales, Fin.sum_univ_succ] using transfer .eightyOne hu k

/-- The affine separator used at depth twelve would demand 128 bits here. -/
theorem separator_fails (hu : depth (U - 1) = 13) :
    constantDepth 4 13 - gain 4 10 = 128 ∧ ¬ Bound 4 (unit 81 U) 128 := by
  rw [eighty_one_iff hu]
  decide +kernel

#print axioms nine_iff
#print axioms eighty_one_iff
#print axioms separator_fails

end Max.Arithmetic.DyadicThirteen
