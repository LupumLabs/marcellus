import Max.Arithmetic.DyadicDefect
import Max.Arithmetic.DyadicBlockCertificate
import Mathlib.LinearAlgebra.Matrix.Block

/-! At perturbation depth twelve the block surplus falls from sixteen to
fourteen bits between orders four and five. -/

namespace Max.Arithmetic.DyadicLayer

open DyadicBlock DyadicBoundary DyadicEvaluation DyadicExchange DyadicFrontier
  InterpolationJetRank Matrix

set_option autoImplicit false

private structure Data (n N : ℕ) where
  order : Fin N → Index n
  scale : Fin N → ℕ
  point : Fin N → Fin (n * 3) × Fin 3
  H : Square N

variable {n N : ℕ} [NeZero n] {U : ℤ}

private def witness (D : Data n N) : Square N :=
  sampleAt 9 4097 D.order (fun j => (D.point j).1.val) (fun j => (D.point j).2.val)

private def bits (D : Data n N) : Square N :=
  Matrix.of fun i j => (D.H * witness D) i j / 2 ^ D.scale i % 2

/-- The box certifies the common divisor. The specified columns attain
it because the normalized minor is upper unitriangular modulo two. -/
private lemma sharp (D : Data n N) (ho : Function.Bijective D.order)
    (hh : ∀ i j, i ≤ j → D.H i j = if i = j then 1 else 0)
    (hb : ∀ i (x : Fin (n * 3)) (z : Fin 3),
      (2 : ℤ) ^ D.scale i ∣ ∑ r, D.H i r * entry 9 4097 x 0 z (asRow (D.order r)))
    (hw : ∀ i j, j ≤ i → bits D i j = if i = j then 1 else 0)
    (hu : depth (U - 1) = 12) (k : ℕ) :
    Bound n (unit 9 U) k ↔ k ≤ ∑ i, D.scale i := by
  have hH : Odd D.H.det := by
    rw [det_of_lowerTriangular _ (fun i j h => (hh i j (le_of_lt h)).trans
      (if_neg (ne_of_lt (show i < j from h))))]
    simp [fun i => hh i i le_rfl]
  have hB : Odd (bits D).det := by
    rw [det_of_upperTriangular (fun i j h => (hw i j (le_of_lt h)).trans
      (if_neg (ne_of_gt h)))]
    simp [fun i => hw i i le_rfl]
  have hit : depth (witness D).det = ((∑ i, D.scale i : ℕ) : ℕ∞) := by
    apply depth_of_normalized_minor _ _ _ _ hH hB
    intro i j
    have hd : (2 : ℤ) ^ D.scale i ∣ (D.H * witness D) i j :=
      hb i (D.point j).1 (D.point j).2
    rw [bits, of_apply, pow_succ]
    have he := (Int.mod_modEq ((D.H * witness D) i j / 2 ^ D.scale i) 2).symm.mul_left'
      (c := 2 ^ D.scale i)
    rwa [Int.mul_ediv_cancel' hd] at he
  have transfer : Bound n (unit 9 U) k ↔ Bound n (unit 9 4097) k := by
    have hv : depth (4097 - 1) = ((12 : ℕ) : ℕ∞) :=
      (depth_iff _ _).mpr ⟨1, odd_one, by decide⟩
    have hg : Odd (9 : ℤ) := by decide
    apply DyadicBlock.congr
    intro x q
    unfold unit
    rw [DyadicLinearCoset.powers (by decide : 2 ≤ 12) hu hg.pow,
      DyadicLinearCoset.powers (by decide : 2 ≤ 12) hv hg.pow]
  rw [transfer]
  exact sharp_iff ho hit (box_bound 9 4097 D.order D.H D.scale hH hb)

-- The transformations are lower unitriangular. Each row is stored
-- modulo one bit more than its scale to preserve the witness parity.
private def four : Data 4 12 where
  order := ![(0,0),(1,0),(2,0),(3,0),(3,1),(3,2),(2,1),(0,1),(1,1),(2,2),(1,2),(0,2)]
  scale := ![0, 0, 1, 1, 6, 9, 12, 12, 13, 14, 18, 20]
  point := ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(1,1),(0,1),(7,0),(2,1),(6,0),(3,1)]
  H := Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 16, -8, -17, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, -512, -128, 145, 46, 1, 0, 0, 0, 0, 0, 0],
      ![0, -4096, 3071, 1986, 1760, 2422, 1, 0, 0, 0, 0, 0],
      ![-1, -488, -315, -1706, -3680, 2194, -3045, 1, 0, 0, 0, 0],
      ![0, 4095, 2653, 4110, -752, 842, -6213, 0, 1, 0, 0, 0],
      ![0, 8706, 3663, 14936, -11968, 14040, -6784, 0, -8706, 1, 0, 0],
      ![0, 237569, 26888, -168688, -117472, -53232, -251968, 0, -106498, -69832, 1, 0],
      ![4097, 831208, 37248, 907200, 186368, 781376, 543936, -4098, 761088, -287744, 406552, 1]]

private def five : Data 5 15 where
  order := ![(0,0),(1,0),(2,0),(3,0),(4,0),(4,1),(4,2),(2,1),(0,1),(3,1),(1,1),
        (3,2),(2,2),(1,2),(0,2)]
  scale := ![0, 0, 1, 1, 3, 6, 10, 12, 12, 13, 13, 14, 21, 22, 25]
  point := ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(1,1),(0,1),(7,0),(2,1),
        (3,1),(12,0),(4,1),(0,2)]
  H := Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -6, -5, -6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -64, 48, 56, -49, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 512, -384, 704, 825, 262, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 3608, 1624, 368, 1816, 1, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 3608, -3135, 1512, 3752, 2704, -536, -1249, 1, 0, 0, 0, 0, 0, 0],
      ![0, -8192, -243, 4295, -6150, 5456, 1390, -5901, 0, 1, 0, 0, 0, 0, 0],
      ![0, -1, 985, -6744, -7736, 7824, 3272, -5569, 0, 4384, 1, 0, 0, 0, 0],
      ![0, 15356, 12646, -10001, -1672, 2944, 4600, -6406, 0, -2560, -15356, 1, 0, 0, 0],
      ![0, -765952, -1892863, 1179048, 305040, -959200, 2057616, 549374, 0,
        1299840, 2076672, 941272, 1, 0, 0],
      ![0, 3328769, -3181272, 2546240, -2999872, -1978368, 1666624, 3614720, 0,
        -3347264, -3328770, 1466176, 3955416, 1, 0],
      ![4097, 2335400, 8012016, -7167104, -24987392, 2502144, -14018304,
        8395872, -4098, -31748096, -26485120, 22838400, -28818192, -24183080, 1]]

theorem nine_four_iff (hu : depth (U - 1) = 12) (k : ℕ) :
    Bound 4 (unit 9 U) k ↔ k ≤ 106 := by
  rw [sharp four _ _ _ _ hu]
  · simp [four, Fin.sum_univ_succ]
  · constructor <;> decide +kernel
  · decide +kernel
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    decide +kernel
  · simp only [bits, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    decide +kernel

theorem nine_five_iff (hu : depth (U - 1) = 12) (k : ℕ) :
    Bound 5 (unit 9 U) k ↔ k ≤ 153 := by
  rw [sharp five _ _ _ _ hu]
  · simp [five, Fin.sum_univ_succ]
  · constructor <;> decide +kernel
  · decide +kernel
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    decide +kernel
  · simp only [bits, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    decide +kernel

theorem eighty_one_four_iff (hu : depth (U - 1) = 12) (k : ℕ) :
    Bound 4 (unit 81 U) k ↔ k ≤ 122 := by
  rw [defect_iff (by decide) hu]
  have h : constantDepth 4 12 = 122 + gain 4 8 + defect 4 := by decide +kernel
  omega

theorem eighty_one_five_iff (hu : depth (U - 1) = 12) (k : ℕ) :
    Bound 5 (unit 81 U) k ↔ k ≤ 167 := by
  rw [defect_iff (by decide) hu]
  have h : constantDepth 5 12 = 167 + gain 5 8 + defect 5 := by decide +kernel
  omega

/-- Difference of the two common determinant depths at order n. -/
noncomputable def surplus (n : ℕ) (U : ℤ) : ℕ :=
  sSup {k | Bound n (unit 81 U) k} - sSup {k | Bound n (unit 9 U) k}

private lemma sup_eq {m : ℕ} {P : ℕ → Prop} (h : ∀ k, P k ↔ k ≤ m) :
    sSup {k | P k} = m :=
  (show IsGreatest {k | P k} m from
    ⟨(h m).mpr le_rfl, fun k hk => (h k).mp hk⟩).csSup_eq

theorem layer_drop (hu : depth (U - 1) = 12) :
    surplus 4 U = 16 ∧ surplus 5 U = 14 ∧ surplus 5 U < surplus 4 U := by
  unfold surplus
  rw [sup_eq (eighty_one_four_iff hu), sup_eq (nine_four_iff hu),
    sup_eq (eighty_one_five_iff hu), sup_eq (nine_five_iff hu)]
  decide

theorem not_monotone (hu : depth (U - 1) = 12) :
    ¬ Monotone (fun n => surplus n U) :=
  fun h => (layer_drop hu).2.2.not_ge (h (show 4 ≤ 5 by decide))

end Max.Arithmetic.DyadicLayer
