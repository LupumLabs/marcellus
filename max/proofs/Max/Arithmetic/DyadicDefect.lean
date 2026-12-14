import Max.Arithmetic.DyadicCompetingSlope
import Max.Arithmetic.DyadicDefectWitness

/-!. The exact defect of slope 81 at depth twelve. -/

namespace Max.Arithmetic.DyadicBoundary

open Matrix DyadicBlock DyadicExchange DyadicFrontier

set_option autoImplicit false

variable {n k : ℕ} {U : ℤ}

private lemma padding_row (hn : 2 ≤ n) (i : Fin (4-n)) (j : Fin 12) :
    matrix n (pad hn (.inl i)) j =
      if (⟨8+i.val, by omega⟩ : Fin 12) = j then 131072 else 0 := by
  change matrix n ⟨2+i.val, by omega⟩ j = _
  have hi := i.isLt
  have : n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num [matrix]

/-- In the two short orders the omitted rows vanish outside their own
padding columns. Splitting these pivots also gives the converse to padding. -/
theorem tail_iff (hn : 2 ≤ n) :
    (∀ g : Tail n → Fin 12, (2 : ℤ)^k ∣ ((matrix n).submatrix row g).det) ↔
      k + 17*(4-n) ≤ boundaryIndex n := by
  rw [← boundaryIndex_iff hn, Nat.add_comm]
  have cancel (z : ℤ) :
      (2 : ℤ)^(17*(4-n)+k) ∣ 2^(17*(4-n))*z ↔ (2 : ℤ)^k ∣ z := by
    rw [pow_add, Int.mul_dvd_mul_iff_left (by positivity)]
  constructor
  · intro h f
    let c : Fin (4-n) → Fin 12 := fun i => ⟨8+i.val, by omega⟩
    let C := (matrix n).submatrix (@row n) c
    let B := (matrix n).submatrix (@row n) (id : Fin 12 → Fin 12)
    let w := fun _ : Fin (4-n) => (131072 : ℤ)
    let M := fromBlocks (diagonal w) 0 C B
    have allCols : ∀ g, (2 : ℤ)^(17*(4-n)+k) ∣ (M.submatrix id g).det := by
      apply (diagonal_iff _ w C B).mpr
      intro g
      have eq : (∏ i, w i) = (2 : ℤ)^(17*(4-n)) := by simp [w, pow_mul]
      rw [eq, cancel]
      exact h g
    have column (j : Fin 12) : ∃ d, ∀ i, matrix n (pad hn i) j = M i d := by
      by_cases hj : ∃ a, c a = j
      · obtain ⟨a, rfl⟩ := hj
        refine ⟨.inl a, ?_⟩
        rintro (i | i)
        · simp only [padding_row, M, fromBlocks_apply₁₁, diagonal_apply, c, w,
            Fin.ext_iff, Nat.add_right_inj]
        · rfl
      · refine ⟨.inr j, ?_⟩
        rintro (i | i)
        · rw [padding_row, if_neg (show c i ≠ j from fun e => hj ⟨i,e⟩)]
          rfl
        · rfl
    choose d hd using column
    have eq : ((matrix n).submatrix id f).submatrix (pad hn) (pad hn) =
        M.submatrix id (d ∘ f ∘ pad hn) := by
      ext i j
      exact hd _ _
    rw [← det_submatrix_equiv_self (pad hn), eq]
    exact allCols _
  · intro h g
    obtain ⟨f, hf⟩ := padded hn g
    exact (cancel _).mp (hf ▸ h f)

/-- The unrepaired modulo-eight prediction. -/
def eightResidue (n : ℕ) : ℕ :=
  if n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 then 2
  else if n % 8 = 1 ∨ n % 8 = 7 then 1 else 0

/-- At the two classes ±1 modulo 1024 the one-bit loss disappears. -/
def defect (n : ℕ) : ℕ :=
  if n % 1024 = 1 ∨ n % 1024 = 1023 then 0 else eightResidue n

private lemma bits {m : ℕ} (hm : m ≠ 0) :
    (ν m = 2 ↔ m % 8 = 4) ∧ (10 ≤ ν m ↔ m % 1024 = 0) := by
  have h4 : 4 ∣ m ↔ 2 ≤ ν m := padicValNat_dvd_iff_le (p := 2) (n := 2) hm
  have h8 : 8 ∣ m ↔ 3 ≤ ν m := padicValNat_dvd_iff_le (p := 2) (n := 3) hm
  have h10 : 1024 ∣ m ↔ 10 ≤ ν m := padicValNat_dvd_iff_le (p := 2) (n := 10) hm
  omega

theorem balance (hn : 2 ≤ n) :
    boundaryIndex n + gain n 8 + defect n = 84 := by
  unfold boundaryIndex gain
  rw [if_neg (by decide : 8 ≠ 0), if_neg (by omega : n ≠ 1)]
  rcases neighbors hn with ⟨he, ht, _, _⟩ | ⟨ho, _, h⟩
  · rw [if_pos he, if_pos he]
    rw [even_iff_two_dvd] at he
    have hb := (bits (by omega : n ≠ 0)).1
    unfold defect eightResidue
    split_ifs <;> omega
  · rw [if_neg ho, if_neg ho]
    rw [even_iff_two_dvd] at ho
    obtain ⟨ha, ha'⟩ := bits (by omega : n-1 ≠ 0)
    obtain ⟨hb, hb'⟩ := bits (by omega : n+1 ≠ 0)
    dsimp only
    unfold defect eightResidue
    split_ifs <;> omega

/-- All block determinants are divisible by 2^k exactly through the
affine depth at radius eight minus the corrected defect. -/
theorem defect_iff (hn : 1 ≤ n) (hu : depth (U - 1) = 12) :
    Bound n (unit 81 U) k ↔ k + gain n 8 + defect n ≤ constantDepth n 12 := by
  rcases hn.eq_or_lt with rfl | hn
  · have hg : depth (81 - 1) = ((4 : ℕ) : ℕ∞) :=
      (depth_iff _ _).mpr ⟨5, by decide, by decide⟩
    have hm : U ≡ 1 [ZMOD 2^4] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd, pow_dvd_iff_le_emultiplicity, ← depth_eq, hu]
      decide
    rw [one (by decide : 2 ≤ 4) (by decide) hm (.inl hg)]
    simp [defect, gain, constantDepth, factorialSum]
  · rw [boundary_iff hn hu, tail_iff hn]
    have h := balance hn
    have hl : 34 ≤ boundaryIndex n := by
      unfold boundaryIndex
      split
      · split <;> omega
      · dsimp only
        split <;> omega
    unfold constantDepth
    omega

/-- On both exceptional classes the index is 60. The uncorrected
rule predicts a one-bit loss, while the full affine depth is attained. -/
theorem reset (hn : 2 ≤ n) (hr : n % 1024 = 1 ∨ n % 1024 = 1023)
    (hu : depth (U - 1) = 12) :
    boundaryIndex n = 60 ∧ defect n = 0 ∧ eightResidue n = 1 ∧
      (Bound n (unit 81 U) k ↔ k + gain n 8 ≤ constantDepth n 12) := by
  have hd : defect n = 0 := if_pos hr
  rw [defect_iff (by omega) hu, hd, add_zero]
  refine ⟨?_, rfl, ?_, Iff.rfl⟩
  · have ha := (bits (by omega : n-1 ≠ 0)).2
    have hb := (bits (by omega : n+1 ≠ 0)).2
    have ho : ¬Even n := by rw [even_iff_two_dvd]; omega
    rw [boundaryIndex, if_neg ho]
    dsimp only
    split <;> omega
  · unfold eightResidue
    split_ifs <;> omega

/-- The proposed modulo-eight upper bound fails at both requested orders. -/
theorem counterexamples (hn : n = 1023 ∨ n = 1025) (hu : depth (U - 1) = 12) :
    boundaryIndex n = 60 ∧ defect n = 0 ∧ eightResidue n = 1 ∧
      ∃ k, Bound n (unit 81 U) k ∧ constantDepth n 12 < k + gain n 8 + eightResidue n := by
  have hn' : 2 ≤ n := by omega
  have hr : n % 1024 = 1 ∨ n % 1024 = 1023 := by omega
  obtain ⟨hi, hd, he, iff⟩ := reset (k := constantDepth n 12 - gain n 8) hn' hr hu
  refine ⟨hi, hd, he, _, iff.mpr ?_, ?_⟩
  · have h := balance hn'
    unfold constantDepth
    omega
  · omega

theorem not_period_eight : ¬ ∀ n, defect (n + 8) = defect n := by
  intro h
  exact (by decide : defect (1015 + 8) ≠ defect 1015) (h 1015)

theorem period_1024 (n : ℕ) : defect (n + 1024) = defect n := by
  unfold defect eightResidue
  rw [show (n+1024) % 1024 = n % 1024 by omega, show (n+1024) % 8 = n % 8 by omega]

#print axioms defect_iff
#print axioms counterexamples

end Max.Arithmetic.DyadicBoundary
