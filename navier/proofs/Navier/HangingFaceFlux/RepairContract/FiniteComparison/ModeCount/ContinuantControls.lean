import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ChainPeel
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.TieCertificateControls

/-! Controls for `sigNeg_tridiag` and `peel`, and a singular worked example for the tie theorems.

Each control drops one hypothesis, keeps the others, and states the failure of a conclusion.

`sigNeg_tridiag`, nonzero off-diagonals (`tridiag_offDiagonal_control`): `tridiag 2 0 0` is the
zero matrix with continuants `1, 0, 0`; the rule would give a radical of dimension `1`, and it is
`2`.

`peel`, on real matrices:
* Nonzero off-diagonals (`peel_offDiagonal_control`): the same matrix as one chain covering both
  coordinates; the radical relation would give `1`, and the radical is `2`.
* Zero last continuant (`zero_continuant_control`): `pTwo` is the one-cell matrix of degree `2` at
  `τ = 1/10` with cell length `1`, from the closed formulas of `OneDim.xForm`: hats `7/30` on the
  diagonal and `4/15` between them, hat to bubble `-1/2`, bubble diagonal `6/5 - 12/10 = 0`. Its
  inertia is `(sigPos, radical, sigNeg) = (1, 0, 2)` (`pTwo_inertia`, two condensations that meet
  every hypothesis). The bubble alone is a chain with continuants `1, 0` whose root meets both
  hats; the radical relation would give `0 + 1 = 1 + r` with `r ≥ 1` the radical of the condensed
  matrix `pTwoCut`.
* Symmetry (`peel_symmetry_control`): `[[1, 2], [0, 1]]` with the chain `(0)`; the relation would
  give `sigNeg = 0 + sigNeg [[0, 0], [0, -3]] ≥ 1`, and the form `(x₀ + x₁)²` has `sigNeg = 0`.
* Tridiagonal block (`peel_block_control`): `[[1, 1], [1, 1]]` read as the chain `tridiag 2 1 2`
  (continuants `1, 1, -3`) covering both coordinates; the relation would give `sigNeg = 1`, and it
  is `0`.
* Chain rows off the chain (`peel_offChain_control`): `[[1, 1, 1], [1, 2, 0], [1, 0, 1]]` with the
  chain `(0, 1)` (continuants `1, 1, 1`), whose position `0` meets coordinate `2`; the relation
  would give `sigNeg = 0`, and the form is `-1` at `(-2, 1, 1)`.

Worked examples, inertia as `(sigPos, radical, sigNeg)`. `tridiag 3 1 1` has the interior zero
continuant in `1, 1, 0, -1`, and `sigNeg_tridiag` gives `(2, 0, 1)` (`interior_zero_example`).
`[[1, 1], [1, 1]]` has inertia `(1, 1, 0)` by `inertia_of_nullComplement` (null vector `(1, -1)`,
complement `e₀`), the same by `sigNeg_tridiag` (continuants `1, 1, 0`), and with `QR = 1` the
null vector saturates `modeCount_add_null_le` between `0` and `1/2`:
`modeCount 0 + 1 = modeCount (1/2) = 1` (`ones_tie_example`, `ones_continuants`). -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ContinuantControls

open Finset Matrix QuadraticMap Module CongruenceControls TieControls

noncomputable section

/-- A form that is nonnegative everywhere has `sigNeg = 0`. -/
theorem sigNeg_eq_zero_of_nonneg {n : ℕ} {Q : QuadraticForm ℝ (Fin n → ℝ)} (hQ : ∀ x, 0 ≤ Q x) :
    sigNeg Q = 0 := by
  have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := ⊤) fun x _ => by
    rw [QuadraticMap.neg_apply]
    linarith [hQ x]
  rw [sigPos_neg, finrank_top] at h
  omega

theorem zero_form (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℝ).toQuadraticForm' = 0 := by
  ext x
  simp [matrixForm_apply]

/-! ### Nonzero off-diagonals -/

theorem tridiag_zero : tridiag 2 (fun _ => 0) (fun _ => 0) = 0 := by
  ext i j
  simp [tridiag]

/-- `sigNeg_tridiag` needs nonzero off-diagonals. With `a = (0, 0)` and `e = (0)` the last
continuant is `0`, so the rule would give a radical of dimension `1`; it is `2`. -/
theorem tridiag_offDiagonal_control :
    (fun _ => (0 : ℝ)) 0 = 0 ∧
      finrank ℝ (tridiag 2 (fun _ => 0) (fun _ => 0)).toQuadraticForm'.radical = 2 ∧
      finrank ℝ (tridiag 2 (fun _ => 0) (fun _ => 0)).toQuadraticForm'.radical ≠
        if cont (fun _ => (0 : ℝ)) (fun _ => 0) 2 = 0 then 1 else 0 := by
  have hc : cont (fun _ => (0 : ℝ)) (fun _ => 0) 2 = 0 := by
    rw [cont_succ_succ]
    simp
  have hr := (sig_zeroForm 2).2.2
  rw [tridiag_zero, zero_form]
  refine ⟨rfl, hr, by rw [hr, if_pos hc]; omega⟩

/-- `peel` needs nonzero off-diagonals. The zero matrix `tridiag 2 0 0` as the chain `id` (so the
conditions off the chain are vacuous) and `B = 0` meet every other hypothesis, and the radical
relation fails. -/
theorem peel_offDiagonal_control :
    (tridiag 2 (fun _ => (0 : ℝ)) (fun _ => 0)).IsSymm ∧
      (∀ s t, tridiag 2 (fun _ => (0 : ℝ)) (fun _ => 0) (id s) (id t) =
        tridiag 2 (fun _ => 0) (fun _ => 0) s t) ∧ (fun _ => (0 : ℝ)) 0 = 0 ∧
      (∀ k l, (0 : Matrix (Fin 2) (Fin 2) ℝ) k l = if (∃ s, id s = k) ∨ (∃ s, id s = l) then 0
        else tridiag 2 (fun _ => 0) (fun _ => 0) k l) ∧
      finrank ℝ (tridiag 2 (fun _ => (0 : ℝ)) (fun _ => 0)).toQuadraticForm'.radical + 2 ≠
        (if cont (fun _ => (0 : ℝ)) (fun _ => 0) 2 = 0 then 1 else 0) +
          finrank ℝ (0 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'.radical := by
  obtain ⟨-, h2, h3⟩ := tridiag_offDiagonal_control
  refine ⟨tridiag_isSymm _ _ _, fun _ _ => rfl, rfl, fun k _ => by
    rw [if_pos (Or.inl ⟨k, rfl⟩)]; rfl, ?_⟩
  rw [zero_form, (sig_zeroForm 2).2.2, h2]
  rw [h2] at h3
  split_ifs at h3 ⊢ <;> omega

/-! ### Zero last continuant -/

/-- The one-cell matrix of degree `2` at `τ = 1/10`: hats `0, 1` and the bubble `2`. -/
def pTwo : Matrix (Fin 3) (Fin 3) ℝ := !![7/30, 4/15, -1/2; 4/15, 7/30, -1/2; -1/2, -1/2, 0]

/-- `pTwo` after condensing hat `0`. -/
def pTwoHat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, -1/14, 1/14; 0, 1/14, -15/14]

/-- `pTwo` with the bubble row and column set to zero. -/
def pTwoCut : Matrix (Fin 3) (Fin 3) ℝ := !![7/30, 4/15, 0; 4/15, 7/30, 0; 0, 0, 0]

/-- Diagonal `(-1/14, -15/14)` of the remaining chain of `pTwoHat`. -/
def hatDiag : ℕ → ℝ := fun i => if i = 0 then -1/14 else -15/14

theorem pTwo_inertia :
    sigPos pTwo.toQuadraticForm' = 1 ∧ sigNeg pTwo.toQuadraticForm' = 2 ∧
      finrank ℝ pTwo.toQuadraticForm'.radical = 0 := by
  have hc1 : cont (fun _ => (7/30 : ℝ)) (fun _ => 0) 1 ≠ 0 := by
    rw [cont_one]
    norm_num
  have hc2 : cont hatDiag (fun _ => (1/14 : ℝ)) 2 ≠ 0 := by
    rw [cont_succ_succ, cont_one, cont_zero]
    norm_num [hatDiag]
  obtain ⟨n1, p1, r1⟩ := peel pTwo pTwoHat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (![0] : Fin 1 → Fin 3) (fun a b _ => Subsingleton.elim a b) (by norm_num) (fun _ => 7/30)
    (fun _ => 0) (fun s t => by fin_cases s; fin_cases t; simp [pTwo, tridiag])
    (fun s hs => absurd hs (by omega)) (fun i hi => absurd hi (by omega)) (Or.inl hc1)
    (fun k l => by
      fin_cases k <;> fin_cases l <;>
        simp [pTwo, pTwoHat, rootRatio, cont_one, cont_zero] <;> norm_num)
  obtain ⟨n2, p2, r2⟩ := peel pTwoHat 0 (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (![1, 2] : Fin 2 → Fin 3) (by decide) (by norm_num) hatDiag (fun _ => 1/14)
    (fun s t => by
      fin_cases s <;> fin_cases t <;> simp [pTwoHat, tridiag, hatDiag])
    (fun s _ k hk => by
      fin_cases k
      · fin_cases s <;> simp [pTwoHat]
      · exact absurd rfl (hk 0)
      · exact absurd rfl (hk 1))
    (fun i _ => by norm_num) (Or.inl hc2)
    (fun k l => by
      fin_cases k <;> fin_cases l <;> simp [pTwoHat, Fin.exists_fin_two])
  have v1 : variations (contList (fun _ => (7/30 : ℝ)) (fun _ => 0) 1) = 0 := by
    norm_num [variations, contList, List.range_succ, signFlips, cont_one, cont_zero]
  have v2 : variations (contList hatDiag (fun _ => (1/14 : ℝ)) 2) = 2 := by
    norm_num [variations, contList, List.range_succ, signFlips, cont_succ_succ, cont_one,
      cont_zero, hatDiag]
  obtain ⟨s1, s2, s3⟩ := sig_zeroForm 3
  rw [if_neg hc1, v1] at p1
  rw [if_neg hc1] at r1
  rw [v1] at n1
  rw [if_neg hc2, v2, zero_form, s1] at p2
  rw [v2, zero_form, s2] at n2
  rw [if_neg hc2, zero_form, s3] at r2
  refine ⟨by omega, by omega, by omega⟩

/-- `peel` needs a nonzero last continuant or a root with no entry off the chain. In `pTwo` the
bubble `(2)` is a chain with `a = (0)`, so its last continuant is `0`, and its root meets hat `0`;
with `pTwoCut` as `B` (root ratio `0`) every other hypothesis holds (a chain of length one has
no off-diagonal and no position before its root), and the radical relation fails. -/
theorem zero_continuant_control :
    pTwo.IsSymm ∧ Function.Injective (![2] : Fin 1 → Fin 3) ∧
      (∀ s t, pTwo (![2] s) (![2] t) = tridiag 1 (fun _ => 0) (fun _ => 0) s t) ∧
      ¬ (cont (fun _ => (0 : ℝ)) (fun _ => 0) 1 ≠ 0 ∨
        ∀ k, (∀ t, (![2] : Fin 1 → Fin 3) t ≠ k) → pTwo 2 k = 0) ∧
      (∀ k l, pTwoCut k l = if (∃ s, (![2] : Fin 1 → Fin 3) s = k) ∨
        (∃ s, (![2] : Fin 1 → Fin 3) s = l) then 0
        else pTwo k l - rootRatio (fun _ => (0 : ℝ)) (fun _ => 0) 1 * pTwo 2 k * pTwo 2 l) ∧
      finrank ℝ pTwo.toQuadraticForm'.radical + 1 ≠
        (if cont (fun _ => (0 : ℝ)) (fun _ => 0) 1 = 0 then 1 else 0) +
          finrank ℝ pTwoCut.toQuadraticForm'.radical := by
  have hc : cont (fun _ => (0 : ℝ)) (fun _ => 0) 1 = 0 := cont_one _ _
  have hcut : pTwoCut.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmem : (Pi.single 2 1 : Fin 3 → ℝ) ∈ pTwoCut.toQuadraticForm'.radical :=
    mem_radical_of_mulVec hcut (by
      ext i
      fin_cases i <;> simp [pTwoCut, mulVec, dotProduct, Fin.sum_univ_succ])
  have hne : finrank ℝ pTwoCut.toQuadraticForm'.radical ≠ 0 := fun h0 => by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at h0
    have := congrFun (h0 _ hmem) 2
    simp at this
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun a b _ => Subsingleton.elim a b,
    fun s t => by fin_cases s; fin_cases t; simp [pTwo, tridiag], fun h => ?_, fun k l => ?_, ?_⟩
  · rcases h with h | h
    · exact h hc
    · have := h 0 fun t => by fin_cases t; decide
      simp [pTwo] at this
  · fin_cases k <;> fin_cases l <;>
      simp [pTwo, pTwoCut, rootRatio, cont_one, cont_zero]
  · rw [pTwo_inertia.2.2, if_pos hc]
    omega

/-! ### Symmetry -/

/-- `[[1, 2], [0, 1]]`. -/
def skew : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]

/-- `skew` after condensing coordinate `0` by the formula of `peel`. -/
def skewCut : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, -3]

/-- `peel` needs a symmetric matrix. `skew` with the chain `(0)`, `a = (1)` and `B = skewCut` meets
every other hypothesis, and the `sigNeg` relation fails. -/
theorem peel_symmetry_control :
    ¬ skew.IsSymm ∧ (∀ s t, skew (![0] s) (![0] t) = tridiag 1 (fun _ => 1) (fun _ => 0) s t) ∧
      cont (fun _ => (1 : ℝ)) (fun _ => 0) 1 ≠ 0 ∧
      (∀ k l, skewCut k l = if (∃ s, (![0] : Fin 1 → Fin 2) s = k) ∨
        (∃ s, (![0] : Fin 1 → Fin 2) s = l) then 0
        else skew k l - rootRatio (fun _ => (1 : ℝ)) (fun _ => 0) 1 * skew 0 k * skew 0 l) ∧
      sigNeg skew.toQuadraticForm' ≠ variations (contList (fun _ => (1 : ℝ)) (fun _ => 0) 1) +
        sigNeg skewCut.toQuadraticForm' := by
  have h0 : sigNeg skew.toQuadraticForm' = 0 := sigNeg_eq_zero_of_nonneg fun x => by
    rw [matrixForm_apply]
    simp [skew, dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have h1 : 1 ≤ sigNeg skewCut.toQuadraticForm' := one_le_sigNeg (v := ![0, 1]) (by
    rw [matrixForm_apply]
    simp [skewCut, dotProduct, mulVec, Fin.sum_univ_two])
  refine ⟨fun h => ?_, fun s t => by fin_cases s; fin_cases t; simp [skew, tridiag],
    by rw [cont_one]; norm_num, fun k l => ?_, by omega⟩
  · have := congrFun (congrFun h 0) 1
    norm_num [skew] at this
  · fin_cases k <;> fin_cases l <;> norm_num [skew, skewCut, rootRatio, cont_one, cont_zero]

/-! ### Tridiagonal block -/

/-- `[[1, 1], [1, 1]]`. -/
def ones : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

theorem ones_symm : ones.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem sigNeg_ones : sigNeg ones.toQuadraticForm' = 0 := sigNeg_eq_zero_of_nonneg fun x => by
  rw [matrixForm_apply]
  simp [ones, dotProduct, mulVec, Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- `peel` needs the chain block to be the tridiagonal matrix. `ones` read as `tridiag 2 1 2` on
the chain `id` (so the conditions off the chain are vacuous) with `B = 0` meets every other
hypothesis, and the `sigNeg` relation fails. -/
theorem peel_block_control :
    ones.IsSymm ∧ ones 0 1 ≠ tridiag 2 (fun _ => 1) (fun _ => 2) 0 1 ∧ (fun _ => (2 : ℝ)) 0 ≠ 0 ∧
      (∀ k l, (0 : Matrix (Fin 2) (Fin 2) ℝ) k l = if (∃ s, id s = k) ∨ (∃ s, id s = l) then 0
        else ones k l) ∧
      sigNeg ones.toQuadraticForm' ≠ variations (contList (fun _ => (1 : ℝ)) (fun _ => 2) 2) +
        sigNeg (0 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' := by
  have v : variations (contList (fun _ => (1 : ℝ)) (fun _ => 2) 2) = 1 := by
    norm_num [variations, contList, List.range_succ, signFlips, cont_succ_succ, cont_one,
      cont_zero]
  refine ⟨ones_symm, by norm_num [ones, tridiag], by norm_num, fun k _ => by
    rw [if_pos (Or.inl ⟨k, rfl⟩)]; rfl, ?_⟩
  rw [sigNeg_ones, v, zero_form, (sig_zeroForm 2).2.1]
  omega

/-! ### Chain rows off the chain -/

/-- `[[1, 1, 1], [1, 2, 0], [1, 0, 1]]`. -/
def offA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 2, 0; 1, 0, 1]

/-- `offA` after condensing the chain `(0, 1)` by the formula of `peel`. -/
def offB : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

/-- Diagonal `(1, 2)` of the chain of `offA`. -/
def offDiag : ℕ → ℝ := fun i => if i = 0 then 1 else 2

/-- `peel` needs the chain rows before the root to vanish off the chain. `offA` with the chain
`(0, 1)`, `a = (1, 2)`, `e = (1)` and `B = offB` meets every other hypothesis, position `0` meets
coordinate `2`, and the `sigNeg` relation fails. -/
theorem peel_offChain_control :
    offA.IsSymm ∧ Function.Injective (![0, 1] : Fin 2 → Fin 3) ∧
      (∀ s t, offA (![0, 1] s) (![0, 1] t) = tridiag 2 offDiag (fun _ => 1) s t) ∧
      cont offDiag (fun _ => (1 : ℝ)) 2 ≠ 0 ∧ offA 0 2 ≠ 0 ∧
      (∀ k l, offB k l = if (∃ s, (![0, 1] : Fin 2 → Fin 3) s = k) ∨
        (∃ s, (![0, 1] : Fin 2 → Fin 3) s = l) then 0
        else offA k l - rootRatio offDiag (fun _ => 1) 2 * offA 1 k * offA 1 l) ∧
      sigNeg offA.toQuadraticForm' ≠
        variations (contList offDiag (fun _ => (1 : ℝ)) 2) + sigNeg offB.toQuadraticForm' := by
  have hc : cont offDiag (fun _ => (1 : ℝ)) 2 = 1 := by
    rw [cont_succ_succ, cont_one, cont_zero]
    norm_num [offDiag]
  have v : variations (contList offDiag (fun _ => (1 : ℝ)) 2) = 0 := by
    norm_num [variations, contList, List.range_succ, signFlips, cont_succ_succ, cont_one,
      cont_zero, offDiag]
  have hB : sigNeg offB.toQuadraticForm' = 0 := sigNeg_eq_zero_of_nonneg fun x => by
    rw [matrixForm_apply]
    simp [offB, dotProduct, mulVec, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (x 2)]
  have hA : 1 ≤ sigNeg offA.toQuadraticForm' := one_le_sigNeg (v := ![-2, 1, 1]) (by
    rw [matrixForm_apply]
    simp [offA, dotProduct, mulVec, Fin.sum_univ_succ]
    norm_num)
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, by decide,
    fun s t => by fin_cases s <;> fin_cases t <;> simp [offA, tridiag, offDiag],
    by rw [hc]; norm_num, by simp [offA], fun k l => ?_, by omega⟩
  have hρ : rootRatio offDiag (fun _ => (1 : ℝ)) 2 = 1 := by
    rw [rootRatio, if_neg (by norm_num), show 2 - 1 = 1 from rfl, hc, cont_one]
    norm_num [offDiag]
  rw [hρ]
  fin_cases k <;> fin_cases l <;> simp [offA, offB, Fin.exists_fin_two]

/-! ### Worked examples -/

/-- An interior zero continuant: `tridiag 3 1 1` has continuants `1, 1, 0, -1`, the zero crossed by
the pair pivot; `sigNeg_tridiag` gives `sigNeg = 1`, a zero radical and `sigPos = 2`, and the form
is `-1` at `(1, -1, 1)`. -/
theorem interior_zero_example :
    contList (fun _ => (1 : ℝ)) (fun _ => 1) 3 = [1, 1, 0, -1] ∧
      sigNeg (tridiag 3 (fun _ => 1) (fun _ => 1)).toQuadraticForm' = 1 ∧
      finrank ℝ (tridiag 3 (fun _ => 1) (fun _ => 1)).toQuadraticForm'.radical = 0 ∧
      sigPos (tridiag 3 (fun _ => 1) (fun _ => 1)).toQuadraticForm' = 2 ∧
      (tridiag 3 (fun _ => 1) (fun _ => 1)).toQuadraticForm' ![1, -1, 1] = -1 := by
  have hl : contList (fun _ => (1 : ℝ)) (fun _ => 1) 3 = [1, 1, 0, -1] := by
    norm_num [contList, List.range_succ, cont_succ_succ, cont_one, cont_zero]
  have v : variations (contList (fun _ => (1 : ℝ)) (fun _ => 1) 3) = 1 := by
    rw [hl]
    norm_num [variations, signFlips]
  have hc : cont (fun _ => (1 : ℝ)) (fun _ => 1) 3 ≠ 0 := by
    rw [cont_succ_succ, cont_succ_succ, cont_one, cont_zero]
    norm_num
  obtain ⟨h1, h2, h3⟩ := sigNeg_tridiag 3 (fun _ => (1 : ℝ)) (fun _ => 1) fun _ _ => one_ne_zero
  rw [v, if_neg hc] at *
  refine ⟨hl, h1, h2, by omega, ?_⟩
  rw [matrixForm_apply]
  simp [tridiag, dotProduct, mulVec, Fin.sum_univ_succ]


/-- `ones` is `tridiag 2 1 1`; its continuants `1, 1, 0` give `sigPos = 1`, `sigNeg = 0` and a
radical of dimension `1` (`sigNeg_tridiag`). -/
theorem ones_continuants :
    sigPos ones.toQuadraticForm' = 1 ∧ sigNeg ones.toQuadraticForm' = 0 ∧
      finrank ℝ ones.toQuadraticForm'.radical = 1 := by
  have he : ones = tridiag 2 (fun _ => 1) (fun _ => 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ones, tridiag]
  have hc : cont (fun _ => (1 : ℝ)) (fun _ => 1) 2 = 0 := by
    rw [cont_succ_succ, cont_one, cont_zero]
    norm_num
  have v : variations (contList (fun _ => (1 : ℝ)) (fun _ => 1) 2) = 0 := by
    norm_num [variations, contList, List.range_succ, signFlips, cont_succ_succ, cont_one,
      cont_zero]
  obtain ⟨h1, h2, h3⟩ := sigNeg_tridiag 2 (fun _ => (1 : ℝ)) (fun _ => 1) fun _ _ => one_ne_zero
  rw [← he, v, if_pos hc] at *
  exact ⟨by omega, h1, h2⟩

/-- Both tie theorems on `ones`. `inertia_of_nullComplement` with the null vector `(1, -1)` and the
complement `e₀` gives `sigPos = 1`, `sigNeg = 0` and a radical of dimension `1`; with `QR = 1`
the null vector gives `modeCount ones 1 0 + 1 ≤ modeCount ones 1 (1/2)`
(`modeCount_add_null_le`), with equality: `ones - 1/2` is `tridiag 2 (1/2) 1`, continuants
`1, 1/2, -3/4`. -/
theorem ones_tie_example :
    sigPos ones.toQuadraticForm' = 1 ∧ sigNeg ones.toQuadraticForm' = 0 ∧
      finrank ℝ ones.toQuadraticForm'.radical = 1 ∧
      modeCount ones.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' 0 + 1 ≤
        modeCount ones.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' (1 / 2) ∧
      modeCount ones.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' (1 / 2) =
        1 := by
  have hW : ∀ i, ((!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * ones *
      (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)) i i = 1 := by
    intro i
    fin_cases i
    simp [ones, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hp, hn, hr⟩ := inertia_of_nullComplement ones_symm !![1; -1] !![1; 0] rfl
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [ones, Matrix.mul_apply, Fin.sum_univ_two])
    !![1, -1] (h := 2) (by norm_num)
    (by ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (fun i => by
      rw [hW i]
      have he : (univ.erase i : Finset (Fin 1)) = ∅ := by
        ext j
        simp [Subsingleton.elim j i]
      rw [he, sum_empty]
      norm_num)
  simp only [hW] at hp hn
  have hle := modeCount_add_null_le (QB := ones.toQuadraticForm') Matrix.PosDef.one.toQuadraticForm'
    (show (0 : ℝ) < 1 / 2 by norm_num) (fun _ : Fin 1 => ![1, -1])
    (linearIndependent_unique_iff.mpr (by simp)) fun _ y => by
      rw [zero_smul, sub_zero, polar_matrix]
      simp [ones, mulVec, dotProduct, Fin.sum_univ_two]
  have hshift :
      ones.toQuadraticForm' - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' =
      (tridiag 2 (fun _ => 1 / 2) (fun _ => 1)).toQuadraticForm' := by
    rw [shifted_matrix]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ones, tridiag]
  have v : variations (contList (fun _ => (1 / 2 : ℝ)) (fun _ => 1) 2) = 1 := by
    norm_num [variations, contList, List.range_succ, signFlips, cont_succ_succ, cont_one,
      cont_zero]
  have hhalf : modeCount ones.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'
      (1 / 2) = 1 := by
    rw [modeCount, hshift, (sigNeg_tridiag 2 _ _ fun _ _ => one_ne_zero).1, v]
  refine ⟨by rw [hp]; simp, by rw [hn]; simp, hr, hle, hhalf⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ContinuantControls
