import Max.Geometry.DiamondStripModelControls

/-! # Firm nonexpansiveness fails inside the certified interval

The control is an exact statement about the model of `Max.DiamondStripModel` for one fixture, in
doubled coordinates, with every center in `[-1/4, 1/4]`.

For all real `s`, `a` and every natural `n`, `retraces s a n` is the list of `n` copies of the
targets `mesh s`, `mesh a`. For `s, a ∈ [-1, 1]` and matrices `A`, `B` with
`gram s s * A = (crossGram a s)ᵀ` and `gram a a * B = (crossGram s a)ᵀ`, the word map of
`retraces s a n` sends `∑ l, c l • jumpField a l` to `∑ j, ((B * A) ^ n *ᵥ c) j • jumpField a j`
(`wordMap_retraces`). `visits_retraces` gives `Visits` for `retraces s a n ++ retraces t a m` with
the centers `pairsLoop s t a n`.

`firm_fails_inside`: the fixture is the word `retraces (-1/4) (1/4) 10 ++ retraces 0 (1/4) 5`, of
length `30`, closing at `1/4`, and the input `x = 5 • jumpField (1/4) 0 + 3 • jumpField (1/4) 1`,
which `mesh (1/4)` fixes. For this fixture `⟪wordMap w x, x⟫_ℝ < 0`, so
`⟪wordMap w x, x⟫_ℝ < ‖wordMap w x‖ ^ 2` and the return is not firmly nonexpansive at `x`, and the
bound of `closed_read_le` with the read `p = wordMap w x - x` in place of `read` fails. So the bound
of `closed_read_le` does not extend to every read, even with every center in `[-1/4, 1/4]`. The
proof computes the pairing exactly through the transfer matrices of the two retraces, written as
positive multiples of integer matrices, and moves three powers to the other side of the pairing.

Remark, not checked by Lean: on the same word, exact rational arithmetic outside Lean gives the
ratio of the squared read of `read` to the squared bound of `closed_read_le` as about `0.72385` at
`x` and about `0.99990` at the worst input in the span of `jumpField (1/4)`; both are below one, as
`closed_read_le` requires.
-/

namespace Max.DiamondStripModelFirmControls

open Set RemeshingProjectionCycle RemeshingProjectionGramOrder RemeshingProjectionDiamondOrder
  SimplexBernsteinDiamond DiamondStripModel DiamondStripModelControls
open Matrix hiding gram
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

section Retraces

/-- The list of `n` copies of the targets `mesh s`, `mesh a`, for all real `s`, `a` and every
natural `n`. -/
noncomputable def retraces (s a : ℝ) : ℕ → List (Projection Model)
  | 0 => []
  | n + 1 => mesh s :: mesh a :: retraces s a n

/-- `retraces s a n` has length `2 * n`. -/
theorem length_retraces (s a : ℝ) : ∀ n : ℕ, (retraces s a n).length = 2 * n
  | 0 => rfl
  | n + 1 => by
    rw [retraces, List.length_cons, List.length_cons, length_retraces s a n]
    ring

/-- Entry `k` of `retraces s a n` is `mesh s` for even `k` and `mesh a` for odd `k`. -/
theorem getElem_retraces (s a : ℝ) : ∀ (n k : ℕ) (hk : k < (retraces s a n).length),
    (retraces s a n)[k] = if k % 2 = 0 then mesh s else mesh a
  | 0, k, hk => by simp [retraces] at hk
  | n + 1, 0, _ => by simp [retraces]
  | n + 1, 1, _ => by simp [retraces]
  | n + 1, k + 2, hk => by
    simp only [retraces, List.getElem_cons_succ]
    rw [getElem_retraces s a n k (by simpa [retraces] using hk), Nat.add_mod_right]

/-- `a` at even `k`, `s` at odd `k ≤ 2 n`, and `t` at odd `k > 2 n`, for all real `s`, `t`, `a`
and all natural `n`, `k`. -/
noncomputable def pairsLoop (s t a : ℝ) (n k : ℕ) : ℝ :=
  if k % 2 = 0 then a else if k ≤ 2 * n then s else t

/-- For `s, t, a ∈ S`, the word `retraces s a n ++ retraces t a m` visits the targets
`mesh (pairsLoop s t a n (k + 1))` with centers in `S`, and it closes at `a`. -/
theorem visits_retraces {S : Set ℝ} {s t a : ℝ} (hs : s ∈ S) (ht : t ∈ S) (ha : a ∈ S)
    (n m : ℕ) : Visits S mesh (pairsLoop s t a n) (retraces s a n ++ retraces t a m) ∧
      pairsLoop s t a n (retraces s a n ++ retraces t a m).length = a := by
  refine ⟨fun k hk => ⟨?_, ?_⟩, ?_⟩
  · unfold pairsLoop
    split_ifs <;> assumption
  · by_cases h : k < (retraces s a n).length
    · rw [List.getElem_append_left h, getElem_retraces]
      rw [length_retraces] at h
      unfold pairsLoop
      split_ifs <;> first | (exfalso; omega) | rfl
    · rw [List.getElem_append_right (by omega), getElem_retraces]
      rw [length_retraces] at h ⊢
      unfold pairsLoop
      split_ifs <;> first | (exfalso; omega) | rfl
  · simp only [List.length_append, length_retraces, pairsLoop]
    rw [if_pos (show (2 * n + 2 * m) % 2 = 0 by omega)]

/-- For `s, a ∈ [-1, 1]` and `A`, `B` with `gram s s * A = (crossGram a s)ᵀ` and
`gram a a * B = (crossGram s a)ᵀ`, the word map of `retraces s a n` sends
`∑ l, c l • jumpField a l` to `∑ j, ((B * A) ^ n *ᵥ c) j • jumpField a j`, for every `n` and `c`. -/
theorem wordMap_retraces {s a : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ha : a ∈ Icc (-1 : ℝ) 1)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : gram s s * A = (crossGram a s)ᵀ)
    (hB : gram a a * B = (crossGram s a)ᵀ) : ∀ (n : ℕ) (c : Fin 2 → ℝ),
      wordMap (retraces s a n) (∑ l, c l • jumpField a l) =
        ∑ j, ((B * A) ^ n *ᵥ c) j • jumpField a j
  | 0, c => by simp [retraces]
  | n + 1, c => by
    rw [retraces, wordMap_cons, wordMap_cons, mesh_sum ha hs A hA, mesh_sum hs ha B hB,
      wordMap_retraces hs ha A B hA hB n, mulVec_mulVec, mulVec_mulVec, pow_succ,
      Matrix.mul_assoc]

end Retraces

section Witness

/-- The step matrix from the center `1/4` to the center `0`. -/
private noncomputable def zeroDown : Matrix (Fin 2) (Fin 2) ℝ :=
  !![21 / 32, 7 / 64; -9 / 64, 117 / 128]

/-- The step matrix from the center `0` to the center `1/4`. -/
private noncomputable def zeroUp : Matrix (Fin 2) (Fin 2) ℝ :=
  !![133952 / 168005, 22064 / 504015; 1152 / 33601, 28832 / 33601]

/-- `28225680025 • quarterStep * quarterStep`, an integer matrix. -/
private noncomputable def sMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![5588030025, 4617950832; -5580112032, 17099707257]

/-- `1344040 • zeroUp * zeroDown`, an integer matrix. -/
private noncomputable def tMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![694974, 170989; -131940, 1059210]

private theorem quarter_mem : (1 / 4 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem neg_quarter_mem : (-1 / 4 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem zero_center : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem gram_zero_quarter :
    gram 0 (1 / 4) = !![3 / 16, -1 / 8; -33 / 256, 167 / 1536] := by
  gram_value

private theorem gram_quarter' : gram (1 / 4) (1 / 4) =
    !![7935 / 32768, -10655 / 65536; -10655 / 65536, 17695 / 131072] := by
  gram_value

private theorem zero_step_down : gram 0 0 * zeroDown = (crossGram (1 / 4) 0)ᵀ := by
  rw [crossGram_of_lt (show (0 : ℝ) < 1 / 4 by norm_num), transpose_transpose, gram_zero,
    gram_zero_quarter]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [zeroDown, Matrix.mul_apply, Fin.sum_univ_two]

private theorem zero_step_up : gram (1 / 4) (1 / 4) * zeroUp = (crossGram 0 (1 / 4))ᵀ := by
  rw [crossGram_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num), gram_quarter', gram_zero_quarter]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [zeroUp, Matrix.mul_apply, Fin.sum_univ_two]

private theorem quarter_return :
    quarterStep * quarterStep = (1 / 28225680025 : ℝ) • sMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterStep, sMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem zero_return : zeroUp * zeroDown = (1 / 1344040 : ℝ) • tMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [zeroUp, zeroDown, tMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]

private theorem iterate_step (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (v : Fin 2 → ℝ) :
    M ^ (n + 1) *ᵥ v = M ^ n *ᵥ (M *ᵥ v) := by
  rw [pow_succ, ← mulVec_mulVec]

private theorem dot_transfer (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, mulVec, transpose_apply, Fin.sum_univ_two]
  ring

private theorem left1 :
    sMatrix *ᵥ
        ![5, 3] =
      ![41794002621, 23398561611] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two]

private theorem left2 :
    sMatrix *ᵥ
        ![41794002621, 23398561611] =
      ![341599548570197405877, 166893336892096675155] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two]

private theorem left3 :
    sMatrix *ᵥ
        ![341599548570197405877, 166893336892096675155] =
      ![2679573757892823059474253435885, 947663452896404400944089887771] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two]

private theorem left4 :
    sMatrix *ᵥ
        ![2679573757892823059474253435885, 947663452896404400944089887771] =
      ![19349801844066119501502710396899668522597, 1252445855637127083411058313378855185827] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two]

private theorem left5 :
    sMatrix *ᵥ
        ![19349801844066119501502710396899668522597,
          1252445855637127083411058313378855185827] =
      ![113911007063516266764563008453023415653416736232989,
        -86557604600251384887049798211016745608317148140565] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two]

private theorem left6 :
    sMatrix *ᵥ
        ![113911007063516266764563008453023415653416736232989,
          -86557604600251384887049798211016745608317148140565] =
      ![236819365469258070507983855565826756751487195531858532794645,
        -2115745880623819298578045314480142330692431489380635660803853] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two]

private theorem left7 :
    sMatrix *ᵥ
        ![236819365469258070507983855565826756751487195531858532794645,
          -2115745880623819298578045314480142330692431489380635660803853] =
      ![-8447056724983676696413959989820171642823851220453234289189099330939571,
        -37500113779536590832306356309395557047910775507618634482489900747329861] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two]

private theorem right1 :
    tMatrixᵀ *ᵥ
        ![94770, -53465] =
      ![72916858080, -40426035120] := by
  funext i
  fin_cases i <;> norm_num [tMatrix, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

private theorem right2 :
    tMatrixᵀ *ᵥ
        ![72916858080, -40426035120] =
      ![56009131601022720, -30351680013214080] := by
  funext i
  fin_cases i <;> norm_num [tMatrix, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

private theorem right3 :
    tMatrixᵀ *ᵥ
        ![56009131601022720, -30351680013214080] =
      ![42929490886232629524480, -22571857583469211806720] := by
  funext i
  fin_cases i <;> norm_num [tMatrix, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

private theorem right4 :
    tMatrixᵀ *ᵥ
        ![42929490886232629524480, -22571857583469211806720] =
      ![32813010888731563276924600320, -16567866553840392748034580480] := by
  funext i
  fin_cases i <;> norm_num [tMatrix, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

private theorem right5 :
    tMatrixᵀ *ᵥ
        ![32813010888731563276924600320, -16567866553840392748034580480] =
      ![24990153742499030875993079731322880, -11938186013639961129487647506104320] := by
  funext i
  fin_cases i <;> norm_num [tMatrix, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

private theorem right6 :
    sMatrixᵀ *ᵥ
        ![24990153742499030875993079731322880, -11938186013639961129487647506104320] =
      ![206262144857417166283117713075038695888650240,
        -88736184745873830918111911380485162346414080] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

private theorem right7 :
    sMatrixᵀ *ᵥ
        ![206262144857417166283117713075038695888650240,
          -88736184745873830918111911380485162346414080] =
      ![1647756910658371895400569314689414295069320157705666560,
        -564854338803097322948623433122210794644612636537978880] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

private theorem right8 :
    sMatrixᵀ *ᵥ
        ![1647756910658371895400569314689414295069320157705666560,
          -564854338803097322948623433122210794644612636537978880] =
      ![12359665582942792519767144069580516412148254634721818623168348160,
        -2049583439870681825171372717476471527560158917011126708582154240] := by
  funext i
  fin_cases i <;> norm_num [sMatrix, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

private theorem left_power : sMatrix ^ 7 *ᵥ ![5, 3] =
      ![-8447056724983676696413959989820171642823851220453234289189099330939571,
        -37500113779536590832306356309395557047910775507618634482489900747329861] := by
  rw [iterate_step, left1, iterate_step, left2, iterate_step, left3, iterate_step, left4,
    iterate_step, left5, iterate_step, left6, iterate_step, left7, pow_zero, one_mulVec]

private theorem right_first : tMatrixᵀ ^ 5 *ᵥ ![94770, -53465] =
      ![24990153742499030875993079731322880, -11938186013639961129487647506104320] := by
  rw [iterate_step, right1, iterate_step, right2, iterate_step, right3, iterate_step, right4,
    iterate_step, right5, pow_zero, one_mulVec]

private theorem right_second : sMatrixᵀ ^ 3 *ᵥ
        ![24990153742499030875993079731322880, -11938186013639961129487647506104320] =
      ![12359665582942792519767144069580516412148254634721818623168348160,
        -2049583439870681825171372717476471527560158917011126708582154240] := by
  rw [iterate_step, right6, iterate_step, right7, iterate_step, right8, pow_zero, one_mulVec]

private theorem pairing_neg :
    ((zeroUp * zeroDown) ^ 5 *ᵥ ((quarterStep * quarterStep) ^ 10 *ᵥ ![5, 3])) ⬝ᵥ
      (gram (1 / 4) (1 / 4) *ᵥ ![5, 3]) < 0 := by
  have g : gram (1 / 4) (1 / 4) *ᵥ ![5, 3] = (1 / 131072 : ℝ) • ![94770, -53465] := by
    rw [gram_quarter']
    funext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  have split : (tMatrix ^ 5 *ᵥ (sMatrix ^ 10 *ᵥ ![5, 3])) ⬝ᵥ ![94770, -53465] =
      (sMatrix ^ 7 *ᵥ ![5, 3]) ⬝ᵥ (sMatrixᵀ ^ 3 *ᵥ (tMatrixᵀ ^ 5 *ᵥ ![94770, -53465])) := by
    rw [dot_transfer, show sMatrix ^ 10 = sMatrix ^ 3 * sMatrix ^ 7 by rw [← pow_add],
      ← mulVec_mulVec, dot_transfer, transpose_pow, transpose_pow]
  have core : (tMatrix ^ 5 *ᵥ (sMatrix ^ 10 *ᵥ ![5, 3])) ⬝ᵥ ![94770, -53465] < 0 := by
    rw [split, left_power, right_first, right_second]
    norm_num [dotProduct, Fin.sum_univ_two]
  have e : ((zeroUp * zeroDown) ^ 5 *ᵥ ((quarterStep * quarterStep) ^ 10 *ᵥ ![5, 3])) ⬝ᵥ
      (gram (1 / 4) (1 / 4) *ᵥ ![5, 3]) = (1 / 1344040) ^ 5 * (1 / 28225680025) ^ 10 *
        (1 / 131072) * ((tMatrix ^ 5 *ᵥ (sMatrix ^ 10 *ᵥ ![5, 3])) ⬝ᵥ ![94770, -53465]) := by
    rw [quarter_return, zero_return, g, smul_pow, smul_pow, smul_mulVec, smul_mulVec, mulVec_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [e]
  exact mul_neg_of_pos_of_neg (by positivity) core

/-- The fixture is the word `retraces (-1/4) (1/4) 10 ++ retraces 0 (1/4) 5`, of length `30`, with
the centers `pairsLoop (-1/4) 0 (1/4) 10`, all in `[-1/4, 1/4]` and closing at `1/4`, and the
input `x = 5 • jumpField (1/4) 0 + 3 • jumpField (1/4) 1`, which `mesh (1/4)` fixes. For this
fixture `⟪wordMap w x, x⟫_ℝ < 0`, so `⟪wordMap w x, x⟫_ℝ < ‖wordMap w x‖ ^ 2` and the return is
not firmly nonexpansive at `x`, and the bound of `closed_read_le` with the read
`p = wordMap w x - x` in place of `read` fails. -/
theorem firm_fails_inside :
    let w := retraces (-1 / 4) (1 / 4) 10 ++ retraces 0 (1 / 4) 5
    let x := (5 : ℝ) • jumpField (1 / 4) 0 + (3 : ℝ) • jumpField (1 / 4) 1
    Visits centers mesh (pairsLoop (-1 / 4) 0 (1 / 4) 10) w ∧
      pairsLoop (-1 / 4) 0 (1 / 4) 10 w.length = 1 / 4 ∧ mesh (1 / 4) x = x ∧
      ⟪wordMap w x, x⟫_ℝ < 0 ∧ ⟪wordMap w x, x⟫_ℝ < ‖wordMap w x‖ ^ 2 ∧
      ¬ |⟪wordMap w x - x, wordMap w x - x⟫_ℝ| ≤
        ‖(Submodule.span ℝ (Set.range (jumpField (1 / 4)))).starProjection (wordMap w x - x)‖ *
          Real.sqrt (2 * loss w x) := by
  intro w x
  have input : x = ∑ j, (![5, 3] : Fin 2 → ℝ) j • jumpField (1 / 4) j := by
    simp [x, Fin.sum_univ_two]
  have word : wordMap w x = ∑ j, ((zeroUp * zeroDown) ^ 5 *ᵥ
      ((quarterStep * quarterStep) ^ 10 *ᵥ ![5, 3])) j • jumpField (1 / 4) j := by
    rw [wordMap_append, input,
      wordMap_retraces neg_quarter_mem quarter_mem _ _ quarter_step_down quarter_step_up,
      wordMap_retraces zero_center quarter_mem _ _ zero_step_down zero_step_up]
  have negative : ⟪wordMap w x, x⟫_ℝ < 0 := by
    rw [word, input, inner_sum_jumpField quarter_mem]
    exact pairing_neg
  have firm : ⟪wordMap w x, x⟫_ℝ < ‖wordMap w x‖ ^ 2 := by
    linarith [sq_nonneg ‖wordMap w x‖]
  have inSpan : wordMap w x - x ∈ Submodule.span ℝ (Set.range (jumpField (1 / 4))) := by
    rw [word, input, sum_sub_fields]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨visits, closed⟩ := visits_retraces (S := centers) (by norm_num [centers])
    (by norm_num [centers]) (by norm_num [centers]) 10 5 (s := -1 / 4) (t := 0) (a := 1 / 4)
  refine ⟨visits, closed, ?_, negative, firm, ?_⟩
  · rw [input]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_sup_right
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  · have pp : ⟪wordMap w x - x, wordMap w x - x⟫_ℝ =
        ‖wordMap w x‖ ^ 2 - 2 * ⟪wordMap w x, x⟫_ℝ + ‖x‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm x (wordMap w x)]
      ring
    have twice : 2 * loss w x = ‖x‖ ^ 2 - ‖wordMap w x‖ ^ 2 := word_loss w x
    have hL : 0 ≤ 2 * loss w x := by linarith [loss_nonnegative w x]
    have hp : 0 ≤ ⟪wordMap w x - x, wordMap w x - x⟫_ℝ := real_inner_self_nonneg
    have gap : 0 < ⟪wordMap w x - x, wordMap w x - x⟫_ℝ - 2 * loss w x := by
      rw [pp, twice]
      linarith
    have ppos : 0 < ⟪wordMap w x - x, wordMap w x - x⟫_ℝ := by linarith
    rw [Submodule.starProjection_eq_self_iff.mpr inSpan, norm_eq_sqrt,
      ← real_inner_self_eq_norm_sq, bound_iff_sq hp hL]
    intro h
    nlinarith [mul_pos ppos gap]

end Witness

end Max.DiamondStripModelFirmControls

/-- info: 'Max.DiamondStripModelFirmControls.firm_fails_inside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelFirmControls.firm_fails_inside

/-- info: 'Max.DiamondStripModelFirmControls.wordMap_retraces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelFirmControls.wordMap_retraces

/-- info: 'Max.DiamondStripModelFirmControls.visits_retraces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelFirmControls.visits_retraces
