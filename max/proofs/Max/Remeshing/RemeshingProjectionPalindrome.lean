import Max.Remeshing.RemeshingProjectionReturnControls

/-! # Palindromic projection words and firm blocks

A word `l` of orthogonal projectors with `l.reverse = l` is a palindrome. Its word map `W`
satisfies `⟪W x, y⟫_ℝ = ⟪x, W y⟫_ℝ` (`palindrome_symmetric`), and `palindrome_firm` gives
`‖W x‖ ^ 2 ≤ ⟪x, W x⟫_ℝ` for every input `x`, with no other hypothesis. With `read_le_of_firm`,
every read `g` has `|⟪g, W x - x⟫_ℝ| ≤ ‖g‖ * √(2 * loss l x)` (`palindrome_read_le`). The words
`u ++ u.reverse` and `u ++ [p] ++ u.reverse` are palindromes (`append_reverse_palindrome`,
`append_singleton_reverse_palindrome`), so is `u ++ l ++ u.reverse` when `l` is one
(`nest_palindrome`), and so is `repeatBlock l n` (`repeatBlock_palindrome`).

For a palindrome `l` and a projector `p₀` with `p₀ x = x`, the closed word `l ++ [p₀]` has
`wordMap (l ++ [p₀]) x = wordMap (p₀ :: (l ++ [p₀])) x`, and `p₀ :: (l ++ [p₀])` is a palindrome,
so `closed_palindrome_firm` and `closed_palindrome_read_le` hold at `x`. The effective retrace
`path ++ [tip] ++ path.reverse ++ [base]` of `Max.RemeshingProjectionCycle.retrace` has this
shape. The hypothesis `p₀ x = x` cannot be dropped (`base_needed`). Without the trailing `p₀`,
`palindrome_firm` needs no hypothesis on `x`.

`FirmBlocks ws x` says that each block of the list of words `ws`, applied in turn from `x`, is
firmly nonexpansive at its own input. Then `blocks_displacement_le` gives
`‖W x - x‖ ≤ √b * √(2 * loss ws.flatten x)` for `W = wordMap ws.flatten` and `b = ws.length`,
`blocks_read_le` gives `|⟪g, W x - x⟫_ℝ| ≤ √b * ‖g‖ * √(2 * loss ws.flatten x)` for every read
`g`, and if `x` and `W x` lie in a subspace `K` with an orthogonal projection,
`blocks_read_le_of_mem` gives the same bound with `‖K.starProjection g‖` in place of `‖g‖`. Words
that are palindromes satisfy `FirmBlocks` at every input (`firmBlocks_of_palindromes`,
`palindromes_read_le_of_mem`).

The controls live in three-dimensional Euclidean space, where `planeXZ`, `planeXY` and
`planeDiag` project onto the planes `y = 0`, `z = 0` and `x = y`. In `base_needed` the palindrome
`[planeXZ, planeXZ]` followed by `planeDiag` sends `x = (1, -1, 0)`, which `planeDiag` does not
fix, to `(1/2, 1/2, 0)`; the word is not firmly nonexpansive at `x`, and the read
`g = (-1/2, 3/2, 0)` has `‖g‖ * √(2 * loss) < |⟪g, W x - x⟫_ℝ|`. In `two_palindromes_fail` the
palindromes `blockOne = [planeXY, planeXZ, planeXY]` and `blockTwo = [planeXY, planeDiag,
planeXY]` satisfy `FirmBlocks` at the same `x`, which lies in the plane `K` given by `z = 0`;
their concatenation sends `x` to `(1/2, 1/2, 0)` in `K`, and the same read, which lies in `K`,
has `‖K.starProjection g‖ * √(2 * loss) < |⟪g, W x - x⟫_ℝ|`. So the factor `√b` of
`blocks_read_le_of_mem` cannot be replaced by `1` at `b = 2`, and a concatenation of two
different palindromes need not satisfy the bound with constant one.
-/

namespace Max.RemeshingProjectionPalindrome

open RemeshingProjectionCycle RemeshingProjectionPowers RemeshingProjectionReturnControls
open RemeshingProjectionConeOrderControls
open scoped InnerProductSpace

set_option autoImplicit false

section Palindromes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A word equal to its reversal has a symmetric word map. -/
theorem palindrome_symmetric (l : List (Projection H)) (pal : l.reverse = l) (x y : H) :
    ⟪wordMap l x, y⟫_ℝ = ⟪x, wordMap l y⟫_ℝ := by
  rw [wordMap_reverse_inner, pal]

private theorem projection_firm (p : Projection H) (x : H) : ‖p x‖ ^ 2 ≤ ⟪x, p x⟫_ℝ := by
  have h : ⟪p x, p x⟫_ℝ = ⟪x, p (p x)⟫_ℝ := p.symmetric x (p x)
  have i : p (p x) = p x := p.idempotent x
  rw [i] at h
  rw [← real_inner_self_eq_norm_sq, h]

private theorem palindrome_firm_of_length (n : ℕ) : ∀ l : List (Projection H), l.length ≤ n →
    l.reverse = l → ∀ x : H, ‖wordMap l x‖ ^ 2 ≤ ⟪x, wordMap l x⟫_ℝ := by
  induction n with
  | zero =>
    intro l hl _ x
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl), wordMap_nil, real_inner_self_eq_norm_sq]
  | succ n ih =>
    intro l hl pal x
    match l, hl, pal with
    | [], _, _ => rw [wordMap_nil, real_inner_self_eq_norm_sq]
    | [p], _, _ => exact projection_firm p x
    | p :: q :: r, hl, pal =>
      obtain ⟨m, z, e⟩ : ∃ m z, q :: r = m ++ [z] :=
        ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil q r)).symm⟩
      rw [e] at hl pal ⊢
      have hm : m.length ≤ n := by
        simp only [List.length_cons, List.length_append] at hl
        omega
      have split : z = p ∧ m.reverse ++ [p] = m ++ [z] := by simpa using pal
      obtain ⟨hz, hpal⟩ := split
      rw [hz] at hpal ⊢
      have mpal : m.reverse = m := List.append_cancel_right hpal
      rw [wordMap_cons, wordMap_append, wordMap_single]
      exact (p.sq_contraction _).trans
        ((ih m hm mpal (p x)).trans_eq (p.symmetric x (wordMap m (p x))))

/-- Every word equal to its reversal is firmly nonexpansive at every input. -/
theorem palindrome_firm (l : List (Projection H)) (pal : l.reverse = l) (x : H) :
    ‖wordMap l x‖ ^ 2 ≤ ⟪x, wordMap l x⟫_ℝ :=
  palindrome_firm_of_length l.length l le_rfl pal x

/-- For a word equal to its reversal, every read `g` and every input `x`,
`|⟪g, wordMap l x - x⟫_ℝ| ≤ ‖g‖ * √(2 * loss l x)`. -/
theorem palindrome_read_le (l : List (Projection H)) (pal : l.reverse = l) (g x : H) :
    |⟪g, wordMap l x - x⟫_ℝ| ≤ ‖g‖ * Real.sqrt (2 * loss l x) :=
  read_le_of_firm l g x (palindrome_firm l pal x)

/-- `u ++ u.reverse` is a palindrome. -/
theorem append_reverse_palindrome (u : List (Projection H)) :
    (u ++ u.reverse).reverse = u ++ u.reverse := by
  simp

/-- `u ++ [p] ++ u.reverse` is a palindrome. -/
theorem append_singleton_reverse_palindrome (u : List (Projection H)) (p : Projection H) :
    (u ++ [p] ++ u.reverse).reverse = u ++ [p] ++ u.reverse := by
  simp

/-- If `l` is a palindrome, so is `u ++ l ++ u.reverse`. -/
theorem nest_palindrome (u l : List (Projection H)) (pal : l.reverse = l) :
    (u ++ l ++ u.reverse).reverse = u ++ l ++ u.reverse := by
  simp [pal]

/-- If `l` is a palindrome, so is `repeatBlock l n` for every `n`. -/
theorem repeatBlock_palindrome (l : List (Projection H)) (pal : l.reverse = l) (n : ℕ) :
    (repeatBlock l n).reverse = repeatBlock l n := by
  rw [repeatBlock, List.reverse_flatten, List.map_replicate, pal, List.reverse_replicate]

/-- If `l` is a palindrome and `p₀ x = x`, then the closed word `l ++ [p₀]` is firmly
nonexpansive at `x`. -/
theorem closed_palindrome_firm (l : List (Projection H)) (pal : l.reverse = l)
    (p₀ : Projection H) (x : H) (base : p₀ x = x) :
    ‖wordMap (l ++ [p₀]) x‖ ^ 2 ≤ ⟪x, wordMap (l ++ [p₀]) x⟫_ℝ := by
  have e : wordMap (l ++ [p₀]) x = wordMap (p₀ :: (l ++ [p₀])) x := by
    rw [wordMap_cons, base]
  rw [e]
  exact palindrome_firm _ (by simp [pal]) x

/-- If `l` is a palindrome and `p₀ x = x`, then every read `g` has
`|⟪g, wordMap (l ++ [p₀]) x - x⟫_ℝ| ≤ ‖g‖ * √(2 * loss (l ++ [p₀]) x)`. -/
theorem closed_palindrome_read_le (l : List (Projection H)) (pal : l.reverse = l)
    (p₀ : Projection H) (g x : H) (base : p₀ x = x) :
    |⟪g, wordMap (l ++ [p₀]) x - x⟫_ℝ| ≤ ‖g‖ * Real.sqrt (2 * loss (l ++ [p₀]) x) :=
  read_le_of_firm _ g x (closed_palindrome_firm l pal p₀ x base)

end Palindromes

section Blocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Each block of `ws`, applied in turn from `x`, is firmly nonexpansive at its own input:
`‖wordMap w y‖ ^ 2 ≤ ⟪y, wordMap w y⟫_ℝ` where `y` is the output of the earlier blocks. -/
def FirmBlocks : List (List (Projection H)) → H → Prop
  | [], _ => True
  | w :: ws, x => ‖wordMap w x‖ ^ 2 ≤ ⟪x, wordMap w x⟫_ℝ ∧ FirmBlocks ws (wordMap w x)

/-- Palindromic blocks are firmly nonexpansive at every input. -/
theorem firmBlocks_of_palindromes :
    ∀ (ws : List (List (Projection H))), (∀ w ∈ ws, w.reverse = w) → ∀ x : H, FirmBlocks ws x
  | [], _, _ => trivial
  | w :: ws, pal, x =>
    ⟨palindrome_firm w (pal w (List.mem_cons_self ..)) x,
      firmBlocks_of_palindromes ws (fun v hv => pal v (List.mem_cons_of_mem _ hv)) _⟩

/-- The loss of a concatenation is the sum of the losses of its parts. -/
theorem loss_append (u v : List (Projection H)) (x : H) :
    loss (u ++ v) x = loss u x + loss v (wordMap u x) := by
  have a := word_loss (u ++ v) x
  have b := word_loss u x
  have c := word_loss v (wordMap u x)
  rw [wordMap_append] at a
  linarith

private theorem sq_add_le {a S b c C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hac : a ^ 2 ≤ c) (hSC : S ^ 2 ≤ b * C) : (a + S) ^ 2 ≤ (b + 1) * (c + C) := by
  have cross : 2 * a * S ≤ b * c + C := by
    rcases hb.eq_or_lt with h | h
    · subst h
      have h2 : S ^ 2 = 0 := le_antisymm (by simpa using hSC) (sq_nonneg S)
      rw [(pow_eq_zero_iff two_ne_zero).mp h2]
      linarith
    · have key : b * (2 * a * S) ≤ b * (b * c + C) := by
        nlinarith [sq_nonneg (b * a - S), mul_nonneg (mul_nonneg hb hb) (sub_nonneg.2 hac)]
      exact le_of_mul_le_mul_left key h
  nlinarith [hac, cross, hSC]

/-- If every block of `ws` is firmly nonexpansive at its own input, then
`‖wordMap ws.flatten x - x‖ ≤ √(ws.length) * √(2 * loss ws.flatten x)`. -/
theorem blocks_displacement_le (ws : List (List (Projection H))) (x : H)
    (firm : FirmBlocks ws x) :
    ‖wordMap ws.flatten x - x‖ ≤ Real.sqrt ws.length * Real.sqrt (2 * loss ws.flatten x) := by
  have key : ∀ (ws : List (List (Projection H))) (x : H), FirmBlocks ws x →
      ∃ S : ℝ, 0 ≤ S ∧ ‖wordMap ws.flatten x - x‖ ≤ S ∧
        S ^ 2 ≤ ws.length * (2 * loss ws.flatten x) := by
    intro ws
    induction ws with
    | nil => intro x _; exact ⟨0, le_rfl, by simp, by simp⟩
    | cons w ws ih =>
      intro x firm
      obtain ⟨hw, rest⟩ := firm
      obtain ⟨S, hS0, hS, hS2⟩ := ih (wordMap w x) rest
      have step : ‖wordMap w x - x‖ ^ 2 ≤ 2 * loss w x := by
        rw [word_loss, norm_sub_sq_real, real_inner_comm x (wordMap w x)]
        linarith
      refine ⟨‖wordMap w x - x‖ + S, by positivity, ?_, ?_⟩
      · rw [List.flatten_cons, wordMap_append]
        calc ‖wordMap ws.flatten (wordMap w x) - x‖
            ≤ ‖wordMap ws.flatten (wordMap w x) - wordMap w x‖ + ‖wordMap w x - x‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖wordMap w x - x‖ + S := by linarith
      · rw [List.flatten_cons, loss_append, List.length_cons]
        push_cast
        have hC := loss_nonnegative ws.flatten (wordMap w x)
        exact (sq_add_le (Nat.cast_nonneg ws.length) (by linarith) step hS2).trans_eq (by ring)
  obtain ⟨S, hS0, hS, hS2⟩ := key ws x firm
  calc ‖wordMap ws.flatten x - x‖ ≤ S := hS
    _ = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS0).symm
    _ ≤ Real.sqrt (ws.length * (2 * loss ws.flatten x)) := Real.sqrt_le_sqrt hS2
    _ = Real.sqrt ws.length * Real.sqrt (2 * loss ws.flatten x) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _

/-- If every block of `ws` is firmly nonexpansive at its own input, every read `g` has
`|⟪g, wordMap ws.flatten x - x⟫_ℝ| ≤ √(ws.length) * ‖g‖ * √(2 * loss ws.flatten x)`. -/
theorem blocks_read_le (ws : List (List (Projection H))) (g x : H) (firm : FirmBlocks ws x) :
    |⟪g, wordMap ws.flatten x - x⟫_ℝ| ≤
      Real.sqrt ws.length * ‖g‖ * Real.sqrt (2 * loss ws.flatten x) := by
  calc |⟪g, wordMap ws.flatten x - x⟫_ℝ| ≤ ‖g‖ * ‖wordMap ws.flatten x - x‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖g‖ * (Real.sqrt ws.length * Real.sqrt (2 * loss ws.flatten x)) :=
        mul_le_mul_of_nonneg_left (blocks_displacement_le ws x firm) (norm_nonneg g)
    _ = _ := by ring

/-- If every block of `ws` is firmly nonexpansive at its own input and both `x` and
`wordMap ws.flatten x` lie in `K`, every read `g` has
`|⟪g, wordMap ws.flatten x - x⟫_ℝ| ≤ √(ws.length) * ‖K.starProjection g‖ *
√(2 * loss ws.flatten x)`. -/
theorem blocks_read_le_of_mem (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (ws : List (List (Projection H))) (g x : H) (firm : FirmBlocks ws x) (start : x ∈ K)
    (finish : wordMap ws.flatten x ∈ K) :
    |⟪g, wordMap ws.flatten x - x⟫_ℝ| ≤
      Real.sqrt ws.length * ‖K.starProjection g‖ * Real.sqrt (2 * loss ws.flatten x) := by
  have e : ⟪g, wordMap ws.flatten x - x⟫_ℝ =
      ⟪K.starProjection g, wordMap ws.flatten x - x⟫_ℝ := by
    have h := K.starProjection_inner_eq_zero g _ (K.sub_mem finish start)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h
  rw [e]
  exact blocks_read_le ws _ x firm

/-- For `b` palindromic blocks with `x` and `wordMap ws.flatten x` in `K`, every read `g` has
`|⟪g, wordMap ws.flatten x - x⟫_ℝ| ≤ √b * ‖K.starProjection g‖ * √(2 * loss ws.flatten x)`. -/
theorem palindromes_read_le_of_mem (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (ws : List (List (Projection H))) (pal : ∀ w ∈ ws, w.reverse = w) (g x : H) (start : x ∈ K)
    (finish : wordMap ws.flatten x ∈ K) :
    |⟪g, wordMap ws.flatten x - x⟫_ℝ| ≤
      Real.sqrt ws.length * ‖K.starProjection g‖ * Real.sqrt (2 * loss ws.flatten x) :=
  blocks_read_le_of_mem K ws g x (firmBlocks_of_palindromes ws pal x) start finish

end Blocks

section Controls

private theorem sqrt_mul_lt {E L r : ℝ} (hE : 0 ≤ E) (hL : 0 ≤ L) (h : E * L < r ^ 2) :
    Real.sqrt E * Real.sqrt L < |r| := by
  rw [← Real.sqrt_mul hE, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (mul_nonneg hE hL) h

private theorem unitY : ⟪vec3 0 1 0, vec3 0 1 0⟫_ℝ ≠ 0 := by
  rw [vec3_inner]; norm_num

private theorem unitZ : ⟪vec3 0 0 1, vec3 0 0 1⟫_ℝ ≠ 0 := by
  rw [vec3_inner]; norm_num

private theorem slant : ⟪vec3 1 (-1) 0, vec3 1 (-1) 0⟫_ℝ ≠ 0 := by
  rw [vec3_inner]; norm_num

/-- The projector onto the plane `y = 0`. -/
noncomputable def planeXZ : Projection Space := hyperplane (vec3 0 1 0) unitY

/-- The projector onto the plane `z = 0`. -/
noncomputable def planeXY : Projection Space := hyperplane (vec3 0 0 1) unitZ

/-- The projector onto the plane `x = y`. -/
noncomputable def planeDiag : Projection Space := hyperplane (vec3 1 (-1) 0) slant

theorem planeXZ_apply (a b c : ℝ) : planeXZ (vec3 a b c) = vec3 a 0 c := by
  simp only [planeXZ, hyperplane_apply, vec3_inner, vec3_smul, vec3_sub]
  congr 1 <;> ring

theorem planeXY_apply (a b c : ℝ) : planeXY (vec3 a b c) = vec3 a b 0 := by
  simp only [planeXY, hyperplane_apply, vec3_inner, vec3_smul, vec3_sub]
  congr 1 <;> ring

theorem planeDiag_apply (a b c : ℝ) :
    planeDiag (vec3 a b c) = vec3 ((a + b) / 2) ((a + b) / 2) c := by
  simp only [planeDiag, hyperplane_apply, vec3_inner, vec3_smul, vec3_sub]
  congr 1 <;> ring

/-- The plane `z = 0`, the orthogonal complement of `(0, 0, 1)`. -/
noncomputable def floorPlane : Submodule ℝ Space := (ℝ ∙ vec3 0 0 1)ᗮ

theorem vec3_mem_floorPlane (a b : ℝ) : vec3 a b 0 ∈ floorPlane := by
  rw [floorPlane, Submodule.mem_orthogonal_singleton_iff_inner_right, vec3_inner]
  ring

private theorem violation (W : List (Projection Space)) (image : wordMap W (vec3 1 (-1) 0) =
    vec3 (1 / 2) (1 / 2) 0) :
    ‖vec3 (-1 / 2) (3 / 2) 0‖ * Real.sqrt (2 * loss W (vec3 1 (-1) 0)) <
      |⟪vec3 (-1 / 2) (3 / 2) 0, wordMap W (vec3 1 (-1) 0) - vec3 1 (-1) 0⟫_ℝ| := by
  have energy : 2 * loss W (vec3 1 (-1) 0) = 3 / 2 := by
    rw [word_loss, image, vec3_norm_sq, vec3_norm_sq]
    norm_num
  have read : ⟪vec3 (-1 / 2) (3 / 2) 0, wordMap W (vec3 1 (-1) 0) - vec3 1 (-1) 0⟫_ℝ = 5 / 2 := by
    rw [image, vec3_sub, vec3_inner]
    norm_num
  have size : ‖vec3 (-1 / 2) (3 / 2) 0‖ = Real.sqrt (5 / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), vec3_norm_sq]
    norm_num
  rw [energy, read, size]
  exact sqrt_mul_lt (by norm_num) (by norm_num) (by norm_num)

/-- The palindrome `[planeXZ, planeXZ]` followed by `planeDiag`, at `x = (1, -1, 0)`, which
`planeDiag` sends to `(0, 0, 0)`: the word map sends `x` to `(1/2, 1/2, 0)`, so
`⟪x, W x⟫_ℝ < ‖W x‖ ^ 2`, and the read `(-1/2, 3/2, 0)` has
`‖(-1/2, 3/2, 0)‖ * √(2 * loss) < |⟪(-1/2, 3/2, 0), W x - x⟫_ℝ|`; as a single block the word
breaks the bound of `blocks_read_le`. So `closed_palindrome_firm` and
`closed_palindrome_read_le` fail without `p₀ x = x`, and `blocks_read_le` fails without
`FirmBlocks` for the single block `[planeXZ, planeXZ, planeDiag]`. -/
theorem base_needed :
    [planeXZ, planeXZ].reverse = [planeXZ, planeXZ] ∧
      planeDiag (vec3 1 (-1) 0) = vec3 0 0 0 ∧
      wordMap ([planeXZ, planeXZ] ++ [planeDiag]) (vec3 1 (-1) 0) = vec3 (1 / 2) (1 / 2) 0 ∧
      ⟪vec3 1 (-1) 0, wordMap ([planeXZ, planeXZ] ++ [planeDiag]) (vec3 1 (-1) 0)⟫_ℝ <
        ‖wordMap ([planeXZ, planeXZ] ++ [planeDiag]) (vec3 1 (-1) 0)‖ ^ 2 ∧
      ‖vec3 (-1 / 2) (3 / 2) 0‖ *
          Real.sqrt (2 * loss ([planeXZ, planeXZ] ++ [planeDiag]) (vec3 1 (-1) 0)) <
        |⟪vec3 (-1 / 2) (3 / 2) 0,
          wordMap ([planeXZ, planeXZ] ++ [planeDiag]) (vec3 1 (-1) 0) - vec3 1 (-1) 0⟫_ℝ| ∧
      ¬ (|⟪vec3 (-1 / 2) (3 / 2) 0,
          wordMap [[planeXZ, planeXZ, planeDiag]].flatten (vec3 1 (-1) 0) - vec3 1 (-1) 0⟫_ℝ| ≤
        Real.sqrt [[planeXZ, planeXZ, planeDiag]].length * ‖vec3 (-1 / 2) (3 / 2) 0‖ *
          Real.sqrt (2 * loss [[planeXZ, planeXZ, planeDiag]].flatten (vec3 1 (-1) 0))) := by
  have image : wordMap ([planeXZ, planeXZ] ++ [planeDiag]) (vec3 1 (-1) 0) =
      vec3 (1 / 2) (1 / 2) 0 := by
    simp only [List.cons_append, List.nil_append, wordMap_cons, wordMap_nil, planeXZ_apply,
      planeDiag_apply]
    norm_num
  have zero : planeDiag (vec3 1 (-1) 0) = vec3 0 0 0 := by
    rw [planeDiag_apply]
    norm_num
  have flat : [[planeXZ, planeXZ, planeDiag]].flatten = [planeXZ, planeXZ] ++ [planeDiag] := rfl
  refine ⟨rfl, zero, image, ?_, violation _ image, ?_⟩
  · rw [image, vec3_inner, vec3_norm_sq]
    norm_num
  · rw [flat, List.length_singleton, Nat.cast_one, Real.sqrt_one, one_mul, not_le]
    exact violation _ image

/-- The palindrome `[planeXY, planeXZ, planeXY]`. -/
noncomputable def blockOne : List (Projection Space) := [planeXY, planeXZ, planeXY]

/-- The palindrome `[planeXY, planeDiag, planeXY]`. -/
noncomputable def blockTwo : List (Projection Space) := [planeXY, planeDiag, planeXY]

/-- `blockOne` and `blockTwo` are palindromes, so `[blockOne, blockTwo]` satisfies `FirmBlocks`
at `x = (1, -1, 0)`; `x` and its image `(1/2, 1/2, 0)` lie in the plane `z = 0`, as does the read
`g = (-1/2, 3/2, 0)`, and `‖K.starProjection g‖ * √(2 * loss (blockOne ++ blockTwo) x)` is less
than `|⟪g, W x - x⟫_ℝ|` for `K` that plane and `W = wordMap (blockOne ++ blockTwo)`. -/
theorem two_palindromes_fail :
    blockOne.reverse = blockOne ∧ blockTwo.reverse = blockTwo ∧
      [blockOne, blockTwo].flatten = blockOne ++ blockTwo ∧
      FirmBlocks [blockOne, blockTwo] (vec3 1 (-1) 0) ∧
      vec3 1 (-1) 0 ∈ floorPlane ∧
      wordMap (blockOne ++ blockTwo) (vec3 1 (-1) 0) = vec3 (1 / 2) (1 / 2) 0 ∧
      wordMap (blockOne ++ blockTwo) (vec3 1 (-1) 0) ∈ floorPlane ∧
      floorPlane.starProjection (vec3 (-1 / 2) (3 / 2) 0) = vec3 (-1 / 2) (3 / 2) 0 ∧
      ‖floorPlane.starProjection (vec3 (-1 / 2) (3 / 2) 0)‖ *
          Real.sqrt (2 * loss (blockOne ++ blockTwo) (vec3 1 (-1) 0)) <
        |⟪vec3 (-1 / 2) (3 / 2) 0,
          wordMap (blockOne ++ blockTwo) (vec3 1 (-1) 0) - vec3 1 (-1) 0⟫_ℝ| := by
  have palOne : blockOne.reverse = blockOne := rfl
  have palTwo : blockTwo.reverse = blockTwo := rfl
  have image : wordMap (blockOne ++ blockTwo) (vec3 1 (-1) 0) = vec3 (1 / 2) (1 / 2) 0 := by
    simp only [blockOne, blockTwo, List.cons_append, List.nil_append, wordMap_cons, wordMap_nil,
      planeXY_apply, planeXZ_apply, planeDiag_apply]
    norm_num
  have fixed : floorPlane.starProjection (vec3 (-1 / 2) (3 / 2) 0) = vec3 (-1 / 2) (3 / 2) 0 :=
    Submodule.starProjection_eq_self_iff.mpr (vec3_mem_floorPlane _ _)
  refine ⟨palOne, palTwo, by simp, firmBlocks_of_palindromes _ ?_ _, vec3_mem_floorPlane _ _,
    image, image ▸ vec3_mem_floorPlane _ _, fixed, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact palOne
    · exact palTwo
  · rw [fixed]
    exact violation _ image

end Controls

end Max.RemeshingProjectionPalindrome

/-- info: 'Max.RemeshingProjectionPalindrome.palindrome_firm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPalindrome.palindrome_firm

/-- info: 'Max.RemeshingProjectionPalindrome.closed_palindrome_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPalindrome.closed_palindrome_read_le

/-- info: 'Max.RemeshingProjectionPalindrome.blocks_read_le_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPalindrome.blocks_read_le_of_mem

/-- info: 'Max.RemeshingProjectionPalindrome.base_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPalindrome.base_needed

/-- info: 'Max.RemeshingProjectionPalindrome.two_palindromes_fail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPalindrome.two_palindromes_fail
