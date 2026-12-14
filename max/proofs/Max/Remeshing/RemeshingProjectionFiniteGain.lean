import Max.Remeshing.RemeshingProjectionNested

/-! # Every word over a finite family obeys one read bound

Let `P : ι → Projection H` be letters and `E : Finset ι → H → H` maps. `MeetRegular P E b` asks
that every letter `P i` with `i ∈ A` fix every vector `E A z` (so `E A` maps into the meet of the
letters of `A`) and that `‖x - E A x‖ ≤ b * m` whenever `0 ≤ m` and `‖x - P i x‖ ≤ m` for every
`i ∈ A`. For a nonempty `A` the second condition says that the distance from `x` to `E A x` is at
most `b` times the largest distance from `x` to the ranges of the letters of `A`. For `A = ∅` it
forces `E ∅ x = x` (`MeetRegular.empty_fix`). It implies `0 ≤ b` (`MeetRegular.nonneg`), and if
`b < 1` every letter fixes every vector (`MeetRegular.fixes_of_lt_one`).

`firstVisit b 0 = 0` and `firstVisit b (j + 1) = b * (2 * firstVisit b j + 1)`. For `1 ≤ b`,
`firstVisit_ge` gives `b * (2 * b) ^ j ≤ firstVisit b (j + 1)`.

`dist_meet_le`: for every word `w : List ι` and every input `x`,
`‖x - E w.toFinset x‖ ≤ firstVisit b w.toFinset.card * √(2 * loss (w.map P) x)`. The proof reads
the letters in order and adds one factor at each first visit of a letter: the letters read before
fix `E A x`, so they move `x` by at most `2 * ‖x - E A x‖`, and the new letter costs one residual.
Repeated letters cost nothing, so the bound does not depend on the length of `w`.

`read_sq_le_of_regular`: every read `g` has
`⟪g, W x - x⟫_ℝ ^ 2 ≤ 4 * firstVisit b J.card ^ 2 * ‖g - E J g‖ ^ 2 * (2 * loss (w.map P) x)`
with `W = wordMap (w.map P)` and `J = w.toFinset`. `closed_read_sq_le_of_regular` replaces
`g - E J g` by `P a g - E J g` when `P a` fixes both `x` and `W x`. For a finite index type,
`finite_read_sq_le` and `finite_closed_read_sq_le` give the same bounds with the single constant
`4 * firstVisit b (Fintype.card ι) ^ 2` for every word of any length and order.

By `firstVisit_ge` the constant is exponential in the number of letters. Lean proves no lower
bound on the squared read of that size: the theorems show that the gain of a finite family is
finite, not what it is. Lean does not check that `E A` is the orthogonal projection onto the meet;
the theorems hold for every `E` that satisfies `MeetRegular`.
-/

namespace Max.RemeshingProjectionFiniteGain

open Function RemeshingProjectionCycle RemeshingProjectionNested
open scoped InnerProductSpace

set_option autoImplicit false

/-- `firstVisit b 0 = 0`, `firstVisit b (j + 1) = b * (2 * firstVisit b j + 1)`. -/
def firstVisit (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => b * (2 * firstVisit b j + 1)

theorem firstVisit_nonneg {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 ≤ firstVisit b j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    change 0 ≤ b * (2 * firstVisit b j + 1)
    positivity

theorem firstVisit_mono {b : ℝ} (hb : 1 ≤ b) : Monotone (firstVisit b) := by
  refine monotone_nat_of_le_succ fun j => ?_
  have h := firstVisit_nonneg (by linarith : (0 : ℝ) ≤ b) j
  change firstVisit b j ≤ b * (2 * firstVisit b j + 1)
  nlinarith

theorem firstVisit_ge {b : ℝ} (hb : 1 ≤ b) (j : ℕ) : b * (2 * b) ^ j ≤ firstVisit b (j + 1) := by
  induction j with
  | zero => simp [firstVisit]
  | succ j ih =>
    change b * (2 * b) ^ (j + 1) ≤ b * (2 * firstVisit b (j + 1) + 1)
    have h0 : 0 ≤ b := by linarith
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 2 * b)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [DecidableEq ι]

/-- `E A` maps into the meet of the letters of `A`, and `‖x - E A x‖ ≤ b * m` whenever `0 ≤ m`
bounds `‖x - P i x‖` for every `i ∈ A`. -/
structure MeetRegular (P : ι → Projection H) (E : Finset ι → H → H) (b : ℝ) : Prop where
  fix : ∀ (A : Finset ι), ∀ i ∈ A, ∀ z, P i (E A z) = E A z
  reg : ∀ (A : Finset ι) (x : H) (m : ℝ), 0 ≤ m → (∀ i ∈ A, ‖x - P i x‖ ≤ m) →
    ‖x - E A x‖ ≤ b * m

variable {P : ι → Projection H} {E : Finset ι → H → H} {b : ℝ}

omit [DecidableEq ι] in
theorem MeetRegular.nonneg (R : MeetRegular P E b) : 0 ≤ b := by
  have h := R.reg ∅ 0 1 zero_le_one (by simp)
  linarith [norm_nonneg ((0 : H) - E ∅ 0)]

omit [DecidableEq ι] in
theorem MeetRegular.empty_fix (R : MeetRegular P E b) (x : H) : E ∅ x = x := by
  have h := R.reg ∅ x 0 le_rfl (by simp)
  rw [mul_zero] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm

private theorem two_loss_append (u : List (Projection H)) (p : Projection H) (x : H) :
    2 * loss (u ++ [p]) x = 2 * loss u x + ‖wordMap u x - p (wordMap u x)‖ ^ 2 := by
  rw [word_loss, word_loss, wordMap_append, wordMap_single]
  linarith [p.pythagoras (wordMap u x)]

/-- If every letter of `w` fixes `z`, then `‖wordMap w x - x‖ ≤ 2 * ‖x - z‖`. -/
theorem displacement_le_of_fixed (w : List (Projection H)) (x z : H)
    (fixed : ∀ p ∈ w, p z = z) : ‖wordMap w x - x‖ ≤ 2 * ‖x - z‖ := by
  have e : wordMap w x - x = wordMap w (x - z) - (x - z) := by
    rw [map_sub, wordMap_fixes w z fixed]
    abel
  rw [e]
  calc ‖wordMap w (x - z) - (x - z)‖ ≤ ‖wordMap w (x - z)‖ + ‖x - z‖ := norm_sub_le _ _
    _ ≤ ‖x - z‖ + ‖x - z‖ := by linarith [wordMap_contraction w (x - z)]
    _ = 2 * ‖x - z‖ := by ring

omit [DecidableEq ι] in
private theorem fixes_of_subset (R : MeetRegular P E b) (A : Finset ι) (u : List ι)
    (sub : ∀ j ∈ u, j ∈ A) (z : H) : ∀ p ∈ u.map P, p (E A z) = E A z := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  exact R.fix A j (sub j hj) z

/-- For every word `w` and every input `x`,
`‖x - E w.toFinset x‖ ≤ firstVisit b w.toFinset.card * √(2 * loss (w.map P) x)`. -/
theorem dist_meet_le (R : MeetRegular P E b) (w : List ι) (x : H) :
    ‖x - E w.toFinset x‖ ≤ firstVisit b w.toFinset.card * Real.sqrt (2 * loss (w.map P) x) := by
  have hb := R.nonneg
  induction w using List.reverseRecOn with
  | nil =>
    have h := R.reg ∅ x 0 le_rfl (by simp)
    simp only [List.toFinset_nil, Finset.card_empty, firstVisit, zero_mul]
    simpa using h
  | append_singleton u i ih =>
    set A := u.toFinset
    set L := wordMap (u.map P) x
    set D := 2 * loss ((u ++ [i]).map P) x
    have hD : D = 2 * loss (u.map P) x + ‖L - P i L‖ ^ 2 := by
      simp only [D, List.map_append, List.map_singleton]
      exact two_loss_append _ _ x
    have hDu : Real.sqrt (2 * loss (u.map P) x) ≤ Real.sqrt D :=
      Real.sqrt_le_sqrt (by rw [hD]; nlinarith [sq_nonneg ‖L - P i L‖])
    have h0 := firstVisit_nonneg hb A.card
    have ihD : ‖x - E A x‖ ≤ firstVisit b A.card * Real.sqrt D :=
      ih.trans (mul_le_mul_of_nonneg_left hDu h0)
    by_cases hi : i ∈ A
    · have hset : (u ++ [i]).toFinset = A := by
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hi)]
      rw [hset]
      exact ihD
    · have hset : (u ++ [i]).toFinset = insert i A := by
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.union_comm, Finset.insert_eq]
      have hcard : (insert i A).card = A.card + 1 := Finset.card_insert_of_notMem hi
      rw [hset, hcard]
      have sD := Real.sqrt_nonneg D
      have resid : ‖L - P i L‖ ≤ Real.sqrt D := by
        rw [← Real.sqrt_sq (norm_nonneg (L - P i L))]
        exact Real.sqrt_le_sqrt (by rw [hD]; linarith [loss_nonnegative (u.map P) x])
      have move : ‖L - x‖ ≤ 2 * ‖x - E A x‖ :=
        displacement_le_of_fixed _ x _
          (fixes_of_subset R A u (fun j hj => List.mem_toFinset.mpr hj) x)
      set m := 2 * (firstVisit b A.card * Real.sqrt D) + Real.sqrt D
      have hm : 0 ≤ m := by positivity
      have dists : ∀ k ∈ insert i A, ‖x - P k x‖ ≤ m := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkA
        · have r1 := (P k).residual_le_of_fixed x (P k L) ((P k).idempotent L)
          have r2 : ‖x - P k L‖ ≤ ‖x - L‖ + ‖L - P k L‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          rw [norm_sub_rev] at move
          linarith
        · have r1 := (P k).residual_le_of_fixed x (E A x) (R.fix A k hkA x)
          have : 0 ≤ firstVisit b A.card * Real.sqrt D := mul_nonneg h0 sD
          linarith
      have key := R.reg (insert i A) x m hm dists
      calc ‖x - E (insert i A) x‖ ≤ b * m := key
        _ = firstVisit b (A.card + 1) * Real.sqrt D := by
          simp only [m, firstVisit]
          ring

private theorem inner_sq_le (g v : H) : ⟪g, v⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := abs_real_inner_le_norm g v
  calc ⟪g, v⟫_ℝ ^ 2 = |⟪g, v⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖g‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ‖g‖ ^ 2 * ‖v‖ ^ 2 := by ring

private theorem read_sq_le_of_shift (R : MeetRegular P E b) (w : List ι) (x g' : H)
    (g : H) (e : ⟪g, wordMap (w.map P) x - x⟫_ℝ = ⟪g', wordMap (w.map P) x - x⟫_ℝ) :
    ⟪g, wordMap (w.map P) x - x⟫_ℝ ^ 2 ≤
      4 * firstVisit b w.toFinset.card ^ 2 * ‖g'‖ ^ 2 * (2 * loss (w.map P) x) := by
  set J := w.toFinset
  have dist := dist_meet_le R w x
  have move : ‖wordMap (w.map P) x - x‖ ≤ 2 * ‖x - E J x‖ :=
    displacement_le_of_fixed _ x _ (fixes_of_subset R J w (fun j hj => List.mem_toFinset.mpr hj) x)
  have hl := loss_nonnegative (w.map P) x
  have sq : ‖wordMap (w.map P) x - x‖ ^ 2 ≤
      4 * firstVisit b J.card ^ 2 * (2 * loss (w.map P) x) := by
    have h1 : ‖wordMap (w.map P) x - x‖ ≤ 2 * (firstVisit b J.card *
        Real.sqrt (2 * loss (w.map P) x)) := move.trans (by linarith)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hs : Real.sqrt (2 * loss (w.map P) x) ^ 2 = 2 * loss (w.map P) x :=
      Real.sq_sqrt (by linarith)
    calc _ ≤ (2 * (firstVisit b J.card * Real.sqrt (2 * loss (w.map P) x))) ^ 2 := h2
      _ = 4 * firstVisit b J.card ^ 2 * Real.sqrt (2 * loss (w.map P) x) ^ 2 := by ring
      _ = _ := by rw [hs]
  rw [e]
  calc ⟪g', wordMap (w.map P) x - x⟫_ℝ ^ 2 ≤ ‖g'‖ ^ 2 * ‖wordMap (w.map P) x - x‖ ^ 2 :=
        inner_sq_le _ _
    _ ≤ ‖g'‖ ^ 2 * (4 * firstVisit b J.card ^ 2 * (2 * loss (w.map P) x)) :=
        mul_le_mul_of_nonneg_left sq (sq_nonneg _)
    _ = _ := by ring

private theorem shift_meet (R : MeetRegular P E b) (w : List ι) (g x : H) :
    ⟪g, wordMap (w.map P) x - x⟫_ℝ = ⟪g - E w.toFinset g, wordMap (w.map P) x - x⟫_ℝ := by
  rw [inner_sub_left, real_inner_comm (wordMap (w.map P) x - x) (E w.toFinset g),
    displacement_orthogonal _ x _
      (fixes_of_subset R _ w (fun j hj => List.mem_toFinset.mpr hj) g), sub_zero]

/-- Every read `g` has `⟪g, W x - x⟫_ℝ ^ 2 ≤
4 * firstVisit b J.card ^ 2 * ‖g - E J g‖ ^ 2 * (2 * loss (w.map P) x)`, where
`W = wordMap (w.map P)` and `J = w.toFinset`. -/
theorem read_sq_le_of_regular (R : MeetRegular P E b) (w : List ι) (g x : H) :
    ⟪g, wordMap (w.map P) x - x⟫_ℝ ^ 2 ≤
      4 * firstVisit b w.toFinset.card ^ 2 * ‖g - E w.toFinset g‖ ^ 2 *
        (2 * loss (w.map P) x) :=
  read_sq_le_of_shift R w x _ g (shift_meet R w g x)

/-- If `P a` fixes `x` and `W x`, every read `g` has `⟪g, W x - x⟫_ℝ ^ 2 ≤
4 * firstVisit b J.card ^ 2 * ‖P a g - E J g‖ ^ 2 * (2 * loss (w.map P) x)`. -/
theorem closed_read_sq_le_of_regular (R : MeetRegular P E b) (w : List ι) (a : ι) (g x : H)
    (start : P a x = x) (finish : P a (wordMap (w.map P) x) = wordMap (w.map P) x) :
    ⟪g, wordMap (w.map P) x - x⟫_ℝ ^ 2 ≤
      4 * firstVisit b w.toFinset.card ^ 2 * ‖P a g - E w.toFinset g‖ ^ 2 *
        (2 * loss (w.map P) x) := by
  refine read_sq_le_of_shift R w x _ g ?_
  have fix : P a (wordMap (w.map P) x - x) = wordMap (w.map P) x - x := by
    rw [map_sub, finish, start]
  rw [shift_meet R w g x, inner_sub_left, inner_sub_left, ← fix, ← (P a).symmetric, fix]

omit [DecidableEq ι] in
theorem MeetRegular.fixes_of_lt_one (R : MeetRegular P E b) (hb : b < 1) (i : ι) (x : H) :
    P i x = x := by
  have r1 := (P i).residual_le_of_fixed x (E {i} x) (R.fix {i} i (Finset.mem_singleton_self i) x)
  have r2 := R.reg {i} x ‖x - P i x‖ (norm_nonneg _) (by simp)
  have h : ‖x - P i x‖ = 0 := by nlinarith [norm_nonneg (x - P i x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h)).symm

private theorem finite_of_word [Fintype ι] (R : MeetRegular P E b) (w : List ι) (x : H) (C : ℝ)
    (hC : 0 ≤ C) (g : H)
    (word : ⟪g, wordMap (w.map P) x - x⟫_ℝ ^ 2 ≤
      4 * firstVisit b w.toFinset.card ^ 2 * C * (2 * loss (w.map P) x)) :
    ⟪g, wordMap (w.map P) x - x⟫_ℝ ^ 2 ≤
      4 * firstVisit b (Fintype.card ι) ^ 2 * C * (2 * loss (w.map P) x) := by
  have hl := loss_nonnegative (w.map P) x
  by_cases hb : 1 ≤ b
  · have m := firstVisit_mono hb (Finset.card_le_univ w.toFinset)
    have h0 := firstVisit_nonneg (by linarith : (0 : ℝ) ≤ b) w.toFinset.card
    have sq := pow_le_pow_left₀ h0 m 2
    refine word.trans ?_
    gcongr
  · have fixed : wordMap (w.map P) x = x :=
      wordMap_fixes _ x fun p hp => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
        exact R.fixes_of_lt_one (not_le.mp hb) j x
    rw [fixed, sub_self, inner_zero_right]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- For a finite index type, every read `g`, every word `w` of any length and order, and every
input `x`: `⟪g, W x - x⟫_ℝ ^ 2 ≤
4 * firstVisit b (Fintype.card ι) ^ 2 * ‖g - E J g‖ ^ 2 * (2 * loss (w.map P) x)`. -/
theorem finite_read_sq_le [Fintype ι] (R : MeetRegular P E b) (w : List ι) (g x : H) :
    ⟪g, wordMap (w.map P) x - x⟫_ℝ ^ 2 ≤
      4 * firstVisit b (Fintype.card ι) ^ 2 * ‖g - E w.toFinset g‖ ^ 2 *
        (2 * loss (w.map P) x) :=
  finite_of_word R w x _ (sq_nonneg _) g (read_sq_le_of_regular R w g x)

/-- For a finite index type, if `P a` fixes `x` and `W x`, every read `g` has
`⟪g, W x - x⟫_ℝ ^ 2 ≤
4 * firstVisit b (Fintype.card ι) ^ 2 * ‖P a g - E J g‖ ^ 2 * (2 * loss (w.map P) x)`. -/
theorem finite_closed_read_sq_le [Fintype ι] (R : MeetRegular P E b) (w : List ι) (a : ι)
    (g x : H) (start : P a x = x) (finish : P a (wordMap (w.map P) x) = wordMap (w.map P) x) :
    ⟪g, wordMap (w.map P) x - x⟫_ℝ ^ 2 ≤
      4 * firstVisit b (Fintype.card ι) ^ 2 * ‖P a g - E w.toFinset g‖ ^ 2 *
        (2 * loss (w.map P) x) :=
  finite_of_word R w x _ (sq_nonneg _) g (closed_read_sq_le_of_regular R w a g x start finish)

end Max.RemeshingProjectionFiniteGain

/-- info: 'Max.RemeshingProjectionFiniteGain.dist_meet_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGain.dist_meet_le

/-- info: 'Max.RemeshingProjectionFiniteGain.read_sq_le_of_regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGain.read_sq_le_of_regular

/-- info: 'Max.RemeshingProjectionFiniteGain.finite_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGain.finite_read_sq_le

/-- info: 'Max.RemeshingProjectionFiniteGain.finite_closed_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGain.finite_closed_read_sq_le
