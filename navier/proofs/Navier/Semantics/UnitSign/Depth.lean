import Navier.Semantics.UnitSign.Elevation

/-! F6: for `r_k = 4^k (3X - 1)^2 + 1` at the native degree `2`, the dyadic leaf holding the
non-dyadic point `1/3` passes exactly from depth `k + 1` on. A uniform tiling therefore
needs `2^(k+1)` leaves, while an adaptive tiling along the binary expansion of `1/3`
needs `k + 2`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

theorem third_square_eq : (3 * X - 1 : ℝ[X]) ^ 2 = C 9 * X ^ 2 + C (-6) * X + C 1 := by
  simp only [map_neg, map_one, map_ofNat]
  ring

theorem thirdFamily_eq (k : ℕ) :
    C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1 =
      C (4 ^ k * 9) * X ^ 2 + C (4 ^ k * -6) * X + C (4 ^ k * 1 + 1) := by
  rw [third_square_eq, lifted_quadratic]

theorem thirdFamily_degree (k : ℕ) :
    (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1).natDegree ≤ 2 := by
  compute_degree

theorem thirdFamily_eval (k : ℕ) (u : ℝ) :
    (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1).eval u = 4 ^ k * (3 * u - 1) ^ 2 + 1 := by
  simp

/-- The middle coefficient on `[a, a + w]`. -/
theorem thirdFamily_middle (k : ℕ) (a w : ℝ) :
    restricted 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) a w 1 =
      1 + 9 * 4 ^ k * (a - 1 / 3) * (a + w - 1 / 3) := by
  rw [restricted_middle, thirdFamily_eq, quadratic_coeff_zero, quadratic_coeff_one,
    quadratic_coeff_two]
  ring

/-- The test at degree `2` is decided by the middle coefficient. -/
theorem thirdFamily_passes (k : ℕ) (a w : ℝ) :
    Passes 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) a w ↔
      0 ≤ 1 + 9 * 4 ^ k * (a - 1 / 3) * (a + w - 1 / 3) := by
  constructor
  · intro h
    rw [← thirdFamily_middle]
    exact h.1 1
  · intro h
    exact passes_two (thirdFamily_degree k) (by rw [thirdFamily_eval]; positivity)
      (by rwa [thirdFamily_middle]) (by rw [thirdFamily_eval]; positivity)

/-- An interval whose interior misses `1/3` passes at degree `2`. -/
theorem thirdFamily_far (k : ℕ) {a w : ℝ} (hw : 0 ≤ w) (h : a + w ≤ 1 / 3 ∨ 1 / 3 ≤ a) :
    Passes 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) a w := by
  rw [thirdFamily_passes]
  have hA : (0 : ℝ) < 4 ^ k := by positivity
  have hprod : 0 ≤ (a - 1 / 3) * (a + w - 1 / 3) := by
    rcases h with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- A dyadic leaf holding `1/3` in its interior has it at relative offset `1/3` or `2/3`. -/
theorem third_offset (l : Leaf) (h : (1 / 3 : ℝ) ∈ Set.Ioo l.low l.high) :
    (1 / 3 - l.low) * (l.low + l.width - 1 / 3) = 2 / 9 * l.width ^ 2 := by
  rw [Leaf.high_eq] at h
  simp only [Leaf.low, Leaf.width] at h ⊢
  have hp : (0 : ℝ) < 2 ^ l.depth := by positivity
  obtain ⟨h1, h2⟩ := h
  rw [div_lt_iff₀ hp] at h1
  rw [lt_div_iff₀ hp] at h2
  have n1 : 3 * l.index < 2 ^ l.depth := by
    have : ((3 * l.index : ℕ) : ℝ) < ((2 ^ l.depth : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have n2 : 2 ^ l.depth < 3 * l.index + 3 := by
    have : ((2 ^ l.depth : ℕ) : ℝ) < ((3 * l.index + 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hcases : 2 ^ l.depth = 3 * l.index + 1 ∨ 2 ^ l.depth = 3 * l.index + 2 := by omega
  rcases hcases with e | e <;>
  · have e' : (2 : ℝ) ^ l.depth = ((2 ^ l.depth : ℕ) : ℝ) := by push_cast; rfl
    rw [e', e]
    push_cast
    field_simp
    ring

/-- F6, leaf law: a dyadic leaf whose interior holds `1/3` has middle coefficient
`1 - 2 * 4^k / 4^depth`. -/
theorem thirdFamily_leaf_middle (k : ℕ) (l : Leaf) (h : (1 / 3 : ℝ) ∈ Set.Ioo l.low l.high) :
    restricted 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) l.low l.width 1 =
      1 - 2 * 4 ^ k / 4 ^ l.depth := by
  rw [thirdFamily_middle]
  have ho := third_offset l h
  have hw : l.width ^ 2 = 1 / 4 ^ l.depth := by
    simp only [Leaf.width, div_pow, one_pow]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have : (l.low - 1 / 3) * (l.low + l.width - 1 / 3) = -(2 / 9 * l.width ^ 2) := by
    rw [← ho]
    ring
  rw [mul_assoc, this, hw]
  ring

/-- F6, depth law: a dyadic leaf whose interior holds `1/3` passes for `r_k` at degree `2`
exactly when its depth is at least `k + 1`. -/
theorem thirdFamily_leaf_passes (k : ℕ) (l : Leaf) (h : (1 / 3 : ℝ) ∈ Set.Ioo l.low l.high) :
    LeafPositive 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) l ↔ k + 1 ≤ l.depth := by
  unfold LeafPositive
  rw [thirdFamily_passes, ← thirdFamily_middle, thirdFamily_leaf_middle k l h]
  have hq : (0 : ℝ) < 4 ^ l.depth := by positivity
  rw [sub_nonneg, div_le_one hq]
  constructor
  · intro hle
    by_contra hlt
    have hpow : (4 : ℝ) ^ l.depth ≤ 4 ^ k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0 : ℝ) < 4 ^ k := by positivity
    linarith
  · intro hle
    have hpow : (4 : ℝ) ^ (k + 1) ≤ 4 ^ l.depth := pow_le_pow_right₀ (by norm_num) hle
    rw [pow_succ] at hpow
    have : (0 : ℝ) < 4 ^ k := by positivity
    linarith

/-- F6 over any dyadic covering: some passing leaf has depth at least `k + 1`. -/
theorem thirdFamily_depth (k : ℕ) {leaves : List Leaf}
    (hcover : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ l ∈ leaves, u ∈ Set.Icc l.low l.high)
    (hpass : ∀ l ∈ leaves, LeafPositive 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) l) :
    ∃ l ∈ leaves, k + 1 ≤ l.depth := by
  obtain ⟨l, hl, hu⟩ := hcover (1 / 3) ⟨by norm_num, by norm_num⟩
  have hlow : l.low ≠ 1 / 3 := fun h => third_not_dyadic l.index l.depth h.symm
  have hhigh : l.high ≠ 1 / 3 := by
    rw [Leaf.high_eq]
    intro h
    exact third_not_dyadic (l.index + 1) l.depth (by rw [← h]; push_cast; ring)
  have hin : (1 / 3 : ℝ) ∈ Set.Ioo l.low l.high :=
    ⟨lt_of_le_of_ne hu.1 hlow, lt_of_le_of_ne hu.2 hhigh.symm⟩
  exact ⟨l, hl, (thirdFamily_leaf_passes k l hin).mp (hpass l hl)⟩

/-- F6, uniform tilings: a passing uniform tiling has depth at least `k + 1`, hence at least
`2^(k+1)` leaves. -/
theorem thirdFamily_uniform (k D : ℕ)
    (hpass : ∀ l ∈ uniform D, LeafPositive 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) l) :
    k + 1 ≤ D ∧ 2 ^ (k + 1) ≤ (uniform D).length := by
  obtain ⟨l, hl, hd⟩ := thirdFamily_depth k (uniform_tiling D).covers hpass
  have hD : k + 1 ≤ D := (mem_uniform.mp hl).1 ▸ hd
  exact ⟨hD, uniform_length D ▸ Nat.pow_le_pow_right (by norm_num) hD⟩

/-- Leaves of the binary path towards `1/3` below the node `(depth, index)`. The flag says
whether `1/3` sits at relative offset `1/3` (`true`) or `2/3` (`false`) of the node. -/
def towardThird : ℕ → Bool → ℕ → ℕ → List Leaf
  | 0, _, depth, index => [⟨depth, index⟩]
  | steps + 1, true, depth, index =>
      towardThird steps false (depth + 1) (2 * index) ++ [⟨depth + 1, 2 * index + 1⟩]
  | steps + 1, false, depth, index =>
      ⟨depth + 1, 2 * index⟩ :: towardThird steps true (depth + 1) (2 * index + 1)

theorem towardThird_length (steps : ℕ) (flag : Bool) (depth index : ℕ) :
    (towardThird steps flag depth index).length = steps + 1 := by
  induction steps generalizing flag depth index with
  | zero => rfl
  | succ steps ih => cases flag <;> simp [towardThird, ih]

theorem child_left (depth index : ℕ) :
    ((2 * index : ℕ) : ℝ) / 2 ^ (depth + 1) = (index : ℝ) / 2 ^ depth := by
  rw [pow_succ]
  push_cast
  field_simp

theorem child_right (depth index : ℕ) :
    ((2 * index + 1 + 1 : ℕ) : ℝ) / 2 ^ (depth + 1) =
      ((index + 1 : ℕ) : ℝ) / 2 ^ depth := by
  rw [pow_succ]
  push_cast
  field_simp
  ring

theorem towardThird_contiguous (steps : ℕ) (flag : Bool) (depth index : ℕ) :
    Contiguous ((index : ℝ) / 2 ^ depth) (towardThird steps flag depth index)
      (((index + 1 : ℕ) : ℝ) / 2 ^ depth) := by
  induction steps generalizing flag depth index with
  | zero => exact ⟨rfl, by rw [Leaf.high_eq]; push_cast; rfl⟩
  | succ steps ih =>
    cases flag
    · refine ⟨(child_left depth index).symm ▸ rfl, ?_⟩
      have h := ih true (depth + 1) (2 * index + 1)
      rw [child_right] at h
      convert h using 1
      rw [Leaf.high_eq]
      push_cast
      ring
    · have h := ih false (depth + 1) (2 * index)
      rw [child_left] at h
      refine h.append ⟨?_, ?_⟩
      · simp only [Leaf.low]
      · show Leaf.high _ = _
        rw [Leaf.high_eq, ← child_right]
        push_cast
        ring

theorem towardThird_tiling (k : ℕ) : DyadicTiling (towardThird (k + 1) true 0 0) := by
  have h := towardThird_contiguous (k + 1) true 0 0
  simpa [DyadicTiling] using h

/-- The position invariant of a node on the path. -/
def ThirdAt (flag : Bool) (depth index : ℕ) : Prop :=
  (1 / 3 : ℝ) = (index + if flag then 1 / 3 else 2 / 3) / 2 ^ depth

theorem towardThird_pass (k steps : ℕ) (flag : Bool) (depth index : ℕ)
    (hat : ThirdAt flag depth index) (hdeep : k + 1 ≤ depth + steps) :
    ∀ l ∈ towardThird steps flag depth index,
      LeafPositive 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) l := by
  induction steps generalizing flag depth index with
  | zero =>
    intro l hl
    simp only [towardThird, List.mem_singleton] at hl
    subst hl
    have hp : (0 : ℝ) < 2 ^ depth := by positivity
    have hin :
        (1 / 3 : ℝ) ∈ Set.Ioo (Leaf.low ⟨depth, index⟩) (Leaf.high ⟨depth, index⟩) := by
      rw [Leaf.high_eq, hat]
      simp only [Leaf.low]
      constructor
      · apply div_lt_div_of_pos_right _ hp
        split_ifs <;> norm_num
      · apply div_lt_div_of_pos_right _ hp
        split_ifs <;> norm_num
    exact (thirdFamily_leaf_passes k _ hin).mpr (by simpa using hdeep)
  | succ steps ih =>
    have hp : (0 : ℝ) < 2 ^ (depth + 1) := by positivity
    have hp' : (0 : ℝ) < 2 ^ depth := by positivity
    intro l hl
    cases flag
    · simp only [towardThird, List.mem_cons] at hl
      rcases hl with rfl | hl
      · apply thirdFamily_far k (Leaf.width_pos _).le
        left
        rw [← Leaf.high, Leaf.high_eq, hat]
        simp only [Bool.false_eq_true, if_false]
        rw [pow_succ, div_le_div_iff₀ (by positivity) hp']
        push_cast
        nlinarith
      · refine ih true (depth + 1) (2 * index + 1) ?_ (by omega) l hl
        unfold ThirdAt at hat ⊢
        simp only [if_true, Bool.false_eq_true, if_false] at hat ⊢
        conv_lhs => rw [hat]
        rw [pow_succ]
        push_cast
        field_simp
        ring
    · simp only [towardThird, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · refine ih false (depth + 1) (2 * index) ?_ (by omega) l hl
        unfold ThirdAt at hat ⊢
        simp only [if_true, Bool.false_eq_true, if_false] at hat ⊢
        conv_lhs => rw [hat]
        rw [pow_succ]
        push_cast
        field_simp
      · apply thirdFamily_far k (Leaf.width_pos _).le
        right
        rw [hat]
        simp only [Leaf.low, if_true]
        rw [pow_succ, div_le_div_iff₀ hp' (by positivity)]
        push_cast
        nlinarith

/-- F6, adaptive tilings: `k + 2` dyadic leaves certify `r_k` at the native degree `2`. -/
theorem thirdFamily_adaptive (k : ℕ) :
    ∃ leaves : List Leaf, DyadicTiling leaves ∧ leaves.length = k + 2 ∧
      ∀ l ∈ leaves, LeafPositive 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) l :=
  ⟨towardThird (k + 1) true 0 0, towardThird_tiling k, towardThird_length _ _ _ _,
    towardThird_pass k (k + 1) true 0 0 (by norm_num [ThirdAt]) (by omega)⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.thirdFamily_leaf_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.thirdFamily_leaf_middle

/-- info: 'Navier.Semantics.UnitSign.thirdFamily_leaf_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.thirdFamily_leaf_passes

/-- info: 'Navier.Semantics.UnitSign.thirdFamily_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.thirdFamily_depth

/-- info: 'Navier.Semantics.UnitSign.thirdFamily_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.thirdFamily_uniform

/-- info: 'Navier.Semantics.UnitSign.thirdFamily_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.thirdFamily_adaptive
