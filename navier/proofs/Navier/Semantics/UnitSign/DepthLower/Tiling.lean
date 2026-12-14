import Navier.Semantics.UnitSign.DepthLower.Leaf

/-! Counting leaves of a dyadic tiling, and the single-branch tiling toward a point.

A tiling with a leaf of depth `D` has at least `D + 1` leaves: halve the cell that holds the
leaf. A leaf straddling the midpoint of a cell inside that cell is the cell itself, so the
chain splits at the midpoint, the half holding the leaf is tiled with one level less to go,
and the other half needs at least one leaf. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

namespace DepthLower

theorem leaf_low_lt_high (l : Leaf) : l.low < l.high := by
  rw [Leaf.high]
  linarith [l.width_pos]

/-- A chain runs forward and stays inside its ends. -/
theorem contiguous_le {s e : ℝ} {leaves : List Leaf} (h : Contiguous s leaves e) :
    s ≤ e ∧ ∀ l ∈ leaves, s ≤ l.low ∧ l.high ≤ e := by
  induction leaves generalizing s with
  | nil => exact ⟨le_of_eq h, by simp⟩
  | cons l rest ih =>
    obtain ⟨hl, hrest⟩ := h
    obtain ⟨hle, hall⟩ := ih hrest
    have hw := leaf_low_lt_high l
    refine ⟨by linarith, fun l' hl' => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact ⟨hl.ge, hle⟩
    · have := hall l' hl'
      exact ⟨by linarith [this.1], this.2⟩

theorem contiguous_self {s : ℝ} {leaves : List Leaf} (h : Contiguous s leaves s) :
    leaves = [] := by
  cases leaves with
  | nil => rfl
  | cons l rest =>
    obtain ⟨hl, hrest⟩ := h
    have := (contiguous_le hrest).1
    have := leaf_low_lt_high l
    linarith

/-- A point of `[s, e]` is a joint of the chain or lies inside one of its leaves. -/
theorem contiguous_split {s e p : ℝ} {leaves : List Leaf} (h : Contiguous s leaves e)
    (hs : s ≤ p) (he : p ≤ e) :
    (∃ left right, leaves = left ++ right ∧ Contiguous s left p ∧ Contiguous p right e) ∨
      ∃ pre l suf, leaves = pre ++ l :: suf ∧ Contiguous s pre l.low ∧
        Contiguous l.high suf e ∧ l.low < p ∧ p < l.high := by
  induction leaves generalizing s with
  | nil =>
    have hse : s = e := h
    exact Or.inl ⟨[], [], rfl, le_antisymm hs (hse ▸ he), le_antisymm he (hse ▸ hs)⟩
  | cons l rest ih =>
    obtain ⟨hl, hrest⟩ := h
    by_cases hp : p = s
    · subst hp
      exact Or.inl ⟨[], l :: rest, rfl, rfl, hl, hrest⟩
    by_cases hlt : p < l.high
    · exact Or.inr ⟨[], l, rest, rfl, hl.symm, hrest,
        hl ▸ lt_of_le_of_ne hs (Ne.symm hp), hlt⟩
    rcases ih hrest (not_lt.mp hlt) with ⟨left, right, rfl, h1, h2⟩ |
        ⟨pre, M, suf, rfl, h1, h2, h3, h4⟩
    · exact Or.inl ⟨l :: left, right, rfl, ⟨hl, h1⟩, h2⟩
    · exact Or.inr ⟨l :: pre, M, suf, rfl, ⟨hl, h1⟩, h2, h3, h4⟩

/-- A leaf inside the cell `(k, u)` whose interior holds the midpoint is the cell. -/
theorem straddle_eq {k u : ℕ} {M : Leaf} (hlo : (u : ℝ) / 2 ^ k ≤ M.low)
    (hhi : M.high ≤ ((u + 1 : ℕ) : ℝ) / 2 ^ k)
    (h1 : M.low < ((2 * u + 1 : ℕ) : ℝ) / 2 ^ (k + 1))
    (h2 : ((2 * u + 1 : ℕ) : ℝ) / 2 ^ (k + 1) < M.high) :
    M.depth = k ∧ M.low = (u : ℝ) / 2 ^ k ∧ M.high = ((u + 1 : ℕ) : ℝ) / 2 ^ k := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hdk : M.depth ≤ k := by
    by_contra hlt
    obtain ⟨j, hj⟩ : ∃ j, M.depth = k + 1 + j := ⟨M.depth - (k + 1), by omega⟩
    rw [Leaf.high_eq] at h2
    simp only [Leaf.low] at h1
    have e : (2 : ℝ) ^ M.depth = 2 ^ (k + 1) * 2 ^ j := by rw [hj, pow_add]
    rw [e] at h1 h2
    have hk1 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hj0 : (0 : ℝ) < 2 ^ j := by positivity
    rw [div_lt_div_iff₀ (by positivity) hk1] at h1
    rw [div_lt_div_iff₀ hk1 (by positivity)] at h2
    have a1 : (M.index : ℝ) < (2 * u + 1 : ℕ) * 2 ^ j := by nlinarith
    have a2 : ((2 * u + 1 : ℕ) : ℝ) * 2 ^ j < M.index + 1 := by nlinarith
    have b1 : M.index < (2 * u + 1) * 2 ^ j := by exact_mod_cast a1
    have b2 : (2 * u + 1) * 2 ^ j < M.index + 1 := by exact_mod_cast a2
    omega
  have hwidth : M.width ≤ 1 / 2 ^ k := by
    have : M.high = M.low + M.width := rfl
    have e : ((u + 1 : ℕ) : ℝ) / 2 ^ k = (u : ℝ) / 2 ^ k + 1 / 2 ^ k := by push_cast; ring
    linarith
  have hkd : k ≤ M.depth := by
    simp only [Leaf.width] at hwidth
    rw [div_le_div_iff₀ (by positivity) hk, one_mul, one_mul] at hwidth
    have : 2 ^ k ≤ 2 ^ M.depth := by exact_mod_cast hwidth
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hd : M.depth = k := le_antisymm hdk hkd
  have hw : M.width = 1 / 2 ^ k := by simp only [Leaf.width, hd]
  have hhigh : M.high = M.low + 1 / 2 ^ k := by rw [← hw]; rfl
  have e : ((u + 1 : ℕ) : ℝ) / 2 ^ k = (u : ℝ) / 2 ^ k + 1 / 2 ^ k := by push_cast; ring
  have hlow : M.low = (u : ℝ) / 2 ^ k := by linarith
  exact ⟨hd, hlow, by rw [hhigh, hlow, e]⟩

/-- A chain tiling the cell `(k, u)` with a leaf of depth `k + n` has at least `n + 1`
leaves. -/
theorem cell_length (n : ℕ) :
    ∀ (k u : ℕ) (leaves : List Leaf),
      Contiguous ((u : ℝ) / 2 ^ k) leaves (((u + 1 : ℕ) : ℝ) / 2 ^ k) →
        ∀ L ∈ leaves, L.depth = k + n → n + 1 ≤ leaves.length := by
  induction n with
  | zero =>
    intro k u leaves _ L hL _
    exact List.length_pos_of_mem hL
  | succ n ih =>
    intro k u leaves h L hL hd
    have hk1 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hs : (u : ℝ) / 2 ^ k < ((2 * u + 1 : ℕ) : ℝ) / 2 ^ (k + 1) := by
      rw [← child_left k u]
      exact div_lt_div_of_pos_right (by push_cast; linarith) hk1
    have he : ((2 * u + 1 : ℕ) : ℝ) / 2 ^ (k + 1) < ((u + 1 : ℕ) : ℝ) / 2 ^ k := by
      rw [← child_right k u]
      exact div_lt_div_of_pos_right (by push_cast; linarith) hk1
    rcases contiguous_split h hs.le he.le with ⟨left, right, rfl, h1, h2⟩ |
        ⟨pre, M, suf, rfl, h1, h2, h3, h4⟩
    · have hleft : left ≠ [] := by
        rintro rfl
        exact hs.ne (h1 : _ = _)
      have hright : right ≠ [] := by
        rintro rfl
        exact he.ne (h2 : _ = _)
      rw [List.length_append]
      rcases List.mem_append.mp hL with hL | hL
      · rw [← child_left k u] at h1
        have := ih (k + 1) (2 * u) left h1 L hL (by omega)
        have := List.length_pos_of_ne_nil hright
        omega
      · rw [← child_right k u] at h2
        have := ih (k + 1) (2 * u + 1) right h2 L hL (by omega)
        have := List.length_pos_of_ne_nil hleft
        omega
    · have hb := (contiguous_le h).2 M (by simp)
      obtain ⟨hMd, hMlo, hMhi⟩ := straddle_eq hb.1 hb.2 h3 h4
      rw [hMlo] at h1
      rw [hMhi] at h2
      rw [contiguous_self h1, contiguous_self h2] at hL
      rw [List.nil_append, List.mem_singleton] at hL
      subst hL
      omega

/-- The single branch toward `x` below the node `(depth, index)`: at each step the child
holding `x` (the right one on a tie) is refined and its sibling is kept as a leaf. -/
def toward (x : ℝ) : ℕ → ℕ → ℕ → List Leaf
  | 0, depth, index => [⟨depth, index⟩]
  | steps + 1, depth, index =>
      if x * 2 ^ (depth + 1) < 2 * index + 1 then
        toward x steps (depth + 1) (2 * index) ++ [⟨depth + 1, 2 * index + 1⟩]
      else ⟨depth + 1, 2 * index⟩ :: toward x steps (depth + 1) (2 * index + 1)

theorem toward_length (x : ℝ) (steps depth index : ℕ) :
    (toward x steps depth index).length = steps + 1 := by
  induction steps generalizing depth index with
  | zero => rfl
  | succ steps ih =>
    simp only [toward]
    split_ifs <;> simp [ih]

theorem toward_contiguous (x : ℝ) (steps depth index : ℕ) :
    Contiguous ((index : ℝ) / 2 ^ depth) (toward x steps depth index)
      (((index + 1 : ℕ) : ℝ) / 2 ^ depth) := by
  induction steps generalizing depth index with
  | zero => exact ⟨rfl, by rw [Leaf.high_eq]; push_cast; rfl⟩
  | succ steps ih =>
    simp only [toward]
    split_ifs
    · have h := ih (depth + 1) (2 * index)
      rw [child_left] at h
      refine h.append ⟨?_, ?_⟩
      · simp only [Leaf.low]
      · show Leaf.high _ = _
        rw [Leaf.high_eq, ← child_right]
        push_cast
        ring
    · refine ⟨(child_left depth index).symm ▸ rfl, ?_⟩
      have h := ih (depth + 1) (2 * index + 1)
      rw [child_right] at h
      convert h using 1
      rw [Leaf.high_eq]
      push_cast
      ring

/-- Every leaf of the branch is the final leaf, of depth `depth + steps` and holding `x`, or
lies on one side of `x`. -/
theorem toward_cases (x : ℝ) (steps depth index : ℕ)
    (hx : x ∈ Set.Icc ((index : ℝ) / 2 ^ depth) (((index + 1 : ℕ) : ℝ) / 2 ^ depth)) :
    ∀ l ∈ toward x steps depth index,
      (l.depth = depth + steps ∧ x ∈ Set.Icc l.low l.high) ∨
        x ≤ l.low ∨ l.high ≤ x := by
  induction steps generalizing depth index with
  | zero =>
    intro l hl
    simp only [toward, List.mem_singleton] at hl
    subst hl
    refine Or.inl ⟨rfl, hx.1, ?_⟩
    rw [Leaf.high_eq]
    exact_mod_cast hx.2
  | succ steps ih =>
    intro l hl
    have hp : (0 : ℝ) < 2 ^ (depth + 1) := by positivity
    have hmid : (((2 * index + 1 : ℕ) : ℝ)) / 2 ^ (depth + 1) =
        (2 * index + 1 : ℝ) / 2 ^ (depth + 1) := by push_cast; rfl
    simp only [toward] at hl
    split_ifs at hl with hlt
    · rw [← lt_div_iff₀ hp] at hlt
      rcases List.mem_append.mp hl with hl | hl
      · have hx' : x ∈ Set.Icc (((2 * index : ℕ) : ℝ) / 2 ^ (depth + 1))
            (((2 * index + 1 : ℕ) : ℝ) / 2 ^ (depth + 1)) := by
          rw [child_left, hmid]
          exact ⟨hx.1, hlt.le⟩
        rcases ih (depth + 1) (2 * index) hx' l hl with ⟨hd, hin⟩ | hside
        · exact Or.inl ⟨by omega, hin⟩
        · exact Or.inr hside
      · rw [List.mem_singleton] at hl
        subst hl
        refine Or.inr (Or.inl ?_)
        simp only [Leaf.low]
        push_cast
        exact hlt.le
    · have hlt : (((2 * index + 1 : ℕ) : ℝ)) / 2 ^ (depth + 1) ≤ x := by
        rw [hmid, div_le_iff₀ hp]
        exact not_lt.mp hlt
      rcases List.mem_cons.mp hl with rfl | hl
      · refine Or.inr (Or.inr ?_)
        rw [Leaf.high_eq]
        push_cast at hlt ⊢
        exact hlt
      · have hx' : x ∈ Set.Icc (((2 * index + 1 : ℕ) : ℝ) / 2 ^ (depth + 1))
            (((2 * index + 1 + 1 : ℕ) : ℝ) / 2 ^ (depth + 1)) := by
          rw [child_right]
          exact ⟨hlt, hx.2⟩
        rcases ih (depth + 1) (2 * index + 1) hx' l hl with ⟨hd, hin⟩ | hside
        · exact Or.inl ⟨by omega, hin⟩
        · exact Or.inr hside

end DepthLower

open DepthLower

/-- Leaf count: a dyadic tiling with a leaf of depth `D` has at least `D + 1` leaves,
one for that leaf and one in each sibling interval along its branch. -/
theorem tiling_depth_succ_le_length {leaves : List Leaf} (h : DyadicTiling leaves) {l : Leaf}
    (hl : l ∈ leaves) : l.depth + 1 ≤ leaves.length := by
  refine cell_length l.depth 0 0 leaves ?_ l hl (by omega)
  simpa [DyadicTiling] using h

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.tiling_depth_succ_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tiling_depth_succ_le_length

/-- info: 'Navier.Semantics.UnitSign.DepthLower.toward_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.DepthLower.toward_cases
