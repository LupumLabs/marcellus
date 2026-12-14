import Navier.HangingFaceFlux.WordLattice.Split

/-! W8, arithmetic only: nothing here reads a kernel. Four children are indexed by `Fin 4` in the
order lower left, lower right, upper right, upper left, and `0` is the guard child.
`guardLast a i` is `share a 4` read at index `(i + 3) % 4`: the guard child holds `a / 4` and the
`a % 4` extra units go to the lower right, upper right and upper left children in that order.

Proved: `guardLast_zero`, `guardLast_one`, `guardLast_two`, `guardLast_three`, `guardLast_eq`,
`guardLast_sum`, `guardLast_of_dvd`, `guardLast_contact_iff`, `guardLast_balanced`,
`guardLast_zero_le`, `guardLast_mono`, `guardLast_mono_iff`, `guardLast_nonneg`,
`guardLast_le_two_pow`, `guardLast_le`, `guardLast_range_iff`, `guardLast_deviation`,
`guardLast_near`, `guardLast_distance`, `guardLast_sum_sq_le`, `no_symmetric_monotone_quota_low`,
`no_symmetric_monotone_quota`. Controls, with the rules `symQuota`, `guardOnly`, `floorOnly`:
`guardLast_hypothesis_controls`, `guardLast_le_attained`, `guardLast_near_attained`,
`guard_first_control`, `symmetric_quota_nonmono`, `quota_hypothesis_controls`. -/

namespace Navier.HangingFaceFlux.WordLattice

open Finset

/-- The guard-last split of `a` over four children: child `i` takes the share at index
`(i + 3) % 4`. -/
def guardLast (a : ℤ) (i : Fin 4) : ℤ :=
  share a 4 ⟨((i : ℕ) + 3) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The guard child holds the floor share. -/
theorem guardLast_zero (a : ℤ) : guardLast a 0 = a / 4 := share_four_three a

/-- The lower right child holds `(a + 3) / 4`. -/
theorem guardLast_one (a : ℤ) : guardLast a 1 = (a + 3) / 4 := share_four_zero a

/-- The upper right child holds `(a + 2) / 4`. -/
theorem guardLast_two (a : ℤ) : guardLast a 2 = (a + 2) / 4 := by
  change share a 4 1 = _
  simp only [share]
  norm_num
  split_ifs <;> omega

/-- The upper left child holds `(a + 1) / 4`. -/
theorem guardLast_three (a : ℤ) : guardLast a 3 = (a + 1) / 4 := by
  change share a 4 2 = _
  simp only [share]
  norm_num
  split_ifs <;> omega

private theorem fin_four_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- Closed form: the guard child holds `a / 4`, and child `i ≠ 0` holds one more unit iff
`i ≤ a % 4`. -/
theorem guardLast_eq (a : ℤ) (i : Fin 4) :
    guardLast a i = a / 4 + if 0 < (i : ℤ) ∧ (i : ℤ) ≤ a % 4 then 1 else 0 := by
  revert i
  refine fin_four_cases ?_ ?_ ?_ ?_ <;>
    simp only [guardLast_zero, guardLast_one, guardLast_two, guardLast_three, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num <;> split_ifs <;> omega

/-- The children sum to the parent. -/
theorem guardLast_sum (a : ℤ) : ∑ i, guardLast a i = a := by
  rw [Fin.sum_univ_four, guardLast_zero, guardLast_one, guardLast_two, guardLast_three]
  omega

/-- If `4 ∣ a`, every child holds `a / 4`. -/
theorem guardLast_of_dvd {a : ℤ} (h : 4 ∣ a) (i : Fin 4) : guardLast a i = a / 4 :=
  share_of_dvd (n := 4) (by exact_mod_cast h) _

/-- The guard child is below `L` iff the floor quotient is. -/
theorem guardLast_contact_iff (a L : ℤ) : guardLast a 0 < L ↔ a / 4 < L := by
  rw [guardLast_zero]

/-- Every child holds `a / 4` or `a / 4 + 1`. -/
theorem guardLast_balanced (a : ℤ) (i : Fin 4) :
    guardLast a i = a / 4 ∨ guardLast a i = a / 4 + 1 :=
  share_eq a 4 _

/-- The guard child holds the least share, and every child at most one unit more. -/
theorem guardLast_zero_le (a : ℤ) (i : Fin 4) :
    guardLast a 0 ≤ guardLast a i ∧ guardLast a i ≤ guardLast a 0 + 1 := by
  rw [guardLast_zero]
  rcases guardLast_balanced a i with h | h <;> rw [h] <;> omega

/-- Each child is monotone in the parent. -/
theorem guardLast_mono {a b : ℤ} (h : a ≤ b) (i : Fin 4) : guardLast a i ≤ guardLast b i := by
  revert i
  refine fin_four_cases ?_ ?_ ?_ ?_ <;>
    simp only [guardLast_zero, guardLast_one, guardLast_two, guardLast_three] <;> omega

/-- Every child of `a` is at most the same child of `b` iff `a ≤ b`. -/
theorem guardLast_mono_iff {a b : ℤ} : (∀ i, guardLast a i ≤ guardLast b i) ↔ a ≤ b := by
  refine ⟨fun h => ?_, fun h => guardLast_mono h⟩
  rw [← guardLast_sum a, ← guardLast_sum b]
  exact Finset.sum_le_sum fun i _ => h i

/-- For `0 ≤ a`, every child is nonnegative. -/
theorem guardLast_nonneg {a : ℤ} (h : 0 ≤ a) (i : Fin 4) : 0 ≤ guardLast a i := by
  revert i
  refine fin_four_cases ?_ ?_ ?_ ?_ <;>
    simp only [guardLast_zero, guardLast_one, guardLast_two, guardLast_three] <;> omega

/-- For `a ≤ 2 ^ 32`, every child is at most `2 ^ 30`. -/
theorem guardLast_le_two_pow {a : ℤ} (h : a ≤ 2 ^ 32) (i : Fin 4) : guardLast a i ≤ 2 ^ 30 := by
  norm_num at h ⊢
  revert i
  refine fin_four_cases ?_ ?_ ?_ ?_ <;>
    simp only [guardLast_zero, guardLast_one, guardLast_two, guardLast_three] <;> omega

/-- For `0 ≤ a ≤ 2 ^ 32`, every child lies in `[0, 2 ^ 30]`. This covers every `u32` parent. -/
theorem guardLast_le {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ 2 ^ 32) (i : Fin 4) :
    0 ≤ guardLast a i ∧ guardLast a i ≤ 2 ^ 30 :=
  ⟨guardLast_nonneg h0 i, guardLast_le_two_pow h1 i⟩

/-- Every child lies in `[0, 2 ^ 30]` iff `0 ≤ a ≤ 2 ^ 32`. -/
theorem guardLast_range_iff {a : ℤ} :
    (∀ i, 0 ≤ guardLast a i ∧ guardLast a i ≤ 2 ^ 30) ↔ 0 ≤ a ∧ a ≤ 2 ^ 32 := by
  refine ⟨fun h => ?_, fun h i => guardLast_le h.1 h.2 i⟩
  have h0 := (h 0).1
  have h1 := (h 1).2
  rw [guardLast_zero] at h0
  rw [guardLast_one] at h1
  norm_num at h1 ⊢
  omega

/-- The bound `2 ^ 30` is attained by the lower right child of the `u32` parent `2 ^ 32 - 1`,
whose guard child holds `2 ^ 30 - 1`. -/
theorem guardLast_le_attained :
    guardLast (2 ^ 32 - 1) 1 = 2 ^ 30 ∧ guardLast (2 ^ 32 - 1) 0 = 2 ^ 30 - 1 := by
  rw [guardLast_one, guardLast_zero]
  norm_num

/-- Four times each child differs from the parent by at most `3`. -/
theorem guardLast_deviation (a : ℤ) (i : Fin 4) :
    -3 ≤ 4 * guardLast a i - a ∧ 4 * guardLast a i - a ≤ 3 := by
  revert i
  refine fin_four_cases ?_ ?_ ?_ ?_ <;>
    simp only [guardLast_zero, guardLast_one, guardLast_two, guardLast_three] <;> omega

/-- Each child lies within `3 / 4` of the rational share `a / 4`. -/
theorem guardLast_near (a : ℤ) (i : Fin 4) : |(guardLast a i : ℚ) - (a : ℚ) / 4| ≤ 3 / 4 := by
  obtain ⟨h0, h1⟩ := guardLast_deviation a i
  have q0 : (-3 : ℚ) ≤ 4 * (guardLast a i : ℚ) - a := by exact_mod_cast h0
  have q1 : 4 * (guardLast a i : ℚ) - a ≤ 3 := by exact_mod_cast h1
  rw [abs_le]
  constructor <;> linarith

/-- The bound `3 / 4` is attained by the guard child of `3` and by the lower right child of
`1`. -/
theorem guardLast_near_attained :
    |(guardLast 3 0 : ℚ) - (3 : ℚ) / 4| = 3 / 4 ∧ |(guardLast 1 1 : ℚ) - (1 : ℚ) / 4| = 3 / 4 := by
  rw [guardLast_zero, guardLast_one]
  norm_num

private theorem guardLast_sum_comp (a : ℤ) (g : ℤ → ℚ) :
    ∑ i, g (guardLast a i) = ∑ i, g (share a 4 i) := by
  have e0 : guardLast a 0 = share a 4 3 := rfl
  have e1 : guardLast a 1 = share a 4 0 := rfl
  have e2 : guardLast a 2 = share a 4 1 := rfl
  have e3 : guardLast a 3 = share a 4 2 := rfl
  rw [Fin.sum_univ_four, Fin.sum_univ_four, e0, e1, e2, e3]
  ring

/-- The children sit at squared distance `r (4 - r) / 4` from the rational split, with
`r = a % 4`. -/
theorem guardLast_distance (a : ℤ) :
    ∑ i, ((guardLast a i : ℚ) - (a : ℚ) / 4) ^ 2 =
      ((a % 4 : ℤ) : ℚ) * (4 - ((a % 4 : ℤ) : ℚ)) / 4 := by
  have h := share_distance (n := 4) (by norm_num) a
  push_cast at h
  rw [guardLast_sum_comp a (fun x => ((x : ℚ) - (a : ℚ) / 4) ^ 2)]
  exact h

/-- For `∑ i, p i = a`, the children have a sum of squares at most that of `p`. -/
theorem guardLast_sum_sq_le {a : ℤ} (p : Fin 4 → ℤ) (hp : ∑ i, p i = a) :
    ∑ i, guardLast a i ^ 2 ≤ ∑ i, p i ^ 2 := by
  have h := sum_sq_share_le (n := 4) (by norm_num) p hp
  have hq : ∑ i, ((guardLast a i ^ 2 : ℤ) : ℚ) = ∑ i, ((share a 4 i ^ 2 : ℤ) : ℚ) :=
    guardLast_sum_comp a (fun x => ((x ^ 2 : ℤ) : ℚ))
  have hz : ∑ i, guardLast a i ^ 2 = ∑ i, share a 4 i ^ 2 := by exact_mod_cast hq
  rw [hz]
  exact h

/-! ## Controls -/

/-- Each hypothesis of `guardLast_of_dvd`, `guardLast_nonneg`, `guardLast_le_two_pow` and
`guardLast_sum_sq_le` is needed. The lower right child of `1` is `1`, not `1 / 4 = 0`. The guard
child of `-1` is `-1`. The lower right child of `2 ^ 32 + 1` is `2 ^ 30 + 1`. The zero split has
sum `0 ≠ 1` and a smaller sum of squares than the children of `1`. The hypothesis `a ≤ b` of
`guardLast_mono` and both of `guardLast_le` are needed by `guardLast_mono_iff` and
`guardLast_range_iff`. -/
theorem guardLast_hypothesis_controls :
    (¬ (4 : ℤ) ∣ 1 ∧ guardLast 1 1 = 1 ∧ (1 : ℤ) / 4 = 0) ∧ guardLast (-1) 0 = -1 ∧
      guardLast (2 ^ 32 + 1) 1 = 2 ^ 30 + 1 ∧
      (∑ i, (0 : Fin 4 → ℤ) i ≠ 1 ∧ ∑ i, (0 : Fin 4 → ℤ) i ^ 2 < ∑ i, guardLast 1 i ^ 2) := by
  refine ⟨⟨by decide, by rw [guardLast_one]; norm_num, by norm_num⟩,
    by rw [guardLast_zero]; norm_num, by rw [guardLast_one]; norm_num, by simp, ?_⟩
  simp only [Fin.sum_univ_four, guardLast_zero, guardLast_one, guardLast_two, guardLast_three]
  norm_num

/-- With the unrotated split the lower left child of `5` holds `2` while `5 / 4 = 1`, and
`guardLast 5 0 = 1`. The equivalence `share a 4 0 < L ↔ a / 4 < L` fails at `a = 5`, `L = 2`:
the floor test calls that child below `2`; `guardLast_contact_iff` holds for every `a` and
`L`. -/
theorem guard_first_control :
    share 5 4 0 = 2 ∧ (5 : ℤ) / 4 = 1 ∧ guardLast 5 0 = 1 ∧
      ¬ (share 5 4 0 < 2 ↔ (5 : ℤ) / 4 < 2) ∧ (guardLast 5 0 < 2 ↔ (5 : ℤ) / 4 < 2) := by
  decide +kernel

/-- The splits of the parents `1`, `2`, `3` of a rule that is exact, monotone from `1` to `2` to
`3`, has every child in `{a / 4, a / 4 + 1} = {0, 1}`, and gives the lower right child (`1`) and
the upper left child (`3`) equal shares: no such three splits exist. -/
theorem no_symmetric_monotone_quota_low (p₁ p₂ p₃ : Fin 4 → ℤ)
    (hsum : ∑ i, p₁ i = 1 ∧ ∑ i, p₂ i = 2 ∧ ∑ i, p₃ i = 3)
    (hmono : ∀ i, p₁ i ≤ p₂ i ∧ p₂ i ≤ p₃ i)
    (hbal : ∀ i, (p₁ i = 0 ∨ p₁ i = 1) ∧ (p₂ i = 0 ∨ p₂ i = 1) ∧ (p₃ i = 0 ∨ p₃ i = 1))
    (hsym : p₁ 1 = p₁ 3 ∧ p₂ 1 = p₂ 3 ∧ p₃ 1 = p₃ 3) : False := by
  obtain ⟨s₁, s₂, s₃⟩ := hsum
  rw [Fin.sum_univ_four] at s₁ s₂ s₃
  have m0 := hmono 0
  have m1 := hmono 1
  have m2 := hmono 2
  have m3 := hmono 3
  have b0 := hbal 0
  have b1 := hbal 1
  have b2 := hbal 2
  have b3 := hbal 3
  omega

/-- No rule `f : ℤ → Fin 4 → ℤ` is exact, monotone in the parent, has every child in
`{a / 4, a / 4 + 1}`, and gives the lower right child (`1`) and the upper left child (`3`) equal
shares. The proof reads only the splits of `1`, `2`, `3` (`no_symmetric_monotone_quota_low`). A
rule here reads only the parent amount: rules with a carry or other state are outside its
scope. -/
theorem no_symmetric_monotone_quota (f : ℤ → Fin 4 → ℤ) (hsum : ∀ a, ∑ i, f a i = a)
    (hmono : ∀ a b i, a ≤ b → f a i ≤ f b i)
    (hbal : ∀ a i, f a i = a / 4 ∨ f a i = a / 4 + 1) (hsym : ∀ a, f a 1 = f a 3) : False := by
  refine no_symmetric_monotone_quota_low (f 1) (f 2) (f 3) ⟨hsum 1, hsum 2, hsum 3⟩
    (fun i => ⟨hmono 1 2 i (by norm_num), hmono 2 3 i (by norm_num)⟩) (fun i => ?_)
    ⟨hsym 1, hsym 2, hsym 3⟩
  have h1 := hbal 1 i
  have h2 := hbal 2 i
  have h3 := hbal 3 i
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A symmetric schedule: the guard child holds `a / 4`; the upper right child (`2`) holds one
more unit for odd `a % 4`; the lower right and upper left children hold one more unit for
`2 ≤ a % 4`. -/
def symQuota (a : ℤ) (i : Fin 4) : ℤ :=
  a / 4 + if (i : ℕ) = 2 then a % 4 % 2 else if (i : ℕ) ≠ 0 ∧ 2 ≤ a % 4 then 1 else 0

private theorem symQuota_cases (a : ℤ) :
    symQuota a 0 = a / 4 ∧ symQuota a 1 = a / 4 + (if 2 ≤ a % 4 then 1 else 0) ∧
      symQuota a 2 = a / 4 + a % 4 % 2 ∧ symQuota a 3 = a / 4 + (if 2 ≤ a % 4 then 1 else 0) := by
  simp [symQuota]

/-- `symQuota` is exact, balanced, symmetric in the lower right and upper left children, and
gives the guard child `a / 4`, and it is not monotone: the upper right child holds `1` for the
parent `1` and `0` for the parent `2`. -/
theorem symmetric_quota_nonmono :
    (∀ a, ∑ i, symQuota a i = a) ∧ (∀ a i, symQuota a i = a / 4 ∨ symQuota a i = a / 4 + 1) ∧
      (∀ a, symQuota a 1 = symQuota a 3) ∧ (∀ a, symQuota a 0 = a / 4) ∧
      symQuota 1 2 = 1 ∧ symQuota 2 2 = 0 := by
  refine ⟨fun a => ?_, fun a i => ?_, fun a => ?_, fun a => (symQuota_cases a).1, by decide,
    by decide⟩
  · obtain ⟨h0, h1, h2, h3⟩ := symQuota_cases a
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    split_ifs <;> omega
  · obtain ⟨h0, h1, h2, h3⟩ := symQuota_cases a
    revert i
    refine fin_four_cases ?_ ?_ ?_ ?_
    · omega
    · rw [h1]; split_ifs <;> omega
    · omega
    · rw [h3]; split_ifs <;> omega
  · obtain ⟨-, h1, -, h3⟩ := symQuota_cases a
    rw [h1, h3]

/-- The whole parent on the guard child. -/
def guardOnly (a : ℤ) (i : Fin 4) : ℤ := if (i : ℕ) = 0 then a else 0

/-- The floor share on every child. -/
def floorOnly (a : ℤ) (_ : Fin 4) : ℤ := a / 4

/-- Each hypothesis of `no_symmetric_monotone_quota` is needed: each rule below meets the other
three on every parent in `ℤ` and fails the named one at a parent in `{1, 2}`, so its splits of
`1`, `2`, `3` do the same for `no_symmetric_monotone_quota_low`. `guardLast` is not symmetric;
`symQuota` is not monotone (`symmetric_quota_nonmono`); `guardOnly` is not balanced;
`floorOnly` is not exact. -/
theorem quota_hypothesis_controls :
    ((∀ a, ∑ i, guardLast a i = a) ∧ (∀ a b i, a ≤ b → guardLast a i ≤ guardLast b i) ∧
      (∀ a i, guardLast a i = a / 4 ∨ guardLast a i = a / 4 + 1) ∧
      guardLast 1 1 = 1 ∧ guardLast 1 3 = 0) ∧
    ((∀ a, ∑ i, guardOnly a i = a) ∧ (∀ a b i, a ≤ b → guardOnly a i ≤ guardOnly b i) ∧
      (∀ a, guardOnly a 1 = guardOnly a 3) ∧ guardOnly 2 0 = 2 ∧ (2 : ℤ) / 4 = 0) ∧
    ((∀ a b i, a ≤ b → floorOnly a i ≤ floorOnly b i) ∧
      (∀ a i, floorOnly a i = a / 4 ∨ floorOnly a i = a / 4 + 1) ∧
      (∀ a, floorOnly a 1 = floorOnly a 3) ∧ ∑ i, floorOnly 1 i = 0) := by
  refine ⟨⟨guardLast_sum, fun a b i h => guardLast_mono h i, guardLast_balanced, ?_, ?_⟩,
    ⟨fun a => ?_, fun a b i h => ?_, fun a => rfl, rfl, by norm_num⟩,
    ⟨fun a b i h => Int.ediv_le_ediv (by norm_num) h, fun a i => Or.inl rfl, fun a => rfl, ?_⟩⟩
  · rw [guardLast_one]; norm_num
  · rw [guardLast_three]; norm_num
  · simp [guardOnly]
  · revert i
    refine fin_four_cases ?_ ?_ ?_ ?_ <;> simp [guardOnly, h]
  · simp [floorOnly]

end Navier.HangingFaceFlux.WordLattice
