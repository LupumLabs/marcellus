import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightTail
import Max.Hypotheses.PolyMax.Scratch.Resolution.SplitDet
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCount

/-! # Joint arithmetic cost of positive-rank components

At level j each positive-rank occupied component consists entirely of
points with a small relative determinant. Its population of roots is at
least two to its rank. Applying the shared determinant budget once to the
union charges all such components simultaneously. This rules out large
ranks near the arithmetic precision limit. It gives no comparable bound
for the early levels of a high-height array.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBranch

open Electrostatics LiftInteger BranchCount Component Set

set_option autoImplicit false
noncomputable section

variable {n h j d L : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}
  {p : Fin n → Space} {r : Fin n → ℝ} {fee : ℕ → ℕ} {s : Finset (Set Space)}

theorem free (pay : Supported fee) : fee 1 = 0 := by
  have h := pay 1 (by decide)
  by_contra! nz
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ fee 1 by omega)
  omega

def charge (p : Fin n → Space) {r : Fin n → ℝ} (active : ∃ i, r i ≠ 0)
    (fee : ℕ → ℕ) (d j : ℕ) (A : Set Space) :=
  Tree.rank fee (children p active (roots p r)) d j A

theorem mass {active : ∃ i, r i ≠ 0} (pay : Supported fee)
    (sub : s ⊆ nodes p active (roots p r) j) (d : ℕ) :
    ↑(∑ A ∈ s, 2 ^ charge p active fee d j A : ℕ) ≤
      (⋃ A ∈ (s : Set (Set Space)), A ∩ roots p r).encard := by
  have disj : (s : Set (Set Space)).PairwiseDisjoint fun A => A ∩ roots p r := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne ((label p active _ (sub ha) hx.1).trans (label p active _ (sub hb) hy.1).symm)
  rw [s.finite_toSet.encard_biUnion disj, finsum_mem_eq_finite_toFinset_sum _ s.finite_toSet,
    Finset.finite_toSet_toFinset, Nat.cast_sum]
  exact Finset.sum_le_sum fun A ha => lower pay (sub ha) d

variable {active : ∃ i, charges q i ≠ 0}

theorem budget (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium (sites a) (charges q) x → Nondegenerate (sites a) (charges q) x)
    (pay : Supported fee) (sub : s ⊆ nodes (sites a) active (roots (sites a) (charges q)) j)
    (high : ∀ A ∈ s, 0 < charge (sites a) active fee d j A)
    (fine : 2 * (L + 6 * n + 23) + 38 ≤ 2 ^ j) :
    (∑ A ∈ s, 2 ^ charge (sites a) active fee d j A) * L ≤ HeightTail.allowance n h := by
  let S := ⋃ A ∈ (s : Set (Set Space)), A ∩ roots (sites a) (charges q)
  have regular (x) (hx : x ∈ S) : Nondegenerate (sites a) (charges q) x := by
    obtain ⟨_, _, _, root⟩ := mem_iUnion₂.mp hx
    exact reg x root
  have thin (x) (hx : x ∈ S) :
      (2 : ℝ) ^ (L + 6 * n + 23) * |LiftProject.relative (sites a) (charges q) x| ≤ 1 := by
    obtain ⟨A, ha, mem, _⟩ := mem_iUnion₂.mp hx
    exact (SplitDet.subset (sub ha) (free pay) (high A ha) fine mem).2.le
  have le := (mul_le_mul_of_nonneg_right (mass pay sub d) (show (0 : ℕ∞) ≤ L from bot_le)).trans
    (HeightTail.population H live regular thin)
  exact_mod_cast le

omit [NeZero n] in
theorem fine_cost (fine : 24 * n + 168 ≤ 2 ^ j) :
    2 * (2 ^ (j - 2) + 6 * n + 23) + 38 ≤ 2 ^ j ∧ 2 ^ j = 2 ^ (j - 2) * 4 := by
  have hj : 2 ≤ j := by
    by_contra! lt
    interval_cases j <;> norm_num at fine <;> omega
  have eq : 2 ^ j = 2 ^ (j - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel hj]
  omega

theorem level (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium (sites a) (charges q) x → Nondegenerate (sites a) (charges q) x)
    (pay : Supported fee) (sub : s ⊆ nodes (sites a) active (roots (sites a) (charges q)) j)
    (high : ∀ A ∈ s, 0 < charge (sites a) active fee d j A)
    (fine : 24 * n + 168 ≤ 2 ^ j) :
    (∑ A ∈ s, 2 ^ charge (sites a) active fee d j A) * 2 ^ j ≤
      4 * HeightTail.allowance n h := by
  obtain ⟨low, eq⟩ := fine_cost fine
  rw [eq, ← mul_assoc, mul_comm 4 (HeightTail.allowance n h)]
  exact Nat.mul_le_mul_right 4 (budget H live reg pay sub high low)

omit [NeZero n] in
theorem exponent {b : ℕ} (H : HeightData.Data a q h) (size : h ≤ 2 ^ b) :
    4 * HeightTail.allowance n h ≤ 2 ^ (b + 7 * n + 38) := by
  have hp := H.positive
  have count := H.count
  have pre : 4 * (128 * h + (6 * n + 20) + 3 + 2 + 7 * (n + 4)) ≤ 2 ^ 10 * 2 ^ b := by
    omega
  rw [HeightTail.allowance, HeightSharp.cost, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ pre).trans_eq ?_
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- A component r levels of rank above a leaf must split early enough
to leave at least r doublings before the arithmetic cutoff. -/
theorem obstruction {b : ℕ} {A : Set Space} (H : HeightData.Data a q h) (size : h ≤ 2 ^ b)
    (live : ∃ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium (sites a) (charges q) x → Nondegenerate (sites a) (charges q) x)
    (pay : Supported fee) (node : A ∈ nodes (sites a) active (roots (sites a) (charges q)) j)
    (high : 0 < charge (sites a) active fee d j A) (fine : 24 * n + 168 ≤ 2 ^ j) :
    j + charge (sites a) active fee d j A ≤ b + 7 * n + 38 := by
  have h₁ := level H live reg pay (Finset.singleton_subset_iff.mpr node)
    (d := d) (by simpa using high) fine
  rw [Finset.sum_singleton, mul_comm, ← pow_add] at h₁
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h₁.trans (exponent H size))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBranch
