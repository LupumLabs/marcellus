import Navier.LayoutCapture.Index

/-! One ghost on every side leaves room for all combinations of one-step
neighbour accesses, including a contiguous row shifted to an edge. -/

namespace Navier.LayoutCapture

open Aeneas Aeneas.Std Result WP NavierLayoutCapture geometry Finset

set_option autoImplicit false

variable {d : Usize} (c : Axes d)

def distance (axes : Finset ℕ) := ∑ i ∈ axes, suffix c (i+1)

theorem margin (i : ℕ) :
    distance c (range (i+1)) = distance c (range i) + suffix c (i+1) :=
  sum_range_succ _ _

theorem distance_le {axes : Finset ℕ} (valid : axes ⊆ range d.val) :
    distance c axes ≤ distance c (range d.val) :=
  sum_le_sum_of_subset_of_nonneg valid fun _ _ _ => Nat.zero_le _

variable {c} {x : Axes d}

theorem shell (inside : Inside c x) (j : ℕ) (hj : j ≤ d.val) :
    distance c (range j) ≤ rank c x 1 j * suffix c j ∧
    rank c x 1 j * suffix c j + distance c (range j) + suffix c j ≤ volume c.val := by
  induction j with
  | zero => simp [distance, rank, pack, suffix]
  | succ j ih =>
    have live : j < d.val := hj
    obtain ⟨left, right⟩ := ih live.le
    have step : rank c x 1 (j+1) * suffix c (j+1) =
        rank c x 1 j * suffix c j + digit x j * suffix c (j+1) + suffix c (j+1) := by
      rw [rank_step, suffix_step c live, add_mul, add_mul, one_mul, mul_assoc]
    have width : digit x j * suffix c (j+1) + suffix c (j+1) + suffix c (j+1) +
        suffix c (j+1) ≤ suffix c j := by
      rw [suffix_step c live, ← Nat.succ_mul, ← Nat.succ_mul, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by have := inside j live; omega)
    rw [margin, step]
    constructor <;> omega

theorem row_end (inside : Inside c x) {last : ℕ} (h : last + 1 = d.val) :
    rank c x 1 d.val + distance c (range d.val) + (digit c last - digit x last) ≤
      volume c.val := by
  have live : last < d.val := by omega
  have right := (shell inside last live.le).2
  have stop : suffix c (last+1) = 1 := suffix_end c _ h.ge
  rw [suffix_step c live, stop, mul_one] at right
  rw [congrArg (rank c x 1) h.symm, congrArg range h.symm, rank_step, margin, stop]
  have := inside last live
  change rank c x 1 last * (digit c last + 2) + digit x last + 1 +
    (distance c (range last) + 1) + (digit c last - digit x last) ≤ _
  omega

/-- This covers center, face and mixed-axis neighbours in either order.
Both the initial upward addition and the whole final row fit. -/
theorem stencil (limit : Usize) (fits : geometry.fits c.to_slice limit = ok true)
    (valid : geometry.contains c x = ok true) {last : ℕ} (h : last + 1 = d.val)
    (up down : Finset ℕ) (forward : up ⊆ range d.val) (back : down ⊆ range d.val) :
    ∃ a len, geometry.offset c x true = ok a ∧ geometry.span c 0#usize = ok len ∧
      distance c down ≤ a.val ∧ a.val + distance c up < len.val ∧
      a.val + distance c up - distance c down + (digit c last - digit x last) ≤ len.val ∧
      len.val ≤ limit.val := by
  have admitted := accepted limit fits
  have inside := checked_index valid
  obtain ⟨a, place, eq, _⟩ := spec_imp_exists (offset_spec admitted inside true)
  obtain ⟨n, length, size⟩ := spec_imp_exists (span_spec c admitted 0#usize)
  change a.val = rank c x 1 d.val at eq
  change n.val = volume c.val at size
  have allocation := fits_spec c.to_slice limit
  rw [fits, spec_ok] at allocation
  have budget : volume c.val ≤ limit.val := allocation.mp rfl
  have right := row_end inside h
  have left := (shell inside d.val le_rfl).1
  rw [suffix_end c _ le_rfl, mul_one] at left
  have positive := inside last (by omega)
  have hi := distance_le c forward
  have lo := distance_le c back
  refine ⟨a, n, place, length, ?_⟩
  omega

/-- info: 'Navier.LayoutCapture.allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allocation

/-- info: 'Navier.LayoutCapture.bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bijection

/-- info: 'Navier.LayoutCapture.round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms round_trip

/-- info: 'Navier.LayoutCapture.stencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stencil

end Navier.LayoutCapture
