import Navier.ExactSumCapture.Order
import Navier.ExactSumCapture.Face

/-! Finite WalledBounds. Absorbing a face is a merge with a singleton.
Empty slabs are identities and both witnesses survive a partition change. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Worker (Acc Good integer amount)

namespace Extrema

abbrev Band := Option (Acc × Acc)

def value (x : Acc) : ℝ := amount x / 2^4352

def zero : Acc := (empty, zeroWords)

theorem value_zero : value zero = 0 := by
  simp [zero, value, Worker.amount, empty_value initial.1]

theorem lt (x y : Acc) : value x < value y ↔ integer x < integer y := by
  rw [value, value, div_lt_div_iff_of_pos_right (by positivity)]
  exact Int.cast_lt

theorem eq {x y : Acc} (hx : Good x) (hy : Good y) (same : value x = value y) :
    x = y := by
  have h := (div_left_inj' (by positivity : (2:ℝ)^4352 ≠ 0)).mp same
  obtain ⟨words, window⟩ := canonical_unique hx.1 hy.1 (Int.cast_injective (α := ℝ) h)
  exact Prod.ext window words

def less (x y : Acc) := kulisch.less x.2 x.1 y.2 y.1

theorem less_eq {x y : Acc} (hx : Good x) (hy : Good y) :
    less x y = ok (decide (value x < value y)) := by
  obtain ⟨b, call, rfl⟩ := spec_imp_exists (Order.compare _ _ _ _ hx.1 hy.1)
  rw [less, call]
  congr 1
  exact (decide_eq_decide.mpr (lt x y)).symm

/-- The stored endpoints are actual samples, including when all coincide. -/
def Selects (xs : List Acc) : Band → Prop
  | none => xs = []
  | some (lo, hi) =>
    lo ∈ xs ∧ hi ∈ xs ∧ ∀ x ∈ xs, value lo ≤ value x ∧ value x ≤ value hi

def merge : Band → Band → Result Band
  | none, b => ok b
  | a, none => ok a
  | some (lo, hi), some (l, h) => do
    let lower ← less l lo
    let upper ← less hi h
    ok (some (if lower then l else lo, if upper then h else hi))

variable {xs ys : List Acc} {a b : Band}

theorem merge_spec (left : Selects xs a) (right : Selects ys b)
    (gx : ∀ x ∈ xs, Good x) (gy : ∀ x ∈ ys, Good x) :
    merge a b ⦃ span => Selects (xs ++ ys) span ⦄ := by
  rcases a with _ | ⟨lo, hi⟩
  · rw [Selects] at left
    rw [merge, spec_ok, left, List.nil_append]
    exact right
  rcases b with _ | ⟨l, h⟩
  · rw [Selects] at right
    simp only [merge, spec_ok, right, List.append_nil]
    exact left
  obtain ⟨hl, hh, inner⟩ := left
  obtain ⟨sl, sh, outer⟩ := right
  simp only [merge, less_eq (gy l sl) (gx lo hl), less_eq (gx hi hh) (gy h sh), bind_tc_ok,
    decide_eq_true_eq, spec_ok, Selects]
  refine ⟨?_, ?_, ?_⟩
  · split <;> simp [sl, hl]
  · split <;> simp [sh, hh]
  · intro x member
    rcases List.mem_append.mp member with first | last
    · obtain ⟨a, b⟩ := inner x first
      constructor
      · split <;> order
      · split <;> order
    · obtain ⟨a, b⟩ := outer x last
      constructor
      · split <;> order
      · split <;> order

/-- A serial scan or a tree of merged slab scans. -/
inductive Scan where
  | empty
  | absorb (earlier : Scan) (x : Acc)
  | merge (left right : Scan)

namespace Scan

def samples : Scan → List Acc
  | empty => []
  | absorb p x => p.samples ++ [x]
  | merge p q => p.samples ++ q.samples

def run : Scan → Result Band
  | empty => ok none
  | absorb p x => do
    let a ← p.run
    Extrema.merge a (some (x,x))
  | merge p q => do
    let a ← p.run
    let b ← q.run
    Extrema.merge a b

theorem bounds (p : Scan) (finite : ∀ x ∈ p.samples, Good x) :
    p.run ⦃ b => Selects p.samples b ⦄ := by
  induction p with
  | empty => rw [run, spec_ok, Selects, samples]
  | absorb p x ih =>
    simp only [samples, List.mem_append, List.mem_singleton] at finite
    have gp : ∀ y ∈ p.samples, Good y := fun y h => finite y (Or.inl h)
    have gx : Good x := finite x (Or.inr rfl)
    obtain ⟨a, call, ok⟩ := spec_imp_exists (ih gp)
    simp only [run, samples, call, bind_tc_ok]
    exact merge_spec ok (by simp [Selects]) gp (by simpa using gx)
  | merge p q ip iq =>
    simp only [samples, List.mem_append] at finite
    have gp : ∀ y ∈ p.samples, Good y := fun y h => finite y (Or.inl h)
    have gq : ∀ y ∈ q.samples, Good y := fun y h => finite y (Or.inr h)
    obtain ⟨a, left, ha⟩ := spec_imp_exists (ip gp)
    obtain ⟨b, right, hb⟩ := spec_imp_exists (iq gq)
    simp only [run, samples, left, right, bind_tc_ok]
    exact merge_spec ha hb gp gq

theorem agreement (p q : Scan) (finite : ∀ x ∈ p.samples, Good x)
    (perm : p.samples.Perm q.samples) : p.run = q.run := by
  have other : ∀ x ∈ q.samples, Good x := fun x h => finite x (perm.mem_iff.mpr h)
  obtain ⟨a, left, l⟩ := spec_imp_exists (p.bounds finite)
  obtain ⟨b, right, r⟩ := spec_imp_exists (q.bounds other)
  rw [left, right]
  rcases a with _ | ⟨lo, hi⟩ <;> rcases b with _ | ⟨l', h'⟩
  · rfl
  · have empty : p.samples = [] := l
    have member := perm.mem_iff.mpr r.1
    simp [empty] at member
  · have empty : q.samples = [] := r
    have member := perm.mem_iff.mp l.1
    simp [empty] at member
  · obtain ⟨ll, lh, ls⟩ := l
    obtain ⟨rl, rh, rs⟩ := r
    have loEq := eq (finite lo ll) (other l' rl) (le_antisymm (ls _ (perm.mem_iff.mpr rl)).1
      (rs _ (perm.mem_iff.mp ll)).1)
    have hiEq := eq (finite hi lh) (other h' rh) (le_antisymm (rs _ (perm.mem_iff.mp lh)).2
      (ls _ (perm.mem_iff.mpr rh)).2)
    rw [loEq, hiEq]

end Scan

def offset : Band → Result Acc
  | none => ok zero
  | some (lo, hi) => do
    let l ← kulisch.sign lo.1
    if l > 0#i8 then ok lo
    else
      let h ← kulisch.sign hi.1
      if h < 0#i8 then ok hi else ok zero

/-- Project zero onto the interval of exact pushes, before conversion. -/
theorem common (lo hi : Acc) (gl : Good lo) (gh : Good hi) :
    offset (some (lo,hi)) = ok
      (if 0 < value lo then lo else if value hi < 0 then hi else zero) := by
  obtain ⟨l, left, low⟩ := spec_imp_exists (sign_spec _ _ gl.1)
  obtain ⟨h, right, high⟩ := spec_imp_exists (sign_spec _ _ gh.1)
  have lp : 0 < value lo ↔ l > 0#i8 := by
    rw [value, lt_div_iff₀ (by positivity), zero_mul, Worker.amount, Int.cast_pos]
    change _ ↔ (0:ℤ) < l.val
    rw [low, Int.sign_pos_iff]
  have hn : value hi < 0 ↔ h < 0#i8 := by
    rw [value, div_lt_iff₀ (by positivity), zero_mul, Worker.amount, Int.cast_lt_zero]
    change _ ↔ h.val < (0:ℤ)
    rw [high, Int.sign_neg_iff]
  simp only [offset, left, right, bind_tc_ok, lp, hn]
  split <;> first | rfl | split <;> rfl

end Extrema

/-- info: 'Navier.ExactSumCapture.Extrema.merge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Extrema.merge_spec

/-- info: 'Navier.ExactSumCapture.Extrema.Scan.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Extrema.Scan.bounds

/-- info: 'Navier.ExactSumCapture.Extrema.Scan.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Extrema.Scan.agreement

/-- info: 'Navier.ExactSumCapture.Extrema.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Extrema.common

end
end Navier.ExactSumCapture
