import Navier.LineCapture.Funs
import Navier.LineCapture.Mean

/-! Segment endpoints retain their original bits. The interior is the
nearest-even image of a rational position, independently of direction. -/

namespace Navier.LineCapture

open Aeneas Aeneas.Std Result WP NavierLineCapture
open Navier.ExactSumCapture (realValue)
open Navier.ExactRoundCapture (nearestEven nearestEven_iff resultSign)
open Navier.ProbeCapture (Finite)

set_option autoImplicit false
noncomputable section
open scoped Classical

theorem intervals (points : Usize) :
    spacing.intervals points ⦃ out =>
      match out with
      | none => points.val < 2 ∨ 65536 < points.val
      | some n => 1 ≤ n.val ∧ n.val ≤ 65535 ∧ n.val + 1 = points.val ⦄ := by
  unfold spacing.intervals
  split
  next lower =>
    split
    next upper =>
      obtain ⟨m, step, sub, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := points) (y := 1#usize) (by scalar_tac))
      have small : m.val < 2^32 := by scalar_tac
      simp! only [step, bind_tc_ok, lift, spec_ok, UScalar.cast_val_eq,
        Nat.mod_eq_of_lt small]
      scalar_tac
    next => rw [spec_ok]; right; scalar_tac
  next => rw [spec_ok]; left; scalar_tac

abbrev Input := (U32 × U64) × (U32 × U64) × U32

def average : Input → Result U64
  | ((l, a), (r, b), n) => mean l r a b n

def divide : core.ops.function.Fn Unit Input U64 :=
  ⟨⟨⟨fun _ => average⟩, fun _ x => do let w ← average x; ok (w, ())⟩, fun _ => average⟩

def exactPosition (a b : U64) (i n : ℕ) : ℝ :=
  ((n - i : ℕ) * realValue a + i * realValue b) / n

def station (a b : U64) (i n : ℕ) : U64 :=
  if i = 0 then a else if i = n then b else nearestEven (exactPosition a b i n) false

def Physical (a : U64) : Prop := Finite a ∧ 0 ≤ realValue a

variable {a b : U64} {i j n : U32}

theorem coordinate (ha : Physical a) (hb : Physical b) (hn : 0 < n.val)
    (hi : i.val ≤ n.val) :
    spacing.coordinate divide a b i n () = ok (station a b i.val n.val) := by
  by_cases first : i = 0#u32
  · subst i
    simp [spacing.coordinate, station]
  by_cases last : i = n
  · subst i
    have nz : n.val ≠ 0 := hn.ne'
    simp [spacing.coordinate, station, first, nz]
  obtain ⟨l, sub, diff, _⟩ := spec_imp_exists (U32.sub_spec (x := n) (y := i) hi)
  obtain ⟨w, call, h⟩ := spec_imp_exists (mean_spec (l := l) (r := i) ha.1 hb.1 ha.2 hb.2 hn)
  have coord : weighted l i a b / n.val = exactPosition a b i.val n.val := by
    rw [weighted, diff, exactPosition]
  have pos : 0 ≤ exactPosition a b i.val n.val := by
    rw [← coord, weighted]
    have := ha.2
    have := hb.2
    positivity
  have rounded : nearestEven (exactPosition a b i.val n.val) false = w := by
    rw [coord] at h
    rw [nearestEven_iff, resultSign, decide_eq_false (not_lt.mpr pos), ite_self]
    exact h
  have nz : i.val ≠ 0 := fun h => first (UScalar.eq_of_val_eq h)
  have lt : i.val ≠ n.val := fun h => last (UScalar.eq_of_val_eq h)
  simp only [spacing.coordinate, if_neg first, if_neg last, sub, bind_tc_ok, divide,
    average, call, station, if_neg nz, if_neg lt, rounded]

theorem reverse (ha : Physical a) (hb : Physical b) (hn : 0 < n.val)
    (pair : i.val + j.val = n.val) :
    spacing.coordinate divide a b i n () = spacing.coordinate divide b a j n () := by
  rw [coordinate ha hb hn (by omega), coordinate hb ha hn (by omega)]
  have eq : exactPosition a b i.val n.val = exactPosition b a j.val n.val := by
    rw [exactPosition, exactPosition, show n.val - i.val = j.val by omega,
      show n.val - j.val = i.val by omega, add_comm]
  simp only [station, eq]
  split_ifs <;> first | rfl | omega

end
/-- info: 'Navier.LineCapture.intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intervals

/-- info: 'Navier.LineCapture.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate

/-- info: 'Navier.LineCapture.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reverse

end Navier.LineCapture
