import Navier.Stokes3RowFrequencyCapture.Funs
import Navier.Stokes3RowRootCapture.Root
import Mathlib.Tactic

/-! The actual frequency, squared-norm and Q32 floor-root leaves used by the
row collector. The per-axis reach condition is the arithmetic contract of
`shape`; the enclosing Rust traversal and its admission are separate. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3RowFrequencyCapture.cartesian.stokes3.certificate.observation.row
open scoped BigOperators

namespace Navier.Stokes3RowFrequencyCapture

set_option autoImplicit false

def coordinate {α : Type} (words : Array α 3#usize) (i : Fin 3) : α :=
  words.val[i.val]'(by rw [words.length_eq]; exact i.isLt)

def scaledFrequency (frame : kernel.Frame) (l : Array I64 3#usize) (i : Fin 3) : Int :=
  (coordinate frame.scale i).val * (coordinate l i).val

private theorem read_coordinate {α : Type} (words : Array α 3#usize) (i : Usize) (j : Fin 3)
    (same : i.val = j.val) : Array.index_usize words i = ok (coordinate words j) := by
  have inside : i.val < words.length := by
    change i.val < words.val.length
    rw [words.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec words i inside)
  refine called.trans (congrArg ok ?_)
  unfold coordinate
  rw [value]
  congr

private theorem mul128 (x y : I128) (lo : -(2 : Int) ^ 127 ≤ x.val * y.val)
    (hi : x.val * y.val < (2 : Int) ^ 127) :
    ∃ out, x * y = ok out ∧ out.val = x.val * y.val := by
  refine spec_imp_exists (I128.mul_spec (x := x) (y := y) ?_ ?_)
  · rw [I128.min_eq]
    norm_num at lo ⊢
    omega
  · rw [I128.max_eq]
    norm_num at hi ⊢
    omega

private theorem add128 (x y : I128) (lo : 0 ≤ x.val + y.val)
    (hi : x.val + y.val < (2 : Int) ^ 127) :
    ∃ out, x + y = ok out ∧ out.val = x.val + y.val := by
  refine spec_imp_exists (I128.add_spec (x := x) (y := y) ?_ ?_)
  · rw [I128.min_eq]
    omega
  · rw [I128.max_eq]
    norm_num at hi ⊢
    omega

private theorem widenedProduct (x y : I64) (cap : |x.val * y.val| ≤ (2 : Int) ^ 20) :
    ∃ out, core.convert.num.FromI128I64.from x * core.convert.num.FromI128I64.from y = ok out ∧
      out.val = x.val * y.val := by
  obtain ⟨lo, hi⟩ := abs_le.mp cap
  obtain ⟨out, called, value⟩ := mul128 (core.convert.num.FromI128I64.from x)
    (core.convert.num.FromI128I64.from y)
    (by simp only [core.convert.num.FromI128I64.from_val_eq]; norm_num at lo ⊢; omega)
    (by simp only [core.convert.num.FromI128I64.from_val_eq]; norm_num at hi ⊢; omega)
  exact ⟨out, called, by simpa only [core.convert.num.FromI128I64.from_val_eq] using value⟩

/-- The three coordinates produced by the emitted `frequency` are exact
signed products under the checker’s frequency cap. -/
theorem frequency_returns (frame : kernel.Frame) (l : Array I64 3#usize)
    (cap : ∀ i, |scaledFrequency frame l i| ≤ (2 : Int) ^ 20) :
    ∃ g, kernel.frequency frame l = ok g ∧ ∀ i, (coordinate g i).val = scaledFrequency frame l i := by
  obtain ⟨g0, called0, val0⟩ := widenedProduct _ _ (cap 0)
  obtain ⟨g1, called1, val1⟩ := widenedProduct _ _ (cap 1)
  obtain ⟨g2, called2, val2⟩ := widenedProduct _ _ (cap 2)
  refine ⟨Array.make 3#usize [g0, g1, g2], ?_, ?_⟩
  · simp only [kernel.frequency, read_coordinate frame.scale 0#usize 0 rfl,
      read_coordinate frame.scale 1#usize 1 rfl, read_coordinate frame.scale 2#usize 2 rfl,
      read_coordinate l 0#usize 0 rfl, read_coordinate l 1#usize 1 rfl, read_coordinate l 2#usize 2 rfl,
      lift, bind_tc_ok, called0, called1, called2]
  · intro i
    fin_cases i
    · exact val0
    · exact val1
    · exact val2

private theorem squareBound (x : Int) (cap : |x| ≤ (2 : Int) ^ 20) :
    x ^ 2 ≤ (2 : Int) ^ 40 := by
  calc
    x ^ 2 = |x| * |x| := (pow_two x).trans (abs_mul_abs_self x).symm
    _ ≤ (2 : Int) ^ 20 * 2 ^ 20 := mul_le_mul cap cap (abs_nonneg _) (by decide)
    _ = (2 : Int) ^ 40 := by decide

private theorem square128 (x : I128) (cap : |x.val| ≤ (2 : Int) ^ 20) :
    ∃ out, x * x = ok out ∧ out.val = x.val ^ 2 ∧ 0 ≤ out.val ∧ out.val ≤ (2 : Int) ^ 40 := by
  have hi := squareBound x.val cap
  have lo := sq_nonneg x.val
  obtain ⟨out, called, value⟩ := mul128 x x
    (by rw [← pow_two]; norm_num; omega)
    (by rw [← pow_two]; norm_num at hi ⊢; omega)
  rw [← pow_two] at value
  exact ⟨out, called, value, by omega, by omega⟩

/-- The emitted `squared` computes the entire squared norm without overflow. -/
theorem squared_returns (g : Array I128 3#usize)
    (cap : ∀ i, |(coordinate g i).val| ≤ (2 : Int) ^ 20) :
    ∃ norm, kernel.squared g = ok norm ∧
      norm.val = ∑ i, (coordinate g i).val ^ 2 ∧ 0 ≤ norm.val ∧ norm.val < (2 : Int) ^ 42 := by
  obtain ⟨s0, called0, val0, lo0, hi0⟩ := square128 _ (cap 0)
  obtain ⟨s1, called1, val1, lo1, hi1⟩ := square128 _ (cap 1)
  obtain ⟨s2, called2, val2, lo2, hi2⟩ := square128 _ (cap 2)
  obtain ⟨s01, called01, val01⟩ := add128 s0 s1 (by omega) (by norm_num at hi0 hi1 ⊢; omega)
  obtain ⟨norm, calledNorm, valNorm⟩ := add128 s01 s2 (by omega)
    (by norm_num at hi0 hi1 hi2 ⊢; omega)
  refine ⟨norm, ?_, ?_, by omega, by norm_num at hi0 hi1 hi2 ⊢; omega⟩
  · simp only [kernel.squared, read_coordinate g 0#usize 0 rfl, read_coordinate g 1#usize 1 rfl,
      read_coordinate g 2#usize 2 rfl, bind_tc_ok, called0, called1, called2, called01, calledNorm]
  · rw [valNorm, val01, val0, val1, val2, Fin.sum_univ_three]

/-- Both separately emitted restoring roots are definitionally equal,
including their translated loop bodies. -/
theorem root_floor_eq : kernel.root_floor =
    NavierStokes3RowRootCapture.cartesian.stokes3.certificate.observation.row.kernel.root_floor := rfl

/-- The signed shift in the actual `weight` prefix is exact, and the emitted
floor root has its mathematical Q32 bracket. -/
theorem norm_root_returns (norm : I128) (lo : 0 ≤ norm.val) (hi : norm.val < (2 : Int) ^ 42) :
    ∃ shifted lower, (norm <<< 64#i32) = ok shifted ∧ shifted.val = norm.val * (2 : Int) ^ 64 ∧
      kernel.root_floor shifted = ok lower ∧ 0 ≤ lower.val ∧
      lower.val ^ 2 ≤ norm.val * (2 : Int) ^ 64 ∧ norm.val * (2 : Int) ^ 64 < (lower.val + 1) ^ 2 := by
  have shiftedLo : 0 ≤ norm.val * (2 : Int) ^ 64 := mul_nonneg lo (by decide)
  have shiftedHi : norm.val * (2 : Int) ^ 64 < (2 : Int) ^ 106 := by
    norm_num at hi ⊢
    omega
  obtain ⟨shifted, shiftCall, shiftVal, _⟩ := spec_imp_exists
    (I128.ShiftLeft_IScalar_spec norm 64#i32 (by decide) (by decide))
  have count : (64#i32).toNat = 64 := by decide
  have size : I128.size = (2 : Nat) ^ 128 := by simp only [I128.size, I128.numBits, IScalarTy.I128_numBits_eq]
  rw [count, size, Int.shiftLeft_eq] at shiftVal
  rw [Int.bmod_eq_of_le (by norm_num at shiftedLo ⊢; omega)
    (by norm_num at shiftedHi ⊢; omega)] at shiftVal
  obtain ⟨lower, rootCall, rootLo, rootFloor, rootNext⟩ :=
    Navier.Stokes3RowRootCapture.root_floor_returns shifted (by rwa [shiftVal])
      (by rw [shiftVal]; exact shiftedHi.trans (by decide))
  exact ⟨shifted, lower, shiftCall, shiftVal, by rwa [root_floor_eq], rootLo,
    by simpa only [shiftVal] using rootFloor, by simpa only [shiftVal] using rootNext⟩

/-- The captured prefix is the one executed by `weight` before its
`weight_from_root` call. -/
theorem weight_uses_root (norm shifted lower : I128) (period decay : I64)
    (shiftCall : (norm <<< 64#i32) = ok shifted) (rootCall : kernel.root_floor shifted = ok lower) :
    kernel.weight norm period decay = kernel.weight_from_root lower period decay := by
  simp only [kernel.weight, shiftCall, bind_tc_ok, rootCall]

/-- A collector mode inside the admitted frame reach produces the exact
squared norm and bracket passed as scalar arguments to `HeatRows.include`.
The same assumptions cover a box index since `shape` starts reach at half. -/
theorem frame_frequency_root_returns (frame : kernel.Frame) (l : Array I64 3#usize)
    (reach : Fin 3 → Int) (positive : ∀ i, 0 < (coordinate frame.scale i).val)
    (inReach : ∀ i, |(coordinate l i).val| ≤ reach i)
    (cap : ∀ i, (coordinate frame.scale i).val * reach i ≤ (2 : Int) ^ 20) :
    ∃ g norm shifted lower,
      kernel.frequency frame l = ok g ∧ (∀ i, (coordinate g i).val = scaledFrequency frame l i) ∧
      kernel.squared g = ok norm ∧ norm.val = ∑ i, scaledFrequency frame l i ^ 2 ∧
      0 ≤ norm.val ∧ norm.val < (2 : Int) ^ 42 ∧
      (norm <<< 64#i32) = ok shifted ∧ shifted.val = norm.val * (2 : Int) ^ 64 ∧
      kernel.root_floor shifted = ok lower ∧ 0 ≤ lower.val ∧
      lower.val ^ 2 ≤ norm.val * (2 : Int) ^ 64 ∧ norm.val * (2 : Int) ^ 64 < (lower.val + 1) ^ 2 := by
  have productCap i : |scaledFrequency frame l i| ≤ (2 : Int) ^ 20 := by
    rw [scaledFrequency, abs_mul, abs_of_pos (positive i)]
    exact (mul_le_mul_of_nonneg_left (inReach i) (positive i).le).trans (cap i)
  obtain ⟨g, freqCall, freqVal⟩ := frequency_returns frame l productCap
  obtain ⟨norm, normCall, normVal, normLo, normHi⟩ :=
    squared_returns g (fun i => by rw [freqVal i]; exact productCap i)
  obtain ⟨shifted, lower, shiftCall, shiftVal, rootCall, rootLo, rootFloor, rootNext⟩ :=
    norm_root_returns norm normLo normHi
  exact ⟨g, norm, shifted, lower, freqCall, freqVal, normCall, by simp only [normVal, freqVal],
    normLo, normHi, shiftCall, shiftVal, rootCall, rootLo, rootFloor, rootNext⟩

end Navier.Stokes3RowFrequencyCapture

/-- info: 'Navier.Stokes3RowFrequencyCapture.frequency_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowFrequencyCapture.frequency_returns

/-- info: 'Navier.Stokes3RowFrequencyCapture.squared_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowFrequencyCapture.squared_returns

/-- info: 'Navier.Stokes3RowFrequencyCapture.root_floor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowFrequencyCapture.root_floor_eq

/-- info: 'Navier.Stokes3RowFrequencyCapture.norm_root_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowFrequencyCapture.norm_root_returns

/-- info: 'Navier.Stokes3RowFrequencyCapture.weight_uses_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowFrequencyCapture.weight_uses_root

/-- info: 'Navier.Stokes3RowFrequencyCapture.frame_frequency_root_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowFrequencyCapture.frame_frequency_root_returns
