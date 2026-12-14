import Navier.Stokes3MixedScanCapture.Funs
import Mathlib.Tactic

/-! Exact values for the checked adjugate remainders returned by the emitted lattice test. -/

open Aeneas Aeneas.Std WP Result ControlFlow
open NavierStokes3MixedScanCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedScanCapture

set_option autoImplicit false

def word {α : Type} (words : Array α 3#usize) (i : Fin 3) : α :=
  words.val[i.val]'(by rw [words.length_eq]; exact i.isLt)

def mode (l : Array I64 3#usize) (i : Fin 3) : Int := (word l i).val

def adjugate (entries : Array (Array I64 3#usize) 3#usize) : Matrix (Fin 3) (Fin 3) Int := fun r i =>
  (word (word entries r) i).val

theorem index_word {α : Type} (words : Array α 3#usize) (i : Usize) (j : Fin 3)
    (same : i.val = j.val) : Array.index_usize words i = ok (word words j) := by
  have inside : i.val < words.length := by
    change i.val < words.val.length
    rw [words.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec words i inside)
  refine called.trans (congrArg ok ?_)
  unfold word
  rw [value]
  congr

private theorem step_index (i : Usize) (hi : i.val < 3) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 :=
  spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))

theorem multiply_word (x y : I128) {cap : Int} (bound : |x.val * y.val| ≤ cap)
    (room : cap < 2^127) : ∃ out, x * y = ok out ∧ out.val = x.val * y.val := by
  obtain ⟨lo, hi⟩ := abs_le.mp bound
  refine spec_imp_exists (I128.mul_spec (x := x) (y := y) ?_ ?_)
  · rw [I128.min_eq]
    norm_num at room ⊢
    omega
  · rw [I128.max_eq]
    norm_num at room ⊢
    omega

private theorem add_word (x y : I128) {cap : Int} (bound : |x.val + y.val| ≤ cap)
    (room : cap < 2^127) : ∃ out, x + y = ok out ∧ out.val = x.val + y.val := by
  obtain ⟨lo, hi⟩ := abs_le.mp bound
  refine spec_imp_exists (I128.add_spec (x := x) (y := y) ?_ ?_)
  · rw [I128.min_eq]
    norm_num at room ⊢
    omega
  · rw [I128.max_eq]
    norm_num at room ⊢
    omega

private def rowTerm (a : Array (Array I64 3#usize) 3#usize) (l : Array I64 3#usize)
    (r : Fin 3) (i : Nat) : Int :=
  if h : i < 3 then adjugate a r ⟨i, h⟩ * mode l ⟨i, h⟩ else 0

private theorem rowTerm_bound {a : Array (Array I64 3#usize) 3#usize} {l : Array I64 3#usize}
    (adjCap : ∀ r i, |adjugate a r i| ≤ 2^40) (modeCap : ∀ i, |mode l i| ≤ 2^12)
    (r : Fin 3) {i : Nat} (inside : i < 3) : |rowTerm a l r i| ≤ 2^52 := by
  rw [rowTerm, dif_pos inside, abs_mul]
  exact (mul_le_mul (adjCap r ⟨i, inside⟩) (modeCap ⟨i, inside⟩) (abs_nonneg _) (by decide)).trans_eq
    (by decide)

private theorem rowSum_returns (a : Array (Array I64 3#usize) 3#usize) (l : Array I64 3#usize)
    (adjCap : ∀ r i, |adjugate a r i| ≤ 2^40) (modeCap : ∀ i, |mode l i| ≤ 2^12)
    (row : Usize) (inside : row.val < 3) :
    kernel.on_lattice_loop0_loop0 a l row 0#i128 0#usize ⦃ out =>
      out.val = (adjugate a).mulVec (mode l) ⟨row.val, inside⟩ ⦄ := by
  let r : Fin 3 := ⟨row.val, inside⟩
  let term := rowTerm a l r
  unfold kernel.on_lattice_loop0_loop0
  apply loop.spec_decr_nat (measure := fun s : I128 × Usize => 3 - s.2.val)
    (inv := fun s => s.2.val ≤ 3 ∧ s.1.val = ∑ i ∈ Finset.range s.2.val, term i ∧
      |s.1.val| ≤ (s.2.val : Int) * 2^52)
  · rintro ⟨sum, i⟩ ⟨indexBound, sumValue, sumCap⟩
    change i.val ≤ 3 at indexBound
    change sum.val = ∑ k ∈ Finset.range i.val, term k at sumValue
    change |sum.val| ≤ (i.val : Int) * 2^52 at sumCap
    by_cases more : i < 3#usize
    · have h : i.val < 3 := more
      let j : Fin 3 := ⟨i.val, h⟩
      let x := core.convert.num.FromI128I64.from (word (word a r) j)
      let y := core.convert.num.FromI128I64.from (word l j)
      have productCap : |x.val * y.val| ≤ 2^52 := by
        simp only [x, y, core.convert.num.FromI128I64.from_val_eq]
        change |adjugate a r j * mode l j| ≤ 2^52
        simpa only [rowTerm, dif_pos h, j] using rowTerm_bound adjCap modeCap r h
      obtain ⟨product, productCall, productValue⟩ := multiply_word x y productCap (by decide)
      have productTerm : product.val = term i.val := by
        simp only [productValue, x, y, core.convert.num.FromI128I64.from_val_eq,
          term, rowTerm, dif_pos h, adjugate, mode, j]
      have nextCap : |sum.val + product.val| ≤ (i.val + 1 : Nat) * (2^52 : Int) := calc
        _ ≤ |sum.val| + |product.val| := abs_add_le _ _
        _ ≤ (i.val : Int) * 2^52 + 2^52 := add_le_add sumCap (productValue ▸ productCap)
        _ = _ := by push_cast; ring
      have room : (i.val + 1 : Nat) * (2^52 : Int) < 2^127 := by norm_num; omega
      obtain ⟨nextSum, nextSumCall, nextSumValue⟩ := add_word sum product nextCap room
      obtain ⟨nextIndex, nextIndexCall, nextIndexValue⟩ := step_index i h
      simp only [kernel.on_lattice_loop0_loop0.body, if_pos more,
        index_word a row r rfl, index_word (word a r) i j rfl, index_word l i j rfl,
        bind_tc_ok, lift, x, y, productCall, nextSumCall, nextIndexCall, spec_ok]
      change (nextIndex.val ≤ 3 ∧ nextSum.val = ∑ k ∈ Finset.range nextIndex.val, term k ∧
        |nextSum.val| ≤ (nextIndex.val : Int) * 2^52) ∧ 3 - nextIndex.val < 3 - i.val
      rw [nextIndexValue]
      exact ⟨⟨by omega, by rw [nextSumValue, sumValue, productTerm, Finset.sum_range_succ],
        nextSumValue ▸ nextCap⟩, by omega⟩
    · have value : i.val = 3 := by change ¬ i.val < 3 at more; omega
      simp only [kernel.on_lattice_loop0_loop0.body, if_neg more, spec_ok]
      rw [value] at sumValue
      rw [sumValue]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, term, rowTerm]
      norm_num [Finset.sum_range_succ]
      rfl
  · simp

/-- The unchanged extracted kernel checks every adjugate row with exact Rust signed remainder. -/
theorem on_lattice_returns (frame : kernel.Frame) (l : Array I64 3#usize)
    (det_pos : 0 < frame.determinant.val)
    (adjCap : ∀ r i, |adjugate frame.adjugate r i| ≤ 2^40)
    (modeCap : ∀ i, |mode l i| ≤ 2^12) :
    kernel.on_lattice frame l ⦃ out =>
      (out = true ↔ ∀ r, frame.determinant.val ∣ (adjugate frame.adjugate).mulVec (mode l) r) ⦄ := by
  let d := core.convert.num.FromI128I64.from frame.determinant
  have dVal : d.val = frame.determinant.val := core.convert.num.FromI128I64.from_val_eq _
  simp only [kernel.on_lattice, lift, bind_tc_ok]
  unfold kernel.on_lattice_loop0
  apply loop.spec_decr_nat (measure := fun row : Usize => 3 - row.val)
    (inv := fun row => row.val ≤ 3 ∧ ∀ r : Fin 3, r.val < row.val →
      frame.determinant.val ∣ (adjugate frame.adjugate).mulVec (mode l) r)
  · intro row h
    change row.val ≤ 3 ∧ ∀ r : Fin 3, r.val < row.val →
      frame.determinant.val ∣ (adjugate frame.adjugate).mulVec (mode l) r at h
    obtain ⟨rowCap, passed⟩ := h
    by_cases more : row < 3#usize
    · have within : row.val < 3 := more
      let r : Fin 3 := ⟨row.val, within⟩
      obtain ⟨sum, sumCall, sumValue⟩ := spec_imp_exists
        (rowSum_returns frame.adjugate l adjCap modeCap row within)
      obtain ⟨rem, remCall, remValue⟩ := spec_imp_exists (I128.rem_spec sum (y := d) (dVal ▸ det_pos).ne')
      have zero : rem = 0#i128 ↔
          frame.determinant.val ∣ (adjugate frame.adjugate).mulVec (mode l) r := by
        rw [Int.dvd_iff_tmod_eq_zero, ← sumValue, ← dVal, ← remValue]
        exact ⟨fun h => congrArg IScalar.val h, fun h => IScalar.eq_of_val_eq h⟩
      by_cases divisible : rem = 0#i128
      · have stop : ¬ (rem != 0#i128) = true := by simp [divisible]
        obtain ⟨next, nextCall, nextValue⟩ := step_index row within
        simp only [kernel.on_lattice_loop0.body, if_pos more, sumCall, bind_tc_ok,
          show sum % core.convert.num.FromI128I64.from frame.determinant = ok rem from remCall,
          if_neg stop, nextCall, spec_ok]
        change (next.val ≤ 3 ∧ _) ∧ 3 - next.val < 3 - row.val
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro a before
        have earlier : a.val ≤ row.val := by omega
        rcases earlier.lt_or_eq with earlier | eq
        · exact passed a earlier
        · have ar : a = r := Fin.ext eq
          exact ar ▸ zero.mp divisible
      · have stop : (rem != 0#i128) = true := by simp [divisible]
        simp only [kernel.on_lattice_loop0.body, if_pos more, sumCall, bind_tc_ok,
          show sum % core.convert.num.FromI128I64.from frame.determinant = ok rem from remCall,
          if_pos stop, spec_ok]
        exact ⟨fun no => Bool.noConfusion no, fun all => (divisible (zero.mpr (all r))).elim⟩
    · have last : row.val = 3 := by change ¬ row.val < 3 at more; omega
      simp only [kernel.on_lattice_loop0.body, if_neg more, spec_ok]
      exact ⟨fun _ r => passed r (by rw [last]; exact r.isLt), fun _ => trivial⟩
  · simp

end NavierStokes3MixedScanCapture

/-- info: 'NavierStokes3MixedScanCapture.on_lattice_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedScanCapture.on_lattice_returns
