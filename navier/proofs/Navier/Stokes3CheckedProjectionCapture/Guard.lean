import Navier.Stokes3CheckedProjectionCapture.Funs
import Navier.Stokes3RowComposeCapture.Compose

/-! The emitted post-row capacity check uses the same rectangle that enters projection. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.observation.row
open Navier.Stokes3ProjectionBoxCapture (Row Frequency word)
open NavierStokes3PressureFoldCapture (Indices rowBound)

namespace NavierStokes3CheckedProjectionCapture

set_option autoImplicit false

local notation "ProjectionReply" => core.result.Result I128 NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.CertificateRefusal
local notation "accepted" => core.result.Result.Ok
local notation "refused" => core.result.Result.Err NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.CertificateRefusal.Capacity

private theorem word_read {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (j : Fin n.val) (same : i.val = j.val) : Array.index_usize a i = ok (word a j) := by
  have inside : i.val < a.length := by
    change i.val < a.val.length
    rw [a.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec a i inside)
  refine called.trans (congrArg ok ?_)
  unfold word
  rw [value]
  congr

private theorem mulFrequency (x y : I64) (fit : |x.val * y.val| ≤ (2 : ℤ)^20) :
    ∃ g, (core.convert.num.FromI128I64.from x) * (core.convert.num.FromI128I64.from y) = ok g ∧
      g.val = x.val * y.val := by
  have hs := abs_le.mp fit
  let a := core.convert.num.FromI128I64.from x
  let b := core.convert.num.FromI128I64.from y
  have ha : a.val = x.val := core.convert.num.FromI128I64.from_val_eq x
  have hb : b.val = y.val := core.convert.num.FromI128I64.from_val_eq y
  have lo : I128.min ≤ a.val * b.val := by rw [I128.min_eq, ha, hb]; norm_num at hs ⊢; omega
  have hi : a.val * b.val ≤ I128.max := by rw [I128.max_eq, ha, hb]; norm_num at hs ⊢; omega
  obtain ⟨g, call, value⟩ := spec_imp_exists (I128.mul_spec (x := a) (y := b) lo hi)
  exact ⟨g, call, by rw [value, ha, hb]⟩

theorem frequency_returns (frame : kernel.Frame) (p : Indices)
    (fit : ∀ j : Fin 3, |(word frame.scale j).val * (word p j).val| ≤ (2 : ℤ)^20) :
    ∃ g, kernel.frequency frame p = ok g ∧
      ∀ j : Fin 3, (word g j).val = (word frame.scale j).val * (word p j).val := by
  obtain ⟨g0, c0, v0⟩ := mulFrequency _ _ (fit 0)
  obtain ⟨g1, c1, v1⟩ := mulFrequency _ _ (fit 1)
  obtain ⟨g2, c2, v2⟩ := mulFrequency _ _ (fit 2)
  refine ⟨Array.make 3#usize [g0,g1,g2], ?_, ?_⟩
  · simp only [kernel.frequency, word_read frame.scale 0#usize (0 : Fin 3) rfl,
      word_read frame.scale 1#usize (1 : Fin 3) rfl, word_read frame.scale 2#usize (2 : Fin 3) rfl,
      word_read p 0#usize (0 : Fin 3) rfl, word_read p 1#usize (1 : Fin 3) rfl,
      word_read p 2#usize (2 : Fin 3) rfl, lift, bind_tc_ok, c0, c1, c2]
  · intro j
    fin_cases j
    · exact v0
    · exact v1
    · exact v2

private theorem absolute_returns (x : I128) (room : I128.min < x.val) :
    ∃ out, kernel.absolute x = ok out ∧ out.val = |x.val| := by
  obtain ⟨nx, called, value⟩ := spec_imp_exists (IScalar.neg_step x
    (by rw [IScalar.min_IScalarTy_I128_eq]; exact room.ne'))
  change (-. x) = ok nx at called
  have sign : x < 0#i128 ↔ x.val < 0 := by rfl
  by_cases h : x.val < 0
  · exact ⟨nx, by simp only [kernel.absolute, called, bind_tc_ok, if_pos (sign.mpr h)],
      by rw [value, abs_of_neg h]⟩
  · exact ⟨x, by simp only [kernel.absolute, called, bind_tc_ok, if_neg (mt sign.mp h)],
      by rw [abs_of_nonneg (le_of_not_gt h)]⟩

private theorem projected_same : kernel.projected_square =
    NavierStokes3ProjectionBoxCapture.cartesian.stokes3.certificate.observation.row.kernel.projected_square := rfl

private theorem root_same : kernel.root_ceil =
    NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.root_ceil := rfl

private theorem cap_returns : kernel.ACCUMULATED = ok 576460752303423488#i128 := by
  rw [kernel.ACCUMULATED]
  rfl

private theorem scan_word (x : Row) (j : Usize) (inside : j.val < 12) :
    ∃ q r a, j / 4#usize = ok q ∧ j % 4#usize = ok r ∧
      Array.index_usize x q = ok a ∧
      (∃ (i : Fin 3) (k : Fin 4), i.val = j.val / 4 ∧ k.val = j.val % 4 ∧
        Array.index_usize a r = ok (word (word x i) k)) := by
  obtain ⟨q, qCall, qVal⟩ := spec_imp_exists (Usize.div_spec j (y := 4#usize) (by decide))
  obtain ⟨r, rCall, rVal⟩ := spec_imp_exists (Usize.rem_spec j (y := 4#usize) (by decide))
  change q.val = j.val / 4 at qVal
  change r.val = j.val % 4 at rVal
  let i : Fin 3 := ⟨j.val / 4, by omega⟩
  let k : Fin 4 := ⟨j.val % 4, by omega⟩
  exact ⟨q, r, word x i, qCall, rCall, word_read x q i qVal, i, k, rfl, rfl,
    word_read (word x i) r k rVal⟩

private theorem guard_next (x : Row) (frame : kernel.Frame) (l : Indices)
    (j : Usize) (inside : j.val < 12)
    (wordSafe : rowBound x ((2 : ℤ)^111)) :
    ∃ i : Fin 3, ∃ k : Fin 4, i.val * 4 + k.val = j.val ∧
      if |(word (word x i) k).val| ≤ (2 : ℤ)^59 then
        ∃ t, kernel.project_checked_row_loop.body x frame l j = ok (.cont t) ∧ t.val = j.val + 1
      else kernel.project_checked_row_loop.body x frame l j = ok (.done refused) := by
  obtain ⟨q,r,a,qCall,rCall,aCall,i,k,iVal,kVal,wCall⟩ := scan_word x j inside
  let w := word (word x i) k
  have inRange : I128.min < w.val := by
    rw [I128.min_eq]
    linarith [(abs_le.mp (wordSafe i k)).1]
  obtain ⟨m, mCall, mVal⟩ := absolute_returns w inRange
  have enter : j < 12#usize := inside
  have coordinates : i.val * 4 + k.val = j.val := by omega
  refine ⟨i,k,coordinates, ?_⟩
  have hgt : m > (576460752303423488#i128 : I128) ↔ (2 : ℤ)^59 < |w.val| := by
    change (2 : ℤ)^59 < m.val ↔ (2 : ℤ)^59 < |w.val|
    rw [mVal]
  by_cases fits : |w.val| ≤ (2 : ℤ)^59
  · have noRefusal := mt hgt.mp (not_lt_of_ge fits)
    have addFit : j.val + (1#usize : Usize).val ≤ Usize.max := by
      have room : 12 ≤ Usize.max := by scalar_tac
      change j.val + 1 ≤ Usize.max
      omega
    obtain ⟨t, tCall, tVal⟩ := spec_imp_exists (Usize.add_spec addFit)
    rw [if_pos fits]
    refine ⟨t, ?_, tVal⟩
    simp only [kernel.project_checked_row_loop.body, if_pos enter, qCall, rCall, aCall, wCall,
      ← show w = word (word x i) k from rfl, bind_tc_ok, mCall, cap_returns, if_neg noRefusal, tCall]
  · have refusal := hgt.mpr (lt_of_not_ge fits)
    rw [if_neg fits]
    simp only [kernel.project_checked_row_loop.body, if_pos enter, qCall, rCall, aCall, wCall,
      ← show w = word (word x i) k from rfl, bind_tc_ok, mCall, cap_returns, if_pos refusal]

private theorem guard_done (x : Row) (frame : kernel.Frame) (l : Indices)
    (j : Usize) (done : ¬ j.val < 12) (g : Frequency) (raw : I128)
    (frequency : kernel.frequency frame l = ok g)
    (projection : (do
      let square ← NavierStokes3ProjectionBoxCapture.cartesian.stokes3.certificate.observation.row.kernel.projected_square x g
      NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.root_ceil square) = ok raw) :
    kernel.project_checked_row_loop.body x frame l j = ok (.done (accepted raw)) := by
  have skip : ¬ j < 12#usize := done
  simp only [kernel.project_checked_row_loop.body, if_neg skip, frequency, bind_tc_ok,
    projected_same, root_same]
  cases h : NavierStokes3ProjectionBoxCapture.cartesian.stokes3.certificate.observation.row.kernel.projected_square x g with
  | ok square =>
    simp only [h, bind_tc_ok] at projection ⊢
    simp only [projection, bind_tc_ok]
  | fail e => simp only [h, bind_tc_fail] at projection; cases projection
  | div => simp only [h, bind_tc_div] at projection; cases projection

private theorem all_scanned (x : Row) (j : ℕ) (finished : 12 ≤ j)
    (passed : ∀ (i : Fin 3) (k : Fin 4), i.val * 4 + k.val < j →
      |(word (word x i) k).val| ≤ (2 : ℤ)^59) :
    rowBound x ((2 : ℤ)^59) := by
  intro i k
  exact passed i k (by have iLt := i.isLt; have kLt := k.isLt; omega)

/-- The actual emitted endpoint guard either returns the Rust capacity refusal
or continues into the existing projection on the same rectangle. Frequency
admission is needed only on the accept branch. -/
theorem project_checked_row_refuses (x : Row) (frame : kernel.Frame) (l : Indices)
    (wordSafe : rowBound x ((2 : ℤ)^111))
    (capacity : ¬ rowBound x ((2 : ℤ)^59)) :
    kernel.project_checked_row x frame l = ok refused := by
  have run : kernel.project_checked_row x frame l ⦃ reply => reply = refused ⦄ := by
    unfold kernel.project_checked_row kernel.project_checked_row_loop
    apply loop.spec_decr_nat (measure := fun j : Usize => 12 - j.val)
      (inv := fun j : Usize => ∀ (i : Fin 3) (k : Fin 4), i.val * 4 + k.val < j.val →
        |(word (word x i) k).val| ≤ (2 : ℤ)^59)
    · intro j passed
      by_cases inside : j.val < 12
      · obtain ⟨i,k,atWord,checked⟩ := guard_next x frame l j inside wordSafe
        split at checked
        · rename_i good
          obtain ⟨t,call,next⟩ := checked
          simp only [call, spec_ok]
          refine ⟨?_, by omega⟩
          intro i' k' before
          by_cases older : i'.val * 4 + k'.val < j.val
          · exact passed i' k' older
          · have ip := i.isLt
            have kp := k.isLt
            have ip' := i'.isLt
            have kp' := k'.isLt
            have hi : i' = i := Fin.ext (by omega)
            have hk : k' = k := Fin.ext (by omega)
            simpa only [hi,hk] using good
        · simp only [checked, spec_ok]
      · exact (capacity (all_scanned x j.val (by omega) passed)).elim
    · intro i k before
      change i.val * 4 + k.val < 0 at before
      omega
  obtain ⟨reply,returned,rfl⟩ := spec_imp_exists run
  exact returned

/-- Admission and its projection result agree with the already checked
square/ceil sequence, using the exact emitted frequency from this Frame. -/
theorem project_checked_row_accepts (x : Row) (frame : kernel.Frame) (l : Indices)
    (capacity : rowBound x ((2 : ℤ)^59))
    (g : Frequency) (raw : I128) (frequency : kernel.frequency frame l = ok g)
    (projection : (do
      let square ← NavierStokes3ProjectionBoxCapture.cartesian.stokes3.certificate.observation.row.kernel.projected_square x g
      NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.root_ceil square) = ok raw) :
    kernel.project_checked_row x frame l = ok (accepted raw) := by
  have run : kernel.project_checked_row x frame l ⦃ reply => reply = accepted raw ⦄ := by
    unfold kernel.project_checked_row kernel.project_checked_row_loop
    apply loop.spec_decr_nat (measure := fun j : Usize => 12 - j.val) (inv := fun _ => True)
    · intro j _
      by_cases inside : j.val < 12
      · have safe : rowBound x ((2 : ℤ)^111) := fun i k => (capacity i k).trans (by decide)
        obtain ⟨i,k,_,checked⟩ := guard_next x frame l j inside safe
        rw [if_pos (capacity i k)] at checked
        obtain ⟨t,call,next⟩ := checked
        simp only [call, spec_ok]
        exact ⟨True.intro, by omega⟩
      · simp only [guard_done x frame l j inside g raw frequency projection, spec_ok]
    · trivial
  obtain ⟨reply,returned,rfl⟩ := spec_imp_exists run
  exact returned

end NavierStokes3CheckedProjectionCapture

/-- info: 'NavierStokes3CheckedProjectionCapture.project_checked_row_refuses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3CheckedProjectionCapture.project_checked_row_refuses

/-- info: 'NavierStokes3CheckedProjectionCapture.project_checked_row_accepts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3CheckedProjectionCapture.project_checked_row_accepts
