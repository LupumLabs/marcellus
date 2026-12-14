import Navier.FourierSchurCapture.Overlap
import Navier.CyclicTail.DirectGram

/-! Accepted direct Gram rows include the rounding allowance, the signed
dot product and the diagonal reserve before taking absolute values. -/

namespace Navier.FourierSchurCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open Navier.CheckedLoop Navier.CyclicTail Gram
open NavierFourierSchurCapture hom_poly.schur hom_poly.kernel

set_option autoImplicit false
set_option warningAsError true

variable {n : ℕ} {size : Usize} {matrix factor : Slice I64}
  {M Z : Fin n → Fin n → ℤ}

/-- Both arrays use row-major storage. The shared dot routine indexes
columns of the transpose. -/
def RowMajor (B : Fin n → Fin n → ℤ) (data : Slice I64) : Prop :=
  Matches (fun j i => B i j) data

private def charge (M Z : Fin n → Fin n → ℤ) (i j : Fin n) : ℤ :=
  |2 ^ 32 * M i j - (∑ k, Z i k * Z j k) - (if i = j then 2 ^ 56 else 0)|

private theorem abs_exact {x y : I128}
    (run : (if x < 0#i128 then -. x else ok x) = ok y) :
    y.val = |x.val| := by
  split at run
  · rename_i neg
    rw [abs_of_neg (show x.val < 0 from (IScalar.lt_equiv _ _).mp neg)]
    exact signed run
  · rename_i nonneg
    cases Result.ok.inj run
    exact (abs_of_nonneg (le_of_not_gt ((IScalar.lt_equiv _ _).not.mp nonneg))).symm

private theorem shift : (1#i128 <<< 56#i32) = ok 72057594037927936#i128 := by rfl

private theorem reserve_exact {i j : Usize} (hi : i.val < n) (hj : j.val < n) {r : I128}
    (run : (if i = j then ok 72057594037927936#i128 else ok 0#i128) = ok r) :
    r.val = if (⟨i.val, hi⟩ : Fin n) = ⟨j.val, hj⟩ then 2 ^ 56 else 0 := by
  simp only [Fin.ext_iff, ← UScalar.eq_equiv]
  split at run
  · rename_i same
    cases Result.ok.inj run
    rw [if_pos same]
    rfl
  · rename_i diff
    cases Result.ok.inj run
    rw [if_neg diff]
    rfl

private theorem direct_row {q : ℕ} {idx : Fin q → Fin n}
    (hm : Matches (fun j k => M (idx k) j) matrix) (hz : RowMajor Z factor)
    (hn : size.val = n) (small : n ≤ 2048) {row i : Usize} (hr : row.val < q)
    (hi : i.val < n) (select : idx ⟨row.val, hr⟩ = ⟨i.val, hi⟩)
    {band : Usize × Usize} (cover : Covers (fun k r => Z r k) band)
    (run : direct_row_fits matrix factor size row i band = ok true) :
    (∑ j, charge M Z ⟨i.val, hi⟩ j) + (n : ℤ) * 2 ^ 31 ≤ 2 ^ 56 := by
  have wide : (UScalar.hcast .I128 size).val = size.val := by
    have spec := UScalar.hcast_inBounds_spec .I128 size (by scalar_tac)
    simpa only [lift, spec_ok] using spec
  simp only [direct_row_fits, lift, bind_tc_ok] at run
  obtain ⟨initial, mul, run⟩ := bind_ok_of_ok run
  have init : initial.val = (n : ℤ) * 2 ^ 31 := by
    have h : initial.val = (UScalar.hcast .I128 size).val * (2147483648#i128).val := signed mul
    rw [h, wide, hn]
    rfl
  let term := charge M Z ⟨i.val, hi⟩
  unfold direct_row_fits_loop at run
  refine loop_of_ok run (fun s => s.2.val ≤ n ∧ s.1.val ≤ 2 ^ 56 ∧
    s.1.val = (∑ j ∈ before s.2.val, term j) + (n : ℤ) * 2 ^ 31) ?_ ?_
  · change 0 ≤ n ∧ initial.val ≤ 2 ^ 56 ∧ initial.val =
      (∑ j ∈ before 0, term j) + (n : ℤ) * 2 ^ 31
    refine ⟨Nat.zero_le _, init.trans_le ?_, by simp [init]⟩
    calc
      _ ≤ (2048 : ℤ) * 2 ^ 31 := by
        gcongr
        exact_mod_cast small
      _ ≤ _ := by norm_num
  rintro ⟨total, j⟩ ⟨inside, bound, prior⟩ flow call
  dsimp only at inside bound prior call
  by_cases more : j < size
  · have hj : j.val < n := hn ▸ (UScalar.lt_equiv _ _).mp more
    simp only [direct_row_fits_loop.body, if_pos more, lift, bind_tc_ok, shift] at call
    obtain ⟨_, base, call⟩ := bind_ok_of_ok call
    obtain ⟨_, index, call⟩ := bind_ok_of_ok call
    obtain ⟨word, read, call⟩ := bind_ok_of_ok call
    obtain ⟨entry, scale, call⟩ := bind_ok_of_ok call
    obtain ⟨r, reserve, call⟩ := bind_ok_of_ok call
    obtain ⟨d, dotRun, call⟩ := bind_ok_of_ok call
    obtain ⟨z, subDot, call⟩ := bind_ok_of_ok call
    obtain ⟨res, subReserve, call⟩ := bind_ok_of_ok call
    obtain ⟨mag, absRun, call⟩ := bind_ok_of_ok call
    obtain ⟨total', add, call⟩ := bind_ok_of_ok call
    by_cases excess : total' > 72057594037927936#i128
    · rw [if_pos excess] at call
      cases Result.ok.inj call
      intro h
      cases h
    rw [if_neg excess] at call
    obtain ⟨next, adv, call⟩ := bind_ok_of_ok call
    have step := next_val adv
    have entryVal : entry.val = 2 ^ 32 * M ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
      have h : entry.val = (IScalar.cast .I128 word).val * (4294967296#i128).val := signed scale
      rw [h, read_entry hm hn hr hj base index read, select, mul_comm]
      rfl
    have zVal : z.val = entry.val - d.val := signed subDot
    have resVal : res.val = z.val - r.val := signed subReserve
    have magVal : mag.val = term ⟨j.val, hj⟩ := by
      rw [abs_exact absRun, resVal, zVal, entryVal, overlap_dot_exact hz hn cover hi hj dotRun,
        reserve_exact hi hj reserve]
      rfl
    have totalVal : total'.val = total.val + mag.val := signed add
    cases Result.ok.inj call
    refine ⟨by dsimp; omega, (IScalar.le_equiv _ _).mp (le_of_not_gt excess), ?_⟩
    dsimp only
    rw [totalVal, prior, magVal, step, sum_before_succ _ hj, add_right_comm]
  · have doneJ : j.val = n := by
      have := (UScalar.lt_equiv _ _).not.mp more
      omega
    simp only [direct_row_fits_loop.body, if_neg more, Result.ok.injEq] at call
    subst flow
    intro _
    simpa only [doneJ, before_full, term] using prior.symm.trans_le bound

variable {first count : Usize} {idx : Fin count.val → Fin n}

private theorem direct_rows (hm : Matches (fun j k => M (idx k) j) matrix)
    (hz : RowMajor Z factor) (hn : size.val = n) (small : n ≤ 2048)
    (order : ∀ k, (idx k).val = first.val + k.val)
    {band : Usize × Usize} (cover : Covers (fun k r => Z r k) band)
    (run : check_direct_gram_panel_loop matrix factor size first count band 0#usize =
      ok HomStatus.Ok) :
    ∀ k, (∑ j, charge M Z (idx k) j) + (n : ℤ) * 2 ^ 31 ≤ 2 ^ 56 := by
  unfold check_direct_gram_panel_loop at run
  refine loop_of_ok run (fun cursor => ∀ k : Fin count.val, k.val < cursor.val →
    (∑ j, charge M Z (idx k) j) + (n : ℤ) * 2 ^ 31 ≤ 2 ^ 56) ?_ ?_
  · simp
  intro cursor prior flow call
  by_cases more : cursor < count
  · have here := (UScalar.lt_equiv _ _).mp more
    simp only [check_direct_gram_panel_loop.body, if_pos more] at call
    obtain ⟨i, offset, call⟩ := bind_ok_of_ok call
    obtain ⟨b, checked, call⟩ := bind_ok_of_ok call
    cases b with
    | false =>
      cases Result.ok.inj call
      intro h
      cases h
    | true =>
      simp only [if_true] at call
      obtain ⟨next, adv, call⟩ := bind_ok_of_ok call
      have step := next_val adv
      cases Result.ok.inj call
      intro k hk
      by_cases earlier : k.val < cursor.val
      · exact prior k earlier
      have same : k = ⟨cursor.val, here⟩ := Fin.ext (by dsimp; omega)
      have shift : i.val = first.val + cursor.val := unsigned offset
      have pos : (idx ⟨cursor.val, here⟩).val = i.val := (order _).trans shift.symm
      have hi : i.val < n := pos ▸ (idx ⟨cursor.val, here⟩).isLt
      have select : idx ⟨cursor.val, here⟩ = ⟨i.val, hi⟩ := Fin.ext pos
      rw [same, select]
      exact direct_row hm hz hn small here hi select cover checked
  · simp only [check_direct_gram_panel_loop.body, if_neg more, Result.ok.injEq] at call
    subst flow
    intro _ k
    have := (UScalar.lt_equiv _ _).not.mp more
    exact prior k (by omega)

/-- A successful panel pays for all columns of each supplied row. -/
theorem check_direct_gram_panel_rows (hm : Matches (fun j k => M (idx k) j) matrix)
    (hz : RowMajor Z factor) (hn : size.val = n)
    (order : ∀ k, (idx k).val = first.val + k.val)
    (run : check_direct_gram_panel matrix factor size first count = ok HomStatus.Ok) :
    ∀ k, Arithmetic.IntegerGram.charge (2 ^ 32) (2 ^ 56) (2 ^ 31) M Z (idx k) ≤ 2 ^ 56 := by
  simp only [Arithmetic.IntegerGram.charge, Fintype.card_fin]
  simp only [check_direct_gram_panel, lift, bind_tc_ok] at run
  split at run
  · cases run
  iterate 5 (split at run; · cases run)
  have small : n ≤ 2048 := by
    rw [← hn]
    exact (UScalar.le_equiv _ _).mp (le_of_not_gt (by assumption : ¬size > 2048#usize))
  obtain ⟨_, _, run⟩ := bind_ok_of_ok run
  split at run
  · cases run
  obtain ⟨_, _, run⟩ := bind_ok_of_ok run
  iterate 2 (split at run; · cases run)
  obtain ⟨fits, _, run⟩ := bind_ok_of_ok run
  split at run
  · obtain ⟨band, scan, run⟩ := bind_ok_of_ok run
    exact direct_rows hm hz hn small order (factor_band_covers hz hn scan) run
  · cases run

/-- Every ordered row is charged in full, even for asymmetric input words. -/
theorem check_direct_gram_rows
    (hm : RowMajor M matrix) (hz : RowMajor Z factor) (hn : size.val = n)
    (run : check_direct_gram matrix factor size = ok HomStatus.Ok) :
    ∀ i, Arithmetic.IntegerGram.charge (2 ^ 32) (2 ^ 56) (2 ^ 31) M Z i ≤ 2 ^ 56 := by
  subst n
  exact check_direct_gram_panel_rows (count := size) (idx := id) (first := 0#usize)
    hm hz rfl (fun k => (Nat.zero_add k.val).symm) run

/-- Each row must occur in an accepted panel of the same matrix and factor.
Overlaps and the order of submission do not affect the result. -/
def PanelCover (M : Fin n → Fin n → ℤ) (factor : Slice I64) (size : Usize) : Prop :=
  ∀ i, ∃ (matrix : Slice I64) (first count : Usize) (idx : Fin count.val → Fin n),
    i ∈ Set.range idx ∧ (∀ k, (idx k).val = first.val + k.val) ∧
    Matches (fun j k => M (idx k) j) matrix ∧
    check_direct_gram_panel matrix factor size first count = ok HomStatus.Ok

theorem PanelCover.gram (panels : PanelCover M factor size) (A : Fin n → Fin n → ℝ)
    (hz : RowMajor Z factor) (hn : size.val = n)
    (symm : ∀ i j, A i j = A j i)
    (rounding : ∀ i j, |2 ^ 80 * A i j - 2 ^ 32 * (M i j : ℝ)| ≤ 2 ^ 31) :
    DirectGram A M Z := by
  refine ⟨symm, rounding, fun i => ?_⟩
  obtain ⟨_, _, _, _, ⟨k, rfl⟩, order, hm, run⟩ := panels i
  exact check_direct_gram_panel_rows hm hz hn order run k

/-- If the symmetric words already include a diagonal deduction, the
assembly and quantization errors can share one budget per row. -/
theorem PanelCover.nonneg (panels : PanelCover M factor size) (A : Fin n → Fin n → ℝ)
    (hz : RowMajor Z factor) (hn : size.val = n) {δ : ℝ}
    (symm : ∀ i j, A i j = A j i) (mirror : ∀ i j, M i j = M j i)
    (error : ∀ i, ∑ j, |A i j - (M i j : ℝ) / 2 ^ 48 - (if i = j then δ else 0)| ≤ δ)
    (x : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, A i j * x i * x j := by
  let B := fun i j => (M i j : ℝ) / 2 ^ 48
  have hs : ∀ i j, B i j = B j i := fun i j => by unfold B; rw [mirror i j]
  have gram := panels.gram B hz hn hs (by
    intro i j
    have exactWord : 2 ^ 80 * B i j - 2 ^ 32 * (M i j : ℝ) = 0 := by unfold B; ring
    rw [exactWord, abs_zero]
    norm_num)
  exact Arithmetic.IntegerGram.nonneg_of_row_error symm hs error gram.nonneg x

/-- Symmetry and entry rounding concern the actual matrix. The captured
execution supplies the integer row inequalities. -/
theorem check_direct_gram_sound (A : Fin n → Fin n → ℝ)
    (hm : RowMajor M matrix) (hz : RowMajor Z factor) (hn : size.val = n)
    (symm : ∀ i j, A i j = A j i)
    (rounding : ∀ i j, |2 ^ 80 * A i j - 2 ^ 32 * (M i j : ℝ)| ≤ 2 ^ 31)
    (run : check_direct_gram matrix factor size = ok HomStatus.Ok) :
    DirectGram A M Z :=
  ⟨symm, rounding, check_direct_gram_rows hm hz hn run⟩

theorem check_direct_gram_nonneg (A : Fin n → Fin n → ℝ)
    (hm : RowMajor M matrix) (hz : RowMajor Z factor) (hn : size.val = n)
    (symm : ∀ i j, A i j = A j i)
    (rounding : ∀ i j, |2 ^ 80 * A i j - 2 ^ 32 * (M i j : ℝ)| ≤ 2 ^ 31)
    (run : check_direct_gram matrix factor size = ok HomStatus.Ok) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, A i j * x i * x j :=
  (check_direct_gram_sound A hm hz hn symm rounding run).nonneg x

end Navier.FourierSchurCapture

/-- info: 'Navier.FourierSchurCapture.check_direct_gram_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.check_direct_gram_rows

/-- info: 'Navier.FourierSchurCapture.check_direct_gram_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.check_direct_gram_sound

/-- info: 'Navier.FourierSchurCapture.check_direct_gram_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.check_direct_gram_nonneg

/-- info: 'Navier.FourierSchurCapture.check_direct_gram_panel_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.check_direct_gram_panel_rows

/-- info: 'Navier.FourierSchurCapture.PanelCover.gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.PanelCover.gram

/-- info: 'Navier.FourierSchurCapture.PanelCover.nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.PanelCover.nonneg
