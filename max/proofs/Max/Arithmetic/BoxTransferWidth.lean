import Max.Arithmetic.BoxTransferAssembly

/-! Exact least common multiples from native adjacent-knot width registration. -/

namespace Max.BoxTransferWidth

open Aeneas Aeneas.Std Result ControlFlow WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferAssembly

set_option autoImplicit false

private def adjacentWidth (grid : Slice U16) (i : Nat) : Nat :=
  tick grid (i + 1) - tick grid i

private def prefixLCM (grid : Slice U16) : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (prefixLCM grid n) (adjacentWidth grid n)

/-- The least common multiple of the adjacent knot widths. -/
def widthLCM (grid : Slice U16) : Nat :=
  prefixLCM grid (grid.length - 1)

private theorem prefixLCM_dvd_iff (grid : Slice U16) (count candidate : Nat) :
    prefixLCM grid count ∣ candidate ↔ ∀ i, i < count → adjacentWidth grid i ∣ candidate := by
  induction count with
  | zero => simp [prefixLCM]
  | succ n ih =>
    rw [prefixLCM, Nat.lcm_dvd_iff, ih]
    constructor
    · rintro ⟨earlier, last⟩ i bound
      by_cases atLast : i = n
      · exact atLast ▸ last
      · exact earlier i (by omega)
    · intro all
      exact ⟨fun i bound => all i (by omega), all n (by omega)⟩

theorem widthLCM_dvd_iff (grid : Slice U16) (candidate : Nat) :
    widthLCM grid ∣ candidate ↔ ∀ i, i + 1 < grid.length →
      tick grid (i + 1) - tick grid i ∣ candidate := by
  rw [widthLCM, prefixLCM_dvd_iff]
  constructor <;> intro h i bound <;> exact h i (by omega)

private theorem prefixLCM_positive (grid : Slice U16)
    (ordered : ∀ i, i + 1 < grid.length → tick grid i < tick grid (i + 1))
    (count : Nat) (bound : count ≤ grid.length - 1) : 0 < prefixLCM grid count := by
  induction count with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have widthPositive : 0 < adjacentWidth grid n := Nat.sub_pos_of_lt (ordered n (by omega))
    exact Nat.lcm_pos (ih (by omega)) widthPositive

theorem widthLCM_positive (grid : Slice U16)
    (ordered : ∀ i, i + 1 < grid.length → tick grid i < tick grid (i + 1)) :
    0 < widthLCM grid :=
  prefixLCM_positive grid ordered _ (Nat.le_refl _)

private theorem prefixLCM_le (grid : Slice U16)
    (ordered : ∀ i, i + 1 < grid.length → tick grid i < tick grid (i + 1))
    {count : Nat} (bound : count ≤ grid.length - 1) :
    prefixLCM grid count ≤ widthLCM grid := by
  apply Nat.le_of_dvd (widthLCM_positive grid ordered)
  have all := (widthLCM_dvd_iff grid (widthLCM grid)).mp (Nat.dvd_refl _)
  exact (prefixLCM_dvd_iff grid count _).mpr (fun i inside => all i (by omega))

private theorem gcd_loop_execution (a b : U64) :
    ∃ out : U64, gcd_loop a b = ok out ∧ out.val = Nat.gcd a.val b.val := by
  by_cases zero : b = 0#u64
  · refine ⟨a, ?_, ?_⟩
    · change loop _ (a, b) = _
      rw [loop.eq_1]
      simp [gcd_loop.body, zero]
    · rw [zero]
      change a.val = Nat.gcd a.val 0
      rw [Nat.gcd_zero_right]
  · have nonzero : b.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨rem, remRun, remVal⟩ := spec_imp_exists (UScalar.rem_spec a nonzero)
    obtain ⟨out, run, value⟩ := gcd_loop_execution b rem
    have step : gcd_loop.body a b = ok (cont (b, rem)) := by
      simp [gcd_loop.body, zero, remRun]
    refine ⟨out, ?_, ?_⟩
    · change loop _ (a, b) = _
      rw [loop.eq_1]
      dsimp only
      rw [step]
      exact run
    · calc
        out.val = Nat.gcd b.val rem.val := value
        _ = Nat.gcd (a.val % b.val) b.val := by rw [remVal, Nat.gcd_comm]
        _ = Nat.gcd b.val a.val := (Nat.gcd_rec b.val a.val).symm
        _ = Nat.gcd a.val b.val := Nat.gcd_comm _ _
termination_by b.val
decreasing_by
  rw [remVal]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero nonzero)

private theorem lcm_after_dividing (a b : Nat) :
    (a / Nat.gcd a b) * b = Nat.lcm a b := by
  calc
    (a / Nat.gcd a b) * b = b * (a / Nat.gcd a b) := Nat.mul_comm _ _
    _ = b * a / Nat.gcd a b := (Nat.mul_div_assoc b (Nat.gcd_dvd_left a b)).symm
    _ = Nat.lcm a b := by rw [Nat.lcm_eq_mul_div, Nat.mul_comm a b]

private theorem common_width_loop_execution (grid : Slice U16) (multiple : U64) (index : Usize)
    (ordered : ∀ i, i + 1 < grid.length → tick grid i < tick grid (i + 1))
    (indexPositive : 1 ≤ index.val) (indexBound : index.val ≤ grid.length)
    (multipleVal : multiple.val = prefixLCM grid (index.val - 1)) :
    ∃ result : Option U64, common_width_loop grid (Slice.len grid) multiple index = ok result ∧
      match result with
      | some out => out.val = widthLCM grid
      | none => U64.max < widthLCM grid := by
  by_cases active : index.val < grid.length
  · have predFits : (1#usize : Usize).val ≤ index.val := indexPositive
    obtain ⟨left, leftRun, leftVal, _⟩ := spec_imp_exists (Usize.sub_spec predFits)
    change left.val = index.val - 1 at leftVal
    have leftBound : left.val < grid.length := by omega
    have leftNext : left.val + 1 = index.val := by omega
    have widthPositive : tick grid left.val < tick grid index.val := by
      rw [← leftNext]
      exact ordered left.val (by omega)
    have subFits : grid.val[left.val].val ≤ grid.val[index.val].val := by
      rw [tick_get grid left leftBound, tick_get grid index active]
      exact widthPositive.le
    obtain ⟨difference, differenceRun, differenceVal, _⟩ := spec_imp_exists (U16.sub_spec subFits)
    let width := core.convert.num.FromU64U16.from difference
    have widthVal : width.val = adjacentWidth grid (index.val - 1) := by
      change (core.convert.num.FromU64U16.from difference).val = _
      rw [core.convert.num.FromU64U16.from_val_eq, differenceVal,
        tick_get grid left leftBound, tick_get grid index active, adjacentWidth, ← leftVal, leftNext]
    obtain ⟨divisor, gcdRun, divisorVal⟩ := gcd_loop_execution multiple width
    have gcdRan : transfer.gcd multiple (core.convert.num.FromU64U16.from difference) =
        ok divisor := gcdRun
    have divisorNonzero : divisor.val ≠ 0 := by
      rw [divisorVal]
      apply (Nat.gcd_pos_of_pos_right multiple.val ?_).ne'
      rw [widthVal, adjacentWidth, ← leftVal, leftNext]
      exact Nat.sub_pos_of_lt widthPositive
    obtain ⟨quotient, quotientRun, quotientVal⟩ := UScalar.div_spec multiple divisorNonzero
    have productVal : quotient.val * width.val = prefixLCM grid index.val := by
      rw [quotientVal, divisorVal, lcm_after_dividing, multipleVal, widthVal]
      change prefixLCM grid (index.val - 1 + 1) = _
      rw [Nat.sub_add_cancel indexPositive]
    have body : common_width_loop.body grid (Slice.len grid) multiple index =
        (match U64.checked_mul quotient width with
        | none => ok (done none)
        | some next => do
          let j ← index + 1#usize
          ok (cont (next, j))) := by
      simp only [common_width_loop.body, UScalar.lt_equiv, Slice.len_val, active, if_true,
        index_read grid index active, leftRun, index_read grid left leftBound, differenceRun,
        bind_tc_ok, lift, gcdRan, quotientRun, width]
      cases U64.checked_mul quotient (core.convert.num.FromU64U16.from difference) with
      | none =>
        simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
          core.intrinsics.assume, read_discriminant]
      | some next => rfl
    have product := U64.checked_mul_bv_spec quotient width
    cases productRun : U64.checked_mul quotient width with
    | none =>
      have overflow : U64.max < prefixLCM grid index.val := by
        simpa only [productRun, productVal] using product
      refine ⟨none, ?_, overflow.trans_le (prefixLCM_le grid ordered (by omega))⟩
      change loop _ (multiple, index) = _
      rw [loop.eq_1]
      dsimp only
      rw [body, productRun]
    | some next =>
      rw [productRun] at product
      have nextVal : next.val = prefixLCM grid index.val := product.2.1.trans productVal
      obtain ⟨j, incRun, incVal⟩ := successor index active grid.length_ineq
      have nextPrefix : next.val = prefixLCM grid (j.val - 1) := by
        simpa only [incVal, Nat.add_sub_cancel] using nextVal
      obtain ⟨result, run, exactValue⟩ := common_width_loop_execution grid next j ordered
        (by omega) (by omega) nextPrefix
      refine ⟨result, ?_, exactValue⟩
      have step : common_width_loop.body grid (Slice.len grid) multiple index = ok (cont (next, j)) := by
        simp only [body, productRun, incRun, bind_tc_ok]
      change loop _ (multiple, index) = _
      rw [loop.eq_1]
      dsimp only
      rw [step]
      exact run
  · refine ⟨some multiple, ?_, ?_⟩
    · change loop _ (multiple, index) = _
      rw [loop.eq_1]
      simp [common_width_loop.body, UScalar.lt_equiv, active]
    · have finished : index.val = grid.length := by omega
      simpa only [finished, widthLCM] using multipleVal
termination_by grid.length - index.val
decreasing_by omega

/-- Native width registration computes the full LCM, or detects its overflow. -/
theorem common_width_execution (grid : Slice U16) (valid : ValidGrid grid) :
    ∃ result : Option U64, common_width grid = ok result ∧
      match result with
      | some multiple => multiple.val = widthLCM grid ∧ GridScale grid multiple
      | none => U64.max < widthLCM grid := by
  have start : 1 ≤ grid.length := Nat.le_trans (by decide : 1 ≤ 2) valid.size.1
  obtain ⟨result, run, value⟩ := common_width_loop_execution grid 1#u64 1#usize valid.ordered
    (by decide) start rfl
  cases result with
  | none => exact ⟨none, run, value⟩
  | some multiple =>
    refine ⟨some multiple, run, value, valid, ?_, ?_⟩
    · exact value ▸ widthLCM_positive grid valid.ordered
    · rw [value]
      exact (widthLCM_dvd_iff grid (widthLCM grid)).mp (Nat.dvd_refl _)

theorem common_width_fits (grid : Slice U16) (valid : ValidGrid grid)
    (fits : widthLCM grid ≤ U64.max) :
    ∃ multiple : U64, common_width grid = ok (some multiple) ∧
      multiple.val = widthLCM grid ∧ GridScale grid multiple := by
  obtain ⟨result, run, value⟩ := common_width_execution grid valid
  cases result with
  | some multiple => exact ⟨multiple, run, value⟩
  | none => exact (Nat.not_lt_of_ge fits value).elim

theorem common_width_overflow (grid : Slice U16) (valid : ValidGrid grid)
    (overflow : U64.max < widthLCM grid) :
    common_width grid = ok none := by
  obtain ⟨result, run, value⟩ := common_width_execution grid valid
  cases result with
  | none => exact run
  | some multiple =>
    have fits : multiple.val ≤ U64.max := by scalar_tac
    rw [value.1] at fits
    exact (Nat.not_lt_of_ge fits overflow).elim

end Max.BoxTransferWidth

/-- info: 'Max.BoxTransferWidth.common_width_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferWidth.common_width_execution
