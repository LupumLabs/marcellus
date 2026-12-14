import Navier.HangingFaceFluxSource.RT0Episode.Threshold
import Navier.HangingFaceFluxSource.RT0Repair.Kernel

/-! The slab and work semantics of the captured owning Rust step. -/

open Aeneas Aeneas.Std Result
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode

open RT0Repair (netWord)

def AdvancesAmounts (flux : leaf.Rt0Patch) (before after : episode.Rt0Amounts) : Prop :=
  (after.coarse.val : ℤ) = before.coarse.val - 4 * netWord flux.coarse ∧
  (after.lower_left.val : ℤ) = before.lower_left.val - 2 * netWord flux.lower_left ∧
  (after.lower_right.val : ℤ) = before.lower_right.val - 2 * netWord flux.lower_right ∧
  (after.upper_right.val : ℤ) = before.upper_right.val - 2 * netWord flux.upper_right ∧
  (after.upper_left.val : ℤ) = before.upper_left.val - 2 * netWord flux.upper_left

def OutsideAmountWord (value : ℤ) : Prop := value < 0 ∨ (U32.max : ℤ) < value

def TransportOutOfRange (flux : leaf.Rt0Patch) (before : episode.Rt0Amounts) : Prop :=
  OutsideAmountWord (before.coarse.val - 4 * netWord flux.coarse) ∨
  OutsideAmountWord (before.lower_left.val - 2 * netWord flux.lower_left) ∨
  OutsideAmountWord (before.lower_right.val - 2 * netWord flux.lower_right) ∨
  OutsideAmountWord (before.upper_right.val - 2 * netWord flux.upper_right) ∨
  OutsideAmountWord (before.upper_left.val - 2 * netWord flux.upper_left)

private theorem widen (word : I32) : (IScalar.cast .I64 word).val = word.val :=
  IScalar.val_mod_pow_greater_numBits .I64 word (by decide)

private theorem net_spec (faces : leaf.Rt0Faces) :
    episode.net faces ⦃ out => out.val = netWord faces ∧
      -8589934592 ≤ out.val ∧ out.val ≤ 8589934592 ⦄ := by
  unfold episode.net netWord
  simp only [lift, bind_tc_ok]
  step as ⟨horizontal, hHorizontal⟩
  step as ⟨threeFaces, hThreeFaces⟩
  step as ⟨n, hn⟩
  constructor
  · simpa only [hHorizontal, hThreeFaces, widen] using hn
  · constructor <;> scalar_tac

private def CellUpdate (amount : U32) (outflow : ℤ) : Option U32 → Prop
  | none => OutsideAmountWord (amount.val - outflow)
  | some next => (next.val : ℤ) = amount.val - outflow

private theorem next_amount_spec (amount : U32) (outflow : I64)
    (bounded : -34359738368 ≤ outflow.val ∧ outflow.val ≤ 34359738368) :
    episode.next_amount amount outflow ⦃ result => CellUpdate amount outflow.val result ⦄ := by
  have widened : (UScalar.hcast .I64 amount).val = (amount.val : ℤ) := by
    have spec := UScalar.hcast_inBounds_spec .I64 amount (by scalar_tac)
    simpa only [lift, WP.spec_ok] using spec
  unfold episode.next_amount
  simp only [lift, bind_tc_ok]
  step as ⟨next, hNext⟩
  by_cases negative : next < 0#i64
  · simp only [if_pos negative, WP.spec_ok, CellUpdate, OutsideAmountWord]
    rw [← widened, ← hNext]
    exact Or.inl (by simpa only [IScalar.lt_equiv, IScalar.ofInt_val_eq] using negative)
  by_cases tooLarge : next > 4294967295#i64
  · simp only [if_neg negative, if_pos tooLarge, WP.spec_ok, CellUpdate, OutsideAmountWord]
    rw [← widened, ← hNext]
    apply Or.inr
    rw [show (U32.max : ℤ) = 4294967295 by norm_num [U32.max_eq]]
    simpa only [IScalar.lt_equiv, IScalar.ofInt_val_eq] using tooLarge
  have lo : 0 ≤ next.val := by
    simpa only [IScalar.le_equiv, IScalar.ofInt_val_eq] using not_lt.mp negative
  have hi : next.val < 4294967296 := by
    have upper := not_lt.mp tooLarge
    simp only [IScalar.le_equiv, IScalar.ofInt_val_eq] at upper
    omega
  have cast : ((IScalar.hcast .U32 next).val : ℤ) = next.val := by
    rw [IScalar.hcast_val_eq]
    change ((next.val % 4294967296).toNat : ℤ) = next.val
    rw [Int.emod_eq_of_lt lo hi, Int.toNat_of_nonneg lo]
  simp only [if_neg negative, if_neg tooLarge, WP.spec_ok, CellUpdate,
    cast, hNext, widened]

private theorem transport_cell {α : Type} (amount : U32) (faces : leaf.Rt0Faces)
    (factor : I64) (scale : factor.val = 2 ∨ factor.val = 4)
    (next : Option U32 → Result α) (post : α → Prop)
    (rest : ∀ result, CellUpdate amount (factor.val * netWord faces) result →
      WP.spec (next result) post) :
    WP.spec (do let n ← episode.net faces
                let outflow ← factor * n
                let result ← episode.next_amount amount outflow
                next result) post := by
  step with net_spec as ⟨n, hn, hLo, hHi⟩
  have scaled : -34359738368 ≤ factor.val * n.val ∧ factor.val * n.val ≤ 34359738368 := by
    rcases scale with scale | scale <;> rw [scale] <;> omega
  step as ⟨outflow, hOutflow⟩
  have bounded : -34359738368 ≤ outflow.val ∧ outflow.val ≤ 34359738368 := by
    simpa only [hOutflow] using scaled
  step with next_amount_spec amount outflow bounded as ⟨result, hResult⟩
  apply rest result
  simpa only [hOutflow, hn] using hResult

/-- Transport returns the exact endpoints or witnesses an unrepresentable endpoint. -/
theorem transport_spec (amounts : episode.Rt0Amounts) (flux : leaf.Rt0Patch) :
    episode.transport amounts flux ⦃ result =>
      match result with
      | none => TransportOutOfRange flux amounts
      | some endpoint => AdvancesAmounts flux amounts endpoint ⦄ := by
  unfold episode.transport
  apply transport_cell amounts.coarse flux.coarse 4#i64 (Or.inr rfl)
  intro coarse hc
  cases coarse with
  | none => exact Or.inl hc
  | some coarse =>
    apply transport_cell amounts.lower_left flux.lower_left 2#i64 (Or.inl rfl)
    intro lowerLeft hll
    cases lowerLeft with
    | none => exact Or.inr (Or.inl hll)
    | some lowerLeft =>
      apply transport_cell amounts.lower_right flux.lower_right 2#i64 (Or.inl rfl)
      intro lowerRight hlr
      cases lowerRight with
      | none => exact Or.inr (Or.inr (Or.inl hlr))
      | some lowerRight =>
        apply transport_cell amounts.upper_right flux.upper_right 2#i64 (Or.inl rfl)
        intro upperRight hur
        cases upperRight with
        | none => exact Or.inr (Or.inr (Or.inr (Or.inl hur)))
        | some upperRight =>
          apply transport_cell amounts.upper_left flux.upper_left 2#i64 (Or.inl rfl)
          intro upperLeft hul
          cases upperLeft with
          | none => exact Or.inr (Or.inr (Or.inr (Or.inr hul)))
          | some upperLeft =>
            exact ⟨hc, hll, hlr, hur, hul⟩

def debited (state : episode.Rt0EpisodeState) (remaining : U16) : episode.Rt0EpisodeState :=
  { state with work := { state.work with remaining } }

/-- The lower-left endpoint times the threshold denominator is below the threshold numerator. -/
def BelowThreshold (threshold : episode.Rt0Threshold) (amount : U32) : Prop :=
  amount.val * threshold.denominator.val < threshold.numerator.val

/-- Every paid result carries the exact one-credit debit. Only an advance or
release replaces the installed cut. The step advances exactly when the lower-left endpoint
is below the threshold in the widened product comparison. -/
inductive StepSound (live : episode.Rt0Episode) : episode.Rt0EpisodeProgress → Prop
  | exhausted (empty : live.state.work.remaining = 0#u16) :
      StepSound live (.Refused live .WorkExhausted)
  | amountRange {remaining : U16} (paid : remaining.val + 1 = live.state.work.remaining.val)
      (outside : TransportOutOfRange live.state.repair.request.candidate live.state.cut.amounts) :
      StepSound live (.Refused ⟨debited live.state remaining⟩ .AmountRange)
  | depositRange {remaining : U16} {trial : episode.Rt0Amounts}
      (paid : remaining.val + 1 = live.state.work.remaining.val)
      (transported : AdvancesAmounts live.state.repair.request.candidate live.state.cut.amounts trial)
      (above : ¬ BelowThreshold live.state.threshold trial.lower_left)
      (overflow : U32.max < trial.lower_left.val + live.state.cut.stock.val) :
      StepSound live (.Refused ⟨debited live.state remaining⟩ .DepositRange)
  | advanced {remaining : U16} {amounts : episode.Rt0Amounts} {tick : U32}
      (paid : remaining.val + 1 = live.state.work.remaining.val)
      (transported : AdvancesAmounts live.state.repair.request.candidate live.state.cut.amounts amounts)
      (below : BelowThreshold live.state.threshold amounts.lower_left)
      (nextTick : tick.val = live.state.cut.tick.val + 1) :
      StepSound live (.Advanced ⟨{ debited live.state remaining with
        cut := { live.state.cut with amounts, tick } }⟩)
  | fired {remaining : U16} {amounts : episode.Rt0Amounts} {tick deposited : U32}
      (paid : remaining.val + 1 = live.state.work.remaining.val)
      (transported : AdvancesAmounts live.state.repair.request.candidate live.state.cut.amounts amounts)
      (above : ¬ BelowThreshold live.state.threshold amounts.lower_left)
      (reset : deposited.val = amounts.lower_left.val + live.state.cut.stock.val)
      (nextTick : tick.val = live.state.cut.tick.val + 1) :
      StepSound live (.Fired ⟨{ debited live.state remaining with
        cut := ⟨{ amounts with lower_left := deposited }, tick, 0#u32⟩ }, amounts.lower_left⟩)

theorem step_spec (live : episode.Rt0Episode) (tickBound : live.state.cut.tick.val ≤ 65535) :
    episode.step_rt0_episode live ⦃ result => StepSound live result ⦄ := by
  by_cases empty : live.state.work.remaining = 0#u16
  · simp only [episode.step_rt0_episode, if_pos empty, WP.spec_ok]
    exact .exhausted empty
  simp only [episode.step_rt0_episode, if_neg empty]
  have enough : 0 < live.state.work.remaining.val := by scalar_tac
  step as ⟨remaining, debit⟩
  have paid : remaining.val + 1 = live.state.work.remaining.val := by omega
  simp only [leaf.CertifiedRt0Repair.impl.request, bind_tc_ok]
  step with transport_spec as ⟨result, transported⟩
  cases result with
  | none => exact .amountRange paid transported
  | some amounts =>
    step with threshold_product_spec as ⟨product, hProduct⟩
    simp only [lift, bind_tc_ok]
    have numerator : (UScalar.cast .U64 live.state.threshold.numerator).val =
        live.state.threshold.numerator.val := U32.cast_U64_val_eq _
    by_cases below : product < UScalar.cast .U64 live.state.threshold.numerator
    · simp only [if_pos below]
      step as ⟨tick, nextTick⟩
      have exact : BelowThreshold live.state.threshold amounts.lower_left := by
        unfold BelowThreshold
        rw [← hProduct, ← numerator]
        exact below
      exact .advanced paid transported exact (by scalar_tac)
    have notBelow : ¬ BelowThreshold live.state.threshold amounts.lower_left := by
      unfold BelowThreshold
      rw [← hProduct, ← numerator]
      exact below
    simp only [if_neg below]
    have sum := U32.checked_add_bv_spec amounts.lower_left live.state.cut.stock
    cases added : U32.checked_add amounts.lower_left live.state.cut.stock with
    | none =>
      simp only [WP.spec_ok]
      simp only [added] at sum
      exact .depositRange paid transported notBelow sum
    | some deposited =>
      simp only [added] at sum
      step as ⟨tick, nextTick⟩
      exact .fired paid transported notBelow sum.2.1 (by scalar_tac)

/-- On an owner whose clock is at most `65535`, the step refuses only with `WorkExhausted`,
`AmountRange` or `DepositRange`, each exactly at its check: no remaining work; remaining work
and a transported amount outside `u32`; remaining work, all five transported amounts in `u32`,
the lower-left endpoint not below the threshold, and a deposit beyond `u32`. With remaining work
and all five transported amounts in `u32`, it advances when the endpoint is below the threshold,
and otherwise fires with that endpoint as the guarded amount when the deposit fits in `u32`. -/
theorem step_exact_spec (live : episode.Rt0Episode) (tickBound : live.state.cut.tick.val ≤ 65535) :
    episode.step_rt0_episode live ⦃ result =>
      (live.state.work.remaining = 0#u16 ∧ result = .Refused live .WorkExhausted) ∨
      (0 < live.state.work.remaining.val ∧
        TransportOutOfRange live.state.repair.request.candidate live.state.cut.amounts ∧
        ∃ restart, result = .Refused restart .AmountRange) ∨
      (0 < live.state.work.remaining.val ∧ ∃ trial,
        AdvancesAmounts live.state.repair.request.candidate live.state.cut.amounts trial ∧
        ((BelowThreshold live.state.threshold trial.lower_left ∧ ∃ next, result = .Advanced next) ∨
          (¬ BelowThreshold live.state.threshold trial.lower_left ∧
            U32.max < trial.lower_left.val + live.state.cut.stock.val ∧
            ∃ restart, result = .Refused restart .DepositRange) ∨
          (¬ BelowThreshold live.state.threshold trial.lower_left ∧
            trial.lower_left.val + live.state.cut.stock.val ≤ U32.max ∧
            ∃ event, result = .Fired event ∧ event.guarded_amount = trial.lower_left))) ⦄ := by
  apply WP.spec_mono (step_spec live tickBound)
  intro result sound
  cases sound with
  | exhausted empty => exact .inl ⟨empty, rfl⟩
  | amountRange paid outside => exact .inr (.inl ⟨by omega, outside, _, rfl⟩)
  | depositRange paid transported above overflow =>
    exact .inr (.inr ⟨by omega, _, transported, .inr (.inl ⟨above, overflow, _, rfl⟩)⟩)
  | advanced paid transported below _ =>
    exact .inr (.inr ⟨by omega, _, transported, .inl ⟨below, _, rfl⟩⟩)
  | @fired _ _ _ deposited paid transported above reset _ =>
    have fits : deposited.val ≤ U32.max := by scalar_tac
    exact .inr (.inr ⟨by omega, _, transported, .inr (.inr ⟨above, by omega, _, rfl, rfl⟩)⟩)

end Navier.HangingFaceFluxSource.RT0Episode
