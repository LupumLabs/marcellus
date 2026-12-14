import Navier.HangingFaceFluxSource.RT0Episode.Lineage

/-! The completion forecast of a live window.

The installed flux of a live owner is fixed, so every cell moves by the same signed word count on
each slab. Slab `j` of an owner ends at the cell amounts `westAt`, `guardAt`, `lowerRightAt`,
`upperRightAt`, `upperLeftAt`: the current amount plus `j` increments. `FiresAt live k` says that
slab `k` is the first slab whose guarded endpoint is not below the threshold, in the widened
comparison of the step. `CompletesIn live k` adds that every endpoint through slab `k` fits in
`u32`, that the deposit fits, and that the four children with the deposit fit, so the close
succeeds.

`forecast_completes_iff`, `forecast_nonprogressing_iff`, `forecast_amount_range_iff`,
`forecast_deposit_range_iff` and `forecast_close_range_iff` characterize each result of
`forecast_rt0_window` on every owner. `Reach.completes`: a live owner of a run whose forecast is
`Completes` with `k` slabs and that has at least `k + 1` remaining credits reaches a closed cut by
`Step`s. `Reach.never_fires`: a live owner of a run whose first firing slab, if any, has an
endpoint outside `u32` never fires along any sequence of `Step`s. -/

open Aeneas Aeneas.Std Result WP
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode

open RT0Repair (netWord)

set_option autoImplicit false

/-! ## The affine path -/

/-- The west increment per slab. -/
def westGain (live : episode.Rt0Episode) : ℤ :=
  -4 * netWord live.state.repair.request.candidate.coarse

/-- The guarded increment per slab. -/
def guardGain (live : episode.Rt0Episode) : ℤ :=
  -2 * netWord live.state.repair.request.candidate.lower_left

def lowerRightGain (live : episode.Rt0Episode) : ℤ :=
  -2 * netWord live.state.repair.request.candidate.lower_right

def upperRightGain (live : episode.Rt0Episode) : ℤ :=
  -2 * netWord live.state.repair.request.candidate.upper_right

def upperLeftGain (live : episode.Rt0Episode) : ℤ :=
  -2 * netWord live.state.repair.request.candidate.upper_left

def westAt (live : episode.Rt0Episode) (j : ℕ) : ℤ :=
  live.state.cut.amounts.coarse.val + j * westGain live

def guardAt (live : episode.Rt0Episode) (j : ℕ) : ℤ :=
  live.state.cut.amounts.lower_left.val + j * guardGain live

def lowerRightAt (live : episode.Rt0Episode) (j : ℕ) : ℤ :=
  live.state.cut.amounts.lower_right.val + j * lowerRightGain live

def upperRightAt (live : episode.Rt0Episode) (j : ℕ) : ℤ :=
  live.state.cut.amounts.upper_right.val + j * upperRightGain live

def upperLeftAt (live : episode.Rt0Episode) (j : ℕ) : ℤ :=
  live.state.cut.amounts.upper_left.val + j * upperLeftGain live

/-- A value is an amount word. -/
def AmountWord (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ 4294967295

/-- All five endpoints of slab `j` are amount words. -/
def InRangeAt (live : episode.Rt0Episode) (j : ℕ) : Prop :=
  AmountWord (westAt live j) ∧ AmountWord (guardAt live j) ∧ AmountWord (lowerRightAt live j) ∧
    AmountWord (upperRightAt live j) ∧ AmountWord (upperLeftAt live j)

/-- The guarded endpoint of slab `j` is below the threshold. -/
def BelowAt (live : episode.Rt0Episode) (j : ℕ) : Prop :=
  guardAt live j * live.state.threshold.denominator.val < live.state.threshold.numerator.val

/-- Slab `k` is the first slab, counted from one, whose guarded endpoint is not below the
threshold. -/
def FiresAt (live : episode.Rt0Episode) (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ BelowAt live k ∧ ∀ j, 1 ≤ j → j < k → BelowAt live j

/-- Every endpoint of every slab through slab `k` is an amount word. -/
def PathInRange (live : episode.Rt0Episode) (k : ℕ) : Prop := ∀ j, j ≤ k → InRangeAt live j

/-- The stock fits on the guarded endpoint of slab `k`. -/
def DepositFits (live : episode.Rt0Episode) (k : ℕ) : Prop :=
  guardAt live k + live.state.cut.stock.val ≤ 4294967295

/-- The four children of slab `k`, with the stock on the guarded one, fit in one word. -/
def CloseFits (live : episode.Rt0Episode) (k : ℕ) : Prop :=
  guardAt live k + live.state.cut.stock.val + lowerRightAt live k + upperRightAt live k +
    upperLeftAt live k ≤ 4294967295

/-- The path fires on slab `k`, every endpoint through it and the deposit fit, and the four
children with the deposit fit. -/
def CompletesIn (live : episode.Rt0Episode) (k : ℕ) : Prop :=
  FiresAt live k ∧ PathInRange live k ∧ DepositFits live k ∧ CloseFits live k

/-- No slab ever reaches the threshold. -/
def NeverFires (live : episode.Rt0Episode) : Prop := ∀ k, ¬ FiresAt live k

/-- What each forecast result says about the path. -/
def ForecastSound (live : episode.Rt0Episode) : episode.Rt0Forecast → Prop
  | .Completes ticks => ∃ k : ℕ, ticks.val = k ∧ CompletesIn live k
  | .NonprogressingGuard => NeverFires live
  | .PredictedAmountRange => ∃ k, FiresAt live k ∧ ¬ PathInRange live k
  | .PredictedDepositRange => ∃ k, FiresAt live k ∧ PathInRange live k ∧ ¬ DepositFits live k
  | .PredictedCloseRange =>
    ∃ k, FiresAt live k ∧ PathInRange live k ∧ DepositFits live k ∧ ¬ CloseFits live k

theorem FiresAt.unique {live : episode.Rt0Episode} {k k' : ℕ} (h : FiresAt live k)
    (h' : FiresAt live k') : k = k' := by
  obtain ⟨one, top, below⟩ := h
  obtain ⟨one', top', below'⟩ := h'
  rcases lt_trichotomy k k' with lt | eq | gt
  · exact (top (below' k one lt)).elim
  · exact eq
  · exact (top' (below k' one' gt)).elim

private theorem affine_word {c δ : ℤ} {j k : ℕ} (hj : j ≤ k) (start : AmountWord c)
    (stop : AmountWord (c + k * δ)) : AmountWord (c + j * δ) := by
  obtain ⟨s₀, s₁⟩ := start
  obtain ⟨t₀, t₁⟩ := stop
  have jk : (j : ℤ) ≤ k := by exact_mod_cast hj
  have j0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  rcases le_or_gt 0 δ with pos | neg
  · have a : 0 ≤ (j : ℤ) * δ := mul_nonneg j0 pos
    have b : (j : ℤ) * δ ≤ k * δ := mul_le_mul_of_nonneg_right jk pos
    exact ⟨by linarith, by linarith⟩
  · have a : (j : ℤ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos j0 neg.le
    have b : (k : ℤ) * δ ≤ j * δ := mul_le_mul_of_nonpos_right jk neg.le
    exact ⟨by linarith, by linarith⟩

private theorem word_of_u32 (x : U32) : AmountWord (x.val : ℤ) :=
  ⟨Int.natCast_nonneg _, by scalar_tac⟩

theorem inRange_zero (live : episode.Rt0Episode) : InRangeAt live 0 := by
  simp only [InRangeAt, westAt, guardAt, lowerRightAt, upperRightAt, upperLeftAt, Nat.cast_zero,
    zero_mul, add_zero]
  exact ⟨word_of_u32 _, word_of_u32 _, word_of_u32 _, word_of_u32 _, word_of_u32 _⟩

/-- Each cell moves monotonically, so the endpoints through slab `k` fit when slab `k`'s do. -/
theorem pathInRange_iff {live : episode.Rt0Episode} {k : ℕ} :
    PathInRange live k ↔ InRangeAt live k := by
  constructor
  · intro h
    exact h k le_rfl
  · intro h j hj
    obtain ⟨w₀, g₀, r₀, u₀, l₀⟩ := inRange_zero live
    simp only [westAt, guardAt, lowerRightAt, upperRightAt, upperLeftAt, Nat.cast_zero,
      zero_mul, add_zero] at w₀ g₀ r₀ u₀ l₀
    obtain ⟨w, g, r, u, l⟩ := h
    exact ⟨affine_word hj w₀ w, affine_word hj g₀ g, affine_word hj r₀ r, affine_word hj u₀ u,
      affine_word hj l₀ l⟩

/-! ## The extracted forecast -/

private theorem widen128 (x : I32) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem hcast128 (x : U32) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have spec := UScalar.hcast_inBounds_spec .I128 x (by
    have : x.val ≤ 4294967295 := by scalar_tac
    simp only [IScalar.max, IScalarTy.numBits]
    omega)
  simpa only [lift, WP.spec_ok] using spec

private theorem netWord_bounds (f : leaf.Rt0Faces) :
    -8589934592 ≤ netWord f ∧ netWord f ≤ 8589934592 := by
  unfold netWord
  constructor <;> scalar_tac

theorem wide_net_spec (f : leaf.Rt0Faces) : episode.wide_net f ⦃ n => n.val = netWord f ⦄ := by
  unfold episode.wide_net netWord
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  simp only [widen128] at ha hb hc
  omega

theorem amount_word_spec (v : I128) :
    episode.amount_word v ⦃ b => b = true ↔ AmountWord v.val ⦄ := by
  unfold episode.amount_word AmountWord
  split
  · simp only [WP.spec_ok, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨by scalar_tac, by scalar_tac⟩
    · intro h
      scalar_tac
  · simp only [WP.spec_ok]
    constructor
    · intro h
      cases h
    · intro h
      scalar_tac

private theorem fits_mul {a b : ℤ} (ha : -2 ^ 63 ≤ a ∧ a ≤ 2 ^ 63) (hb : -2 ^ 63 ≤ b ∧ b ≤ 2 ^ 63) :
    I128.min ≤ a * b ∧ a * b ≤ I128.max := by
  rw [I128.min_eq, I128.max_eq]
  obtain ⟨a₀, a₁⟩ := ha
  obtain ⟨b₀, b₁⟩ := hb
  constructor <;> nlinarith

/-- The hand specification of the horizon. The least `j ≥ 1` with
`(guarded + j * gain) * d ≥ n`, if any, for `0 ≤ guarded ≤ 2^32` and `|gain| ≤ 2^35`. -/
theorem first_firing_slab_spec (guarded gain : I128) (threshold : episode.Rt0Threshold)
    (hg : 0 ≤ guarded.val ∧ guarded.val ≤ 4294967296)
    (hv : -34359738368 ≤ gain.val ∧ gain.val ≤ 34359738368) :
    episode.first_firing_slab guarded gain threshold ⦃ out => match out with
      | none => ∀ j : ℕ, 1 ≤ j →
          (guarded.val + j * gain.val) * threshold.denominator.val < threshold.numerator.val
      | some t => ∃ k : ℕ, t.val = k ∧ 1 ≤ k ∧ k ≤ 4294967298 ∧
          (threshold.numerator.val : ℤ) ≤ (guarded.val + k * gain.val) * threshold.denominator.val ∧
          ∀ j : ℕ, 1 ≤ j → j < k →
            (guarded.val + j * gain.val) * threshold.denominator.val <
              threshold.numerator.val ⦄ := by
  unfold episode.first_firing_slab
  simp only [lift, bind_tc_ok]
  have n0 : (0 : ℤ) ≤ threshold.numerator.val := Int.natCast_nonneg _
  have d0 : (0 : ℤ) ≤ threshold.denominator.val := Int.natCast_nonneg _
  have n1 : (threshold.numerator.val : ℤ) ≤ 4294967295 := (word_of_u32 threshold.numerator).2
  have d1 : (threshold.denominator.val : ℤ) ≤ 4294967295 := (word_of_u32 threshold.denominator).2
  have hn := hcast128 threshold.numerator
  have hd := hcast128 threshold.denominator
  step as ⟨e, he⟩
  have fitsFirst := fits_mul (a := e.val) (b := (UScalar.hcast .I128 threshold.denominator).val)
    ⟨by scalar_tac, by scalar_tac⟩ ⟨by rw [hd]; omega, by rw [hd]; omega⟩
  step with I128.mul_spec fitsFirst.1 fitsFirst.2 as ⟨first, hfirst⟩
  rw [hd, he] at hfirst
  split
  · rename_i reached
    refine ⟨1, rfl, le_rfl, by norm_num, ?_, fun j one lt => by omega⟩
    have r : (UScalar.hcast .I128 threshold.numerator).val ≤ first.val := by scalar_tac
    rw [hn, hfirst] at r
    simpa using r
  rename_i notReached
  have below : first.val < threshold.numerator.val := by
    have r : first.val < (UScalar.hcast .I128 threshold.numerator).val := by scalar_tac
    rwa [hn] at r
  have fitsRise := fits_mul (a := gain.val) (b := (UScalar.hcast .I128 threshold.denominator).val)
    ⟨by omega, by omega⟩ ⟨by rw [hd]; omega, by rw [hd]; omega⟩
  step with I128.mul_spec fitsRise.1 fitsRise.2 as ⟨rise, hrise⟩
  rw [hd] at hrise
  split
  · rename_i flat
    have flat' : rise.val ≤ 0 := by scalar_tac
    intro j one
    have j1 : (1 : ℤ) ≤ j := by exact_mod_cast one
    have step : (guarded.val + j * gain.val) * threshold.denominator.val =
        first.val + ((j : ℤ) - 1) * rise.val := by
      rw [hfirst, hrise]
      ring
    have : ((j : ℤ) - 1) * rise.val ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) flat'
    rw [step]
    omega
  rename_i rising
  have rise0 : 0 < rise.val := by scalar_tac
  have gain0 : 0 < gain.val := by
    by_contra h
    have : gain.val * threshold.denominator.val ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) d0
    omega
  have first0 : 0 ≤ first.val := by
    rw [hfirst]
    exact mul_nonneg (by omega) d0
  step as ⟨gap, hgap⟩
  rw [hn] at hgap
  step as ⟨gapLess, hgapLess⟩
  have gapNonneg : 0 ≤ gapLess.val := by omega
  step with I128.div_spec (x := gapLess) (y := rise) (by omega) (by scalar_tac) as ⟨q, hq⟩
  have qEq : q.val = gapLess.val / rise.val := by
    rw [hq, Int.tdiv_eq_ediv_of_nonneg gapNonneg]
  have q0 : 0 ≤ q.val := by rw [qEq]; exact Int.ediv_nonneg gapNonneg rise0.le
  have qle : q.val ≤ gapLess.val := by
    rw [qEq]
    exact Int.ediv_le_self _ gapNonneg
  step as ⟨t, ht⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t.val = k := ⟨t.val.toNat, by omega⟩
  refine ⟨k, hk, by omega, by omega, ?_, ?_⟩
  · have bound : gapLess.val < (q.val + 1) * rise.val := by
      rw [qEq]
      have := Int.lt_ediv_add_one_mul_self gapLess.val rise0
      linarith
    have step : (guarded.val + (k : ℤ) * gain.val) * threshold.denominator.val =
        first.val + (q.val + 1) * rise.val := by
      rw [hfirst, ← hk, ht, hrise]
      ring
    rw [step]
    omega
  · intro j one lt
    have j1 : (1 : ℤ) ≤ j := by exact_mod_cast one
    have jk : (j : ℤ) < k := by exact_mod_cast lt
    have jq : (j : ℤ) - 1 ≤ q.val := by omega
    have mono : ((j : ℤ) - 1) * rise.val ≤ q.val * rise.val :=
      mul_le_mul_of_nonneg_right jq rise0.le
    have below' : q.val * rise.val ≤ gapLess.val := by
      rw [qEq]
      exact Int.ediv_mul_le _ rise0.ne'
    have step : (guarded.val + (j : ℤ) * gain.val) * threshold.denominator.val =
        first.val + ((j : ℤ) - 1) * rise.val := by
      rw [hfirst, hrise]
      ring
    rw [step]
    omega

private theorem bounded_product {a b : ℤ} (ha : -4294967298 ≤ a ∧ a ≤ 4294967298)
    (hb : -34359738368 ≤ b ∧ b ≤ 34359738368) :
    -(2 : ℤ) ^ 68 ≤ a * b ∧ a * b ≤ 2 ^ 68 := by
  have ha' : |a| ≤ 4294967298 := abs_le.mpr ha
  have hb' : |b| ≤ 34359738368 := abs_le.mpr hb
  have prod : |a * b| ≤ 4294967298 * 34359738368 := by
    rw [abs_mul]
    exact mul_le_mul ha' hb' (abs_nonneg _) (by norm_num)
  have := abs_le.mp (prod.trans (by norm_num : (4294967298 : ℤ) * 34359738368 ≤ 2 ^ 68))
  exact this

/-- The forecast returns on every owner, with the result that `ForecastSound` describes. -/
theorem forecast_spec (live : episode.Rt0Episode) :
    episode.forecast_rt0_window live ⦃ r => ForecastSound live r ⦄ := by
  unfold episode.forecast_rt0_window
  simp only [leaf.CertifiedRt0Repair.impl.request, lift, bind_tc_ok]
  have hll := hcast128 live.state.cut.amounts.lower_left
  obtain ⟨ll0, ll1⟩ := word_of_u32 live.state.cut.amounts.lower_left
  step with wide_net_spec as ⟨nll, hnll⟩
  have bll := netWord_bounds live.state.repair.request.candidate.lower_left
  step as ⟨gain, hgain⟩
  have gainEq : gain.val = guardGain live := by rw [hgain, hnll]; rfl
  step with first_firing_slab_spec _ gain live.state.threshold
    ⟨by rw [hll]; omega, by rw [hll]; omega⟩ ⟨by omega, by omega⟩ as ⟨o, ho⟩
  cases o with
  | none =>
    intro k ⟨one, top, _⟩
    apply top
    have := ho k one
    rw [hll, gainEq] at this
    exact this
  | some ticks =>
    obtain ⟨k, hk, one, kle, reach, early⟩ := ho
    rw [hll, gainEq] at reach early
    have fires : FiresAt live k := ⟨one, not_lt.mpr reach, fun j a b => early j a b⟩
    have kb : -4294967298 ≤ ticks.val ∧ ticks.val ≤ 4294967298 := by omega
    have hw := hcast128 live.state.cut.amounts.coarse
    have hlr := hcast128 live.state.cut.amounts.lower_right
    have hur := hcast128 live.state.cut.amounts.upper_right
    have hul := hcast128 live.state.cut.amounts.upper_left
    have hs := hcast128 live.state.cut.stock
    obtain ⟨ws0, ws1⟩ := word_of_u32 live.state.cut.amounts.coarse
    obtain ⟨lrs0, lrs1⟩ := word_of_u32 live.state.cut.amounts.lower_right
    obtain ⟨urs0, urs1⟩ := word_of_u32 live.state.cut.amounts.upper_right
    obtain ⟨uls0, uls1⟩ := word_of_u32 live.state.cut.amounts.upper_left
    obtain ⟨ss0, ss1⟩ := word_of_u32 live.state.cut.stock
    have bw := netWord_bounds live.state.repair.request.candidate.coarse
    have blr := netWord_bounds live.state.repair.request.candidate.lower_right
    have bur := netWord_bounds live.state.repair.request.candidate.upper_right
    have bul := netWord_bounds live.state.repair.request.candidate.upper_left
    -- west
    step with wide_net_spec as ⟨nw, hnw⟩
    step as ⟨w4, hw4⟩
    have pw := bounded_product kb (b := w4.val) ⟨by omega, by omega⟩
    have fw := fits_mul (a := ticks.val) (b := w4.val) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    step with I128.mul_spec fw.1 fw.2 as ⟨tw, htw⟩
    step as ⟨coarse, hcoarse⟩
    have coarseEq : coarse.val = westAt live k := by
      rw [hcoarse, htw, hw4, hnw, hw, hk]
      simp only [westAt, westGain]
      ring
    -- guarded
    have pg := bounded_product kb (b := gain.val) ⟨by omega, by omega⟩
    have fg := fits_mul (a := ticks.val) (b := gain.val) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    step with I128.mul_spec fg.1 fg.2 as ⟨tg, htg⟩
    step as ⟨lowerLeft, hlowerLeft⟩
    have lowerLeftEq : lowerLeft.val = guardAt live k := by
      rw [hlowerLeft, htg, hll, gainEq, hk]
      rfl
    -- lower right
    step with wide_net_spec as ⟨nlr, hnlr⟩
    step as ⟨lr2, hlr2⟩
    have plr := bounded_product kb (b := lr2.val) ⟨by omega, by omega⟩
    have flr := fits_mul (a := ticks.val) (b := lr2.val) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    step with I128.mul_spec flr.1 flr.2 as ⟨tlr, htlr⟩
    step as ⟨lowerRight, hlowerRight⟩
    have lowerRightEq : lowerRight.val = lowerRightAt live k := by
      rw [hlowerRight, htlr, hlr2, hnlr, hlr, hk]
      simp only [lowerRightAt, lowerRightGain]
      ring
    -- upper right
    step with wide_net_spec as ⟨nur, hnur⟩
    step as ⟨ur2, hur2⟩
    have pur := bounded_product kb (b := ur2.val) ⟨by omega, by omega⟩
    have fur := fits_mul (a := ticks.val) (b := ur2.val) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    step with I128.mul_spec fur.1 fur.2 as ⟨tur, htur⟩
    step as ⟨upperRight, hupperRight⟩
    have upperRightEq : upperRight.val = upperRightAt live k := by
      rw [hupperRight, htur, hur2, hnur, hur, hk]
      simp only [upperRightAt, upperRightGain]
      ring
    -- upper left
    step with wide_net_spec as ⟨nul, hnul⟩
    step as ⟨ul2, hul2⟩
    have pul := bounded_product kb (b := ul2.val) ⟨by omega, by omega⟩
    have ful := fits_mul (a := ticks.val) (b := ul2.val) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    step with I128.mul_spec ful.1 ful.2 as ⟨tul, htul⟩
    step as ⟨upperLeft, hupperLeft⟩
    have upperLeftEq : upperLeft.val = upperLeftAt live k := by
      rw [hupperLeft, htul, hul2, hnul, hul, hk]
      simp only [upperLeftAt, upperLeftGain]
      ring
    have outside (bad : ¬ InRangeAt live k) :
        ∃ k, FiresAt live k ∧ ¬ PathInRange live k :=
      ⟨k, fires, fun path => bad (pathInRange_iff.mp path)⟩
    step with amount_word_spec as ⟨b0, hb0⟩
    split
    · rename_i good0
      step with amount_word_spec as ⟨b1, hb1⟩
      split
      · rename_i good1
        step with amount_word_spec as ⟨b2, hb2⟩
        split
        · rename_i good2
          step with amount_word_spec as ⟨b3, hb3⟩
          split
          · rename_i good3
            step with amount_word_spec as ⟨b4, hb4⟩
            split
            · rename_i good4
              have inRange : InRangeAt live k := by
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · rw [← coarseEq]; exact hb0.mp good0
                · rw [← lowerLeftEq]; exact hb1.mp good1
                · rw [← lowerRightEq]; exact hb2.mp good2
                · rw [← upperRightEq]; exact hb3.mp good3
                · rw [← upperLeftEq]; exact hb4.mp good4
              have path : PathInRange live k := pathInRange_iff.mpr inRange
              obtain ⟨_, ⟨g0, g1⟩, ⟨r0, r1⟩, ⟨u0, u1⟩, ⟨l0, l1⟩⟩ := inRange
              step as ⟨deposit, hdeposit⟩
              rw [hs, lowerLeftEq] at hdeposit
              step with amount_word_spec as ⟨b5, hb5⟩
              split
              · rename_i good5
                have fitsDeposit : DepositFits live k := by
                  have := (hb5.mp good5).2
                  rw [hdeposit] at this
                  exact this
                step as ⟨s1, hs1⟩
                step as ⟨s2, hs2⟩
                step as ⟨s3, hs3⟩
                have sumEq : s3.val = guardAt live k + live.state.cut.stock.val +
                    lowerRightAt live k + upperRightAt live k + upperLeftAt live k := by
                  rw [hs3, hs2, hs1, hdeposit, lowerRightEq, upperRightEq, upperLeftEq]
                step with amount_word_spec as ⟨b6, hb6⟩
                split
                · rename_i good6
                  have fitsClose : CloseFits live k := by
                    have := (hb6.mp good6).2
                    rw [sumEq] at this
                    exact this
                  exact ⟨k, hk, fires, path, fitsDeposit, fitsClose⟩
                · rename_i bad6
                  refine ⟨k, fires, path, fitsDeposit, fun close => bad6 (hb6.mpr ?_)⟩
                  rw [sumEq]
                  exact ⟨by omega, close⟩
              · rename_i bad5
                refine ⟨k, fires, path, fun deposit => bad5 (hb5.mpr ?_)⟩
                rw [hdeposit]
                exact ⟨by omega, deposit⟩
            · rename_i bad4
              exact outside fun h => bad4 (hb4.mpr (upperLeftEq ▸ h.2.2.2.2))
          · rename_i bad3
            exact outside fun h => bad3 (hb3.mpr (upperRightEq ▸ h.2.2.2.1))
        · rename_i bad2
          exact outside fun h => bad2 (hb2.mpr (lowerRightEq ▸ h.2.2.1))
      · rename_i bad1
        exact outside fun h => bad1 (hb1.mpr (lowerLeftEq ▸ h.2.1))
    · rename_i bad0
      exact outside fun h => bad0 (hb0.mpr (coarseEq ▸ h.1))

/-! ## Characterizations -/

private theorem forecast_sound {live : episode.Rt0Episode} {r : episode.Rt0Forecast}
    (returned : episode.forecast_rt0_window live = ok r) : ForecastSound live r := by
  have spec := forecast_spec live
  rw [returned, WP.spec_ok] at spec
  exact spec

private theorem forecast_classify (live : episode.Rt0Episode) :
    ∃ r, episode.forecast_rt0_window live = ok r ∧ ForecastSound live r := by
  obtain ⟨r, returned, sound⟩ := spec_imp_exists (forecast_spec live)
  exact ⟨r, returned, sound⟩

/-- The forecast is `Completes ticks` exactly when `CompletesIn live ticks`: the path fires on
slab `ticks`, and every endpoint through it, the deposit, and the four children with the deposit
fit in `u32`. -/
theorem forecast_completes_iff (live : episode.Rt0Episode) (ticks : I128) :
    episode.forecast_rt0_window live = ok (.Completes ticks) ↔
      ∃ k : ℕ, ticks.val = k ∧ CompletesIn live k := by
  constructor
  · exact forecast_sound
  · rintro ⟨k, hk, fires, path, deposit, close⟩
    obtain ⟨r, returned, sound⟩ := forecast_classify live
    rw [returned]
    cases r with
    | Completes t =>
      obtain ⟨k', hk', fires', _⟩ := sound
      have same := fires.unique fires'
      subst same
      have : t = ticks := IScalar.eq_of_val_eq (by rw [hk, hk'])
      rw [this]
    | NonprogressingGuard => exact (sound k fires).elim
    | PredictedAmountRange =>
      obtain ⟨k', fires', bad⟩ := sound
      rw [← fires.unique fires'] at bad
      exact (bad path).elim
    | PredictedDepositRange =>
      obtain ⟨k', fires', _, bad⟩ := sound
      rw [← fires.unique fires'] at bad
      exact (bad deposit).elim
    | PredictedCloseRange =>
      obtain ⟨k', fires', _, _, bad⟩ := sound
      rw [← fires.unique fires'] at bad
      exact (bad close).elim

/-- The forecast is `NonprogressingGuard` exactly when no slab reaches the threshold, whatever
the endpoints of the other cells. -/
theorem forecast_nonprogressing_iff (live : episode.Rt0Episode) :
    episode.forecast_rt0_window live = ok .NonprogressingGuard ↔ NeverFires live := by
  constructor
  · exact forecast_sound
  · intro never
    obtain ⟨r, returned, sound⟩ := forecast_classify live
    rw [returned]
    cases r with
    | NonprogressingGuard => rfl
    | Completes _ => obtain ⟨k, _, fires, _⟩ := sound; exact (never k fires).elim
    | PredictedAmountRange => obtain ⟨k, fires, _⟩ := sound; exact (never k fires).elim
    | PredictedDepositRange => obtain ⟨k, fires, _⟩ := sound; exact (never k fires).elim
    | PredictedCloseRange => obtain ⟨k, fires, _⟩ := sound; exact (never k fires).elim

/-- The forecast is `PredictedAmountRange` exactly when the first firing slab exists and some
endpoint through it leaves `u32`. -/
theorem forecast_amount_range_iff (live : episode.Rt0Episode) :
    episode.forecast_rt0_window live = ok .PredictedAmountRange ↔
      ∃ k, FiresAt live k ∧ ¬ PathInRange live k := by
  constructor
  · exact forecast_sound
  · rintro ⟨k, fires, bad⟩
    obtain ⟨r, returned, sound⟩ := forecast_classify live
    rw [returned]
    cases r with
    | PredictedAmountRange => rfl
    | NonprogressingGuard => exact (sound k fires).elim
    | Completes _ =>
      obtain ⟨k', _, fires', path, _⟩ := sound
      rw [fires.unique fires'] at bad
      exact (bad path).elim
    | PredictedDepositRange =>
      obtain ⟨k', fires', path, _⟩ := sound
      rw [fires.unique fires'] at bad
      exact (bad path).elim
    | PredictedCloseRange =>
      obtain ⟨k', fires', path, _⟩ := sound
      rw [fires.unique fires'] at bad
      exact (bad path).elim

/-- The forecast is `PredictedDepositRange` exactly when the first firing slab exists, every
endpoint through it fits in `u32`, and the deposit does not. -/
theorem forecast_deposit_range_iff (live : episode.Rt0Episode) :
    episode.forecast_rt0_window live = ok .PredictedDepositRange ↔
      ∃ k, FiresAt live k ∧ PathInRange live k ∧ ¬ DepositFits live k := by
  constructor
  · exact forecast_sound
  · rintro ⟨k, fires, path, bad⟩
    obtain ⟨r, returned, sound⟩ := forecast_classify live
    rw [returned]
    cases r with
    | PredictedDepositRange => rfl
    | NonprogressingGuard => exact (sound k fires).elim
    | Completes _ =>
      obtain ⟨k', _, fires', _, deposit, _⟩ := sound
      rw [fires.unique fires'] at bad
      exact (bad deposit).elim
    | PredictedAmountRange =>
      obtain ⟨k', fires', badPath⟩ := sound
      rw [← fires.unique fires'] at badPath
      exact (badPath path).elim
    | PredictedCloseRange =>
      obtain ⟨k', fires', _, deposit, _⟩ := sound
      rw [fires.unique fires'] at bad
      exact (bad deposit).elim

/-- The forecast is `PredictedCloseRange` exactly when the first firing slab exists, every
endpoint through it and the deposit fit in `u32`, and the four children with the deposit do
not. -/
theorem forecast_close_range_iff (live : episode.Rt0Episode) :
    episode.forecast_rt0_window live = ok .PredictedCloseRange ↔
      ∃ k, FiresAt live k ∧ PathInRange live k ∧ DepositFits live k ∧ ¬ CloseFits live k := by
  constructor
  · exact forecast_sound
  · rintro ⟨k, fires, path, deposit, bad⟩
    obtain ⟨r, returned, sound⟩ := forecast_classify live
    rw [returned]
    cases r with
    | PredictedCloseRange => rfl
    | NonprogressingGuard => exact (sound k fires).elim
    | Completes _ =>
      obtain ⟨k', _, fires', _, _, close⟩ := sound
      rw [fires.unique fires'] at bad
      exact (bad close).elim
    | PredictedAmountRange =>
      obtain ⟨k', fires', badPath⟩ := sound
      rw [← fires.unique fires'] at badPath
      exact (badPath path).elim
    | PredictedDepositRange =>
      obtain ⟨k', fires', _, badDeposit⟩ := sound
      rw [← fires.unique fires'] at badDeposit
      exact (badDeposit deposit).elim

/-! ## Runs that follow the path -/

/-- An owner at slab `j` of `live`'s path: the same certificate, threshold and stock, and the
endpoints of slab `j` as its amounts. -/
structure AtSlab (live cur : episode.Rt0Episode) (j : ℕ) : Prop where
  repair : cur.state.repair = live.state.repair
  threshold : cur.state.threshold = live.state.threshold
  stock : cur.state.cut.stock = live.state.cut.stock
  west : (cur.state.cut.amounts.coarse.val : ℤ) = westAt live j
  guard : (cur.state.cut.amounts.lower_left.val : ℤ) = guardAt live j
  lowerRight : (cur.state.cut.amounts.lower_right.val : ℤ) = lowerRightAt live j
  upperRight : (cur.state.cut.amounts.upper_right.val : ℤ) = upperRightAt live j
  upperLeft : (cur.state.cut.amounts.upper_left.val : ℤ) = upperLeftAt live j

theorem AtSlab.start (live : episode.Rt0Episode) : AtSlab live live 0 := by
  constructor <;> simp [westAt, guardAt, lowerRightAt, upperRightAt, upperLeftAt]

private theorem AtSlab.congr {live cur cur' : episode.Rt0Episode} {j : ℕ} (h : AtSlab live cur j)
    (repair : cur'.state.repair = cur.state.repair)
    (threshold : cur'.state.threshold = cur.state.threshold)
    (cut : cur'.state.cut = cur.state.cut) : AtSlab live cur' j := by
  obtain ⟨r, th, s, w, g, lr, ur, ul⟩ := h
  exact ⟨repair.trans r, threshold.trans th, by rw [cut]; exact s, by rw [cut]; exact w,
    by rw [cut]; exact g, by rw [cut]; exact lr, by rw [cut]; exact ur, by rw [cut]; exact ul⟩

/-- The transport of an owner at slab `j` ends at the endpoints of slab `j + 1`. -/
private theorem AtSlab.trial {live cur : episode.Rt0Episode} {j : ℕ} {trial : episode.Rt0Amounts}
    (h : AtSlab live cur j)
    (moved : AdvancesAmounts cur.state.repair.request.candidate cur.state.cut.amounts trial) :
    (trial.coarse.val : ℤ) = westAt live (j + 1) ∧
      (trial.lower_left.val : ℤ) = guardAt live (j + 1) ∧
      (trial.lower_right.val : ℤ) = lowerRightAt live (j + 1) ∧
      (trial.upper_right.val : ℤ) = upperRightAt live (j + 1) ∧
      (trial.upper_left.val : ℤ) = upperLeftAt live (j + 1) := by
  obtain ⟨hw, hll, hlr, hur, hul⟩ := moved
  rw [h.repair] at hw hll hlr hur hul
  rw [h.west] at hw
  rw [h.guard] at hll
  rw [h.lowerRight] at hlr
  rw [h.upperRight] at hur
  rw [h.upperLeft] at hul
  simp only [westAt, guardAt, lowerRightAt, upperRightAt, upperLeftAt, westGain, guardGain,
    lowerRightGain, upperRightGain, upperLeftGain] at hw hll hlr hur hul ⊢
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem AtSlab.outside {live cur : episode.Rt0Episode} {j : ℕ} (h : AtSlab live cur j)
    (out : TransportOutOfRange cur.state.repair.request.candidate cur.state.cut.amounts) :
    ¬ InRangeAt live (j + 1) := by
  have ew : (cur.state.cut.amounts.coarse.val : ℤ) -
      4 * netWord cur.state.repair.request.candidate.coarse = westAt live (j + 1) := by
    rw [h.west, h.repair]; simp only [westAt, westGain]; push_cast; ring
  have eg : (cur.state.cut.amounts.lower_left.val : ℤ) -
      2 * netWord cur.state.repair.request.candidate.lower_left = guardAt live (j + 1) := by
    rw [h.guard, h.repair]; simp only [guardAt, guardGain]; push_cast; ring
  have elr : (cur.state.cut.amounts.lower_right.val : ℤ) -
      2 * netWord cur.state.repair.request.candidate.lower_right = lowerRightAt live (j + 1) := by
    rw [h.lowerRight, h.repair]; simp only [lowerRightAt, lowerRightGain]; push_cast; ring
  have eur : (cur.state.cut.amounts.upper_right.val : ℤ) -
      2 * netWord cur.state.repair.request.candidate.upper_right = upperRightAt live (j + 1) := by
    rw [h.upperRight, h.repair]; simp only [upperRightAt, upperRightGain]; push_cast; ring
  have eul : (cur.state.cut.amounts.upper_left.val : ℤ) -
      2 * netWord cur.state.repair.request.candidate.upper_left = upperLeftAt live (j + 1) := by
    rw [h.upperLeft, h.repair]; simp only [upperLeftAt, upperLeftGain]; push_cast; ring
  unfold TransportOutOfRange OutsideAmountWord at out
  rw [ew, eg, elr, eur, eul, show ((U32.max : ℕ) : ℤ) = 4294967295 by norm_num [U32.max_eq]] at out
  rintro ⟨⟨w0, w1⟩, ⟨g0, g1⟩, ⟨lr0, lr1⟩, ⟨ur0, ur1⟩, ⟨ul0, ul1⟩⟩
  rcases out with o | o | o | o | o <;> rcases o with o | o <;> omega

private theorem below_iff {live cur : episode.Rt0Episode} {j : ℕ} {e : U32}
    (h : AtSlab live cur j) (he : (e.val : ℤ) = guardAt live (j + 1)) :
    BelowThreshold cur.state.threshold e ↔ BelowAt live (j + 1) := by
  unfold BelowThreshold BelowAt
  rw [h.threshold, ← he]
  constructor
  · intro below
    exact_mod_cast below
  · intro below
    exact_mod_cast below

private theorem trial_inRange {live : episode.Rt0Episode} {j : ℕ} {trial : episode.Rt0Amounts}
    (hw : (trial.coarse.val : ℤ) = westAt live (j + 1))
    (hll : (trial.lower_left.val : ℤ) = guardAt live (j + 1))
    (hlr : (trial.lower_right.val : ℤ) = lowerRightAt live (j + 1))
    (hur : (trial.upper_right.val : ℤ) = upperRightAt live (j + 1))
    (hul : (trial.upper_left.val : ℤ) = upperLeftAt live (j + 1)) : InRangeAt live (j + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw]; exact word_of_u32 _
  · rw [← hll]; exact word_of_u32 _
  · rw [← hlr]; exact word_of_u32 _
  · rw [← hur]; exact word_of_u32 _
  · rw [← hul]; exact word_of_u32 _

private theorem completes_from {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode} {k : ℕ}
    (complete : CompletesIn live k) (m : ℕ) :
    ∀ (j : ℕ) (cur : episode.Rt0Episode), j + m + 1 = k → AtSlab live cur j →
      Reach origin released (.live input cur) → m + 2 ≤ cur.state.work.remaining.val →
      ∃ closed, Relation.ReflTransGen Step (released, .live input cur)
        (released + input.stock.val, .closed closed) := by
  obtain ⟨fires, path, deposit, close⟩ := complete
  induction m with
  | zero =>
    intro j cur sum slab reach credit
    obtain ⟨progress, returned, sound⟩ := spec_imp_exists (step_spec cur reach.live.tick_bound)
    have last : j + 1 = k := by omega
    cases sound with
    | exhausted empty =>
      have : cur.state.work.remaining.val = 0 := by rw [empty]; rfl
      omega
    | amountRange _ out => exact ((slab.outside out) (path (j + 1) (by omega))).elim
    | depositRange paid moved _ overflow =>
      obtain ⟨_, hll, _, _, _⟩ := slab.trial moved
      have fits := deposit
      unfold DepositFits at fits
      rw [← last, ← hll, ← slab.stock] at fits
      rw [show (U32.max : ℕ) = 4294967295 by norm_num [U32.max_eq]] at overflow
      omega
    | advanced _ moved below _ =>
      obtain ⟨_, hll, _, _, _⟩ := slab.trial moved
      have top := fires.2.1
      rw [← last] at top
      exact (top ((below_iff slab hll).mp below)).elim
    | @fired remaining trial tick deposited paid moved above reset nextTick =>
      obtain ⟨hw, hll, hlr, hur, hul⟩ := slab.trial moved
      let event : episode.Rt0Event :=
        ⟨{ debited cur.state remaining with
          cut := ⟨{ trial with lower_left := deposited }, tick, 0#u32⟩ }, trial.lower_left⟩
      obtain ⟨result, closing, closeSound⟩ := spec_imp_exists (close_spec event)
      cases closeSound with
      | exhausted empty =>
        have : remaining.val = 0 := by
          have := congrArg UScalar.val empty
          simpa [event, debited] using this
        omega
      | amountRange _ overflow =>
        have fits := close
        unfold CloseFits at fits
        rw [← last, ← hll, ← hlr, ← hur, ← hul, ← slab.stock] at fits
        unfold childTotal at overflow
        simp only [event] at overflow
        rw [show (U32.max : ℕ) = 4294967295 by norm_num [U32.max_eq]] at overflow
        omega
      | closed _ _ =>
        exact ⟨_, Relation.ReflTransGen.head ⟨1, .fire returned⟩
          (Relation.ReflTransGen.single ⟨1, .close closing⟩)⟩
  | succ m ih =>
    intro j cur sum slab reach credit
    obtain ⟨progress, returned, sound⟩ := spec_imp_exists (step_spec cur reach.live.tick_bound)
    have before : j + 1 < k := by omega
    have belowNext := fires.2.2 (j + 1) (by omega) before
    cases sound with
    | exhausted empty =>
      have : cur.state.work.remaining.val = 0 := by rw [empty]; rfl
      omega
    | amountRange _ out => exact ((slab.outside out) (path (j + 1) (by omega))).elim
    | depositRange _ moved above _ =>
      obtain ⟨_, hll, _, _, _⟩ := slab.trial moved
      exact (above ((below_iff slab hll).mpr belowNext)).elim
    | fired _ moved above _ _ =>
      obtain ⟨_, hll, _, _, _⟩ := slab.trial moved
      exact (above ((below_iff slab hll).mpr belowNext)).elim
    | @advanced remaining amounts tick paid moved below nextTick =>
      obtain ⟨hw, hll, hlr, hur, hul⟩ := slab.trial moved
      have slab' : AtSlab live ⟨{ debited cur.state remaining with
          cut := { cur.state.cut with amounts, tick } }⟩ (j + 1) :=
        ⟨slab.repair, slab.threshold, slab.stock, hw, hll, hlr, hur, hul⟩
      obtain ⟨closed, run⟩ := ih (j + 1) _ (by omega) slab' (reach.next (.advance returned))
        (by simp only [debited]; omega)
      exact ⟨closed, Relation.ReflTransGen.head ⟨1, .advance returned⟩ run⟩

/-- A live owner of a run whose forecast is `Completes ticks`, with `ticks = k` and at least
`k + 1` remaining credits, reaches a closed cut by `Step`s: `k` slab steps and one close. The
released stock grows by its window's stock. -/
theorem Reach.completes {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (reach : Reach origin released (.live input live)) {ticks : I128} {k : ℕ}
    (forecast : episode.forecast_rt0_window live = ok (.Completes ticks)) (hk : ticks.val = k)
    (credit : k + 1 ≤ live.state.work.remaining.val) :
    ∃ closed, Relation.ReflTransGen Step (released, .live input live)
      (released + input.stock.val, .closed closed) := by
  obtain ⟨k', hk', complete⟩ := (forecast_completes_iff live ticks).mp forecast
  have same : k' = k := by omega
  subst same
  have one := complete.1.1
  exact completes_from complete (k' - 1) 0 live (by omega) (AtSlab.start live) reach (by omega)

/-- A live owner of a run whose first firing slab, if any, has an endpoint outside `u32` before
or at it, never fires: every sequence of `Step`s from it ends at a live owner of the same window
with the same released stock. -/
theorem Reach.never_fires {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (reach : Reach origin released (.live input live))
    (blocked : ∀ k, FiresAt live k → ¬ PathInRange live k) {after : ℕ × Phase}
    (run : Relation.ReflTransGen Step (released, .live input live) after) :
    ∃ cur, after = (released, .live input cur) := by
  suffices strong : ∃ cur j, after = (released, .live input cur) ∧ AtSlab live cur j ∧
      PathInRange live j ∧ ∀ i, 1 ≤ i → i ≤ j → BelowAt live i by
    obtain ⟨cur, _, same, _⟩ := strong
    exact ⟨cur, same⟩
  induction run with
  | refl =>
    exact ⟨live, 0, rfl, AtSlab.start live, fun j hj => by
      rw [Nat.le_zero.mp hj]; exact inRange_zero live, fun i one le => by omega⟩
  | @tail mid last prefixRun step ih =>
    obtain ⟨cur, j, same, slab, path, belows⟩ := ih
    subst same
    have curReach : Reach origin released (.live input cur) := reach.steps prefixRun
    have h := curReach.live
    obtain ⟨cost, next⟩ := step
    cases next with
    | advance returned =>
      have spec := step_spec _ h.tick_bound
      rw [returned, WP.spec_ok] at spec
      cases spec with
      | advanced _ moved below _ =>
        obtain ⟨hw, hll, hlr, hur, hul⟩ := slab.trial moved
        refine ⟨_, j + 1, rfl, ⟨slab.repair, slab.threshold, slab.stock, hw, hll, hlr, hur, hul⟩,
          pathInRange_iff.mpr (trial_inRange hw hll hlr hur hul), fun i one le => ?_⟩
        rcases Nat.lt_or_ge i (j + 1) with lt | ge
        · exact belows i one (by omega)
        · rw [show i = j + 1 by omega]
          exact (below_iff slab hll).mp below
    | stepRefused returned =>
      have spec := step_spec _ h.tick_bound
      rw [returned, WP.spec_ok] at spec
      cases spec with
      | exhausted _ => exact ⟨cur, j, rfl, slab, path, belows⟩
      | amountRange _ _ => exact ⟨_, j, rfl, slab.congr rfl rfl rfl, path, belows⟩
      | depositRange _ _ _ _ => exact ⟨_, j, rfl, slab.congr rfl rfl rfl, path, belows⟩
    | narrowed returned =>
      obtain ⟨_, _, _, _, rfl⟩ := narrow_guard_accepts_iff.mp returned
      exact ⟨_, j, rfl, slab.congr rfl rfl rfl, path, belows⟩
    | narrowRefused returned =>
      rw [narrow_refused_owner returned]
      exact ⟨cur, j, rfl, slab, path, belows⟩
    | fire returned =>
      have spec := step_spec _ h.tick_bound
      rw [returned, WP.spec_ok] at spec
      cases spec with
      | fired _ moved above _ _ =>
        obtain ⟨hw, hll, hlr, hur, hul⟩ := slab.trial moved
        have fires : FiresAt live (j + 1) :=
          ⟨by omega, fun below => above ((below_iff slab hll).mpr below),
            fun i one lt => belows i one (by omega)⟩
        exact ((blocked _ fires) (pathInRange_iff.mpr (trial_inRange hw hll hlr hur hul))).elim

/-! ## Controls -/

private theorem prolong_zeros :
    episode.prolong_flux zeroFaces zeroFaces = ok (some zeroPatch) := by
  simp only [episode.prolong_flux, episode.midpoint, HDiv.hDiv, IScalar.div,
    IScalar.min_IScalarTy_I64_eq, I64.min_eq]
  rfl

/-- The zero-field owner never reaches its threshold: its guarded gain is zero. -/
theorem zero_field_forecast :
    episode.forecast_rt0_window zeroLive = ok .NonprogressingGuard ∧ NeverFires zeroLive :=
  ⟨rfl, (forecast_nonprogressing_iff zeroLive).mp rfl⟩

/-- The drain window completes on its first slab, and the owner that `drainWindow` reopens
after it is forecast to leave `u32` in the west cell. -/
theorem drain_forecasts :
    episode.forecast_rt0_window drainLive = ok (.Completes 1#i128) ∧
      episode.forecast_rt0_window drainReopened = ok .PredictedAmountRange :=
  ⟨rfl, rfl⟩

def mergeCandidate : leaf.Rt0Patch :=
  ⟨zeroFaces, ⟨0#i32, (-1)#i32, 0#i32, 0#i32⟩, ⟨(-1)#i32, 0#i32, 0#i32, 0#i32⟩, zeroFaces,
    zeroFaces⟩

/-- Zero parents, east amount `2^32 - 4`, stock `4`, guarded gain `2`, threshold `2^30`. -/
def mergeInput : episode.Rt0EpisodeInput where
  west := zeroFaces
  east := zeroFaces
  west_amount := 0#u32
  east_amount := 4294967292#u32
  stock := 4#u32
  candidate := mergeCandidate
  fine_sources := ⟨(-2)#i32, 2#i32, 0#i32, 0#i32⟩
  budget := .Absolute 2#u128
  guard := ⟨1073741824#u32, 1073741824#u32⟩
  threshold := ⟨1073741824#u32, 1#u32⟩
  work_limit := 4#u16

def mergeRepair : leaf.CertifiedRt0Repair where
  request := {
    data := ⟨0#i32, (-2)#i32, 2#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32,
      0#i32, 0#i32, 0#i32⟩
    target := zeroPatch
    candidate := mergeCandidate
    budget := .Absolute 2#u128 }
  squared_mismatch_numerator := 2#u128

def mergeLive : episode.Rt0Episode :=
  ⟨⟨mergeRepair, ⟨⟨0#u32, 1073741823#u32, 1073741823#u32, 1073741823#u32, 1073741823#u32⟩,
    0#u32, 4#u32⟩, ⟨1073741824#u32, 1073741824#u32⟩, ⟨1073741824#u32, 1#u32⟩, ⟨4#u16, 3#u16⟩⟩⟩

def mergeEvent : episode.Rt0Event :=
  ⟨⟨mergeRepair, ⟨⟨0#u32, 1073741829#u32, 1073741821#u32, 1073741823#u32, 1073741823#u32⟩,
    1#u32, 0#u32⟩, ⟨1073741824#u32, 1073741824#u32⟩, ⟨1073741824#u32, 1#u32⟩, ⟨4#u16, 2#u16⟩⟩,
    1073741825#u32⟩

/-- The guard and deposit clauses alone do not forecast a close. The merge window fires on its
first slab with a deposit that fits, its four children then sum to `2^32`, and the close
refuses with `AmountRange`. The forecast is `PredictedCloseRange`. -/
theorem merge_control :
    episode.start_rt0_episode mergeInput = ok (.Ok mergeLive) ∧
      episode.step_rt0_episode mergeLive = ok (.Fired mergeEvent) ∧
      episode.close_rt0_event mergeEvent =
        ok (.Err ⟨⟨debited mergeEvent.state 1#u16, 1073741825#u32⟩, .AmountRange⟩) ∧
      episode.forecast_rt0_window mergeLive = ok .PredictedCloseRange ∧
      ∃ k, FiresAt mergeLive k ∧ PathInRange mergeLive k ∧ DepositFits mergeLive k ∧
        ¬ CloseFits mergeLive k := by
  have forecast : episode.forecast_rt0_window mergeLive = ok .PredictedCloseRange := rfl
  refine ⟨?_, rfl, rfl, forecast, (forecast_close_range_iff mergeLive).mp forecast⟩
  simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request, mergeInput,
    prolong_zeros]
  rfl

def eastNineWest : leaf.Rt0Faces := ⟨2#i32, 0#i32, 0#i32, 0#i32⟩

def eastNineEast : leaf.Rt0Faces := ⟨0#i32, 2#i32, 0#i32, 0#i32⟩

def eastNineTarget : leaf.Rt0Patch :=
  ⟨eastNineWest, ⟨0#i32, 1#i32, 0#i32, 0#i32⟩, ⟨1#i32, 2#i32, 0#i32, 0#i32⟩,
    ⟨1#i32, 2#i32, 0#i32, 0#i32⟩, ⟨0#i32, 1#i32, 0#i32, 0#i32⟩⟩

def eastNineCandidate : leaf.Rt0Patch :=
  ⟨eastNineWest, ⟨0#i32, 0#i32, 0#i32, (-1)#i32⟩, ⟨0#i32, 2#i32, 0#i32, 0#i32⟩,
    ⟨0#i32, 2#i32, 0#i32, 0#i32⟩, ⟨0#i32, 0#i32, (-1)#i32, 0#i32⟩⟩

/-- West parent net `-2`, east amount `16`, stock `1`, guarded gain `2`, threshold `5`. -/
def eastNineInput : episode.Rt0EpisodeInput where
  west := eastNineWest
  east := eastNineEast
  west_amount := 0#u32
  east_amount := 16#u32
  stock := 1#u32
  candidate := eastNineCandidate
  fine_sources := ⟨(-2)#i32, 4#i32, 4#i32, 2#i32⟩
  budget := .Absolute 6#u128
  guard := ⟨5#u32, 5#u32⟩
  threshold := ⟨5#u32, 1#u32⟩
  work_limit := 16#u16

def eastNineRepair : leaf.CertifiedRt0Repair where
  request := {
    data := ⟨(-2)#i32, (-2)#i32, 4#i32, 4#i32, 2#i32, 2#i32, 0#i32, 0#i32, 2#i32, 2#i32, 0#i32,
      0#i32, 0#i32, 0#i32⟩
    target := eastNineTarget
    candidate := eastNineCandidate
    budget := .Absolute 6#u128 }
  squared_mismatch_numerator := 6#u128

def eastNineLive : episode.Rt0Episode :=
  ⟨⟨eastNineRepair, ⟨⟨0#u32, 4#u32, 4#u32, 4#u32, 4#u32⟩, 0#u32, 1#u32⟩, ⟨5#u32, 5#u32⟩,
    ⟨5#u32, 1#u32⟩, ⟨16#u16, 15#u16⟩⟩⟩

def eastNineEvent : episode.Rt0Event :=
  ⟨⟨eastNineRepair, ⟨⟨8#u32, 7#u32, 0#u32, 0#u32, 2#u32⟩, 1#u32, 0#u32⟩, ⟨5#u32, 5#u32⟩,
    ⟨5#u32, 1#u32⟩, ⟨16#u16, 14#u16⟩⟩, 6#u32⟩

def eastNineClosed : episode.Rt0Closed :=
  ⟨eastNineWest, eastNineEast, 8#u32, 9#u32, 1#u32, ⟨16#u16, 13#u16⟩⟩

private theorem prolong_east_nine :
    episode.prolong_flux eastNineWest eastNineEast = ok (some eastNineTarget) := by
  simp only [episode.prolong_flux, episode.midpoint, HDiv.hDiv, IScalar.div,
    IScalar.min_IScalarTy_I64_eq, I64.min_eq]
  rfl

/-- The east-nine window opens at the absolute budget `6`, is forecast to complete on its first
slab, fires there, and closes with west amount `8` and east amount `9`. -/
theorem east_nine_replay :
    episode.start_rt0_episode eastNineInput = ok (.Ok eastNineLive) ∧
      episode.forecast_rt0_window eastNineLive = ok (.Completes 1#i128) ∧
      episode.step_rt0_episode eastNineLive = ok (.Fired eastNineEvent) ∧
      episode.close_rt0_event eastNineEvent = ok (.Ok eastNineClosed) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request,
    eastNineInput, prolong_east_nine]
  rfl

/-- The east-nine closed cut is dead. It is the closed owner of a run from `eastNineInput` with
released stock `1` and east amount `9`. For every window, the owner that a successful reopen
returns has no first firing slab with all endpoints through it in `u32`, and every sequence of
`Step`s from it ends at a live owner of that window: no successor window fires. Each successor
loses `8` east words per slab from `9`, and a successor whose first slab fires has a guarded
gain of at least one. -/
theorem east_nine_dead :
    Reach eastNineInput 1 (.closed eastNineClosed) ∧ eastNineClosed.east_amount.val = 9 ∧
      ∀ (window : episode.Rt0Window) (live : episode.Rt0Episode),
        episode.reopen_rt0_episode eastNineClosed window = ok (.Ok live) →
        (∀ k, FiresAt live k → ¬ PathInRange live k) ∧
        ∀ after, Relation.ReflTransGen Step (1, .live (reopenInput eastNineClosed window) live)
          after → ∃ cur, after = (1, .live (reopenInput eastNineClosed window) cur) := by
  obtain ⟨started, _, fired, closing⟩ := east_nine_replay
  have reach : Reach eastNineInput 1 (.closed eastNineClosed) :=
    ((Reach.start started).next (.fire fired)).next (.close closing)
  refine ⟨reach, rfl, fun window live returned => ?_⟩
  have opened := reach.next (.reopen returned)
  have h : Live (reopenInput eastNineClosed window) live := opened.live
  have spec := reopen_spec eastNineClosed window
  rw [returned, WP.spec_ok] at spec
  have cut := spec.cut
  have e9 : (reopenInput eastNineClosed window).east_amount.val = 9 := by
    change (9#u32 : U32).val = 9
    decide
  have ll : live.state.cut.amounts.lower_left.val = 2 := by
    rw [cut.quarter, e9]
  have lr : live.state.cut.amounts.lower_right.val = 3 := by
    rw [cut.lowerRight, e9]; decide
  have ur : live.state.cut.amounts.upper_right.val = 2 := by
    rw [cut.upperRight, e9]; decide
  have ul : live.state.cut.amounts.upper_left.val = 2 := by
    rw [cut.upperLeft, e9]; decide
  have balance := periodic_amount_rates_sum h.admitted h.request.periodic
  rw [h.coarse_west] at balance
  have westNet : netWord (reopenInput eastNineClosed window).west = -2 := rfl
  rw [westNet] at balance
  have below := h.below
  unfold BelowThreshold at below
  rw [ll] at below
  have blocked : ∀ k, FiresAt live k → ¬ PathInRange live k := by
    rintro k ⟨one, top, _⟩ path
    obtain ⟨_, ⟨g0, _⟩, ⟨lr0, _⟩, ⟨ur0, _⟩, ⟨ul0, _⟩⟩ := path 1 (by omega)
    simp only [guardAt, lowerRightAt, upperRightAt, upperLeftAt, guardGain, lowerRightGain,
      upperRightGain, upperLeftGain, ll, lr, ur, ul] at g0 lr0 ur0 ul0
    rcases Nat.lt_or_ge k 2 with small | large
    · have k1 : k = 1 := by omega
      subst k1
      unfold BelowAt at top
      simp only [guardAt, guardGain, ll] at top
      have d0 : (0 : ℤ) ≤ live.state.threshold.denominator.val := Int.natCast_nonneg _
      have below' : (2 : ℤ) * live.state.threshold.denominator.val <
          live.state.threshold.numerator.val := by exact_mod_cast below
      push_cast at top g0 lr0 ur0 ul0
      have gain : 0 < -2 * netWord live.state.repair.request.candidate.lower_left := by
        rcases le_or_gt (-2 * netWord live.state.repair.request.candidate.lower_left) 0 with
          nonpos | pos
        · have : (-2 * netWord live.state.repair.request.candidate.lower_left) *
              (live.state.threshold.denominator.val : ℤ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg nonpos d0
          nlinarith
        · exact pos
      omega
    · obtain ⟨_, ⟨g0', _⟩, ⟨lr0', _⟩, ⟨ur0', _⟩, ⟨ul0', _⟩⟩ := path 2 large
      simp only [guardAt, lowerRightAt, upperRightAt, upperLeftAt, guardGain, lowerRightGain,
        upperRightGain, upperLeftGain, ll, lr, ur, ul] at g0' lr0' ur0' ul0'
      push_cast at g0' lr0' ur0' ul0'
      omega
  exact ⟨blocked, fun after run => opened.never_fires blocked run⟩

end Navier.HangingFaceFluxSource.RT0Episode
