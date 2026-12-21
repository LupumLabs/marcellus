import SecurityAnalysis.Wide

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result
open Generated Generated.asset_floors

@[step]
private theorem sub_u128_or_overflow_spec (lhs rhs : Std.U128) :
    sub_u128_or_overflow lhs rhs ⦃ res =>
      match res with
      | .Ok diff => diff.val = (lhs.val : Int) - (rhs.val : Int)
      | .Err _ => True ⦄ := by
  unfold sub_u128_or_overflow
  step as ⟨opt, hopt⟩
  cases opt with
  | none => trivial
  | some diff => exact hopt

/-- Exact arithmetic specification of successful (`Ok`) outcomes of
    `compute_asset_floors` (Graham and Dodd, *Security Analysis*, Ch. 42-43,
    pp. 548-561). Error (`Err`) outcomes are unconstrained. -/
@[step]
theorem compute_asset_floors_spec (input : KernelAssetFloorsInput) :
    compute_asset_floors input ⦃ res =>
      match res with
      | .Ok floors =>
        floors.cash_assets = input.cash_assets ∧
        floors.receivables = input.receivables ∧
        floors.inventories = input.inventories ∧
        floors.other_current_assets = input.other_current_assets ∧
        floors.net_fixed_and_misc_tangible_assets = input.net_fixed_and_misc_tangible_assets ∧
        floors.intangible_assets = input.intangible_assets ∧
        floors.trade_and_accrued_current_liabilities = input.trade_and_accrued_current_liabilities ∧
        floors.short_term_debt = input.short_term_debt ∧
        floors.non_current_liabilities = input.non_current_liabilities ∧
        floors.prior_equity_claims = input.prior_equity_claims ∧
        floors.total_current_assets.val =
          input.cash_assets.val + input.receivables.val +
          input.inventories.val + input.other_current_assets.val ∧
        floors.total_tangible_assets.val =
          floors.total_current_assets.val + input.net_fixed_and_misc_tangible_assets.val ∧
        floors.total_assets.val =
          floors.total_tangible_assets.val + input.intangible_assets.val ∧
        floors.total_current_liabilities.val =
          input.trade_and_accrued_current_liabilities.val + input.short_term_debt.val ∧
        floors.total_liabilities.val =
          floors.total_current_liabilities.val + input.non_current_liabilities.val ∧
        floors.total_prior_claims.val =
          floors.total_liabilities.val + input.prior_equity_claims.val ∧
        floors.net_working_capital.val =
          (floors.total_current_assets.val : Int) - (floors.total_current_liabilities.val : Int) ∧
        floors.quick_working_capital.val =
          ((input.cash_assets.val + input.receivables.val : Nat) : Int) -
          (floors.total_current_liabilities.val : Int) ∧
        floors.cash_asset_value.val =
          (input.cash_assets.val : Int) - (floors.total_prior_claims.val : Int) ∧
        floors.net_current_asset_value.val =
          (floors.total_current_assets.val : Int) - (floors.total_prior_claims.val : Int) ∧
        floors.net_tangible_asset_value.val =
          (floors.total_tangible_assets.val : Int) - (floors.total_prior_claims.val : Int) ∧
        floors.common_book_equity.val =
          (floors.total_assets.val : Int) - (floors.total_prior_claims.val : Int)
      | .Err _ => True ⦄ := by
  unfold compute_asset_floors
  step*
  all_goals
    repeat (cases ‹core.result.Result I128 AssetFloorsKernelError› <;> simp_all)

/-- Graham and Dodd four-rung monotonic asset-floor ladder and quick/net
    working-capital ordering. -/
theorem asset_floors_monotonic_ladder (input : KernelAssetFloorsInput)
    (floors : KernelAssetFloors)
    (h : compute_asset_floors input = ok (.Ok floors)) :
    floors.cash_asset_value.val ≤ floors.net_current_asset_value.val ∧
    floors.net_current_asset_value.val ≤ floors.net_tangible_asset_value.val ∧
    floors.net_tangible_asset_value.val ≤ floors.common_book_equity.val ∧
    floors.quick_working_capital.val ≤ floors.net_working_capital.val := by
  have hspec := compute_asset_floors_spec input
  rw [h, WP.spec_ok] at hspec
  omega

/-- Exact balance-sheet accounting identity:
    `total_assets = total_liabilities + prior_equity_claims + common_book_equity`. -/
theorem asset_floors_balance_sheet_identity (input : KernelAssetFloorsInput)
    (floors : KernelAssetFloors)
    (h : compute_asset_floors input = ok (.Ok floors)) :
    (floors.total_assets.val : Int) =
      (floors.total_liabilities.val : Int) + (floors.prior_equity_claims.val : Int) +
      floors.common_book_equity.val := by
  have hspec := compute_asset_floors_spec input
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, hpe, _, _, _, _, _, htpc, _, _, _, _, _, hcbe⟩
  rw [hpe]
  omega

/-- Exact specification of successful (`Ok`) outcomes of
    `compute_scaled_liquidating_value`. Error (`Err`) outcomes are
    unconstrained. -/
@[step]
theorem compute_scaled_liquidating_value_spec (floors : KernelAssetFloors)
    (weights : KernelRealizationWeights) :
    compute_scaled_liquidating_value floors weights ⦃ res =>
      match res with
      | .Ok lv =>
        0 < weights.scale.val ∧
        weights.cash_assets.val ≤ weights.scale.val ∧
        weights.receivables.val ≤ weights.scale.val ∧
        weights.inventories.val ≤ weights.scale.val ∧
        weights.other_current_assets.val ≤ weights.scale.val ∧
        weights.net_fixed_and_misc_tangible_assets.val ≤ weights.scale.val ∧
        weights.intangible_assets.val ≤ weights.scale.val ∧
        lv.val =
          ((floors.cash_assets.val * weights.cash_assets.val +
            floors.receivables.val * weights.receivables.val +
            floors.inventories.val * weights.inventories.val +
            floors.other_current_assets.val * weights.other_current_assets.val +
            floors.net_fixed_and_misc_tangible_assets.val *
              weights.net_fixed_and_misc_tangible_assets.val +
            floors.intangible_assets.val * weights.intangible_assets.val : Nat) : Int) -
          ((floors.total_prior_claims.val * weights.scale.val : Nat) : Int)
      | .Err _ => True ⦄ := by
  unfold compute_scaled_liquidating_value
  step*
  all_goals
    try (
      repeat (first | constructor | scalar_tac | omega)
    )

/-- Estimated liquidating value never exceeds common book equity, and never
    exceeds net tangible asset value when intangibles carry zero realization
    weight (Graham and Dodd, Ch. 43, p. 560). -/
theorem liquidating_value_upper_bound (input : KernelAssetFloorsInput)
    (floors : KernelAssetFloors) (weights : KernelRealizationWeights) (lv : Std.I128)
    (hf : compute_asset_floors input = ok (.Ok floors))
    (hlv : compute_scaled_liquidating_value floors weights = ok (.Ok lv)) :
    lv.val ≤ floors.common_book_equity.val * (weights.scale.val : Int) ∧
    (weights.intangible_assets.val = 0 →
      lv.val ≤ floors.net_tangible_asset_value.val * (weights.scale.val : Int)) := by
  have hfs := compute_asset_floors_spec input
  rw [hf, WP.spec_ok] at hfs
  rcases hfs with ⟨hfc, hfr, hfi, hfo, hff, hfn, _, _, _, _, htca, htta, hta, _, _, _, _, _, _, _, htb_eq, hcb_eq⟩
  have hlvs := compute_scaled_liquidating_value_spec floors weights
  rw [hlv, WP.spec_ok] at hlvs
  rcases hlvs with ⟨_, hwc, hwr, hwi, hwo, hwf, hwn, hlv_eq⟩
  have hc : floors.cash_assets.val * weights.cash_assets.val ≤
      floors.cash_assets.val * weights.scale.val := Nat.mul_le_mul_left _ hwc
  have hr : floors.receivables.val * weights.receivables.val ≤
      floors.receivables.val * weights.scale.val := Nat.mul_le_mul_left _ hwr
  have hi : floors.inventories.val * weights.inventories.val ≤
      floors.inventories.val * weights.scale.val := Nat.mul_le_mul_left _ hwi
  have ho : floors.other_current_assets.val * weights.other_current_assets.val ≤
      floors.other_current_assets.val * weights.scale.val := Nat.mul_le_mul_left _ hwo
  have hfix : floors.net_fixed_and_misc_tangible_assets.val *
        weights.net_fixed_and_misc_tangible_assets.val ≤
      floors.net_fixed_and_misc_tangible_assets.val * weights.scale.val :=
    Nat.mul_le_mul_left _ hwf
  have hn : floors.intangible_assets.val * weights.intangible_assets.val ≤
      floors.intangible_assets.val * weights.scale.val := Nat.mul_le_mul_left _ hwn
  have hta_mul : floors.total_assets.val * weights.scale.val =
      floors.cash_assets.val * weights.scale.val +
      floors.receivables.val * weights.scale.val +
      floors.inventories.val * weights.scale.val +
      floors.other_current_assets.val * weights.scale.val +
      floors.net_fixed_and_misc_tangible_assets.val * weights.scale.val +
      floors.intangible_assets.val * weights.scale.val := by
    have : floors.total_assets.val =
        floors.cash_assets.val + floors.receivables.val + floors.inventories.val +
        floors.other_current_assets.val + floors.net_fixed_and_misc_tangible_assets.val +
        floors.intangible_assets.val := by rw [hfc, hfr, hfi, hfo, hff, hfn]; omega
    rw [this]; ring
  have htta_mul : floors.total_tangible_assets.val * weights.scale.val =
      floors.cash_assets.val * weights.scale.val +
      floors.receivables.val * weights.scale.val +
      floors.inventories.val * weights.scale.val +
      floors.other_current_assets.val * weights.scale.val +
      floors.net_fixed_and_misc_tangible_assets.val * weights.scale.val := by
    have : floors.total_tangible_assets.val =
        floors.cash_assets.val + floors.receivables.val + floors.inventories.val +
        floors.other_current_assets.val + floors.net_fixed_and_misc_tangible_assets.val := by
      rw [hfc, hfr, hfi, hfo, hff]; omega
    rw [this]; ring
  constructor
  · have hcb : floors.common_book_equity.val * (weights.scale.val : Int) =
        ((floors.total_assets.val * weights.scale.val : Nat) : Int) -
        ((floors.total_prior_claims.val * weights.scale.val : Nat) : Int) := by
      rw [hcb_eq]; push_cast; ring
    rw [hlv_eq, hcb, hta_mul]
    omega
  · intro hn0
    have htb : floors.net_tangible_asset_value.val * (weights.scale.val : Int) =
        ((floors.total_tangible_assets.val * weights.scale.val : Nat) : Int) -
        ((floors.total_prior_claims.val * weights.scale.val : Nat) : Int) := by
      rw [htb_eq]; push_cast; ring
    rw [hlv_eq, htb, htta_mul, hn0, Nat.mul_zero]
    omega

/-- Whenever cash carries a 100% realization weight (`weights.cash_assets = weights.scale`),
    estimated liquidating value is bounded below by cash-asset value. -/
theorem liquidating_value_cash_floor (input : KernelAssetFloorsInput)
    (floors : KernelAssetFloors) (weights : KernelRealizationWeights) (lv : Std.I128)
    (hf : compute_asset_floors input = ok (.Ok floors))
    (hlv : compute_scaled_liquidating_value floors weights = ok (.Ok lv))
    (hcash : weights.cash_assets = weights.scale) :
    floors.cash_asset_value.val * (weights.scale.val : Int) ≤ lv.val := by
  have hfs := compute_asset_floors_spec input
  rw [hf, WP.spec_ok] at hfs
  rcases hfs with ⟨hfc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcav_eq, _, _, _⟩
  have hlvs := compute_scaled_liquidating_value_spec floors weights
  rw [hlv, WP.spec_ok] at hlvs
  rcases hlvs with ⟨_, _, _, _, _, _, _, hlv_eq⟩
  have hcav : floors.cash_asset_value.val * (weights.scale.val : Int) =
      ((floors.cash_assets.val * weights.scale.val : Nat) : Int) -
      ((floors.total_prior_claims.val * weights.scale.val : Nat) : Int) := by
    rw [hcav_eq, hfc]; push_cast; ring
  rw [hlv_eq, hcav, hcash]
  omega

/-- Component-wise increasing realization weights at the same scale never
    decrease estimated liquidating value. -/
theorem liquidating_value_weight_monotone (floors : KernelAssetFloors)
    (w1 w2 : KernelRealizationWeights) (lv1 lv2 : Std.I128)
    (h1 : compute_scaled_liquidating_value floors w1 = ok (.Ok lv1))
    (h2 : compute_scaled_liquidating_value floors w2 = ok (.Ok lv2))
    (hscale : w1.scale = w2.scale)
    (hc : w1.cash_assets.val ≤ w2.cash_assets.val)
    (hr : w1.receivables.val ≤ w2.receivables.val)
    (hi : w1.inventories.val ≤ w2.inventories.val)
    (ho : w1.other_current_assets.val ≤ w2.other_current_assets.val)
    (hf : w1.net_fixed_and_misc_tangible_assets.val ≤ w2.net_fixed_and_misc_tangible_assets.val)
    (hn : w1.intangible_assets.val ≤ w2.intangible_assets.val) :
    lv1.val ≤ lv2.val := by
  have hs1 := compute_scaled_liquidating_value_spec floors w1
  rw [h1, WP.spec_ok] at hs1
  have hs2 := compute_scaled_liquidating_value_spec floors w2
  rw [h2, WP.spec_ok] at hs2
  have mc := Nat.mul_le_mul_left floors.cash_assets.val hc
  have mr := Nat.mul_le_mul_left floors.receivables.val hr
  have mi := Nat.mul_le_mul_left floors.inventories.val hi
  have mo := Nat.mul_le_mul_left floors.other_current_assets.val ho
  have mf := Nat.mul_le_mul_left floors.net_fixed_and_misc_tangible_assets.val hf
  have mn := Nat.mul_le_mul_left floors.intangible_assets.val hn
  rw [hs1.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2, hscale]
  omega

end SecurityAnalysis
