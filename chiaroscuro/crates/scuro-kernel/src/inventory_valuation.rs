//! Multi-period Normal-Stock / LIFO vs. FIFO inventory valuation, clean-surplus
//! valuation-reserve conservation, rising-market paper-profit illusion, full
//! price-cycle self-cancellation, and normal-stock liquidation reserve release
//! (Graham and Dodd, *Security Analysis*, Ch. 32, pp. 429-430: National Lead Co.
//! normal-stock method and Swift & Co.).
//!
//! Strictly price-free of security market quotes: unit costs are accounting
//! inventory replacement / base carrying costs per physical unit.

use crate::wide::{
    SignedAcc256, acc_add_i128, acc_to_i128, add_u256_u128, checked_sub_u128_to_i128,
    negative_i128_magnitude, non_negative_i128_to_u128,
};

/// Maximum number of reporting periods admitted in one inventory-valuation audit.
pub const MAX_INVENTORY_PERIODS: usize = 32;

/// One reporting period in a multi-period FIFO vs. Normal-Stock inventory audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelInventoryPeriod {
    /// Period operating cash-margin flow before inventory-carrying change
    /// (`sales - non_inventory_opex - purchases`), so that
    /// `fifo_earnings = operating_flow_before_inventory_change + (fifo_end - fifo_open)`
    /// and `normal_stock_earnings = operating_flow_before_inventory_change + (base_end - base_open)`.
    pub operating_flow_before_inventory_change: i128,
    /// Ending physical inventory units held at period close.
    pub ending_units: u128,
    /// Ending replacement / FIFO carrying cost per unit at period close (strictly positive).
    pub ending_unit_cost: u128,
}

/// Opening state and normal-stock policy parameters for an inventory-valuation audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelInventoryValuationInput {
    /// Physical normal-stock / base-stock unit layer (`0` collapses Normal-Stock to FIFO).
    pub base_stock_units: u128,
    /// Fixed normal-stock / base-stock carrying cost per unit (strictly positive).
    pub base_unit_cost: u128,
    /// Opening physical inventory units held at the start of period 1.
    pub opening_units: u128,
    /// Opening replacement / FIFO carrying cost per unit (strictly positive).
    pub opening_unit_cost: u128,
}

/// Complete multi-period FIFO vs. Normal-Stock inventory-valuation audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelInventoryValuationAudit {
    /// Number of periods evaluated (`1..=MAX_INVENTORY_PERIODS`).
    pub period_count: usize,
    /// Opening FIFO inventory carrying value (`opening_units * opening_unit_cost`).
    pub opening_fifo_inventory: u128,
    /// Ending FIFO inventory carrying value (`ending_units * ending_unit_cost`).
    pub ending_fifo_inventory: u128,
    /// Opening Normal-Stock inventory carrying value.
    pub opening_normal_stock_inventory: u128,
    /// Ending Normal-Stock inventory carrying value.
    pub ending_normal_stock_inventory: u128,
    /// Opening valuation reserve (`opening_fifo_inventory - opening_normal_stock_inventory`).
    pub opening_valuation_reserve: i128,
    /// Ending valuation reserve (`ending_fifo_inventory - ending_normal_stock_inventory`).
    pub ending_valuation_reserve: i128,
    /// Cumulative pre-tax operating earnings reported under FIFO.
    pub cumulative_fifo_earnings: i128,
    /// Cumulative pre-tax operating earnings reported under Normal-Stock.
    pub cumulative_normal_stock_earnings: i128,
    /// Cumulative FIFO paper inventory profit over Normal-Stock
    /// (`cumulative_fifo_earnings - cumulative_normal_stock_earnings = ending_valuation_reserve - opening_valuation_reserve`).
    pub cumulative_paper_inventory_profit: i128,
    /// Sum of absolute period-by-period paper inventory profits (`sum_t |paper_profit_t|`).
    pub total_abs_period_paper_profit: u128,
    /// Maximum single-period absolute paper inventory profit (`max_t |paper_profit_t|`).
    pub max_abs_period_paper_profit: u128,
    /// First `0`-based period index attaining `max_abs_period_paper_profit`.
    pub peak_distortion_period_index: usize,
    /// Number of periods whose ending physical units dipped below `base_stock_units`.
    pub base_stock_dip_period_count: usize,
    /// `true` iff `cumulative_paper_inventory_profit > 0`.
    pub fifo_overstates_cumulative: bool,
    /// `true` iff `cumulative_paper_inventory_profit == 0`.
    pub cycle_self_canceled: bool,
}

/// Rejection reasons for [`evaluate_inventory_valuation`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InventoryValuationKernelError {
    ZeroBaseUnitCost,
    ZeroOpeningUnitCost,
    EmptyPeriods,
    TooManyPeriods,
    ZeroPeriodUnitCost(usize),
    Overflow,
}

/// FIFO, Normal-Stock, and valuation-reserve snapshot for one `(units, unit_cost)` state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct InventorySnapshot {
    fifo_value: u128,
    normal_stock_value: u128,
    valuation_reserve: i128,
}

/// Intermediate loop accumulator across inventory periods.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct InventoryLoopAcc {
    ending_snapshot: InventorySnapshot,
    fifo_earnings_acc: SignedAcc256,
    normal_earnings_acc: SignedAcc256,
    total_abs_distortion: u128,
    max_abs_distortion: u128,
    peak_index: usize,
    dip_count: usize,
}

/// Validate that every period carries a strictly positive ending unit cost.
fn validate_period_unit_costs(periods: &[KernelInventoryPeriod]) -> Result<(), usize> {
    let mut i: usize = 0;
    while i < periods.len() {
        if periods[i].ending_unit_cost == 0 {
            return Err(i);
        }
        i += 1;
    }
    Ok(())
}

/// Compute exact FIFO value, Normal-Stock value, and valuation reserve for `(units, unit_cost)`.
#[allow(clippy::question_mark)]
fn compute_snapshot(
    base_stock_units: u128,
    base_unit_cost: u128,
    units: u128,
    unit_cost: u128,
) -> Option<InventorySnapshot> {
    let Some(fifo_value) = units.checked_mul(unit_cost) else {
        return None;
    };
    let base_layer = if units < base_stock_units {
        units
    } else {
        base_stock_units
    };
    let excess_units = units - base_layer;
    let Some(base_part) = base_layer.checked_mul(base_unit_cost) else {
        return None;
    };
    let Some(excess_part) = excess_units.checked_mul(unit_cost) else {
        return None;
    };
    let Some(normal_stock_value) = base_part.checked_add(excess_part) else {
        return None;
    };
    let Some(valuation_reserve) = checked_sub_u128_to_i128(fifo_value, normal_stock_value) else {
        return None;
    };
    Some(InventorySnapshot {
        fifo_value,
        normal_stock_value,
        valuation_reserve,
    })
}

/// Exact unsigned difference `hi - lo` when `hi >= lo`, handling the full
/// `i128::MAX - i128::MIN = u128::MAX` span without overflow.
fn sub_i128_ge_to_u128(hi: i128, lo: i128) -> u128 {
    if hi <= lo {
        return 0;
    }
    if let Some(hi_u) = non_negative_i128_to_u128(hi) {
        if let Some(lo_u) = non_negative_i128_to_u128(lo) {
            hi_u - lo_u
        } else if let Some(lo_mag) = negative_i128_magnitude(lo) {
            hi_u + lo_mag
        } else {
            0
        }
    } else if let Some(hi_mag) = negative_i128_magnitude(hi) {
        if let Some(lo_mag) = negative_i128_magnitude(lo) {
            lo_mag - hi_mag
        } else {
            0
        }
    } else {
        0
    }
}

/// Exact unsigned absolute difference between two `i128` values.
fn abs_diff_i128(a: i128, b: i128) -> u128 {
    if a >= b {
        sub_i128_ge_to_u128(a, b)
    } else {
        sub_i128_ge_to_u128(b, a)
    }
}

/// Add `add_val` and subtract `sub_val` inside `SignedAcc256` without premature narrowing.
#[allow(clippy::question_mark)]
fn acc_add_u128_diff(acc: SignedAcc256, add_val: u128, sub_val: u128) -> Option<SignedAcc256> {
    let Some(pos) = add_u256_u128(acc.pos, add_val) else {
        return None;
    };
    let Some(neg) = add_u256_u128(acc.neg, sub_val) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg })
}

/// Step the multi-period inventory loop state by one reporting period.
#[allow(clippy::question_mark)]
fn step_inventory_period(
    base_stock_units: u128,
    base_unit_cost: u128,
    state: &InventoryLoopAcc,
    p: KernelInventoryPeriod,
    i: usize,
) -> Option<InventoryLoopAcc> {
    let Some(curr) = compute_snapshot(
        base_stock_units,
        base_unit_cost,
        p.ending_units,
        p.ending_unit_cost,
    ) else {
        return None;
    };

    // FIFO period earnings = operating_flow + curr.fifo_value - prev.fifo_value
    // accumulated directly in SignedAcc256 so large offsetting values cancel
    // without premature i128 narrowing.
    let Some(f1) = acc_add_i128(
        state.fifo_earnings_acc,
        p.operating_flow_before_inventory_change,
    ) else {
        return None;
    };
    let Some(fifo_earnings_acc) =
        acc_add_u128_diff(f1, curr.fifo_value, state.ending_snapshot.fifo_value)
    else {
        return None;
    };

    // Normal-Stock period earnings = operating_flow + curr.normal_stock_value - prev.normal_stock_value.
    let Some(n1) = acc_add_i128(
        state.normal_earnings_acc,
        p.operating_flow_before_inventory_change,
    ) else {
        return None;
    };
    let Some(normal_earnings_acc) = acc_add_u128_diff(
        n1,
        curr.normal_stock_value,
        state.ending_snapshot.normal_stock_value,
    ) else {
        return None;
    };

    // Period paper inventory profit = curr.valuation_reserve - prev.valuation_reserve.
    let abs_paper = abs_diff_i128(
        curr.valuation_reserve,
        state.ending_snapshot.valuation_reserve,
    );
    let Some(total_abs_distortion) = state.total_abs_distortion.checked_add(abs_paper) else {
        return None;
    };
    let (max_abs_distortion, peak_index) = if i == 0 || abs_paper > state.max_abs_distortion {
        (abs_paper, i)
    } else {
        (state.max_abs_distortion, state.peak_index)
    };
    let dip_count = if p.ending_units < base_stock_units {
        state.dip_count + 1
    } else {
        state.dip_count
    };

    Some(InventoryLoopAcc {
        ending_snapshot: curr,
        fifo_earnings_acc,
        normal_earnings_acc,
        total_abs_distortion,
        max_abs_distortion,
        peak_index,
        dip_count,
    })
}

/// Accumulate period-by-period FIFO and Normal-Stock earnings and distortions.
#[allow(clippy::question_mark)]
fn accumulate_inventory_periods(
    base_stock_units: u128,
    base_unit_cost: u128,
    opening: InventorySnapshot,
    periods: &[KernelInventoryPeriod],
) -> Option<InventoryLoopAcc> {
    let mut state = InventoryLoopAcc {
        ending_snapshot: opening,
        fifo_earnings_acc: SignedAcc256::ZERO,
        normal_earnings_acc: SignedAcc256::ZERO,
        total_abs_distortion: 0,
        max_abs_distortion: 0,
        peak_index: 0,
        dip_count: 0,
    };

    let mut i: usize = 0;
    while i < periods.len() {
        let Some(next_state) =
            step_inventory_period(base_stock_units, base_unit_cost, &state, periods[i], i)
        else {
            return None;
        };
        state = next_state;
        i += 1;
    }

    Some(state)
}

/// Exact `a - b` in `i128` via `SignedAcc256` without premature intermediate overflow.
#[allow(clippy::question_mark)]
fn sub_i128_checked(a: i128, b: i128) -> Option<i128> {
    let Some(acc1) = acc_add_i128(SignedAcc256::ZERO, a) else {
        return None;
    };
    let acc2 = if let Some(b_u) = non_negative_i128_to_u128(b) {
        let Some(neg) = add_u256_u128(acc1.neg, b_u) else {
            return None;
        };
        SignedAcc256 { pos: acc1.pos, neg }
    } else if let Some(b_mag) = negative_i128_magnitude(b) {
        let Some(pos) = add_u256_u128(acc1.pos, b_mag) else {
            return None;
        };
        SignedAcc256 { pos, neg: acc1.neg }
    } else {
        return None;
    };
    acc_to_i128(acc2)
}

/// Evaluate a multi-period FIFO vs. Normal-Stock inventory valuation audit.
pub fn evaluate_inventory_valuation(
    input: KernelInventoryValuationInput,
    periods: &[KernelInventoryPeriod],
) -> Result<KernelInventoryValuationAudit, InventoryValuationKernelError> {
    if input.base_unit_cost == 0 {
        return Err(InventoryValuationKernelError::ZeroBaseUnitCost);
    }
    if input.opening_unit_cost == 0 {
        return Err(InventoryValuationKernelError::ZeroOpeningUnitCost);
    }
    if periods.is_empty() {
        return Err(InventoryValuationKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_INVENTORY_PERIODS {
        return Err(InventoryValuationKernelError::TooManyPeriods);
    }
    if let Err(idx) = validate_period_unit_costs(periods) {
        return Err(InventoryValuationKernelError::ZeroPeriodUnitCost(idx));
    }

    let Some(opening) = compute_snapshot(
        input.base_stock_units,
        input.base_unit_cost,
        input.opening_units,
        input.opening_unit_cost,
    ) else {
        return Err(InventoryValuationKernelError::Overflow);
    };

    let Some(acc) = accumulate_inventory_periods(
        input.base_stock_units,
        input.base_unit_cost,
        opening,
        periods,
    ) else {
        return Err(InventoryValuationKernelError::Overflow);
    };

    let Some(cumulative_fifo_earnings) = acc_to_i128(acc.fifo_earnings_acc) else {
        return Err(InventoryValuationKernelError::Overflow);
    };
    let Some(cumulative_normal_stock_earnings) = acc_to_i128(acc.normal_earnings_acc) else {
        return Err(InventoryValuationKernelError::Overflow);
    };
    let Some(cumulative_paper_inventory_profit) =
        sub_i128_checked(cumulative_fifo_earnings, cumulative_normal_stock_earnings)
    else {
        return Err(InventoryValuationKernelError::Overflow);
    };

    Ok(KernelInventoryValuationAudit {
        period_count: periods.len(),
        opening_fifo_inventory: opening.fifo_value,
        ending_fifo_inventory: acc.ending_snapshot.fifo_value,
        opening_normal_stock_inventory: opening.normal_stock_value,
        ending_normal_stock_inventory: acc.ending_snapshot.normal_stock_value,
        opening_valuation_reserve: opening.valuation_reserve,
        ending_valuation_reserve: acc.ending_snapshot.valuation_reserve,
        cumulative_fifo_earnings,
        cumulative_normal_stock_earnings,
        cumulative_paper_inventory_profit,
        total_abs_period_paper_profit: acc.total_abs_distortion,
        max_abs_period_paper_profit: acc.max_abs_distortion,
        peak_distortion_period_index: acc.peak_index,
        base_stock_dip_period_count: acc.dip_count,
        fifo_overstates_cumulative: cumulative_paper_inventory_profit > 0,
        cycle_self_canceled: cumulative_paper_inventory_profit == 0,
    })
}
