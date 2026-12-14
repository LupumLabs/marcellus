use core::array::from_fn;

use num_bigint::BigUint;

use super::{HomStatus, check_cyclic_tail_floor, edge, pair};

type Matrix = [[i128; 3]; 3];

fn mul(a: Matrix, b: Matrix) -> Matrix {
    from_fn(|i| from_fn(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum()))
}

fn projector(k: [i128; 3]) -> (Matrix, i128) {
    let weight = k.iter().map(|x| x * x).sum::<i128>();
    let matrix = from_fn(|i| from_fn(|j| i128::from(i == j) * weight - k[i] * k[j]));
    (matrix, weight)
}

// Independent Cartesian calculation for a signed shift on the first axis.
// Project at both endpoints before taking the spectrum of the Gram matrix.
fn cartesian(k: [i128; 3], shift: i128) -> impl Fn(u128) -> bool {
    let l = [k[0] - shift, k[1], k[2]];
    let active = |v: [i128; 3]| v.iter().any(|x| x.abs() > 2);
    let (left, a) = projector(k);
    let (right, b) = projector(l);
    let transport = 3 * shift * l[1] * (a - b);
    let middle = [
        [transport, 3 * b, 0],
        [3 * a, transport, 0],
        [0, 0, transport],
    ];
    let n = mul(mul(left, middle), right);
    let denominator = 2 * a * a * b * b;
    let trace = n.iter().flatten().map(|x| x * x).sum::<i128>();
    let mut minors = 0;
    for i in 0..3 {
        for j in 0..3 {
            let r = (i + 1) % 3;
            let c = (j + 1) % 3;
            minors += (n[i][j] * n[r][c] - n[r][j] * n[i][c]).pow(2);
        }
    }
    let scale = BigUint::from(10_000u32).pow(2);
    let trace = BigUint::try_from(trace).unwrap() * &scale;
    let minors = BigUint::try_from(minors).unwrap() * scale.pow(2);
    move |p| {
        if !active(k) || !active(l) {
            return true;
        }
        let lambda = (BigUint::from(p) * denominator.unsigned_abs()).pow(2);
        trace <= 2u32 * &lambda && &trace * &lambda <= lambda.pow(2) + &minors
    }
}

#[test]
fn compressed_edges_match_both_projectors_at_every_grid_threshold() {
    for x in -6i128..=6 {
        for y in -6i128..=6 {
            for z in -6i128..=6 {
                for shift in [-1, 1] {
                    let fits = cartesian([x, y, z], shift);
                    let p = edge(
                        x.unsigned_abs(),
                        (x - shift).unsigned_abs(),
                        y.unsigned_abs(),
                        z.unsigned_abs(),
                    );
                    assert!(fits(p), "({x}, {y}, {z}) shift {shift}, cap {p}");
                    assert!(
                        p == 0 || !fits(p - 1),
                        "({x}, {y}, {z}) shift {shift}, cap {p}"
                    );
                }
            }
        }
    }
}

#[test]
fn exclude_the_core_but_charge_the_exterior_and_both_orientations() {
    assert_eq!(edge(3, 2, 1, 1), 0);
    assert_eq!(edge(6, 7, 1, 1), 125);
    assert_eq!(pair(6, 1, 1), 200 + 125);
    assert_eq!(pair(0, 3, 1), 2 * 684);
    assert_eq!(edge(3, 4, 0, 0), 0);
}

#[test]
fn worst_row_sets_an_inclusive_floor() {
    let worst = pair(3, 1, 1) + pair(1, 1, 3) + pair(1, 3, 1);
    assert_eq!(worst, 5098);
    for floor in [1, 4900, 4902] {
        assert_eq!(check_cyclic_tail_floor(floor), HomStatus::Ok);
    }
    for floor in [4903, 5000, 5001, 10_000] {
        assert_eq!(check_cyclic_tail_floor(floor), HomStatus::BracketFailed);
    }
    for floor in [0, 10_001, u16::MAX] {
        assert_eq!(check_cyclic_tail_floor(floor), HomStatus::InvalidScale);
    }
}

#[test]
fn slab_rounding_at_extremes_and_after_thirteen_steps() {
    use super::{SlabEquation::*, slab_energy_step};

    for side in [Primal, Adjoint] {
        assert_eq!(slab_energy_step(side, 0, u64::MAX), u64::MAX);
        assert_eq!(slab_energy_step(side, u16::MAX, 0), 0);
        assert_eq!(slab_energy_step(side, u16::MAX, 1), 1);
    }
    let propagate = |side| {
        (3..16).fold(1_000_000_000_000_000_000, |energy, r| {
            slab_energy_step(side, r, energy)
        })
    };
    assert_eq!(propagate(Primal), 806_528);
    assert_eq!(propagate(Adjoint), 55_813);
}

proptest::proptest! {
    #[test]
    fn least_energy_covering_the_boundary_flux(r in 1..=u16::MAX, energy in 0..=u64::MAX) {
        use super::{SlabEquation::*, slab_energy_step};

        // Unreduced floor and face charge from the energy inequality.
        for (side, face) in [(Primal, u128::from(r)), (Adjoint, u128::from(r) + 1)] {
            let next = slab_energy_step(side, r, energy);
            let covers = |cap: u64| {
                (4_902 * face).pow(2) * u128::from(cap)
                    >= 15_000u128.pow(2) * u128::from(energy - cap)
            };
            proptest::prop_assert!(next <= energy);
            proptest::prop_assert!(covers(next));
            proptest::prop_assert!(next == 0 || !covers(next - 1));
        }
    }
}

#[test]
fn square_floor_scales_and_charges_the_whole_perturbation() {
    use super::{CyclicTailBudget, check_perturbed_floor};

    let base = CyclicTailBudget {
        viscosity_floor: 10_000,
        amplitude_cap: 60_000,
        remainder_cap: 0,
    };
    assert_eq!(check_perturbed_floor(base, 6_400), HomStatus::Ok);
    assert_eq!(check_perturbed_floor(base, 6_401), HomStatus::BracketFailed);
    let perturbed = CyclicTailBudget {
        remainder_cap: 1,
        ..base
    };
    assert_eq!(
        check_perturbed_floor(perturbed, 6_400),
        HomStatus::BracketFailed
    );
    assert_eq!(check_perturbed_floor(perturbed, 6_399), HomStatus::Ok);
    assert_eq!(check_perturbed_floor(base, 0), HomStatus::InvalidScale);
    let inviscid = CyclicTailBudget {
        viscosity_floor: 0,
        ..base
    };
    assert_eq!(check_perturbed_floor(inviscid, 1), HomStatus::InvalidScale);
}

#[test]
fn square_budget_widens_before_adding_or_scaling() {
    use super::{CyclicTailBudget, check_perturbed_floor};

    let mut b = CyclicTailBudget {
        viscosity_floor: u64::MAX,
        amplitude_cap: u64::MAX,
        remainder_cap: u64::MAX,
    };
    assert_eq!(check_perturbed_floor(b, u64::MAX), HomStatus::BracketFailed);
    b.remainder_cap = 0;
    let cap = ((u64::MAX as u128) * 47 / 50) as u64;
    assert_eq!(check_perturbed_floor(b, cap), HomStatus::Ok);
    assert_eq!(check_perturbed_floor(b, cap + 1), HomStatus::BracketFailed);
}

#[test]
fn direct_floor_charges_the_last_grid_unit() {
    use super::{CyclicTailBudget, check_direct_floor, check_perturbed_floor};

    let base = CyclicTailBudget {
        viscosity_floor: 1_000_000,
        amplitude_cap: 6_000_000,
        remainder_cap: 0,
    };
    assert_eq!(check_direct_floor(base, 688_453), HomStatus::Ok);
    assert_eq!(check_direct_floor(base, 688_454), HomStatus::BracketFailed);
    assert_eq!(
        check_perturbed_floor(base, 688_453),
        HomStatus::BracketFailed
    );
    let perturbed = CyclicTailBudget {
        remainder_cap: 1,
        ..base
    };
    assert_eq!(check_direct_floor(perturbed, 688_452), HomStatus::Ok);
    assert_eq!(
        check_direct_floor(perturbed, 688_453),
        HomStatus::BracketFailed
    );
    let extra = CyclicTailBudget {
        amplitude_cap: base.amplitude_cap + 1,
        ..base
    };
    assert_eq!(check_direct_floor(extra, 688_453), HomStatus::BracketFailed);
    assert_eq!(check_direct_floor(base, 0), HomStatus::InvalidScale);
    let inviscid = CyclicTailBudget {
        viscosity_floor: 0,
        ..base
    };
    assert_eq!(check_direct_floor(inviscid, 1), HomStatus::InvalidScale);
}

#[test]
fn a_coarse_grid_certifies_only_the_encoded_floor() {
    use super::{CyclicTailBudget, check_direct_floor};

    let bounds = CyclicTailBudget {
        viscosity_floor: 1_000,
        amplitude_cap: 6_000,
        remainder_cap: 0,
    };
    // A request for 0.688455 needs 689 thousandths. Only 688 are certified.
    let required = 688_455_u64.div_ceil(1_000);
    assert_eq!(
        check_direct_floor(bounds, required),
        HomStatus::BracketFailed
    );
    assert_eq!(check_direct_floor(bounds, required - 1), HomStatus::Ok);
}

#[test]
fn direct_floor_widens_before_adding() {
    use super::{CyclicTailBudget, check_direct_floor};

    let mut bounds = CyclicTailBudget {
        viscosity_floor: u64::MAX,
        amplitude_cap: u64::MAX,
        remainder_cap: u64::MAX,
    };
    assert_eq!(
        check_direct_floor(bounds, u64::MAX),
        HomStatus::BracketFailed
    );
    bounds.remainder_cap = 0;
    let charge = (311_547 * u128::from(u64::MAX)).div_ceil(6_000_000);
    let limit = u64::MAX - u64::try_from(charge).unwrap();
    assert_eq!(check_direct_floor(bounds, limit), HomStatus::Ok);
    assert_eq!(
        check_direct_floor(bounds, limit + 1),
        HomStatus::BracketFailed
    );
}

proptest::proptest! {
    #[test]
    fn both_floor_checks_match_their_rational_radius(
        viscosity_floor: u64, amplitude_cap: u64, remainder_cap: u64, target: u64,
    ) {
        use super::{CyclicTailBudget, check_direct_floor, check_perturbed_floor};
        use num_rational::BigRational;

        let integer = |n: u64| BigRational::from_integer(n.into());
        let bounds = CyclicTailBudget { viscosity_floor, amplitude_cap, remainder_cap };
        for (radius, result) in [
            (integer(9) / integer(25), check_perturbed_floor(bounds, target)),
            (integer(311_547) / integer(1_000_000), check_direct_floor(bounds, target)),
        ] {
            let floor = integer(viscosity_floor) - radius * integer(amplitude_cap) / integer(6)
                - integer(remainder_cap);
            let expected = if target == 0 || viscosity_floor == 0 {
                HomStatus::InvalidScale
            } else if integer(target) <= floor {
                HomStatus::Ok
            } else {
                HomStatus::BracketFailed
            };
            proptest::prop_assert_eq!(result, expected);
        }
    }
}

#[test]
fn a_long_jump_charges_both_legs_and_retained_uncertainty_is_never_discounted() {
    use super::{Cube20Residual, check_cube20_return};

    let mut residual = Cube20Residual {
        retained: 0,
        assembly: 0,
        outgoing: 10_000_000_000_000_000,
    };
    assert_eq!(check_cube20_return(residual, 0, 4_564_763), HomStatus::Ok);
    assert_eq!(
        check_cube20_return(residual, 0, 4_564_762),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_cube20_return(residual, 1, 4_564_763),
        HomStatus::BracketFailed
    );
    residual.outgoing = 0;
    residual.retained = 15;
    residual.assembly = 1;
    assert_eq!(check_cube20_return(residual, 0, 25), HomStatus::Ok);
    assert_eq!(
        check_cube20_return(residual, 0, 24),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_cube20_return(residual, 1, 25),
        HomStatus::BracketFailed
    );
}

#[test]
fn a_missing_unit_shift_is_visible_only_in_the_assembly_term() {
    use super::{Cube20Residual, check_cube20_return};

    // LongJump.retained_obstruction with c = 9/1000 gives η = 8/1000
    // and a retained residual of 6/1000. Use thousandths for the residuals.
    let residual = Cube20Residual {
        retained: 0,
        assembly: 6,
        outgoing: 0,
    };
    let eta = 80_000_000_000_000;
    assert_eq!(check_cube20_return(residual, eta, 10), HomStatus::Ok);
    assert_eq!(
        check_cube20_return(residual, eta, 9),
        HomStatus::BracketFailed
    );
}

#[test]
fn floor_loss_rejects_even_a_zero_residual() {
    use super::{Cube20Residual, check_cube20_return};

    let zero = Cube20Residual {
        retained: 0,
        assembly: 0,
        outgoing: 0,
    };
    let floor = 6_400_000_000_000_000;
    assert_eq!(check_cube20_return(zero, floor - 1, 0), HomStatus::Ok);
    for eta in [floor, u64::MAX] {
        assert_eq!(
            check_cube20_return(zero, eta, u64::MAX),
            HomStatus::BracketFailed
        );
    }
    let large = Cube20Residual {
        retained: u64::MAX,
        assembly: u64::MAX,
        outgoing: u64::MAX,
    };
    assert_eq!(
        check_cube20_return(large, floor - 1, u64::MAX),
        HomStatus::BracketFailed
    );
}

proptest::proptest! {
    #[test]
    fn cube_twenty_matches_the_rational_perturbation_budget(
        retained: u64, assembly: u64, outgoing: u64, tolerance: u64,
        eta in 0..=6_400_000_000_000_000u64,
    ) {
        use super::{Cube20Residual, check_cube20_return};
        use num_rational::BigRational;

        let integer = |n: u64| BigRational::from_integer(n.into());
        let grid = integer(10_000_000_000_000_000);
        let b = integer(16) / integer(25);
        let perturbation = integer(eta) / &grid;
        let reference = integer(2_921_448) / grid;
        let cap = integer(retained) + integer(assembly)
            + (reference + &perturbation / &b) * integer(outgoing);
        let passes = perturbation < b && cap <= (b - perturbation) * integer(tolerance);
        let residual = Cube20Residual { retained, assembly, outgoing };
        proptest::prop_assert_eq!(check_cube20_return(residual, eta, tolerance) == HomStatus::Ok, passes);
    }
}

#[test]
fn measured_cube_spends_the_total_once() {
    use super::{VelocityBudget, check_velocity_loss};
    use HomStatus::{BracketFailed, InvalidScale, Ok};

    for (total_cap, low_cap, loss) in [
        (1_000_000, 1000, 169_747_430_800_000),
        (1_000_000, 0, 163_002_200_000_000),
        (10_000, 0, 16_322_000_000),
        (1_000_000, u32::MAX, 7_071_070_000_000_000),
        // A purely quadratic test would accept 163 at the smallest remote cap.
        (1, 0, 2363),
    ] {
        let bounds = VelocityBudget { total_cap, low_cap };
        assert_eq!(check_velocity_loss(bounds, loss), Ok);
        assert_eq!(check_velocity_loss(bounds, loss - 1), BracketFailed);
    }
    let mut bounds = VelocityBudget {
        total_cap: 0,
        low_cap: u32::MAX,
    };
    assert_eq!(check_velocity_loss(bounds, 0), Ok);
    bounds.total_cap = 1_000_001;
    assert_eq!(check_velocity_loss(bounds, u64::MAX), InvalidScale);
}

#[test]
fn tested_operator_charges_the_conversion_and_both_diagonals() {
    use super::check_strong_probe;
    use HomStatus::{BracketFailed, InvalidScale, Ok};

    for (amplitude, last) in [
        (17_250, 1512),
        (18_000, 1648),
        (19_250, 1774),
        (19_300, 1777),
        (20_000, 1803),
    ] {
        assert_eq!(check_strong_probe(amplitude, last), Ok);
        assert_eq!(check_strong_probe(amplitude, last + 1), BracketFailed);
    }
    assert_eq!(check_strong_probe(20_000, 3150), BracketFailed);
    // Two negative shifted diagonals can have a positive determinant.
    assert_eq!(check_strong_probe(0, u16::MAX), BracketFailed);
    assert_eq!(check_strong_probe(20_001, 1), InvalidScale);
    assert_eq!(check_strong_probe(20_000, 0), InvalidScale);
}

proptest::proptest! {
    #[test]
    fn velocity_loss_dominates_every_admissible_split(
        total in 0..=1_000_000u32, low in 0..=1_000_000u32,
        spent in 0..=1_000_000u32, remote in 0..=1_000_000u32,
    ) {
        use super::{VelocityBudget, check_velocity_loss};

        let l = u64::from(spent.min(total).min(low));
        let r = u64::from(remote).min(u64::from(total) - l);
        let cost = 7_071_070_000 * l + 2200 * r + 163 * r * r;
        let bounds = VelocityBudget { total_cap: total, low_cap: low };
        if cost > 0 {
            proptest::prop_assert_eq!(check_velocity_loss(bounds, cost - 1), HomStatus::BracketFailed);
        }
        let full = l == u64::from(low.min(total)) && l + r == u64::from(total);
        proptest::prop_assert_eq!(check_velocity_loss(bounds, cost) == HomStatus::Ok, full);
    }

    #[test]
    fn strong_probe_matches_unscaled_rational_form(k in 0..=20_000u16, s in 1..=4000u16) {
        use num_rational::BigRational;

        let ratio = |a: u32, b: u32| BigRational::new(a.into(), b.into());
        let t = ratio(k.into(), 20_000);
        let shift = ratio(7, 4) * ratio(s.into(), 10_000);
        let retained = &t * ratio(9999, 10_000) - (ratio(1, 1) - &t) * ratio(7, 4) - &shift;
        let exterior = ratio(1, 1) - &t * ratio(32, 75) - shift;
        let cross = t * ratio(21, 50);
        let passes = retained >= ratio(0, 1) && exterior >= ratio(0, 1)
            && retained * exterior >= &cross * &cross;
        proptest::prop_assert_eq!(super::check_strong_probe(k, s) == HomStatus::Ok, passes);
    }
}

#[test]
fn strong_budget_charges_the_remainder_on_both_sides_of_twenty() {
    use super::{CyclicTailBudget, check_strong_budget};
    use HomStatus::{BracketFailed, InvalidScale, Ok};

    for (viscosity_floor, amplitude_cap, remainder_cap, last) in [
        (1_000_000, 0, 0, 245_199),
        (1_000_000, 20_000_000, 199, 245_000),
        (20_000_000, 520_000_000, 174, 375_000),
    ] {
        let b = CyclicTailBudget {
            viscosity_floor,
            amplitude_cap,
            remainder_cap,
        };
        assert_eq!(check_strong_budget(b, last), Ok);
        assert_eq!(check_strong_budget(b, last + 1), BracketFailed);
        assert_eq!(check_strong_budget(b, 0), InvalidScale);
    }
    let mut b = CyclicTailBudget {
        viscosity_floor: 0,
        amplitude_cap: u64::MAX,
        remainder_cap: u64::MAX,
    };
    assert_eq!(check_strong_budget(b, 1), InvalidScale);
    b.viscosity_floor = u64::MAX;
    assert_eq!(check_strong_budget(b, u64::MAX), BracketFailed);
    b.remainder_cap = 0;
    assert_eq!(check_strong_budget(b, 1), Ok);
}

proptest::proptest! {
    #[test]
    fn strong_budget_matches_the_clamped_amplitude(
        viscosity_floor: u64, amplitude_cap: u64, remainder_cap: u64, target: u64,
    ) {
        use super::{CyclicTailBudget, check_strong_budget};
        use HomStatus::{BracketFailed, InvalidScale, Ok};

        let b = CyclicTailBudget { viscosity_floor, amplitude_cap, remainder_cap };
        let nu = i128::from(viscosity_floor);
        let amplitude = i128::from(amplitude_cap).max(20 * nu);
        let margin = 20_000_000 * nu - 754_801 * amplitude;
        let required = 20_000_000 * (i128::from(target) + i128::from(remainder_cap));
        let expected = if target == 0 || nu == 0 {
            InvalidScale
        } else if required <= margin {
            Ok
        } else {
            BracketFailed
        };
        proptest::prop_assert_eq!(check_strong_budget(b, target), expected);
    }
}

#[test]
fn metric_exclusion_requires_strict_separation() {
    use super::{MetricObstruction, check_metric_exclusion};
    let bounds = MetricObstruction {
        deficit_floor: 1,
        response_cap: 4,
    };
    assert_eq!(
        check_metric_exclusion(bounds, 0, 0),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_metric_exclusion(bounds, 1, 1),
        HomStatus::InvalidScale
    );
    assert_eq!(check_metric_exclusion(bounds, 0, 1), HomStatus::Ok);
    assert_eq!(
        check_metric_exclusion(bounds, 1, 4),
        HomStatus::BracketFailed
    );
    assert_eq!(check_metric_exclusion(bounds, 1, 5), HomStatus::Ok);
    let wide = MetricObstruction {
        deficit_floor: u64::MAX - 1,
        response_cap: u64::MAX,
    };
    assert_eq!(
        check_metric_exclusion(wide, u64::MAX - 1, u64::MAX),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_metric_exclusion(wide, u64::MAX - 2, u64::MAX - 1),
        HomStatus::Ok
    );
}

proptest::proptest! {
    #[test]
    fn metric_exclusion_matches_rational_order(
        deficit_floor: u64, response_cap: u64, n: u64, d: u64,
    ) {
        use super::{MetricObstruction, check_metric_exclusion};
        use num_rational::BigRational;
        let bounds = MetricObstruction { deficit_floor, response_cap };
        let expected = if n >= d {
            HomStatus::InvalidScale
        } else if BigRational::new(n.into(), d.into()) * BigRational::from_integer(response_cap.into())
            < BigRational::from_integer(deficit_floor.into())
        {
            HomStatus::Ok
        } else {
            HomStatus::BracketFailed
        };
        proptest::prop_assert_eq!(check_metric_exclusion(bounds, n, d), expected);
    }
}

#[test]
fn peak_cell_charges_for_growth_between_nodes() {
    use super::check_peak_cell;
    let central = 1_016_200_000_u64.pow(2);
    let cap = |limit: u64| check_peak_cell(200, central, limit.pow(2));
    assert_eq!(cap(1_016_375_932), HomStatus::Ok);
    assert_eq!(cap(1_016_375_931), HomStatus::BracketFailed);
    assert_eq!(cap(1_016_300_000), HomStatus::BracketFailed);
    // The exact algebraic upper bound is a tie, even on a common integer grid.
    let endpoint = 5_081_u64.pow(2) * 299_896_151;
    let ceiling = 309_798_732 * 5_000_u64.pow(2);
    assert_eq!(
        check_peak_cell(200, endpoint, ceiling),
        HomStatus::BracketFailed
    );
    assert_eq!(check_peak_cell(200, endpoint, ceiling + 1), HomStatus::Ok);

    let witness = 10_159_728_u64.pow(2);
    assert_eq!(
        check_peak_cell(200, 10_157_000_u64.pow(2), witness),
        HomStatus::Ok
    );
    assert_eq!(
        check_peak_cell(200, 10_162_000_u64.pow(2), witness),
        HomStatus::BracketFailed
    );
}

#[test]
fn refined_peak_needs_both_a_tighter_node_and_a_finer_mesh() {
    use super::check_peak_cell;
    let tight = 1_016_060_000_u64.pow(2);
    let old = 1_016_200_000_u64.pow(2);
    let target = 1_016_070_992_u64.pow(2);
    assert_eq!(check_peak_cell(800, tight, target), HomStatus::Ok);
    assert_eq!(check_peak_cell(800, old, target), HomStatus::BracketFailed);
    assert_eq!(
        check_peak_cell(200, tight, target),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_peak_cell(800, tight, 1_016_070_991_u64.pow(2)),
        HomStatus::BracketFailed
    );
}

#[test]
fn peak_cell_scale_and_word_boundaries() {
    use super::check_peak_cell;
    for n in 0..4 {
        assert_eq!(check_peak_cell(n, 0, u64::MAX), HomStatus::InvalidScale);
    }
    assert_eq!(check_peak_cell(4, 0, 1), HomStatus::Ok);
    assert_eq!(check_peak_cell(4, 0, 0), HomStatus::BracketFailed);
    assert_eq!(
        check_peak_cell(u16::MAX, u64::MAX, u64::MAX),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_peak_cell(u16::MAX, u64::MAX / 2, u64::MAX),
        HomStatus::Ok
    );
}

proptest::proptest! {
    #[test]
    fn peak_cell_matches_rational_interpolation(n: u16, endpoint: u64, ceiling: u64) {
        use num_rational::BigRational;
        let curvature = BigRational::new(207_698.into(), 1_875.into());
        let expected = if n == 0 {
            HomStatus::InvalidScale
        } else {
            let width = BigRational::new(1.into(), n.into());
            let denominator = BigRational::from_integer(1.into())
                - curvature * width.pow(2) / BigRational::from_integer(8.into());
            if denominator <= BigRational::from_integer(0.into()) {
                HomStatus::InvalidScale
            } else if BigRational::from_integer(endpoint.into()) / denominator
                < BigRational::from_integer(ceiling.into())
            {
                HomStatus::Ok
            } else {
                HomStatus::BracketFailed
            }
        };
        proptest::prop_assert_eq!(super::check_peak_cell(n, endpoint, ceiling), expected);
    }
}

#[test]
fn curvature_budget_charges_motion_and_rejects_equality() {
    use super::{PeakCurvature, check_peak_curvature};
    // Shared unit 10⁻⁵. Lower the gap to test the residual charge independently.
    let mut cell = PeakCurvature {
        gap_floor: 6_200,
        fixed_drop: 174_000,
        energy_cap: 36_100,
        residual_cap: 34,
        target_charge: 101_200,
    };
    assert_eq!(check_peak_curvature(cell), HomStatus::Ok);
    cell.gap_floor = 3;
    assert_eq!(check_peak_curvature(cell), HomStatus::BracketFailed);
    cell.gap_floor = 0;
    assert_eq!(check_peak_curvature(cell), HomStatus::InvalidScale);
    cell.gap_floor = 12;
    cell.residual_cap = 60;
    assert_eq!(check_peak_curvature(cell), HomStatus::BracketFailed);
    cell.fixed_drop += 1;
    assert_eq!(check_peak_curvature(cell), HomStatus::Ok);
    cell.energy_cap += 1;
    assert_eq!(check_peak_curvature(cell), HomStatus::BracketFailed);
}

#[test]
fn curvature_budget_handles_full_width_products() {
    use super::{PeakCurvature, check_peak_curvature};
    let mut cell = PeakCurvature {
        gap_floor: u64::MAX,
        fixed_drop: u64::MAX,
        energy_cap: 0,
        residual_cap: u64::MAX - 1,
        target_charge: 0,
    };
    // The square fits below the budget, while twice the square exceeds u128.
    assert_eq!(check_peak_curvature(cell), HomStatus::BracketFailed);
    cell.residual_cap = u64::MAX / 2;
    assert_eq!(check_peak_curvature(cell), HomStatus::Ok);
    cell.energy_cap = u64::MAX;
    cell.target_charge = u64::MAX;
    assert_eq!(check_peak_curvature(cell), HomStatus::BracketFailed);
    cell.energy_cap = 0;
    cell.residual_cap = 0;
    assert_eq!(check_peak_curvature(cell), HomStatus::BracketFailed);
    cell.target_charge -= 1;
    assert_eq!(check_peak_curvature(cell), HomStatus::Ok);
}

proptest::proptest! {
    #[test]
    fn curvature_matches_unbounded_integer_budget(
        gap_floor: u64, fixed_drop: u64, energy_cap: u64, residual_cap: u64, target_charge: u64,
    ) {
        use super::{PeakCurvature, check_peak_curvature};
        let cell = PeakCurvature { gap_floor, fixed_drop, energy_cap, residual_cap, target_charge };
        let gap = BigUint::from(gap_floor);
        let cost = (BigUint::from(target_charge) + BigUint::from(energy_cap) * 2u8) * &gap
            + BigUint::from(residual_cap).pow(2) * 2u8;
        let expected = if gap_floor == 0 {
            HomStatus::InvalidScale
        } else if cost < gap * fixed_drop {
            HomStatus::Ok
        } else {
            HomStatus::BracketFailed
        };
        proptest::prop_assert_eq!(check_peak_curvature(cell), expected);
    }
}
