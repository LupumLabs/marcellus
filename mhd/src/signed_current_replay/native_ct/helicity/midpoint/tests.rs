use std::{
    array,
    num::{NonZeroU8, NonZeroU16},
};

use super::super::GuideHistory;
use super::{Checkpoint, Duration, Endpoint, Error, Grid, Input, MidpointReceipt, verify_midpoint};

const AXIAL_GUIDE: [i16; 3] = [0, 0, 1];
const AXIAL_COEFFICIENT: [i16; 6] = [1, 1, 2, 2, 1, 1];
const ORIGIN_HISTORY: i128 = 37;

struct Step<const N: usize> {
    before_flux: [[i16; 3]; N],
    after_flux: [[i16; 3]; N],
    before_potential: [[i16; 3]; N],
    after_potential: [[i16; 3]; N],
    before_history: i128,
    after_history: i128,
    emf: [[i128; 3]; N],
}

impl<const N: usize> Step<N> {
    fn receipt(&self) -> MidpointReceipt<'_> {
        MidpointReceipt {
            before: Checkpoint {
                flux: &self.before_flux,
                potential: &self.before_potential,
                history: GuideHistory::from_sixteenths(self.before_history),
            },
            after: Checkpoint {
                flux: &self.after_flux,
                potential: &self.after_potential,
                history: GuideHistory::from_sixteenths(self.after_history),
            },
            emf_numerators: &self.emf,
        }
    }
}

fn grid(extents: [usize; 3], lengths: [u8; 3]) -> Grid {
    Grid::new(extents, lengths.map(|h| NonZeroU8::new(h).unwrap()), 4096).unwrap()
}

fn strip() -> Grid {
    grid([1, 1, 6], [1; 3])
}

fn duration(numerator: u16, denominator: u16) -> Duration {
    Duration::new(
        NonZeroU16::new(numerator).unwrap(),
        NonZeroU16::new(denominator).unwrap(),
    )
}

fn axial_step(
    x: [i16; 6],
    ay: [i16; 6],
    ex_quarters: [i16; 6],
    ez_eighths: [i16; 6],
    exchange_eighths: i128,
) -> Step<6> {
    // On this strip, the cell current is J_y = (x_+ - x_-)/2, and
    // (G P B)_x = (x_- + 2 x + x_+)/4. The Hall product has components
    // k J_y and -k J_y (G P B)_x. Only E_x has a transverse z scatter.
    // For τ = 8, the endpoint A_x values are ±4 E_x. E_z has zero curl.
    let step_curl = |site: usize| ex_quarters[(site + 1) % 6] - ex_quarters[site];
    Step {
        before_flux: array::from_fn(|site| [x[site], step_curl(site), 1]),
        after_flux: array::from_fn(|site| [x[site], -step_curl(site), 1]),
        before_potential: array::from_fn(|site| [ex_quarters[site], ay[site], 0]),
        after_potential: array::from_fn(|site| [-ex_quarters[site], ay[site], 0]),
        before_history: ORIGIN_HISTORY,
        after_history: ORIGIN_HISTORY - exchange_eighths,
        emf: array::from_fn(|site| {
            [
                512 * i128::from(ex_quarters[site]),
                0,
                256 * i128::from(ez_eighths[site]),
            ]
        }),
    }
}

fn left_step() -> Step<6> {
    axial_step(
        [1, -1, 0, 0, 0, 0],
        [0, -1, 0, 0, 0, 0],
        [0, -2, 1, 2, 0, 1],
        [1, -1, 2, 0, 0, -1],
        16,
    )
}

#[test]
fn axial_wave_placements_produce_opposite_signed_guide_exchange() {
    let right = axial_step(
        [0, 0, 0, 0, 1, -1],
        [0, 0, 0, 0, 0, -1],
        [0, 1, 0, 2, 1, -2],
        [1, 0, 0, -2, 1, -1],
        -16,
    );
    for (step, exchange) in [(left_step(), 16), (right, -16)] {
        let ledger = verify_midpoint(
            strip(),
            AXIAL_GUIDE,
            &AXIAL_COEFFICIENT,
            duration(16, 2),
            step.receipt(),
        )
        .unwrap();
        assert_eq!(ledger.guide_exchange_eighths, exchange);
        assert_eq!(ledger.before.helicity_eighths, -exchange / 2);
        assert_eq!(ledger.after.helicity_eighths, exchange / 2);
        assert_eq!(ledger.before.periods, [0, 0, 1]);
        assert_eq!(ledger.before.periods, ledger.after.periods);
        assert_eq!(
            ledger.before.anchored_eighths,
            ORIGIN_HISTORY - exchange / 2
        );
        assert_eq!(
            ledger.before.anchored_eighths,
            ledger.after.anchored_eighths
        );
    }
}

#[test]
fn reversing_the_authoritative_coefficient_reverses_the_step() {
    let step = left_step();
    let forward = step.receipt();
    let emf = step.emf.map(|row| row.map(|component| -component));
    let coefficient = AXIAL_COEFFICIENT.map(|k| -k);
    let reverse = MidpointReceipt {
        before: forward.after,
        after: forward.before,
        emf_numerators: &emf,
    };
    let ledger =
        verify_midpoint(strip(), AXIAL_GUIDE, &coefficient, duration(8, 1), reverse).unwrap();
    assert_eq!(ledger.guide_exchange_eighths, -16);
    assert_eq!(ledger.before.helicity_eighths, 8);
    assert_eq!(ledger.after.helicity_eighths, -8);
    assert_eq!(ledger.before.anchored_eighths, 29);
    assert_eq!(ledger.after.anchored_eighths, 29);
    assert_eq!(
        verify_midpoint(strip(), AXIAL_GUIDE, &coefficient, duration(8, 1), forward,),
        Err(Error::EmfMismatch { site: 0 }),
    );
}

#[test]
fn constant_coefficient_gives_no_guide_exchange_for_the_axial_wave() {
    let step = axial_step(
        [1, -1, 0, 0, 0, 0],
        [0, -1, 0, 0, 0, 0],
        [0, -2, 0, 1, 0, 1],
        [1, -1, 1, 0, 0, -1],
        0,
    );
    let ledger = verify_midpoint(
        strip(),
        AXIAL_GUIDE,
        &[1; 6],
        duration(8, 1),
        step.receipt(),
    )
    .unwrap();
    assert_eq!(ledger.guide_exchange_eighths, 0);
    assert_eq!(ledger.before, ledger.after);
    assert_ne!(step.before_flux, step.after_flux);
}

#[test]
fn curl_free_and_unbounded_stored_emf_edits_fail_assembly() {
    let step = left_step();
    for direction in [0, 2] {
        // Both edits have zero curl. The x edit also has zero guide work.
        let mut shifted = step.emf;
        for row in &mut shifted {
            row[direction] += 2048;
        }
        let receipt = MidpointReceipt {
            emf_numerators: &shifted,
            ..step.receipt()
        };
        assert_eq!(
            verify_midpoint(
                strip(),
                AXIAL_GUIDE,
                &AXIAL_COEFFICIENT,
                duration(8, 1),
                receipt
            ),
            Err(Error::EmfMismatch { site: 0 }),
        );
    }
    let mut extreme = step.emf;
    extreme[5][0] = i128::MIN;
    let receipt = MidpointReceipt {
        emf_numerators: &extreme,
        ..step.receipt()
    };
    assert_eq!(
        verify_midpoint(
            strip(),
            AXIAL_GUIDE,
            &AXIAL_COEFFICIENT,
            duration(8, 1),
            receipt
        ),
        Err(Error::EmfMismatch { site: 5 }),
    );
}

#[test]
fn dense_step_fields_require_one_row_per_site() {
    let step = left_step();
    let short = MidpointReceipt {
        emf_numerators: &step.emf[..5],
        ..step.receipt()
    };
    for (coefficient, receipt, input) in [
        (&AXIAL_COEFFICIENT[..5], step.receipt(), Input::Coefficient),
        (&AXIAL_COEFFICIENT[..], short, Input::Emf),
    ] {
        assert_eq!(
            verify_midpoint(strip(), AXIAL_GUIDE, coefficient, duration(8, 1), receipt),
            Err(Error::CountMismatch {
                input,
                expected: 6,
                actual: 5,
            }),
        );
    }
}

#[test]
fn both_endpoints_must_realize_the_same_signed_guide() {
    for endpoint in [Endpoint::Before, Endpoint::After] {
        let mut step = left_step();
        let flux = match endpoint {
            Endpoint::Before => &mut step.before_flux,
            Endpoint::After => &mut step.after_flux,
        };
        for row in flux {
            row[2] = -1;
        }
        assert_eq!(
            verify_midpoint(
                strip(),
                AXIAL_GUIDE,
                &AXIAL_COEFFICIENT,
                duration(8, 1),
                step.receipt(),
            ),
            Err(Error::InvalidPrimitive { endpoint, site: 0 }),
        );
    }
}

#[test]
fn exact_endpoints_with_the_right_midpoint_can_fail_faraday() {
    let mut step = left_step();
    // The opposite changes preserve the midpoint and each B = h + curl A.
    step.before_potential[0][0] += 1;
    step.after_potential[0][0] -= 1;
    step.before_flux[0][1] -= 1;
    step.before_flux[5][1] += 1;
    step.after_flux[0][1] += 1;
    step.after_flux[5][1] -= 1;
    assert_eq!(
        verify_midpoint(
            strip(),
            AXIAL_GUIDE,
            &AXIAL_COEFFICIENT,
            duration(8, 1),
            step.receipt(),
        ),
        Err(Error::FaradayMismatch { site: 0 }),
    );
}

#[test]
fn a_history_change_must_match_the_actual_guide_wedge() {
    let mut step = left_step();
    // Changing closed parts of either primitive leaves the endpoint pairing fixed.
    for (row, shift) in [
        (&mut step.before_potential, [5, -4, 3]),
        (&mut step.after_potential, [-2, 7, -1]),
    ] {
        for a in row {
            *a = array::from_fn(|axis| a[axis] + shift[axis]);
        }
    }
    step.before_history += 11;
    step.after_history += 11;
    let ledger = verify_midpoint(
        strip(),
        AXIAL_GUIDE,
        &AXIAL_COEFFICIENT,
        duration(8, 1),
        step.receipt(),
    )
    .unwrap();
    assert_eq!(ledger.guide_exchange_eighths, 16);
    assert_eq!(ledger.before.anchored_eighths, 40);
    assert_eq!(ledger.after.anchored_eighths, 40);

    step.after_history += 1;
    assert_eq!(
        verify_midpoint(
            strip(),
            AXIAL_GUIDE,
            &AXIAL_COEFFICIENT,
            duration(8, 1),
            step.receipt(),
        ),
        Err(Error::HistoryMismatch),
    );
}

#[test]
fn anisotropic_plane_replays_all_emf_components_and_wrapped_corners() {
    let grid = grid([3, 3, 1], [1, 2, 3]);
    let guide = [1, -1, 2];
    let coefficient = [-2, 1, 3, 4, -1, -3, 1, 2, 3];
    let midpoint: [[i16; 3]; 9] = [
        [1, -1, 2],
        [0, 1, -1],
        [0, 0, 0],
        [0, 0, 0],
        [-1, 2, 0],
        [0, 0, 0],
        [1, 0, 1],
        [0, 0, 0],
        [0, -1, 0],
    ];
    // Exact τ E/2 from separate rational density averages and the Hall
    // cross product, with τ = 4608 and edge lengths 1, 2, and 3.
    let half_step_emf: [[i16; 3]; 9] = [
        [1396, 1875, 1044],
        [-117, 1047, -774],
        [-2325, 1530, 774],
        [4572, 5481, 18],
        [732, 3729, -414],
        [1020, 1434, 108],
        [4552, 944, -378],
        [-1167, -2432, -792],
        [3081, -352, -306],
    ];
    let endpoint = |sign| {
        let potential: [[i16; 3]; 9] = array::from_fn(|site| {
            array::from_fn(|axis| midpoint[site][axis] + sign * half_step_emf[site][axis])
        });
        let flux = array::from_fn(|site| {
            let x = 3 * (site / 3) + (site + 1) % 3;
            let y = (site + 3) % 9;
            let [ax, ay, az] = potential[site];
            [
                guide[0] + potential[y][2] - az,
                guide[1] + az - potential[x][2],
                guide[2] + potential[x][1] - ay - potential[y][0] + ax,
            ]
        });
        (potential, flux)
    };
    let (before_potential, before_flux) = endpoint(1_i16);
    let (after_potential, after_flux) = endpoint(-1_i16);
    assert_eq!(grid.emf_denominator(), 442_368);
    let step = Step {
        before_flux,
        after_flux,
        before_potential,
        after_potential,
        before_history: -91,
        after_history: 94_373,
        emf: half_step_emf.map(|row| row.map(|component| i128::from(component) * 192)),
    };
    let ledger =
        verify_midpoint(grid, guide, &coefficient, duration(4608, 1), step.receipt()).unwrap();
    assert_eq!(ledger.guide_exchange_eighths, -94_464);
    assert_eq!(ledger.before.helicity_eighths, 14_494_200);
    assert_eq!(ledger.after.helicity_eighths, 14_399_736);
    assert_eq!(ledger.before.anchored_eighths, 14_494_109);
    assert_eq!(ledger.before.periods, [3, -3, 18]);
    assert_eq!(
        ledger.after.anchored_eighths,
        ledger.before.anchored_eighths
    );
    assert_eq!(ledger.after.periods, ledger.before.periods);
}

#[test]
fn common_volume_reduces_the_full_width_guide_exchange() {
    let unit = left_step();
    let grid = grid([26, 26, 6], [u8::MAX; 3]);
    let layer_size = 26 * 26;
    let scale = 10_200;
    let layer = |site| site / layer_size;
    let scale_rows = |rows: [[i16; 3]; 6]| -> Vec<_> {
        (0..grid.site_count())
            .map(|site| rows[layer(site)].map(|value| value * scale))
            .collect()
    };
    let before_flux = scale_rows(unit.before_flux);
    let before_potential = scale_rows(unit.before_potential);
    let after_flux = scale_rows(unit.after_flux);
    let after_potential = scale_rows(unit.after_potential);
    let coefficient: Vec<_> = (0..grid.site_count())
        .map(|site| AXIAL_COEFFICIENT[layer(site)] * 16_320)
        .collect();
    // Shifting all three lengths to 255 scales the integrated EMF by
    // scale² · 16_320 / 255⁴. The denominator gains a factor of 255⁹.
    let emf_scale = 102_400 * 255_i128.pow(8);
    let emf: Vec<_> = (0..grid.site_count())
        .map(|site| unit.emf[layer(site)].map(|value| value * emf_scale))
        .collect();
    let exchange = 16 * i128::from(scale).pow(2) * layer_size as i128;
    assert!(exchange.checked_mul(grid.emf_denominator() * 320).is_none());
    let receipt = MidpointReceipt {
        before: Checkpoint {
            flux: &before_flux,
            potential: &before_potential,
            history: GuideHistory::from_sixteenths(0),
        },
        after: Checkpoint {
            flux: &after_flux,
            potential: &after_potential,
            history: GuideHistory::from_sixteenths(-exchange),
        },
        emf_numerators: &emf,
    };
    let ledger = verify_midpoint(
        grid,
        AXIAL_GUIDE.map(|value| value * scale),
        &coefficient,
        duration(65_025, 320),
        receipt,
    )
    .unwrap();
    assert_eq!(ledger.guide_exchange_eighths, exchange);
    assert_eq!(ledger.before.anchored_eighths, -exchange / 2);
    assert_eq!(ledger.after.anchored_eighths, -exchange / 2);
}
