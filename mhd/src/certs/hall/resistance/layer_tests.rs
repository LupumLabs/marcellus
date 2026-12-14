use super::*;
use proptest::prelude::*;

fn link(discrete: u32, reference: u32) -> Link {
    Link {
        discrete,
        reference,
    }
}

fn gap(peak: u128, total: i128) -> Discrepancy {
    Discrepancy { peak, total }
}

#[test]
fn locking_survives_refinement_despite_the_correct_global_mean() {
    for n in [4, 6, 512, 4096] {
        // Unit 2d/8. For k = 1,4 the exact two-cell integral is five units.
        let point = [link(8, 5), link(2, 5)].repeat(n / 2);
        let drift = 3 * (n / 2) as i128;
        assert_eq!(
            compare(&point),
            Ok(Chains::Even {
                even: gap(drift as u128, -drift),
                odd: gap(drift as u128, drift),
            })
        );
        assert_eq!(
            compare(&vec![link(5, 5); n]),
            Ok(Chains::Even {
                even: gap(0, 0),
                odd: gap(0, 0)
            })
        );
    }
}

#[test]
fn odd_cover_crosses_the_seam_before_accumulating_the_second_lap() {
    // Centers 1,3,0,2,4 give prefixes 2,4,3,1,0. Site order peaks at one.
    let line = [2, 5, 1, 5, 2].map(|r| link(r, 3));
    assert_eq!(compare(&line), Ok(Chains::Odd(gap(4, 0))));
}

#[test]
fn equal_totals_can_change_the_inverse_energy() {
    // In chain order [1,1,2] and [2,1,1] give energies 12 and 16
    // for integrated load [4,-4,0]. See Resistance.equal_total_energy_gap.
    let line = [link(1, 1), link(1, 2), link(2, 1)];
    assert_eq!(compare(&line), Ok(Chains::Odd(gap(1, 0))));
}

#[test]
fn complete_circuit_can_be_the_only_nonzero_prefix() {
    let mut line = [link(1, 1); 5];
    line[4] = link(1, u32::MAX);
    let d = i128::from(u32::MAX) - 1;
    assert_eq!(compare(&line), Ok(Chains::Odd(gap(d as u128, -d))));
    assert_eq!(
        compare(&[line[4]; 5]),
        Ok(Chains::Odd(gap(5 * d as u128, -5 * d)))
    );
}

#[test]
fn validation_covers_both_chains_and_both_media() {
    for n in 0..3 {
        assert_eq!(
            compare(&[link(0, 0); 2][..n]),
            Err(ResistanceError::ShortPeriod)
        );
    }
    for n in 3..=12 {
        for site in 0..n {
            for zero in [link(1, 0), link(0, 1)] {
                let mut line = vec![link(1, 1); n];
                line[site] = zero;
                assert_eq!(compare(&line), Err(ResistanceError::Zero(site)));
            }
        }
    }
}

// Materialize all prefixes from the unwrapped spatial coordinates.
fn oracle(line: &[Link], start: usize, count: usize) -> Discrepancy {
    let prefixes: Vec<_> = (0..=count)
        .map(|j| {
            (0..j)
                .map(|i| {
                    let a = line[(start + 2 * i + 1) % line.len()];
                    i128::from(a.discrete) - i128::from(a.reference)
                })
                .sum::<i128>()
        })
        .collect();
    gap(
        prefixes.iter().map(|x| x.unsigned_abs()).max().unwrap(),
        prefixes[count],
    )
}

proptest! {
    #[test]
    fn every_prefix_matches_unwrapped_coordinates(
        pairs in prop::collection::vec((1..=u32::MAX, 1..=u32::MAX), 3..80)
    ) {
        let line: Vec<_> = pairs.into_iter().map(|(r, s)| link(r, s)).collect();
        let n = line.len();
        let expected = if n.is_multiple_of(2) {
            Chains::Even {
                even: oracle(&line, 0, n / 2),
                odd: oracle(&line, 1, n / 2),
            }
        } else {
            Chains::Odd(oracle(&line, 0, n))
        };
        prop_assert_eq!(compare(&line), Ok(expected));
    }
}

#[test]
fn exact_certified_midpoints_can_hide_and_restore_the_low_mode() {
    use crate::certs::hall::layer::{Layer, Parameters, produce};

    // h g / (8 dx²) = 1/8. The two exact Cayley factors differ by i.
    const G: i32 = 1 << 20;
    const A: i32 = 2 * 5_i32.pow(4);
    let parameters = Parameters {
        numerator: 1,
        denominator: 8 * G as u32,
        guide: G,
        aspect: 1,
    };
    // A times exp(2πij/4), represented by (y,z).
    let mut state = [(A, 0), (0, A), (-A, 0), (0, -A)];
    let energy = |(y, z): (i32, i32)| y * y + z * z;
    for step in 1..=4 {
        let end: [_; 4] = std::array::from_fn(|j| {
            let (y, z) = state[j];
            let (c, s) = if j % 2 == 0 { (-4, 3) } else { (3, 4) };
            ((c * y - s * z) / 5, (s * y + c * z) / 5)
        });
        let line: [_; 4] = std::array::from_fn(|j| Layer {
            material: if j % 2 == 0 { 1 } else { 6 },
            initial_y: state[j].0,
            initial_z: state[j].1,
            trial_y: (state[j].0 + end[j].0) / 2,
            trial_z: (state[j].1 + end[j].1) / 2,
        });
        assert_eq!(produce(parameters, &line).unwrap().radius, 0);
        for (layer, (y, z)) in line.iter().zip(end) {
            assert_eq!(2 * layer.trial_y - layer.initial_y, y);
            assert_eq!(2 * layer.trial_z - layer.initial_z, z);
            assert_eq!(energy((y, z)), A * A);
        }
        // Four times the index-one Fourier coefficient.
        let [(a, b), (c, d), (e, f), (g, h)] = end;
        let resolved = energy((a + d - e - h, b - c - f + g));
        assert_eq!(resolved, [8, 0, 8, 16][step - 1] * A * A);
        state = end;
    }
}

#[test]
fn moment_limits_and_shape_errors_leave_no_partial_output() {
    let max = u32::MAX / 2;
    for invalid in [0, max + 1, u32::MAX] {
        assert_eq!(hat_moments(invalid, 1), None);
        assert_eq!(hat_moments(1, invalid), None);
    }
    let line = [hat_moments(max, max).unwrap(); 3];
    let mut out = [link(8, 9); 3];
    for n in 0..3 {
        assert_eq!(
            corrected_links(&line[..n], &mut out[..n]),
            Err(MomentError::ShortPeriod)
        );
        assert_eq!(
            corrected_links(&line, &mut out[..n]),
            Err(MomentError::LengthMismatch)
        );
        assert_eq!(out, [link(8, 9); 3]);
    }
    corrected_links(&line, &mut out).unwrap();
    assert_eq!(out, [link(2 * max, 2 * max); 3]);
}

// Integrate the hats on four equal subintervals, in units of link length / 32.
// Each physical cell supplies two halves, shared by both incident links.
fn split_cells(cells: &[[u32; 2]]) -> Vec<Link> {
    let n = cells.len();
    let moments: Vec<_> = (0..n)
        .map(|center| {
            let [a, b] = cells[(center + n - 1) % n];
            let [c, d] = cells[center];
            hat_moments(7 * a + 5 * b + 3 * c + d, a + 3 * b + 5 * c + 7 * d).unwrap()
        })
        .collect();
    let mut out = vec![link(0, 0); n];
    corrected_links(&moments, &mut out).unwrap();
    out
}

#[test]
fn identical_raw_links_on_both_chains_hide_a_stiffness_change() {
    let a = [3, 1];
    let b = [1, 3];
    let uniform = split_cells(&[[2, 2]; 6]);
    let layered = split_cells(&[a, a, b, b, a, b]);
    assert_eq!(uniform, [link(64, 64); 6]);
    assert_eq!(layered, [64, 56, 64, 68, 64, 68].map(|s| link(s, 64)));
    assert_eq!(
        compare(&layered),
        Ok(Chains::Even {
            even: gap(8, 0),
            odd: gap(0, 0),
        })
    );
}

#[test]
fn corrected_links_follow_the_six_cell_flux_example() {
    // In units of 1/96, the first chain has raw links 2/3 and
    // corrected links 1/2, 3/4, 3/4. Check the other chain independently.
    let line = split_cells(&[3, 1, 1, 3, 2, 2].map(|r| [r, r]));
    assert_eq!(
        [line[1], line[3], line[5]],
        [48, 72, 72].map(|s| link(s, 64))
    );
    assert_eq!(
        [line[2], line[4], line[0]],
        [link(60, 32), link(72, 80), link(60, 80)]
    );
}

proptest! {
    #[test]
    fn corrected_prefix_is_an_endpoint_difference(
        pairs in prop::collection::vec((1..=u32::MAX / 2, 1..=u32::MAX / 2), 3..100)
    ) {
        let n = pairs.len();
        let moments: Vec<_> = pairs.iter().map(|&(l, r)| hat_moments(l, r).unwrap()).collect();
        let mut line = vec![link(0, 0); n];
        corrected_links(&moments, &mut line).unwrap();
        let peak = |start: usize| {
            let first = pairs[(start + 1) % n].0;
            let count = if n.is_multiple_of(2) { n / 2 } else { n };
            let mut largest = 0;
            for i in 0..count {
                let center = (start + 2 * i + 1) % n;
                let (l, r) = pairs[center];
                let next_left = pairs[(center + 2) % n].0;
                assert_eq!(line[center], link(r + next_left, l + r));
                largest = largest.max(first.abs_diff(l));
            }
            gap(largest.into(), 0)
        };
        let expected = if n.is_multiple_of(2) {
            Chains::Even { even: peak(0), odd: peak(1) }
        } else {
            Chains::Odd(peak(0))
        };
        prop_assert_eq!(compare(&line), Ok(expected));
    }
}
