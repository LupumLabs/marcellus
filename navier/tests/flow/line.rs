use super::*;

use navier::flow::{Case, LayoutMismatch, LineProbe, LineProbeError, ProbeError, Wall};
use proptest::prelude::*;

fn cavity() -> Flow<2> {
    Case::LidDrivenCavity { reynolds: 100.0 }
        .build([7, 9])
        .unwrap()
}

#[test]
fn line_probe_follows_the_lid_and_samples_the_live_interior() {
    let mut flow = cavity();
    let line = flow.probe_line([0.5, 0.0], [0.5, 1.0], 17).unwrap();
    assert_eq!(line.positions().len(), 17);
    let first = line.sample_flow(&flow).unwrap().collect::<Vec<_>>();
    assert_eq!(first[0].1.velocity, [0.0; 2]);
    assert_eq!(first[8].1.velocity, [0.0; 2]);
    assert_eq!(first[16].1.velocity, [1.0, 0.0]);
    flow.advance_to(0.5, TimeStep::Cfl(0.8)).unwrap();
    let pressure = flow.pressure().unwrap();
    let samples = line.sample_flow(&flow).unwrap();
    let cells = line.cells(&pressure).unwrap();
    assert_eq!((samples.len(), cells.len()), (17, 17));
    for ((point, sample), (at, value)) in samples.zip(cells) {
        assert_eq!(at, point);
        let probe = flow.probe(point).unwrap();
        assert_eq!(sample, probe.sample_flow(&flow).unwrap());
        assert_eq!(value, probe.cells(&pressure).unwrap());
        assert_eq!(sample.time, 0.5);
    }
    assert_ne!(
        line.sample_flow(&flow).unwrap().nth(8).unwrap().1.velocity,
        [0.0; 2]
    );
}

#[test]
fn reversing_a_three_dimensional_line_reverses_the_readings() {
    let domain = Domain::channel([1.0, 2.0, 0.9]).unwrap();
    let flow = Flow::at_rest(domain, [49, 5, 7], viscosity(0.1))
        .unwrap()
        .with_scalar(0.1, |_, _| Side::Held(7.0), |[x, y, z]| x + y + z)
        .unwrap();
    let (start, end) = ([0.0; 3], [1.0, 2.0, 0.9]);
    let forward = LineProbe::for_flow(&flow, start, end, 24).unwrap();
    let reverse = flow.probe_line(end, start, 24).unwrap();
    assert_eq!(forward.positions().next(), Some(start));
    assert_eq!(forward.positions().next_back(), Some(end));
    let a = forward.sample_flow(&flow).unwrap();
    let b = reverse.sample_flow(&flow).unwrap().rev();
    for ((p, s), (q, r)) in a.zip(b) {
        assert_eq!(p.map(f64::to_bits), q.map(f64::to_bits));
        assert_eq!(s, r);
        assert_eq!(s, flow.probe(p).unwrap().sample_flow(&flow).unwrap());
        assert!(s.scalar.unwrap() < 4.0);
    }
}

#[test]
fn line_probe_refuses_a_different_domain_even_if_spacing_matches() {
    let make = |width| {
        Flow::at_rest(
            Domain::cavity([width, 1.0], speed(1.0)).unwrap(),
            [3, 4],
            Viscosity::ZERO,
        )
        .unwrap()
    };
    let mut flow = make(1.0);
    let narrow = make(1.0_f64.next_down());
    assert_eq!(flow.layout(), narrow.layout());
    let line = flow.probe_line([0.0, 0.5], [1.0, 0.5], 13).unwrap();
    assert!(matches!(line.sample_flow(&narrow), Err(LayoutMismatch)));
    flow.set_wall_velocity(1, Wall::Upper, [2.0, 0.0]).unwrap();
    assert!(matches!(line.sample_flow(&flow), Err(LayoutMismatch)));
    assert!(matches!(
        line.cells(&flow.pressure().unwrap()),
        Err(LayoutMismatch)
    ));
}

#[test]
fn line_probe_refuses_bad_endpoints_counts_and_indistinguishable_positions() {
    let flow = cavity();
    for n in [0, 1, LineProbe::<2>::MAX_POINTS + 1, usize::MAX] {
        assert!(matches!(
            flow.probe_line([0.0; 2], [1.0; 2], n),
            Err(LineProbeError::Count(_))
        ));
    }
    for bad in [-1.0, f64::INFINITY, f64::NAN, 1.0_f64.next_up()] {
        for (a, b) in [([0.0, bad], [1.0; 2]), ([0.0; 2], [1.0, bad])] {
            assert!(matches!(
                flow.probe_line(a, b, 3),
                Err(LineProbeError::Position(ProbeError::OutOfDomain {
                    axis: 1,
                    ..
                }))
            ));
        }
    }
    let tiny = f64::from_bits(1);
    for step in [0.0, tiny] {
        assert!(matches!(
            flow.probe_line([0.0; 2], [step, 0.0], 3),
            Err(LineProbeError::Coincident {
                first: 0,
                second: 1
            })
        ));
    }
    assert_eq!(
        flow.probe_line([0.0; 2], [tiny, 0.0], 2)
            .unwrap()
            .positions()
            .len(),
        2
    );
    let midpoint = flow
        .probe_line([0.0; 2], [3.0 * tiny, 0.0], 3)
        .unwrap()
        .positions()
        .nth(1);
    assert_eq!(midpoint, Some([2.0 * tiny, 0.0]));
}

#[test]
fn interior_collapse_reports_both_indices_in_traversal_order() {
    let flow = cavity();
    let first = [0.0, 0.0];
    let last = [f64::from_bits(3), 0.0];
    // Three ulps in four intervals round to [0,1,2,2,3].
    for (start, end, want) in [(first, last, (2, 3)), (last, first, (1, 2))] {
        let Err(LineProbeError::Coincident { first, second }) = flow.probe_line(start, end, 5)
        else {
            panic!("interior collapse was accepted or misclassified");
        };
        assert_eq!((first, second), want)
    }
}

proptest! {
    #[test]
    fn line_probe_rounds_each_coordinate_once(
        first in 0..=1.0_f64.to_bits(),
        last in 0..=1.0_f64.to_bits(),
        count in 2usize..14,
    ) {
        let (a, b) = (f64::from_bits(first), f64::from_bits(last));
        let line = cavity().probe_line([a, 0.0], [b, 1.0], count).unwrap();
        let n = count - 1;
        for (i, [x, _]) in line.positions().enumerate() {
            let weighted = rational(a) * rational((n - i) as f64) + rational(b) * rational(i as f64);
            prop_assert!(rounds_to(weighted / rational(n as f64), x));
        }
    }
}
