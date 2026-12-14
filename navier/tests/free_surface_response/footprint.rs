use super::*;
use navier::free_surface::phase::TurnCoordinate;
use std::f64::consts::{PI, SQRT_2};

const TURN: u128 = 1 << 64;
const K0: f64 = 0.75;
const DIRECTION: [f64; 2] = [1.0, -0.25];

fn operator() -> Operator {
    Operator::new(
        Parameters::new([1.0, 1.0, 0.125, 1.0, 0.25, K0]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap()
}

fn time(theta: f64) -> CellLocalTime {
    CellLocalTime::new(theta).unwrap()
}

fn rectangle(origin: [u128; 2], span: [u128; 2]) -> FootprintRectangle {
    FootprintRectangle::new(
        origin.map(|axis| TurnCoordinate::from_word((axis * (TURN / 32)) as u64)),
        span.map(|axis| axis * (TURN / 32)),
    )
    .unwrap()
}

fn commit<'o>(
    state: &mut State<'o>,
    probe: &mut ResponseProbe<'o>,
    method: Method,
    duration: f64,
    loads: [Loads; 2],
) -> ProbedCell<'o> {
    let traction = state
        .operator()
        .traction_cell(state.time(), duration, loads[0], loads[1])
        .unwrap();
    let prepared = state
        .prepare(&traction, method, Limits::default(), &mut budget())
        .unwrap();
    probe.commit(prepared, &mut budget()).unwrap()
}

fn surface_probe<'o>(state: &State<'o>) -> ResponseProbe<'o> {
    ResponseProbe::bind(
        state,
        [TurnCoordinate::from_word(0); 2],
        DetailDepth::new(1.0).unwrap(),
    )
}

fn history<'o, const N: usize>(
    op: &'o Operator,
    origin: f64,
    amplitudes: [Phase; MODES],
    plan: [(Method, f64); N],
) -> [ProbedCell<'o>; N] {
    let mut state = op
        .state(
            amplitudes.map(|height| ModeCoefficients {
                height,
                ..ModeCoefficients::ZERO
            }),
            origin,
        )
        .unwrap();
    let mut probe = surface_probe(&state);
    let load = |join: u64| {
        amplitudes.map(|phase| Traction {
            normal: phase.map(|amplitude| amplitude * (join as f64 - 0.5)),
            ..Traction::ZERO
        })
    };
    plan.map(|(method, duration)| {
        let i = state.steps();
        commit(
            &mut state,
            &mut probe,
            method,
            duration,
            [load(i), load(i + 1)],
        )
    })
}

fn observe<'a, 'o>(
    exposure: FootprintExposure<'a, 'o>,
    rectangle: FootprintRectangle,
) -> FootprintObservation<'a, 'o> {
    let mut work = Budget::new(exposure.work_bound());
    let reading = exposure.observe(rectangle, &mut work).unwrap();
    assert_eq!(work.remaining(), 0);
    reading
}

fn project(reading: &FootprintObservation<'_, '_>, direction: [f64; 2]) -> Interval {
    Interval::observed(
        reading
            .directional_variance(direction, &mut Budget::new(FOOTPRINT_DIRECTION_WORK))
            .unwrap(),
    )
}

fn lagrange_heights(receipt: &Receipt<'_>, theta: f64) -> [Phase; MODES] {
    let nodes: &[f64] = match receipt.method() {
        Method::BackwardEuler => &[0.0, 1.0],
        Method::RadauIIA => &[0.0, 1.0 / 3.0, 1.0],
    };
    let mut heights = [[0.0; 2]; MODES];
    let snapshots = [receipt.source()].into_iter().chain(receipt.stages());
    for (i, (snapshot, &node)) in snapshots.zip(nodes).enumerate() {
        let basis: f64 = nodes
            .iter()
            .enumerate()
            .filter(|&(j, _)| i != j)
            .map(|(_, &other)| (theta - other) / (node - other))
            .product();
        for (out, stored) in heights.iter_mut().zip(snapshot) {
            for (height, coefficient) in out.iter_mut().zip(stored.height) {
                *height += basis * coefficient;
            }
        }
    }
    heights
}

type TimeSample = ([Phase; MODES], f64);

// Three-point Gauss integration is exact for the time polynomials and their
// products. The independent oracle uses binary64 evaluation of that rule.
fn time_samples(
    cells: &[ProbedCell<'_>],
    limits: [f64; 2],
    duration: impl Fn(&Receipt<'_>) -> f64,
) -> Vec<TimeSample> {
    let node = 0.6_f64.sqrt();
    let gauss = [(-node, 5.0 / 18.0), (0.0, 4.0 / 9.0), (node, 5.0 / 18.0)];
    let mut samples = Vec::new();
    let mut mass = 0.0;
    for (index, cell) in cells.iter().enumerate() {
        let lower = if index == 0 { limits[0] } else { 0.0 };
        let upper = if index + 1 == cells.len() {
            limits[1]
        } else {
            1.0
        };
        let receipt = cell.receipt();
        let cell_mass = duration(receipt) * (upper - lower);
        for (node, weight) in gauss {
            let theta = ((1.0 - node) * lower + (1.0 + node) * upper) / 2.0;
            samples.push((lagrange_heights(receipt, theta), weight * cell_mass));
        }
        mass += cell_mass;
    }
    for (_, weight) in &mut samples {
        *weight /= mass;
    }
    samples
}

fn average(samples: &[TimeSample], quantity: impl Fn([Phase; MODES]) -> f64) -> f64 {
    samples
        .iter()
        .map(|&(heights, weight)| weight * quantity(heights))
        .sum()
}

#[derive(Clone, Copy, Debug)]
struct Interval {
    lower: f64,
    upper: f64,
}

impl Interval {
    const ZERO: Self = Self {
        lower: 0.0,
        upper: 0.0,
    };

    #[track_caller]
    fn observed(value: FootprintInterval) -> Self {
        let interval = Self {
            lower: value.lower(),
            upper: value.upper(),
        };
        interval.assert_sharp(2e-9);
        interval
    }

    #[track_caller]
    fn assert_sharp(self, width: f64) {
        assert!(self.lower.is_finite() && self.upper.is_finite());
        assert!(
            self.lower <= self.upper && self.upper - self.lower <= width,
            "{self:?}"
        );
    }

    #[track_caller]
    fn assert_contains(self, value: f64) {
        assert!(
            self.lower <= value && value <= self.upper,
            "{self:?} misses {value}"
        );
    }

    #[track_caller]
    fn assert_estimate(self, value: f64) {
        // Allow rounding in the independent quadrature and analytic constants.
        let rounding = 256.0 * f64::EPSILON * (1.0 + value.abs());
        assert!(
            self.lower <= value + rounding && self.upper >= value - rounding,
            "{self:?} misses oracle {value:.17e}"
        );
    }

    #[track_caller]
    fn assert_overlaps(self, other: Self) {
        other.assert_sharp(1e-8);
        assert!(
            self.lower <= other.upper && other.lower <= self.upper,
            "{self:?} does not overlap recomposition {other:?}"
        );
    }

    fn outward(lower: f64, upper: f64) -> Self {
        Self {
            lower: lower.next_down(),
            upper: upper.next_up(),
        }
    }

    fn add(self, other: Self) -> Self {
        Self::outward(self.lower + other.lower, self.upper + other.upper)
    }

    fn subtract(self, other: Self) -> Self {
        Self::outward(self.lower - other.upper, self.upper - other.lower)
    }

    fn scale(self, weight: f64) -> Self {
        let a = self.lower * weight;
        let b = self.upper * weight;
        Self::outward(a.min(b), a.max(b))
    }

    fn square(self) -> Self {
        let a = self.lower * self.lower;
        let b = self.upper * self.upper;
        Self {
            lower: if self.lower <= 0.0 && self.upper >= 0.0 {
                0.0
            } else {
                a.min(b).next_down()
            },
            upper: a.max(b).next_up(),
        }
    }
}

#[test]
fn four_unequal_rectangles_recover_the_parent_space_time_moments() {
    let op = operator();
    let cells = history(
        &op,
        0.0,
        [[-0.125, 0.0], [0.0625, 0.0], [0.5, 0.0]],
        [
            (Method::BackwardEuler, 0.125),
            (Method::RadauIIA, 0.25),
            (Method::BackwardEuler, 0.0625),
        ],
    );
    let limits = [0.25, 0.625];
    let exposure = FootprintExposure::new(&cells, time(limits[0]), time(limits[1])).unwrap();
    let parent_rectangle = rectangle([8, 4], [16, 8]);
    let parent = observe(exposure, parent_rectangle);
    assert!(std::ptr::eq(parent.exposure().cells(), cells.as_slice()));
    assert_eq!(parent.rectangle(), parent_rectangle);
    let children = [
        rectangle([8, 4], [4, 3]),
        rectangle([12, 4], [12, 3]),
        rectangle([8, 7], [4, 5]),
        rectangle([12, 7], [12, 5]),
    ]
    .map(|child| observe(exposure, child));
    let weights = [3.0 / 32.0, 9.0 / 32.0, 5.0 / 32.0, 15.0 / 32.0];
    let mix = |values: [Interval; 4]| {
        values
            .into_iter()
            .zip(weights)
            .fold(Interval::ZERO, |sum, (value, weight)| {
                sum.add(value.scale(weight))
            })
    };
    let height = Interval::observed(parent.mean_height());
    let slope = parent.mean_slope().map(Interval::observed);
    height.assert_overlaps(mix(children
        .each_ref()
        .map(|c| Interval::observed(c.mean_height()))));
    let child_slopes = children
        .each_ref()
        .map(|child| child.mean_slope().map(Interval::observed));
    for (axis, mean) in slope.into_iter().enumerate() {
        mean.assert_contains(0.0);
        mean.assert_overlaps(mix(child_slopes.map(|child| child[axis])));
    }

    let directional = child_slopes.map(|[x, y]| x.scale(DIRECTION[0]).add(y.scale(DIRECTION[1])));
    assert!(
        directional
            .iter()
            .all(|m| m.upper < -1e-3 || m.lower > 1e-3)
    );
    let center = mix(directional);
    let between = mix(directional.map(|mean| mean.subtract(center).square()));
    let within = mix(children.each_ref().map(|child| project(child, DIRECTION)));
    let variance = project(&parent, DIRECTION);
    variance.assert_overlaps(within.add(between));
    assert!(between.lower > 1e-3 && variance.lower > within.upper + 1e-3);

    // About the parent center, the phases are pi+u, pi+v and u+v with
    // u and v uniform on [-pi/2, pi/2]. In particular E[sin(u)sin(u+v)] = 1/pi.
    let samples = time_samples(&cells, limits, |receipt| receipt.duration());
    let sinc = 2.0 / PI;
    height.assert_estimate(
        SQRT_2
            * average(&samples, |[[a, _], [b, _], [c, _]]| {
                -sinc * (a + b) + sinc * sinc * c
            }),
    );
    let xx = K0
        * K0
        * average(&samples, |[[a, _], _, [c, _]]| {
            a * a + c * c - 2.0 * sinc * a * c
        });
    let xy = 2.0
        * K0
        * K0
        * average(&samples, |[[a, _], [b, _], [c, _]]| {
            c * c - sinc * (a + b) * c
        });
    let yy = 4.0
        * K0
        * K0
        * average(&samples, |[_, [b, _], [c, _]]| {
            b * b + c * c - 2.0 * sinc * b * c
        });
    for (actual, expected) in parent.slope_covariance().into_iter().zip([xx, xy, yy]) {
        Interval::observed(actual).assert_estimate(expected);
    }
    variance.assert_estimate(xx - 0.5 * xy + 0.0625 * yy);
}

#[test]
fn physical_slope_covariance_on_wrapped_torus_and_tiny_rectangles_uses_stored_time() {
    let op = operator();
    let cells = history(
        &op,
        2.0_f64.powi(52),
        [[0.0; 2], [0.0; 2], [0.375, -0.125]],
        [(Method::BackwardEuler, 1.25), (Method::RadauIIA, 2.75)],
    );
    let rounded_duration =
        |receipt: &Receipt<'_>| receipt.stage_times().last().unwrap() - receipt.start();
    assert!(
        cells
            .iter()
            .all(|cell| rounded_duration(cell.receipt()) != cell.receipt().duration())
    );
    let limits = [0.125, 0.625];
    let exposure = FootprintExposure::new(&cells, time(limits[0]), time(limits[1])).unwrap();
    let samples = time_samples(&cells, limits, |receipt| receipt.duration());
    let rounded = time_samples(&cells, limits, rounded_duration);
    let phase_difference = |[_, _, [a, b]]: [Phase; MODES]| b - a;
    let phase_sum = |[_, _, [a, b]]: [Phase; MODES]| a + b;
    let height = average(&samples, phase_difference);
    let gx = -K0 * average(&samples, phase_sum);
    assert!((height - average(&rounded, phase_difference)).abs() > 1e-4);
    let radau = cells[1].receipt();
    let chord = (2.0 * radau.source()[2].height[0] + radau.endpoint()[2].height[0]) / 3.0;
    assert!((radau.stages()[0][2].height[0] - chord).abs() > 1e-3);

    // For wave (1,2), this wrapped rectangle has center phase 3pi/4.
    // The averaged normalized cos and sin are -sinc²(pi/4) and +sinc²(pi/4).
    // Its doubled phase has zero mean cosine and mean sine -4/pi².
    let sinc_squared = 8.0 / (PI * PI);
    let square_sum = average(&samples, |[_, _, [a, b]]| a * a + b * b);
    let cross = average(&samples, |[_, _, [a, b]]| a * b);
    let torus_var = K0 * K0 * square_sum;
    let wrapped_var = K0 * K0 * (square_sum + sinc_squared * cross) - (sinc_squared * gx).powi(2);
    let tiny_var = K0 * K0 * average(&samples, |phase| phase_sum(phase).powi(2)) - gx * gx;
    assert!(tiny_var > 1e-4);

    // Both widths are tiny in turns, and the x interval straddles turn one.
    // At x=0 and y=3/16 the normalized cos and sin are exactly -1 and +1.
    let tiny = FootprintRectangle::new(
        [
            TurnCoordinate::from_word(u64::MAX),
            TurnCoordinate::from_word(6 << 59),
        ],
        [2, 1],
    )
    .unwrap();
    for (rectangle, height, gx, xx) in [
        (
            rectangle([28, 4], [8, 4]),
            sinc_squared * height,
            sinc_squared * gx,
            wrapped_var,
        ),
        (rectangle([31, 1], [32, 32]), 0.0, 0.0, torus_var),
        (tiny, height, gx, tiny_var),
    ] {
        let reading = observe(exposure, rectangle);
        Interval::observed(reading.mean_height()).assert_estimate(height);
        for (actual, expected) in reading.mean_slope().into_iter().zip([gx, 2.0 * gx]) {
            Interval::observed(actual).assert_estimate(expected);
        }
        for (actual, expected) in
            reading
                .slope_covariance()
                .into_iter()
                .zip([xx, 2.0 * xx, 4.0 * xx])
        {
            Interval::observed(actual).assert_estimate(expected);
        }
        let variance = project(&reading, [2.0, -0.25]);
        assert!(variance.lower > 0.0);
        variance.assert_estimate(2.25 * xx);
    }
}

#[test]
fn exposure_crosses_an_actual_vertical_transfer_with_a_rebound_probe() {
    let low = operator();
    let high = Operator::new(low.parameters(), VerticalOrder::new(4, 4).unwrap()).unwrap();
    let mut initial = [ModeCoefficients::ZERO; MODES];
    initial[2].height = [0.375, -0.125];
    initial[2].poloidal[3][0] = 0.125;
    let mut state = high.state(initial, 0.0).unwrap();
    let mut probe = surface_probe(&state);
    let unloaded = [[Traction::ZERO; MODES]; 2];
    let first = commit(&mut state, &mut probe, Method::RadauIIA, 0.125, unloaded);
    let (mut state, _) = state.transfer(&low, first.receipt()).unwrap();
    let mut rebound = surface_probe(&state);
    let next = commit(
        &mut state,
        &mut rebound,
        Method::BackwardEuler,
        0.25,
        unloaded,
    );
    assert_ne!(first.receipt().endpoint()[2].poloidal[3], [0.0; 2]);
    assert_eq!(next.receipt().source()[2].poloidal[3], [0.0; 2]);
    assert_eq!(
        first.receipt().endpoint()[2].height,
        next.receipt().source()[2].height
    );
    let cells = [first, next];
    let limits = [0.25, 0.75];
    let exposure = FootprintExposure::new(&cells, time(limits[0]), time(limits[1])).unwrap();
    let reading = observe(exposure, rectangle([0, 0], [32, 32]));
    let samples = time_samples(&cells, limits, |receipt| receipt.duration());
    let xx = K0 * K0 * average(&samples, |[_, _, [a, b]]| a * a + b * b);
    let variance = project(&reading, [0.0, 1.0]);
    assert!(variance.lower > 0.0);
    variance.assert_estimate(4.0 * xx);
}

#[test]
fn geometry_resources_and_committed_lineage_are_checked() {
    let op = operator();
    let (start, end) = (time(0.0), time(1.0));
    let rect = rectangle([0, 0], [8, 4]);
    let origin = [TurnCoordinate::from_word(0); 2];
    for span in [[0, TURN], [TURN, TURN + 1]] {
        let invalid = FootprintRectangle::new(origin, span);
        assert_eq!(invalid.unwrap_err(), FootprintRefusal::Rectangle);
    }
    let empty = FootprintExposure::new(&[], start, end);
    assert_eq!(empty.unwrap_err(), FootprintRefusal::Exposure);

    let zero = [Traction::ZERO; MODES];
    let be = Method::BackwardEuler;
    let mut state = op.rest(0.0).unwrap();
    let mut probe = surface_probe(&state);
    let mut cells = [
        commit(&mut state, &mut probe, be, 0.125, [zero; 2]),
        commit(&mut state, &mut probe, be, 0.25, [zero; 2]),
    ];
    let backward = FootprintExposure::new(&cells[..1], end, start);
    assert_eq!(backward.unwrap_err(), FootprintRefusal::Exposure);
    let exposure = FootprintExposure::new(&cells, start, end).unwrap();
    let required = exposure.work_bound();
    let mut short = Budget::new(required - 1);
    let refused = exposure.observe(rect, &mut short);
    assert_eq!(refused.unwrap_err(), FootprintRefusal::Budget);
    assert_eq!(short.remaining(), required - 1);

    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(required, cancellation);
    let refused = exposure.observe(rect, &mut cancelled);
    assert_eq!(refused.unwrap_err(), FootprintRefusal::Cancelled);
    assert_eq!(cancelled.remaining(), 0);
    let reading = observe(exposure, rect);
    Interval::observed(reading.mean_height()).assert_contains(0.0);
    let mut direction_work = Budget::new(FOOTPRINT_DIRECTION_WORK);
    let refused = reading.directional_variance([f64::NAN, 0.0], &mut direction_work);
    assert_eq!(refused.unwrap_err(), FootprintRefusal::Direction);
    assert_eq!(direction_work.remaining(), FOOTPRINT_DIRECTION_WORK);

    cells.swap(0, 1);
    let reverse = FootprintExposure::new(&cells, start, end).unwrap();
    let refused = reverse.observe(rect, &mut budget());
    assert_eq!(refused.unwrap_err(), FootprintRefusal::Gap);
    cells.swap(0, 1);

    // Backward Euler sees only the end load in its stage. An altered start
    // load gives a different committed predecessor with the same zero state.
    let mut fork = op.rest(0.0).unwrap();
    let mut fork_probe = surface_probe(&fork);
    let mut different = zero;
    different[2].normal[1] = 0.125;
    let predecessor = commit(&mut fork, &mut fork_probe, be, 0.125, [different, zero]);
    assert_ne!(
        predecessor.receipt().start_load(),
        cells[0].receipt().start_load()
    );
    cells[1] = commit(&mut fork, &mut fork_probe, be, 0.25, [zero; 2]);
    assert_eq!(cells[0].receipt().endpoint(), cells[1].receipt().source());
    assert_eq!(*state.values(), *fork.values());
    let mixed = FootprintExposure::new(&cells, start, end).unwrap();
    let refused = mixed.observe(rect, &mut budget());
    assert_eq!(refused.unwrap_err(), FootprintRefusal::History);
}

#[test]
fn two_minimum_subnormal_clipped_durations_preserve_rest_moments() {
    let op = operator();
    let duration = 2.0_f64.powi(-1021);
    let fraction = f64::EPSILON / 2.0;
    assert_eq!((duration * fraction).to_bits(), 1);
    let cells = history(
        &op,
        0.0,
        [[0.0; 2]; MODES],
        [(Method::BackwardEuler, duration); 2],
    );
    let exposure = FootprintExposure::new(&cells, time(1.0 - fraction), time(fraction)).unwrap();
    let reading = observe(exposure, rectangle([0, 0], [8, 4]));
    for interval in [reading.mean_height()]
        .into_iter()
        .chain(reading.mean_slope())
        .chain(reading.slope_covariance())
    {
        assert_eq!([interval.lower(), interval.upper()], [0.0; 2]);
    }
}

#[test]
fn distinct_subnormal_weights_preserve_the_nonzero_weighted_mean() {
    // Tiny positive viscosity keeps the nearly unchanged stage velocity
    // within the solver's residual limits on these short cells.
    let op = Operator::new(
        Parameters::new([1.0, 1.0, 2.0_f64.powi(-100), 1.0, 0.25, K0]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap();
    let mut initial = [ModeCoefficients::ZERO; MODES];
    initial[0].poloidal[0][0] = 1.0;
    let mut state = op.state(initial, 0.0).unwrap();
    let mut probe = surface_probe(&state);
    let duration = 2.0_f64.powi(-1021);
    let cells: [_; 2] = std::array::from_fn(|_| {
        commit(
            &mut state,
            &mut probe,
            Method::BackwardEuler,
            duration,
            [[Traction::ZERO; MODES]; 2],
        )
    });

    // Both covered durations are subnormal, in the ratio 2:1. Scale the
    // height oracle by the original duration to keep the signal near unity.
    let exposure = FootprintExposure::new(&cells, time(0.75), time(0.125)).unwrap();
    let cell_mean = |index: usize, midpoint: f64| {
        let cell = cells[index].receipt();
        let source = cell.source()[0].height[0] / duration;
        let endpoint = cell.endpoint()[0].height[0] / duration;
        source + midpoint * (endpoint - source)
    };
    let first = cell_mean(0, 0.875);
    let second = cell_mean(1, 0.0625);
    assert!((second - first).abs() > 0.1);
    // The x span is one quarter of a turn centered on zero, so the
    // average of sqrt(2) cos over it equals 4/pi.
    let expected = (2.0 * first + second) / 3.0 * (4.0 / PI);
    let reading = observe(exposure, rectangle([28, 0], [8, 4]));
    let height = Interval::observed(reading.mean_height());
    let scaled = Interval::outward(height.lower / duration, height.upper / duration);
    scaled.assert_sharp(2e-9);
    scaled.assert_estimate(expected);
}

#[test]
fn large_direction_with_cancelling_terms_has_finite_variance() {
    let op = operator();
    let cells = history(
        &op,
        0.0,
        [[0.0; 2], [0.0; 2], [0.375, -0.125]],
        [(Method::RadauIIA, 0.125)],
    );
    let limits = [0.25, 0.75];
    let samples = time_samples(&cells, limits, |receipt| receipt.duration());
    // On the torus this single (1,2) mode gives covariance c times the
    // outer product of (1,2), with the normalized phases having unit energy.
    let c = K0 * K0 * average(&samples, |[_, _, [a, b]]| a * a + b * b);
    let exposure = FootprintExposure::new(&cells, time(limits[0]), time(limits[1])).unwrap();
    let reading = observe(exposure, rectangle([0, 0], [32, 32]));

    let root_max = f64::MAX.sqrt();
    let x = (0.75 / c).sqrt() * root_max;
    let y = -0.4 * x;
    let [scaled_x, scaled_y] = [x / root_max, y / root_max];
    assert!(-4.0 * c * scaled_x * scaled_y > 1.1);
    let expected = c * (scaled_x + 2.0 * scaled_y).powi(2);
    assert!((0.02..0.04).contains(&expected));
    let variance = reading
        .directional_variance([x, y], &mut Budget::new(FOOTPRINT_DIRECTION_WORK))
        .unwrap();
    let scaled = Interval::outward(variance.lower() / f64::MAX, variance.upper() / f64::MAX);
    scaled.assert_sharp(expected * 1e-9);
    scaled.assert_estimate(expected);

    // The same projection at the other end of binary64 retains its
    // positive subnormal answer, measured in smallest-subnormal units.
    let tiny = reading
        .directional_variance(
            [2.0_f64.powi(-530), 0.0],
            &mut Budget::new(FOOTPRINT_DIRECTION_WORK),
        )
        .unwrap();
    assert!(tiny.lower() > 0.0 && tiny.upper() < f64::MIN_POSITIVE);
    let unit = f64::from_bits(1);
    let units = Interval {
        lower: tiny.lower() / unit,
        upper: tiny.upper() / unit,
    };
    units.assert_sharp(2.0);
    units.assert_estimate(c * 2.0_f64.powi(14));

    let unrepresentable =
        reading.directional_variance([2.0 * x, 0.0], &mut Budget::new(FOOTPRINT_DIRECTION_WORK));
    assert_eq!(
        unrepresentable.unwrap_err(),
        FootprintRefusal::ArithmeticCapacity
    );
}

fn long_wave_operator() -> Operator {
    let depth = 2.0_f64.powi(300);
    let k0 = 2.0_f64.powi(-530);
    let gravity = f64::from_bits(1 << 14); // 2^-1060
    Operator::new(
        Parameters::new([depth, 1.0, depth, gravity, 1.0, k0]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap()
}

fn held_height_cells<const N: usize>(
    op: &Operator,
    heights: [Phase; MODES],
    durations: [f64; N],
) -> [ProbedCell<'_>; N] {
    let initial = heights.map(|height| ModeCoefficients {
        height,
        ..ModeCoefficients::ZERO
    });
    let loads = std::array::from_fn(|mode| {
        let restoring = op.matrices(mode).unwrap().restoring();
        Traction {
            normal: heights[mode].map(|amplitude| restoring * amplitude),
            ..Traction::ZERO
        }
    });
    let mut state = op.state(initial, 0.0).unwrap();
    let mut probe = surface_probe(&state);
    durations.map(|duration| {
        let cell = commit(
            &mut state,
            &mut probe,
            Method::BackwardEuler,
            duration,
            [loads; 2],
        );
        assert_eq!(
            cell.receipt().endpoint().map(|mode| mode.height),
            initial.map(|mode| mode.height)
        );
        cell
    })
}

#[test]
fn representable_moments_at_extreme_amplitude_are_independent_of_torus_origin() {
    let op = long_wave_operator();
    let k0 = op.parameters().values()[5];
    let height = 1.5 * 2.0_f64.powi(1023);
    assert!((SQRT_2 * height).is_infinite());
    let cells = held_height_cells(&op, [[height, 0.0], [0.0; 2], [0.0; 2]], [1.0]);
    let exposure = FootprintExposure::new(&cells, time(0.0), time(1.0)).unwrap();
    let variance = (k0 * height).powi(2);
    // Both torus origins have zero means. On the wrapped half-period centered
    // at zero, the mean height gains 2*sqrt(2)/pi and the sine's squared mean
    // still gives exactly the same slope variance as on the torus.
    for (rect, height_ratio) in [
        (rectangle([4, 0], [32, 32]), 0.0),
        (rectangle([0, 0], [32, 32]), 0.0),
        (rectangle([24, 0], [16, 32]), 2.0 * SQRT_2 / PI),
    ] {
        let reading = observe(exposure, rect);
        let mean = reading.mean_height();
        let normalized = Interval::outward(mean.lower() / height, mean.upper() / height);
        normalized.assert_sharp(2e-9);
        if height_ratio == 0.0 {
            assert_eq!([mean.lower(), mean.upper()], [0.0; 2]);
        } else {
            normalized.assert_estimate(height_ratio);
        }

        let [xx, xy, yy] = reading.slope_covariance();
        let normalized = Interval::outward(xx.lower() / variance, xx.upper() / variance);
        normalized.assert_sharp(2e-9);
        normalized.assert_contains(1.0);
        for zero in reading.mean_slope().into_iter().chain([xy, yy]) {
            assert_eq!([zero.lower(), zero.upper()], [0.0; 2]);
        }
    }
}

#[test]
fn three_extreme_modes_cancel_to_a_representable_mean_height() {
    let op = long_wave_operator();
    let amplitude = 2.0_f64.powi(1023);
    assert!((SQRT_2 * amplitude).is_finite());
    assert!((2.0 * (SQRT_2 * amplitude)).is_infinite());
    let heights = [amplitude, amplitude, -amplitude].map(|height| [height, 0.0]);
    let cells = held_height_cells(&op, heights, [1.0]);
    let exposure = FootprintExposure::new(&cells, time(0.0), time(1.0)).unwrap();
    let rectangle = FootprintRectangle::new([TurnCoordinate::from_word(0); 2], [1, 1]).unwrap();
    let reading = observe(exposure, rectangle);
    let height = reading.mean_height();
    let scaled = Interval::outward(height.lower() / amplitude, height.upper() / amplitude);
    // Across this one-word square all |phase| <= 6*pi*2^-64. The inequality
    // 0 <= 1-cos(phase) <= phase^2/2 makes each averaged cosine differ from
    // one by less than 10^-36. The signed relative amplitudes sum to one.
    scaled.assert_sharp(2e-9);
    scaled.assert_estimate(SQRT_2);
}

fn stationary_covariance_operator() -> Operator {
    // Keep the stationary restoring energy finite at extreme heights.
    let restoring = 2.0_f64.powi(-800);
    Operator::new(
        Parameters::new([1.0, 1.0, 0.125, restoring, restoring, 1.0]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap()
}

#[track_caller]
fn assert_narrow_cosine_variance(variance: FootprintInterval, slope_amplitude: f64) -> Interval {
    // On t in [0, delta^2], the derivative of 1-cos(sqrt(t)) is between
    // (1-delta^2/6)/2 and 1/2. Since Var(U^2) = 4*delta^4/45, this gives
    // Var(cos(U))/delta^4 = 1/45 to binary64 accuracy. The cosine's range
    // is at most delta^2/2, giving a conservative upper enclosure.
    let delta = 2.0 * PI / TURN as f64;
    let scale = (slope_amplitude * delta.powi(2)).powi(2);
    let scaled = Interval::outward(variance.lower() / scale, variance.upper() / scale);
    assert!(
        variance.lower() >= 0.0 && scaled.lower <= scaled.upper && scaled.upper <= 0.255,
        "{scaled:?}"
    );
    scaled.assert_estimate(1.0 / 45.0);
    scaled
}

#[test]
fn stationary_covariance_is_preserved_across_equal_and_unequal_cells() {
    let op = stationary_covariance_operator();
    let amplitude = 2.0_f64.powi(600);
    let heights = [[amplitude, 0.0], [0.0; 2], [0.0; 2]];
    let cells = held_height_cells(&op, heights, [1.0, 1.0, 4.0]);
    let rectangle = FootprintRectangle::new(
        [
            TurnCoordinate::from_word((TURN / 4 - 1) as u64),
            TurnCoordinate::from_word(0),
        ],
        [2, TURN],
    )
    .unwrap();

    // Around the quarter turn, the x slope is -sqrt(2) * amplitude * cos(U).
    let [first, second, pair, unequal] = [&cells[..1], &cells[1..2], &cells[..2], cells.as_slice()]
        .map(|window| {
            let exposure = FootprintExposure::new(window, time(0.0), time(1.0)).unwrap();
            let [xx, _, _] = observe(exposure, rectangle).slope_covariance();
            assert_narrow_cosine_variance(xx, SQRT_2 * amplitude)
        });
    for combined in [pair, unequal] {
        for single in [first, second] {
            assert!(combined.lower <= single.upper && single.lower <= combined.upper);
        }
    }
}

fn check_stationary_rotation(center: u64, phases: Phase, slope_amplitude: f64, height_mean: f64) {
    let op = stationary_covariance_operator();
    let cells = held_height_cells(&op, [phases, [0.0; 2], [0.0; 2]], [1.0]);
    let rectangle = FootprintRectangle::new(
        [
            TurnCoordinate::from_word(center - 1),
            TurnCoordinate::from_word(0),
        ],
        [2, TURN],
    )
    .unwrap();
    let exposure = FootprintExposure::new(&cells, time(0.0), time(1.0)).unwrap();
    let reading = observe(exposure, rectangle);

    let [xx, xy, yy] = reading.slope_covariance();
    assert_narrow_cosine_variance(xx, slope_amplitude);
    let [gx, gy] = reading.mean_slope();
    let scaled = Interval::outward(gx.lower() / slope_amplitude, gx.upper() / slope_amplitude);
    scaled.assert_sharp(2e-9);
    scaled.assert_estimate(-1.0);
    for zero in [gy, xy, yy] {
        assert_eq!([zero.lower(), zero.upper()], [0.0; 2]);
    }
    let mean = reading.mean_height();
    Interval::outward(mean.lower(), mean.upper()).assert_contains(height_mean);
}

#[test]
fn eighth_turn_rotation_preserves_stationary_covariance() {
    let amplitude = 2.0_f64.powi(620);
    // At pi/4 + U the height is -2 * amplitude * sin(U).
    check_stationary_rotation(
        (TURN / 8) as u64,
        [amplitude, -amplitude],
        2.0 * amplitude,
        0.0,
    );
}

#[test]
fn oblique_rotation_preserves_stationary_covariance() {
    let center = 0x2492_4924_9249_2492;
    let phases =
        [3_761_769_196_673_744.0, -2_999_910_829_464_849.0].map(|word| word * 2.0_f64.powi(579));
    // Evaluating the sine and cosine series at 2*pi*center/2^64 gives
    // an even height coefficient of -1.5876383302300772 * 2^524.
    // Its contribution to slope variance is less than 2^-85 of the
    // odd height coefficient's contribution. The rotation preserves
    // the squared norm, giving the leading slope amplitude.
    let height_mean = -1.587_638_330_230_077_2 * 2.0_f64.powi(524);
    check_stationary_rotation(
        center,
        phases,
        SQRT_2 * phases[0].hypot(phases[1]),
        height_mean,
    );
}

#[test]
fn tiny_x_and_quarter_y_preserve_the_covariance_of_two_active_waves() {
    let op = stationary_covariance_operator();
    let a = 2.0_f64.powi(566);
    let delta = 2.0 * PI / TURN as f64;
    let rectangle = FootprintRectangle::new(
        [
            TurnCoordinate::from_word(u64::MAX),
            TurnCoordinate::from_word((TURN - TURN / 8) as u64),
        ],
        [2, TURN / 4],
    )
    .unwrap();

    // With x in [-delta, delta] and y in [-pi/2, pi/2], sin(x+y)
    // has mean square 1/2 and E[sin(x) sin(x+y)] = (2/pi) E[sin(x)^2].
    // E[sin(x)^2] differs from delta^2/3 by at most delta^4/15.
    // The smaller b makes the mixed contribution comparable to b^2 in xy.
    for b in [2.0_f64.powi(505), 2.0_f64.powi(442)] {
        let cells = held_height_cells(&op, [[a, 0.0], [0.0; 2], [b, 0.0]], [1.0]);
        let exposure = FootprintExposure::new(&cells, time(0.0), time(1.0)).unwrap();
        let reading = observe(exposure, rectangle);
        let b_squared = b.powi(2);
        let mixed = (8.0 / (3.0 * PI)) * (a * delta) * (b * delta);
        let expected = [
            (2.0 / 3.0) * (a * delta).powi(2) + mixed + b_squared,
            mixed + 2.0 * b_squared,
            4.0 * b_squared,
        ];
        for (actual, expected) in reading.slope_covariance().into_iter().zip(expected) {
            let scaled = Interval::outward(actual.lower() / expected, actual.upper() / expected);
            scaled.assert_sharp(2e-9);
            scaled.assert_estimate(1.0);
        }
        for mean in reading.mean_slope() {
            assert_eq!([mean.lower(), mean.upper()], [0.0; 2]);
        }
    }
}

#[test]
fn three_wave_temporal_covariance_preserves_spatial_mean_cancellation() {
    let op = stationary_covariance_operator();
    let mut state = op.rest(0.0).unwrap();
    let mut probe = surface_probe(&state);
    // These load words make the endpoint x and y slopes vanish at the center.
    let loads = [
        0xca90_a3d8_0358_4c53,
        0xca89_01be_7955_d4e8,
        0x4a89_0e4b_8f63_a0e4,
    ]
    .map(|word| Traction {
        normal: [0.0, f64::from_bits(word)],
        ..Traction::ZERO
    });
    let traction = op
        .traction_cell(0.0, 2.0_f64.powi(450), loads, loads)
        .unwrap();
    let limits = Limits {
        relative_stage_residual: 1.0,
        relative_work_balance: 1.0,
        ..Limits::default()
    };
    let prepared = state
        .prepare(&traction, Method::BackwardEuler, limits, &mut budget())
        .unwrap();
    let cells = [probe.commit(prepared, &mut budget()).unwrap()];
    let amplitude = 2.0_f64.powi(620);
    assert_eq!(
        cells[0].receipt().endpoint().map(|mode| mode.height),
        [[0.0, -amplitude], [0.0, -amplitude], [0.0, amplitude]]
    );
    let rectangle =
        FootprintRectangle::new([TurnCoordinate::from_word(u64::MAX); 2], [2, 2]).unwrap();
    let exposure = FootprintExposure::new(&cells, time(0.0), time(1.0)).unwrap();
    let reading = observe(exposure, rectangle);

    // For r,s uniform on [-1,1] and local time theta uniform on [0,1],
    // the scaled slopes are -theta*[2rs+2s^2, 4rs+r^2] up to O(delta^2).
    // This comes from cos(z) = 1-z^2/2 with remainder at most z^4/24.
    let delta = 2.0 * PI / TURN as f64;
    let scale = (SQRT_2 * amplitude) * delta.powi(2);
    for (actual, expected) in reading
        .mean_slope()
        .into_iter()
        .zip([-1.0 / 3.0, -1.0 / 6.0])
    {
        Interval::outward(actual.lower() / scale, actual.upper() / scale).assert_estimate(expected);
    }
    let scale = scale.powi(2);
    let cap = 2.0_f64.powi(1003);
    let expected = [41.0 / 135.0, 17.0 / 54.0, 341.0 / 540.0];
    for (actual, expected) in reading.slope_covariance().into_iter().zip(expected) {
        assert!(
            actual.lower() >= -cap && actual.upper() <= cap,
            "{actual:?}"
        );
        Interval::outward(actual.lower() / scale, actual.upper() / scale).assert_estimate(expected);
    }
}

fn extreme_temporal_operator() -> Operator {
    let depth = 2.0_f64.powi(-100);
    Operator::new(
        Parameters::new([
            depth,
            1.0,
            depth,
            2.0_f64.powi(-800),
            2.0_f64.powi(-1000),
            2.0_f64.powi(100),
        ])
        .unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap()
}

fn extreme_temporal_cells(op: &Operator) -> ([ProbedCell<'_>; 2], f64) {
    let zero = [Traction::ZERO; MODES];
    let mut loads = zero;
    loads[0].normal[1] = 8.320007423904974;
    let mut state = op.rest(0.0).unwrap();
    let mut probe = surface_probe(&state);
    let duration = 2.0_f64.powi(413);
    let rest = commit(
        &mut state,
        &mut probe,
        Method::BackwardEuler,
        16.0 * duration,
        [zero; 2],
    );
    let driven = commit(
        &mut state,
        &mut probe,
        Method::BackwardEuler,
        duration,
        [loads; 2],
    );
    let slope_amplitude = op.parameters().values()[5] * driven.receipt().endpoint()[0].height[1];
    ([rest, driven], slope_amplitude)
}

fn narrow_wrapped_rectangle() -> FootprintRectangle {
    FootprintRectangle::new(
        [
            TurnCoordinate::from_word(u64::MAX),
            TurnCoordinate::from_word(0),
        ],
        [2, TURN],
    )
    .unwrap()
}

#[test]
fn finite_temporal_variance_can_have_an_overflowing_unweighted_square() {
    let op = extreme_temporal_operator();
    let (cells, slope_amplitude) = extreme_temporal_cells(&op);
    let mean = slope_amplitude / SQRT_2;
    assert!(mean.is_finite() && mean > 0.0 && mean.powi(2).is_infinite());
    // The BE height is affine from rest, so slope is proportional to theta.
    // The rectangle gives |angle| <= 2*pi*2^-64, where cosine differs from
    // one by less than 10^-37. Uniform theta has variance 1/12.
    let variance = (slope_amplitude / 6.0_f64.sqrt()).powi(2);
    assert!(variance.is_finite() && variance > 0.0);
    let exposure = FootprintExposure::new(&cells[1..], time(0.0), time(1.0)).unwrap();
    let reading = observe(exposure, narrow_wrapped_rectangle());
    let [gx, gy] = reading.mean_slope();
    let [xx, xy, yy] = reading.slope_covariance();
    for (actual, expected) in [(gx, mean), (xx, variance)] {
        let scaled = Interval::outward(actual.lower() / expected, actual.upper() / expected);
        scaled.assert_sharp(2e-9);
        scaled.assert_estimate(1.0);
    }
    for zero in [reading.mean_height(), gy, xy, yy] {
        assert_eq!([zero.lower(), zero.upper()], [0.0; 2]);
    }
}

#[test]
fn time_weighting_keeps_an_overflowing_between_cell_square_finite() {
    let op = extreme_temporal_operator();
    let (cells, slope_amplitude) = extreme_temporal_cells(&op);
    let root_max = f64::MAX.sqrt();
    let amplitude = slope_amplitude / root_max;
    let driven_fraction = 1.0 / 17.0;

    // Cosine is within 10^-37 of one on the narrow rectangle. The driven
    // slope is effectively sqrt(2) * amplitude * theta in these units.
    let driven_mean = amplitude / SQRT_2;
    assert!(driven_mean.powi(2) > 1.0 && amplitude.powi(2) / 6.0 < 1.0);
    let mean = driven_fraction * driven_mean;
    let second_moment = driven_fraction * (2.0 / 3.0) * amplitude.powi(2);
    let covariance = second_moment - mean.powi(2);
    assert!((0.14..0.16).contains(&covariance));

    let exposure = FootprintExposure::new(&cells, time(0.0), time(1.0)).unwrap();
    let reading = observe(exposure, narrow_wrapped_rectangle());
    let [gx, gy] = reading.mean_slope();
    let [xx, xy, yy] = reading.slope_covariance();
    for (actual, scale, expected) in [(gx, root_max, mean), (xx, f64::MAX, covariance)] {
        let scaled = Interval::outward(actual.lower() / scale, actual.upper() / scale);
        scaled.assert_sharp(expected * 2e-9);
        scaled.assert_estimate(expected);
    }
    for zero in [reading.mean_height(), gy, xy, yy] {
        assert_eq!([zero.lower(), zero.upper()], [0.0; 2]);
    }
}

#[test]
fn time_weighting_keeps_an_overflowing_full_torus_cell_covariance_finite() {
    let op = extreme_temporal_operator();
    let (cells, slope_amplitude) = extreme_temporal_cells(&op);
    let amplitude = slope_amplitude / f64::MAX.sqrt();

    // Cosine squared averages 1/2 on the torus and theta squared averages
    // 1/3 in the driven cell. The rest cell has zero slope.
    let driven_covariance = amplitude.powi(2) / 3.0;
    assert!(driven_covariance > 1.25);
    let covariance = driven_covariance / 17.0;
    let rectangle = rectangle([0, 0], [32, 32]);

    let exposure = FootprintExposure::new(&cells, time(0.0), time(1.0)).unwrap();
    let reading = observe(exposure, rectangle);
    let [gx, gy] = reading.mean_slope();
    let [xx, xy, yy] = reading.slope_covariance();
    let scaled = Interval::outward(xx.lower() / f64::MAX, xx.upper() / f64::MAX);
    scaled.assert_sharp(covariance * 2e-9);
    scaled.assert_estimate(covariance);
    for zero in [reading.mean_height(), gx, gy, xy, yy] {
        assert_eq!([zero.lower(), zero.upper()], [0.0; 2]);
    }

    // The last 1/128 of the rest cell leaves a driven fraction of 8/9.
    // Both this clipped exposure and the driven cell alone exceed MAX.
    for (covered, start) in [(&cells[1..], 0.0), (cells.as_slice(), 127.0 / 128.0)] {
        let exposure = FootprintExposure::new(covered, time(start), time(1.0)).unwrap();
        let refused = exposure.observe(rectangle, &mut Budget::new(exposure.work_bound()));
        assert_eq!(refused.unwrap_err(), FootprintRefusal::ArithmeticCapacity);
    }
}
