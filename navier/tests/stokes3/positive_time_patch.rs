//! Explicit release experiment for the nonlinear paired-traction problem.
//! External cell-six enclosures remain conditional analytic suppliers.
use super::{limits, operator, patch_traction::oracle};
use navier::cartesian::{
    Axis3, PatchOrientation3, PatchTraction3Limits, PeriodicPatch3, PeriodicStokes3,
    RadauTransport3Forcing, RadauTransport3Limits, RadauTransport3Stage, RationalTurn3,
    Stokes3Budget, TurnSpan3,
};
use num_bigint::BigInt;
use num_rational::BigRational as R;
use oracle::{I, r};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
const ENDPOINT: f64 = 1.0 / 16.0;
// fixture ad2f98e6...; checks/certificate_N3_20.json b94a2ce6... .
// whole_cells[6], [3/50,7/100], signed NS minus stationary Stokes,
// mean-zero pressure, positive normals and unaveraged physical traction.
const FINITE: [[[&str; 2]; 3]; 3] = [
    [
        ["-0.036858946485150868", "-0.036761751107916163"],
        ["0.000262271251252218", "0.000297340959607893"],
        ["0.000995822302308679", "0.001140026982951034"],
    ],
    [
        ["0.000381699573976061", "0.000436340135589329"],
        ["0.035686556555083773", "0.035699254379311952"],
        ["0.000439758416796148", "0.000508810412865183"],
    ],
    [
        ["0.000063895283264969", "0.000072873165273547"],
        ["0.000447833994052944", "0.000521476648949507"],
        ["0.017536234190753525", "0.017578619696764895"],
    ],
];
// Upper outward decimals of ONE complete Euclidean error ball per patch.
const BALL: [&str; 3] = ["0.000261455858", "0.000174303906", "0.000104582344"];

fn decimal(value: &str) -> R {
    let (whole, fraction) = value.split_once('.').unwrap();
    R::new(
        BigInt::parse_bytes(format!("{whole}{fraction}").as_bytes(), 10).unwrap(),
        BigInt::from(10).pow(fraction.len() as u32),
    )
}
fn patch(axis: Axis3) -> PeriodicPatch3 {
    PeriodicPatch3::new(
        axis,
        PatchOrientation3::Positive,
        RationalTurn3::new(7, 20).unwrap(),
        [
            RationalTurn3::new(9, 10).unwrap(),
            RationalTurn3::new(22, 25).unwrap(),
        ],
        [
            TurnSpan3::new(4, 15).unwrap(),
            TurnSpan3::new(6, 25).unwrap(),
        ],
    )
}
fn resources() -> PatchTraction3Limits {
    PatchTraction3Limits {
        workspace_bytes: 64 * 1024 * 1024,
        mode_terms: 1_000_000,
        phase_evaluations: 2_000_000,
    }
}
fn policy(op: &PeriodicStokes3) -> RadauTransport3Limits {
    RadauTransport3Limits {
        endpoint: navier::cartesian::Stokes3Limits {
            workspace_values: 192 * op.grid().cells() + 32768,
            momentum: 1e-11,
            ..limits(op)
        },
        max_iterations: 12,
        outgoing_cfl: 0.25,
        source_divergence: 1e-10,
        divergence_inheritance: 1e-11,
        momentum_drift: 1e-8,
        residual_work: 1e-7,
        divergence_work: 1e-7,
        pressure_work: 1e-7,
        external_work: 1e6,
        temporal_loss: 1e6,
        stage_reconstruction: 1e-11,
        derivative_rounding: 1e-10,
        native_work: 1e-8,
        stage_time_error: 1e-12,
    }
}
fn targets(axis: usize) -> ([I; 3], R) {
    oracle::assert_fixture();
    let linear = oracle::physical(
        axis,
        false,
        r(7, 20),
        [r(9, 10), r(22, 25)],
        [r(4, 15), r(6, 25)],
    );
    let absolute = std::array::from_fn(|j| {
        let [lo, hi] = FINITE[axis][j];
        linear[j].add(&I {
            lo: I::rational(decimal(lo)).lo,
            hi: I::rational(decimal(hi)).hi,
        })
    });
    (absolute, decimal(BALL[axis]))
}
fn accuracy(axis: usize, actual: [f64; 3], label: &str) -> (bool, bool) {
    let (target, ball) = targets(axis);
    let (lower, upper) = oracle::squared_distance(actual, &target);
    let tolerance = r(1, 500);
    let allowance = &tolerance - &ball;
    let refusal = &tolerance + &ball;
    // sqrt(upper)+ball <= tolerance, without a rounded square root.
    // The returned arithmetic radius is not added to this direct word error.
    let meets = allowance >= r(0, 1) && upper <= &allowance * &allowance;
    let misses = lower > &refusal * &refusal;
    eprintln!(
        "STOKES3_POSITIVE_ACCURACY {label} axis={:?} meets={meets} misses={misses} norm_lower={:.12e} norm_upper={:.12e} finite_squared=[{},{}] ball={}",
        AXES[axis],
        (oracle::diagnostic(&lower).sqrt() - oracle::diagnostic(&ball)).max(0.0),
        oracle::diagnostic(&upper).sqrt() + oracle::diagnostic(&ball),
        lower,
        upper,
        ball,
    );
    (meets, misses)
}
struct ResultRow {
    centers: [[f64; 3]; 3],
    meets: [bool; 3],
    frozen_misses: [bool; 3],
    x_z_grid_change: R,
    x_z_stationary_lower: R,
}
fn run(shape: [usize; 3], steps: usize) -> ResultRow {
    assert!(steps.is_power_of_two());
    assert!(r(3, 50) < r(1, 16) && r(1, 16) < r(7, 100));
    let op = operator(shape, oracle::LENGTHS, 0.05);
    let (u, p, f) = oracle::samples(shape);
    oracle::assert_stationary_forcing(shape, &f);
    assert_eq!(
        op.viscosity(),
        oracle::VISCOSITY[0] as f64 / oracle::VISCOSITY[1] as f64
    );
    let original_pressure = p.clone();
    let mut state = op.state(u, p, 0.0).unwrap();
    let mut observation_budget = Stokes3Budget::new(100_000_000);
    let initial: [[f64; 3]; 3] = AXES.map(|axis| {
        state
            .current()
            .stress_flux()
            .patch_traction(patch(axis), resources(), &mut observation_budget)
            .unwrap()
            .centers()
    });
    let l = policy(&op);
    let cost = op.radau_transport_cost(l).unwrap();
    let admitted = cost
        .worst_case_operations
        .checked_mul(steps as u64)
        .unwrap();
    let mut work = Stokes3Budget::new(admitted);
    let dt = ENDPOINT / steps as f64;
    let clock = std::time::Instant::now();
    let mut maximum_iterations = 0;
    let mut maximum_residual = 0.0_f64;
    let mut maximum_cfl = 0.0_f64;
    for step in 0..steps {
        let forcing =
            RadauTransport3Forcing::new(op.force(f.clone()).unwrap(), op.force(f.clone()).unwrap());
        let prepared = state
            .prepare_radau_transport(forcing, dt, l, &mut work)
            .unwrap();
        let receipt = prepared.receipt();
        assert_eq!(receipt.times().endpoint, (step + 1) as f64 * dt);
        assert_eq!(receipt.times().endpoint_rounding, 0.0);
        for stage in [
            RadauTransport3Stage::OneThird,
            RadauTransport3Stage::Endpoint,
        ] {
            assert_eq!(receipt.forcing().at(stage).as_slice(), f);
        }
        maximum_iterations = maximum_iterations.max(receipt.iterations().len());
        maximum_residual = receipt
            .iterations()
            .last()
            .unwrap()
            .residual
            .into_iter()
            .fold(maximum_residual, f64::max);
        maximum_cfl = receipt
            .iterations()
            .iter()
            .flat_map(|i| i.outgoing_cfl)
            .fold(maximum_cfl.max(receipt.source_cfl()), f64::max);
        assert!(receipt.operations() <= receipt.cost().worst_case_operations);
        assert!(receipt.workspace_values() <= l.endpoint.workspace_values);
        prepared.commit();
    }
    let elapsed = clock.elapsed().as_secs_f64();
    let frame = state.current();
    assert_eq!(frame.time().to_bits(), ENDPOINT.to_bits());
    assert_eq!(frame.step(), steps as u64);
    assert_eq!(frame.pressure().as_slice()[0], 0.0);
    assert_eq!(
        frame.velocity().operator().grid().lengths(),
        oracle::LENGTHS
    );
    // Control only: same endpoint velocity and original pressure. This frame
    // has no timestep receipt and is never presented as an accepted NS step.
    let frozen = op
        .state(
            frame.velocity().as_slice().to_vec(),
            original_pressure,
            ENDPOINT,
        )
        .unwrap();
    let mut meets = [false; 3];
    let mut frozen_misses = [false; 3];
    let centers = AXES.map(|axis| {
        let index = axis.index();
        let geometry = patch(axis);
        let observed = frame.stress_flux().patch_traction(geometry, resources(), &mut observation_budget).unwrap();
        assert!(std::ptr::eq(observed.frame(), frame));
        assert_eq!(observed.patch(), geometry);
        let tangents = [(index + 1) % 3, (index + 2) % 3];
        let spans = observed.patch().spans();
        let lengths = observed.frame().velocity().operator().grid().lengths();
        let area = R::from_float(lengths[tangents[0]]).unwrap()
            * R::from_float(lengths[tangents[1]]).unwrap()
            * r(i64::from(spans[0].numerator()), i64::from(spans[0].denominator()))
            * r(i64::from(spans[1].numerator()), i64::from(spans[1].denominator()));
        assert_eq!(area, [r(24, 25), r(16, 25), r(48, 125)][index]);
        let actual = observed.centers();
        let control = frozen.current().stress_flux().patch_traction(geometry, resources(), &mut observation_budget).unwrap().centers();
        for j in 0..3 {
            if j != index { assert_eq!(actual[j].to_bits(), control[j].to_bits()); }
        }
        meets[index] = accuracy(index, actual, "radau").0;
        frozen_misses[index] = accuracy(index, control, "evolved-u-original-P").1;
        eprintln!(
            "STOKES3_POSITIVE_WORDS shape={shape:?} steps={steps} axis={axis:?} center={:?} initial={:?} frozen={:?} radii={:?} frozen_misses={}",
            actual.map(f64::to_bits), initial[index].map(f64::to_bits), control.map(f64::to_bits), observed.radii().map(f64::to_bits), frozen_misses[index],
        );
        actual
    });
    let x_z_grid_change =
        R::from_float(centers[0][2]).unwrap() - R::from_float(initial[0][2]).unwrap();
    let linear = oracle::physical(
        0,
        false,
        r(7, 20),
        [r(9, 10), r(22, 25)],
        [r(4, 15), r(6, 25)],
    );
    let (lo, hi) = linear[2].bounds();
    let x_z_stationary_lower = R::from_float(centers[0][2]).unwrap() - hi;
    let x_z_stationary_upper = R::from_float(centers[0][2]).unwrap() - lo;
    eprintln!(
        "STOKES3_POSITIVE_SIGNED_XZ shape={shape:?} steps={steps} grid_change={x_z_grid_change} stationary=[{x_z_stationary_lower},{x_z_stationary_upper}] threshold=1/2500"
    );
    eprintln!(
        "STOKES3_POSITIVE_COST shape={shape:?} steps={steps} seconds={elapsed:.6} operations={} admitted={admitted} workspace_limit={} time={:016x} max_iterations={maximum_iterations} max_residual={maximum_residual:.12e} max_cfl={maximum_cfl:.12e}",
        admitted - work.remaining(),
        l.endpoint.workspace_values,
        frame.time().to_bits()
    );
    ResultRow {
        centers,
        meets,
        frozen_misses,
        x_z_grid_change,
        x_z_stationary_lower,
    }
}

#[test]
#[ignore = "explicit release experiment: finest three-mode endpoint and half-step control"]
fn positive_time_radau_finest() {
    let coarse = run([18, 20, 22], 8);
    let normal = run([36, 40, 44], 8);
    let half = run([36, 40, 44], 16);
    eprintln!(
        "STOKES3_POSITIVE_REFINEMENT coarse_meets={:?} normal_meets={:?} half_meets={:?}",
        coarse.meets, normal.meets, half.meets
    );
    for (axis, name) in AXES.into_iter().enumerate() {
        let delta: [R; 3] = std::array::from_fn(|j| {
            R::from_float(normal.centers[axis][j]).unwrap()
                - R::from_float(half.centers[axis][j]).unwrap()
        });
        let norm_squared: R = delta.into_iter().map(|x| &x * &x).sum();
        eprintln!(
            "STOKES3_POSITIVE_TIME_CONTROL axis={:?} squared={norm_squared}",
            name
        );
    }
    assert!(normal.meets.into_iter().all(|v| v));
    assert!(half.meets.into_iter().all(|v| v));
    assert!(normal.frozen_misses.into_iter().all(|v| v));
    assert!(half.frozen_misses.into_iter().all(|v| v));
    // Signed X-normal/Z-tangential evolution cannot be supplied by pressure.
    for result in [normal, half] {
        assert!(result.x_z_grid_change > r(1, 2500));
        assert!(result.x_z_stationary_lower > r(1, 2500));
    }
}
