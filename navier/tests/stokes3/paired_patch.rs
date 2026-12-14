//! Test-owned paired observations of two actual histories; no field transfer.
use super::{limits, operator, patch_traction::oracle};
use navier::cartesian::{
    Axis3, PatchOrientation3, PatchTraction3, PatchTraction3Limits, PeriodicPatch3,
    PeriodicStokes3, RadauTransport3Forcing, RadauTransport3Limits, RadauTransport3Stage,
    RationalTurn3, Stokes3Budget, StokesState3, TurnSpan3,
};
use num_rational::BigRational as R;
use oracle::r;
#[path = "paired_patch/continuum.rs"]
mod continuum;
#[path = "paired_patch/reference.rs"]
mod reference;
use reference::{Age, Decision};

const DT: f64 = 1.0 / 128.0;
const STEPS: u64 = 12;
const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
struct Work {
    native: Stokes3Budget,
    scalar_operations: u64,
}
impl Work {
    fn new() -> Self {
        Self {
            native: Stokes3Budget::new(100_000_000),
            scalar_operations: 0,
        }
    }
    fn rounded(&mut self, coarse: [f64; 3], fine: [f64; 3]) -> Result<[f64; 3], PairError> {
        self.scalar_operations = self
            .scalar_operations
            .checked_add(9)
            .ok_or(PairError::Budget)?;
        if self.scalar_operations > 128 {
            return Err(PairError::Budget);
        }
        let mut result = [0.0; 3];
        for i in 0..3 {
            let difference = fine[i] - coarse[i];
            let third = difference / 3.0;
            result[i] = fine[i] + third;
            if !difference.is_finite() || !third.is_finite() || !result[i].is_finite() {
                return Err(PairError::Arithmetic);
            }
        }
        Ok(result)
    }
}
#[derive(Debug, PartialEq, Eq)]
enum PairError {
    Schedule,
    Query,
    Units,
    Time,
    Step,
    Grid,
    Arithmetic,
    Budget,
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
struct History<'a> {
    state: StokesState3<'a>,
    force: Vec<f64>,
    original_pressure: Vec<f64>,
    solve_seconds: f64,
    solve_operations: u64,
}
impl<'a> History<'a> {
    // Test-private factory: callers supply neither initial data nor forcing.
    // Every history uses this one checked problem and advance() fixes DT.
    fn new(op: &'a PeriodicStokes3) -> Self {
        oracle::assert_fixture();
        assert_eq!(op.grid().lengths(), oracle::LENGTHS);
        assert_eq!(
            op.viscosity(),
            oracle::VISCOSITY[0] as f64 / oracle::VISCOSITY[1] as f64
        );
        let (u, p, force) = oracle::samples(op.grid().shape());
        oracle::assert_stationary_forcing(op.grid().shape(), &force);
        Self {
            state: op.state(u, p.clone(), 0.0).unwrap(),
            force,
            original_pressure: p,
            solve_seconds: 0.0,
            solve_operations: 0,
        }
    }
    fn advance(&mut self, work: &mut Work) {
        let clock = std::time::Instant::now();
        let before = work.native.remaining();
        let op = self.state.current().velocity().operator();
        let expected = self.state.current().step() + 1;
        assert!(expected <= STEPS);
        let forcing = RadauTransport3Forcing::new(
            op.force(self.force.clone()).unwrap(),
            op.force(self.force.clone()).unwrap(),
        );
        let prepared = self
            .state
            .prepare_radau_transport(forcing, DT, policy(op), &mut work.native)
            .unwrap();
        let receipt = prepared.receipt();
        assert_eq!(receipt.times().endpoint, expected as f64 * DT);
        assert_eq!(receipt.times().endpoint_rounding, 0.0);
        for stage in [
            RadauTransport3Stage::OneThird,
            RadauTransport3Stage::Endpoint,
        ] {
            assert_eq!(receipt.forcing().at(stage).as_slice(), self.force);
        }
        assert!(receipt.operations() <= receipt.cost().worst_case_operations);
        prepared.commit();
        self.solve_operations += before - work.native.remaining();
        self.solve_seconds += clock.elapsed().as_secs_f64();
    }
    fn sample<'f>(&'f self, axis: Axis3, work: &mut Work) -> Sample<'f, 'a> {
        self.sample_query(patch(axis), work)
    }
    fn sample_query<'f>(&'f self, query: PeriodicPatch3, work: &mut Work) -> Sample<'f, 'a> {
        let actual = self
            .state
            .current()
            .stress_flux()
            .patch_traction(query, resources(), &mut work.native)
            .unwrap();
        assert!(std::ptr::eq(actual.frame(), self.state.current()));
        Sample { actual }
    }
    fn adverse(&self, axis: Axis3, work: &mut Work) -> [f64; 3] {
        // Deliberate evolved-velocity/original-P control, with no NS step claim.
        let frame = self.state.current();
        let op = frame.velocity().operator();
        let control = op
            .state(
                frame.velocity().as_slice().to_vec(),
                self.original_pressure.clone(),
                frame.time(),
            )
            .unwrap();
        control
            .current()
            .stress_flux()
            .patch_traction(patch(axis), resources(), &mut work.native)
            .unwrap()
            .centers()
    }
}
struct Sample<'f, 'a> {
    actual: PatchTraction3<'f, 'a>,
}
struct Paired<'b, 'f, 'a> {
    coarse: &'b Sample<'f, 'a>,
    fine: &'b Sample<'f, 'a>,
    centers: [f64; 3],
    age: Age,
}
impl<'b, 'f, 'a> Paired<'b, 'f, 'a> {
    fn new(
        coarse: &'b Sample<'f, 'a>,
        fine: &'b Sample<'f, 'a>,
        work: &mut Work,
    ) -> Result<Self, PairError> {
        Self::for_query(coarse, fine, patch(coarse.actual.patch().axis()), work)
    }
    fn for_query(
        coarse: &'b Sample<'f, 'a>,
        fine: &'b Sample<'f, 'a>,
        expected_query: PeriodicPatch3,
        work: &mut Work,
    ) -> Result<Self, PairError> {
        let c = coarse.actual.frame();
        let f = fine.actual.frame();
        let cg = c.velocity().operator().grid();
        let fg = f.velocity().operator().grid();
        if coarse.actual.patch() != fine.actual.patch() || coarse.actual.patch() != expected_query {
            return Err(PairError::Query);
        }
        if cg.lengths().map(f64::to_bits) != fg.lengths().map(f64::to_bits)
            || cg.lengths() != oracle::LENGTHS
            || c.velocity().operator().viscosity().to_bits()
                != f.velocity().operator().viscosity().to_bits()
        {
            return Err(PairError::Units);
        }
        if f.time().to_bits() != c.time().to_bits() {
            return Err(PairError::Time);
        }
        if f.step() != c.step() {
            return Err(PairError::Step);
        }
        let age = [Age::Comparison, Age::HeldOut]
            .into_iter()
            .find(|a| a.step() == c.step() && a.time().to_bits() == c.time().to_bits())
            .ok_or(PairError::Schedule)?;
        if cg
            .shape()
            .into_iter()
            .zip(fg.shape())
            .any(|(a, b)| a.checked_mul(2) != Some(b))
        {
            return Err(PairError::Grid);
        }
        if c.pressure().as_slice()[0] != 0.0 || f.pressure().as_slice()[0] != 0.0 {
            return Err(PairError::Units);
        }
        let centers = work.rounded(coarse.actual.centers(), fine.actual.centers())?;
        Ok(Self {
            coarse,
            fine,
            centers,
            age,
        })
    }
}
struct Row {
    paired: [Decision; 3],
    closer: [bool; 3],
    adverse: [Decision; 3],
    xz_lower: R,
}
fn observe(coarse: &History<'_>, fine: &History<'_>, work: &mut Work, initial_xz: f64) -> Row {
    let mut decisions = [Decision::ValidWide; 3];
    let mut closer = [false; 3];
    let mut adverse = [Decision::ValidWide; 3];
    let mut xz_lower = r(0, 1);
    for axis in AXES {
        let i = axis.index();
        let c = coarse.sample(axis, work);
        let f = fine.sample(axis, work);
        let pair = Paired::new(&c, &f, work).unwrap();
        let target = reference::target(pair.age, i);
        let raw_c = c.actual.centers();
        let raw_f = f.actual.centers();
        decisions[i] = reference::decision(pair.centers, &target);
        closer[i] = reference::closer(raw_f, pair.centers, &target);
        let ac = coarse.adverse(axis, work);
        let af = fine.adverse(axis, work);
        let ap = work.rounded(ac, af).unwrap();
        adverse[i] = reference::decision(ap, &target);
        for j in 0..3 {
            if j != i {
                assert_eq!(raw_c[j].to_bits(), ac[j].to_bits());
                assert_eq!(raw_f[j].to_bits(), af[j].to_bits());
            }
        }
        let (lo, hi) = reference::distance(pair.centers, &target.finite);
        eprintln!(
            "STOKES3_PAIRED_DECISION cell={} time={:016x} step={} axis={axis:?} coarse={:?} fine={:?} paired={:?} adverse={:?} closer_fine={} squared=[{lo},{hi}] ball={}",
            pair.age.cell(),
            pair.coarse.actual.frame().time().to_bits(),
            pair.fine.actual.frame().step(),
            reference::decision(raw_c, &target),
            reference::decision(raw_f, &target),
            decisions[i],
            adverse[i],
            closer[i],
            target.ball
        );
        eprintln!(
            "STOKES3_PAIRED_WORDS cell={} axis={axis:?} coarse={:?} fine={:?} paired={:?} adverse={:?}",
            pair.age.cell(),
            raw_c.map(f64::to_bits),
            raw_f.map(f64::to_bits),
            pair.centers.map(f64::to_bits),
            ap.map(f64::to_bits)
        );
        if axis == Axis3::X {
            // The private history factory binds the original forcing and data.
            // Compare this run's gauge-corrected word with the report interval
            // at its admitted age. Archive identity is logged separately.
            assert_eq!(
                c.actual.frame().velocity().operator().grid().shape(),
                [9, 10, 11]
            );
            assert_eq!(
                f.actual.frame().velocity().operator().grid().shape(),
                [18, 20, 22]
            );
            continuum::check_x_normal(
                pair.age,
                continuum::Words {
                    coarse: raw_c[i].to_bits(),
                    fine: raw_f[i].to_bits(),
                    paired: pair.centers[i].to_bits(),
                    adverse: ap[i].to_bits(),
                },
            );
            let (lo, hi) = reference::signed(pair.centers[2], &target.stationary[2]);
            xz_lower = lo.clone();
            let grid = R::from_float(pair.centers[2]).unwrap() - R::from_float(initial_xz).unwrap();
            let csign = reference::signed(raw_c[2], &target.stationary[2]);
            let fsign = reference::signed(raw_f[2], &target.stationary[2]);
            eprintln!(
                "STOKES3_PAIRED_XZ cell={} paired_stationary=[{lo},{hi}] paired_initial={grid} coarse_stationary=[{},{}] fine_stationary=[{},{}]",
                pair.age.cell(),
                csign.0,
                csign.1,
                fsign.0,
                fsign.1
            );
        }
    }
    Row {
        paired: decisions,
        closer,
        adverse,
        xz_lower,
    }
}

#[test]
fn fixed_rounding_and_one_euclidean_ball() {
    let mut work = Work::new();
    let c = f64::from_bits(0x3f9cc06f055d6027);
    let f = f64::from_bits(0x3f96b275476698f2);
    assert_eq!(
        work.rounded([c; 3], [f; 3]).unwrap()[0].to_bits(),
        0x3f94adccb2bf0136
    );
    assert_ne!(((4.0 * f - c) / 3.0).to_bits(), 0x3f94adccb2bf0136);
    let zero = std::array::from_fn(|_| (r(0, 1), r(0, 1)));
    let point = [
        (r(3, 5000), r(3, 5000)),
        (r(4, 5000), r(4, 5000)),
        (r(0, 1), r(0, 1)),
    ];
    let mut target = reference::Target {
        finite: point,
        ball: r(1, 1000),
        stationary: zero,
    };
    assert_eq!(reference::decision([0.0; 3], &target), Decision::Meets);
    target.ball = r(1001, 1_000_000);
    assert_eq!(reference::decision([0.0; 3], &target), Decision::ValidWide);
    assert_eq!(
        work.rounded([-f64::MAX; 3], [f64::MAX; 3]),
        Err(PairError::Arithmetic)
    );
}

#[test]
#[ignore = "explicit release: one paired Radau history, comparison and held-out endpoint"]
fn paired_comparison_and_holdout() {
    let clock = std::time::Instant::now();
    let co = operator([9, 10, 11], oracle::LENGTHS, 0.05);
    let fi = operator([18, 20, 22], oracle::LENGTHS, 0.05);
    let mut coarse = History::new(&co);
    let mut fine = History::new(&fi);
    let mut work = Work::new();
    let c0 = coarse.sample(Axis3::X, &mut work);
    let f0 = fine.sample(Axis3::X, &mut work);
    assert!(matches!(
        Paired::new(&c0, &f0, &mut work),
        Err(PairError::Schedule)
    ));
    let initial = work
        .rounded(c0.actual.centers(), f0.actual.centers())
        .unwrap()[2];
    drop(c0);
    drop(f0);
    let mut rows = Vec::new();
    let mut observation_seconds = 0.0;
    for step in 1..=STEPS {
        coarse.advance(&mut work);
        fine.advance(&mut work);
        if step == 8 || step == 12 {
            let observe_clock = std::time::Instant::now();
            let row = observe(&coarse, &fine, &mut work, initial);
            observation_seconds += observe_clock.elapsed().as_secs_f64();
            rows.push(row);
            eprintln!(
                "STOKES3_PAIRED_COST step={step} whole_seconds={:.6} coarse_solve={:.6} fine_solve={:.6} observations={observation_seconds:.6} coarse_ops={} fine_ops={} total_native_ops={} scalar_ops={} remaining={}",
                clock.elapsed().as_secs_f64(),
                coarse.solve_seconds,
                fine.solve_seconds,
                coarse.solve_operations,
                fine.solve_operations,
                100_000_000 - work.native.remaining(),
                work.scalar_operations,
                work.native.remaining()
            );
        }
    }
    assert_eq!(rows.len(), 2);
    assert_eq!(work.scalar_operations, 117);
    // This established comparison is strictly stronger than a tighter upper bound.
    // It uses one shared target set, never two independent uncertainty balls.
    for row in rows {
        assert_eq!(row.closer, [true; 3]);
        assert_eq!(row.paired, [Decision::Meets; 3]);
        assert_eq!(row.adverse, [Decision::Misses; 3]);
        assert!(row.xz_lower > r(1, 2500));
    }
}

#[path = "paired_patch/translated.rs"]
mod translated;
