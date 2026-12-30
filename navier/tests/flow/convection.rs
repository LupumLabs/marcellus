//! Natural convection against the theory of its onset and published heat transfer.
use std::f64::consts::PI;

use navier::flow::Wall;

use super::*;

/// A fluid of Prandtl number `prandtl` in units of the height and the free-fall speed,
/// so that the two walls across `axis` hold 0.5 and -0.5 and buoyancy is the scalar
/// itself. The other walls insulate.
fn heated(
    domain: Domain<2>,
    cells: [usize; 2],
    [rayleigh, prandtl]: [f64; 2],
    axis: usize,
    start: impl FnMut([f64; 2]) -> f64,
) -> Flow<2> {
    let side = |a, wall| match wall {
        _ if a != axis => Side::Insulated,
        Wall::Lower => Side::Held(0.5),
        Wall::Upper => Side::Held(-0.5),
    };
    Flow::at_rest(domain, cells, viscosity((prandtl / rayleigh).sqrt()))
        .unwrap()
        .with_scalar(1.0 / (rayleigh * prandtl).sqrt(), side, start)
        .unwrap()
        .with_buoyancy([0.0, 1.0])
        .unwrap()
}

/// A layer twice as long as it is high, warm below, with a ripple that starts two rolls.
fn layer(n: usize, rayleigh: f64, ripple: f64) -> Flow<2> {
    let domain = Domain::couette([2.0, 1.0], speed(0.0)).unwrap();
    let start = |[x, y]: [f64; 2]| 0.5 - y + ripple * (PI * x).cos() * (PI * y).sin();
    heated(domain, [2 * n, n], [rayleigh, 1.0], 1, start)
}

/// The rate at which weak rolls grow on `n` cells of height once the others are gone.
fn growth(n: usize, rayleigh: f64) -> f64 {
    let mut flow = layer(n, rayleigh, 1e-6);
    let [early, late] = [40.0, 50.0].map(|time| {
        flow.run_until(time, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
        flow.kinetic_energy().sqrt()
    });
    (late / early).ln() / 10.0
}

/// The Rayleigh number at which they neither grow nor decay, by the secant method.
fn onset(n: usize) -> f64 {
    let [mut last, mut next] = [1600.0, 1800.0].map(|rayleigh| (rayleigh, growth(n, rayleigh)));
    assert!(last.1 < 0.0 && next.1 > 0.0, "{last:?} {next:?}");
    for _ in 0..3 {
        let rayleigh = next.0 - next.1 * (next.0 - last.0) / (next.1 - last.1);
        (last, next) = (next, (rayleigh, growth(n, rayleigh)));
    }
    assert!(next.1.abs() < 1e-7, "{next:?}");
    next.0
}

/// Rolls as wide as they are high start at a Rayleigh number of 1707.9223, from the
/// determinant of the linear problem.
#[test]
fn convection_starts_at_the_critical_rayleigh_number() {
    let [coarse, fine] = [16, 32].map(onset);
    let limit = fine + (fine - coarse) / 3.0;
    println!("onset {coarse:.3} {fine:.3}, limit {limit:.3}");
    assert!((limit / 1707.9223 - 1.0).abs() < 3e-4, "{coarse} {fine}");
}

/// Supercritical Rayleigh-Benard rolls enhance heat transfer above conduction, grow with
/// Rayleigh number, and balance lower and upper wall fluxes at steady state.
#[test]
fn rolls_enhance_heat_transfer_monotonically_and_conserve_wall_flux() {
    let run = |rayleigh: f64| {
        let mut flow = layer(16, rayleigh, 0.1);
        flow.run_until(40.0, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
        let nu = flow.nusselt(1).unwrap();
        let lower = flow.scalar_flux(1, Wall::Lower).unwrap();
        let upper = flow.scalar_flux(1, Wall::Upper).unwrap();
        assert!(lower > 0.0 && upper < 0.0, "{lower} {upper}");
        assert!(
            (lower + upper).abs() < 1e-3 * lower.abs(),
            "Ra {rayleigh}: fluxes {lower} {upper}"
        );
        nu
    };
    let nu_2500 = run(2500.0);
    let nu_5000 = run(5000.0);
    assert!((1.35..1.65).contains(&nu_2500), "Nu(2500)={nu_2500}");
    assert!((1.95..2.35).contains(&nu_5000), "Nu(5000)={nu_5000}");
    assert!(nu_5000 > nu_2500 + 0.4, "{nu_2500} {nu_5000}");
}

/// A side-heated square cavity at Ra = 1e4 develops convective heat transfer above twice
/// conduction and balances opposite wall fluxes.
#[test]
fn side_heated_cavity_enhances_heat_transfer() {
    let square = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
    let mut flow = heated(square, [16, 16], [1e4, 0.71], 0, |[x, _]| 0.5 - x);
    flow.run_until(30.0, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
    let nu = flow.nusselt(0).unwrap();
    assert!((2.1..2.5).contains(&nu), "Nu={nu}");
    let hot = flow.scalar_flux(0, Wall::Lower).unwrap();
    let cold = flow.scalar_flux(0, Wall::Upper).unwrap();
    assert!(hot > 0.0 && cold < 0.0, "{hot} {cold}");
    assert!((hot + cold).abs() < 1e-3 * hot.abs(), "{hot} {cold}");
}

/// The Nusselt number at `end`, by when it has settled.
fn steady_heat(flow: &mut Flow<2>, axis: usize, end: f64) -> f64 {
    let [before, after] = [0.8 * end, end].map(|time| {
        flow.run_until(time, TimeStep::Cfl(1.0), |_, _| {}).unwrap();
        flow.nusselt(axis).unwrap()
    });
    println!("settled to {:e}", after / before - 1.0);
    assert!((after / before - 1.0).abs() < 1e-6, "{before} {after}");
    after
}

/// Steady rolls at a Prandtl number of 1: Wen, Goluskin and Doering, J. Fluid Mech. 933,
/// R4 (2022), table 1S, by a spectral method.
#[test]
#[ignore = "a minute; cargo test --release --test flow convection -- --ignored --nocapture"]
fn rolls_carry_the_published_heat() {
    for (rayleigh, published, end) in [
        (2000.0, 1.212037, 240.0),
        (3000.0, 1.663162, 80.0),
        (5000.0, 2.111714, 80.0),
        (10_000.0, 2.648664, 80.0),
    ] {
        let run = |n: usize| {
            let mut flow = layer(n, rayleigh, 0.1);
            let heat = steady_heat(&mut flow, 1, end);
            // What one plate gives the other takes.
            let fluxes = [Wall::Lower, Wall::Upper].map(|wall| flow.scalar_flux(1, wall).unwrap());
            assert!((fluxes[0] / fluxes[1] + 1.0).abs() < 1e-12, "{fluxes:?}");
            heat
        };
        let [coarse, fine] = [32, 64].map(run);
        let limit = fine + (fine - coarse) / 3.0;
        println!("Ra {rayleigh}: {coarse:.6} {fine:.6}, limit {limit:.6}, published {published}");
        assert!((limit / published - 1.0).abs() < 2e-5);
    }
}

/// Air in a square between a warm and a cold side: Le Quéré's and Hortmann's values,
/// which refine de Vahl Davis, Int. J. Numer. Methods Fluids 3, 249 (1983).
#[test]
#[ignore = "ten seconds; cargo test --release --test flow convection -- --ignored --nocapture"]
fn a_side_heated_square_carries_the_published_heat() {
    for (rayleigh, published, end) in [(1e4, 2.245, 60.0), (1e5, 4.522, 100.0)] {
        let run = |n: usize| {
            let square = Domain::cavity([1.0; 2], speed(0.0)).unwrap();
            let mut flow = heated(square, [n, n], [rayleigh, 0.71], 0, |[x, _]| 0.5 - x);
            steady_heat(&mut flow, 0, end)
        };
        let [coarse, fine] = [32, 64].map(run);
        let limit = fine + (fine - coarse) / 3.0;
        println!("Ra {rayleigh}: {coarse:.6} {fine:.6}, limit {limit:.6}, published {published}");
        assert!((limit / published - 1.0).abs() < 2e-4);
    }
}
