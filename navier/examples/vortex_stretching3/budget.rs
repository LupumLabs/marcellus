//! The centered part of the donor flux is even under velocity negation.
//! Its work against the source curl is odd. The jump term of the donor flux
//! has the opposite parity, so its work survives in the even part.
//! Take these combinations on the linear predictor rate before adding the
//! forward-Euler square. For this source, discrete phase orthogonality gives
//! the same odd rate as the instantaneous signed stretching diagnostic.

use super::*;
use navier::cartesian::MomentumEnstrophy3;

pub(super) struct Reading {
    pub(super) rates: MomentumEnstrophy3,
    pub(super) stretching: f64,
    pub(super) operations: u64,
    start: f64,
    pub(super) end: f64,
}

pub(super) fn observe(
    operator: &PeriodicStokes3,
    velocity: &[f64],
    dt: f64,
    work: &mut Stokes3Budget,
) -> Result<Reading, Box<dyn Error>> {
    let grid = operator.grid();
    let cells = grid.cells();
    let mut state = operator.state(velocity.to_vec(), vec![0.0; cells], 0.0)?;
    let force = operator.force(vec![0.0; grid.face_count()])?;
    let outcome = state
        .prepare_momentum_transport(force, dt, transport_limits(cells), work)?
        .commit();
    let rates = outcome.enstrophy_rates()?;
    if rates.force != 0.0
        || rates.diffusion >= 0.0
        || rates.forward_euler <= 0.0
        || rates.backward_euler >= 0.0
        || rates.residual.abs() > RATE_TOLERANCE
        || rates.defect.abs() > RATE_TOLERANCE
    {
        return Err(io::Error::other(format!(
            "enstrophy ledger failed at {:?}, dt={dt}: {rates:?}",
            grid.shape()
        ))
        .into());
    }
    let source = outcome.previous();
    Ok(Reading {
        rates,
        stretching: source.velocity().mean_vortex_stretching()?,
        operations: outcome.receipt().operations(),
        start: source.time(),
        end: outcome.committed().time(),
    })
}

fn pair(
    operator: &PeriodicStokes3,
    [source, reversed]: &[Vec<f64>; 2],
    dt: f64,
) -> Result<([Reading; 2], [f64; 2]), Box<dyn Error>> {
    let original = observe(operator, source, dt, &mut Stokes3Budget::new(WORK_CREDITS))?;
    let flipped = observe(
        operator,
        reversed,
        dt,
        &mut Stokes3Budget::new(WORK_CREDITS),
    )?;
    let odd = 0.5 * (original.rates.transport - flipped.rates.transport);
    let even = 0.5 * (original.rates.transport + flipped.rates.transport);
    let side = operator.grid().shape()[0];
    let h = TAU / side as f64;
    let expected = CONTINUUM_INITIAL * sinc(h).powi(3);
    if (odd - expected).abs() > RATE_TOLERANCE
        || (original.stretching - expected).abs() > RATE_TOLERANCE
        || (flipped.stretching + expected).abs() > RATE_TOLERANCE
        || even >= 0.0
    {
        return Err(io::Error::other(format!("{side}³ predictor parity check failed")).into());
    }

    let diffusion = initial_diffusion_rate(side);
    let initial_rates = [odd + diffusion, -odd + diffusion];
    println!("\n{side}³  dt={dt:.9} s");
    println!(
        "field   source t [s]  endpoint t [s]       stretching      transport        FE square       diffusion       BE square          change"
    );
    for (label, readout) in [("u", &original), ("-u", &flipped)] {
        let r = &readout.rates;
        println!(
            "{label:>4}   {:>12.9}   {:>12.9}   {:+14.9}  {:+14.9}  {:+14.9}  {:+14.9}  {:+14.9}  {:+14.9}",
            readout.start,
            readout.end,
            readout.stretching,
            r.transport,
            r.forward_euler,
            r.diffusion,
            r.backward_euler,
            r.change
        );
    }
    println!("Odd centered transport {odd:+.9}   Even donor mixing {even:+.9}");
    println!(
        "Discrete initial centered transport plus source viscosity   u {:+.9}   -u {:+.9}",
        initial_rates[0], initial_rates[1]
    );
    Ok(([original, flipped], initial_rates))
}

pub(super) fn run() -> Result<(), Box<dyn Error>> {
    println!("Unforced donor-cell momentum transport, ν={ENSTROPHY_VISCOSITY} m²/s");
    println!("Enstrophy and stretching rates in s^-3");
    println!(
        "Continuum initial reference   u {:+.6}   -u {:+.6}",
        CONTINUUM_DERIVATIVES[0], CONTINUUM_DERIVATIVES[1]
    );
    let coarse = operator(16, ENSTROPHY_VISCOSITY)?;
    let source = signed_source(&coarse);
    let (full, coarse_initial) = pair(&coarse, &source, STEP_SECONDS)?;
    let (half, _) = pair(&coarse, &source, STEP_SECONDS / 2.0)?;
    for (full, half) in full.iter().zip(half) {
        if (full.rates.transport - half.rates.transport).abs() > RATE_TOLERANCE
            || (full.rates.forward_euler - 2.0 * half.rates.forward_euler).abs() > RATE_TOLERANCE
        {
            return Err(io::Error::other("the halved step failed the predictor-rate check").into());
        }
    }

    let fine = operator(32, ENSTROPHY_VISCOSITY)?;
    let ([original, flipped], fine_initial) = pair(&fine, &signed_source(&fine), STEP_SECONDS)?;
    for ((coarse, fine), reference) in coarse_initial
        .into_iter()
        .zip(fine_initial)
        .zip(CONTINUUM_DERIVATIVES)
    {
        if (fine - reference).abs() >= 0.3 * (coarse - reference).abs() {
            return Err(io::Error::other("the discrete initial rate failed refinement").into());
        }
    }
    let flipped_without_fe = flipped.rates.change - flipped.rates.forward_euler;
    if original.rates.change >= -0.4 || flipped_without_fe <= 0.01 {
        return Err(io::Error::other("the fine grid failed the signed enstrophy check").into());
    }
    println!(
        "Fine-grid reversed change after subtracting the FE square   {flipped_without_fe:+.9}"
    );
    Ok(())
}
