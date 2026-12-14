//! Compare signed mean enstrophy changes at the original endpoint time.
//! The closed-form initial derivatives refer to the ideal trigonometric
//! field in the continuum and on the MAC stencil. The steps and reported
//! rates use the actual stored binary64 data.

use super::*;
use navier::cartesian::{CenteredEnstrophy3, CenteredTransport3Limits, StokesState3};

struct CenteredReading {
    rates: CenteredEnstrophy3,
    operations: u64,
    iterations: usize,
}

struct Comparison {
    side: usize,
    label: &'static str,
    initial_rate: f64,
    donor: budget::Reading,
    centered: CenteredReading,
    half: [CenteredReading; 2],
}

impl Comparison {
    fn two_half_steps(&self) -> f64 {
        0.5 * (self.half[0].rates.change + self.half[1].rates.change)
    }
}

fn centered_limits(cells: usize) -> CenteredTransport3Limits {
    CenteredTransport3Limits {
        endpoint: Stokes3Limits {
            workspace_values: 128 * cells + 32_768,
            momentum: 1e-10,
            ..transport_limits(cells).linear
        },
        max_iterations: 12,
        outgoing_cfl: 0.25,
        source_divergence: 1e-10,
        divergence_inheritance: 1e-11,
        momentum_drift: 1e-8,
        residual_work: 1e-7,
        divergence_work: 1e-7,
        pressure_work: 1e-7,
        temporal_loss: 0.025 * TAU.powi(3),
    }
}

fn centered_step(
    state: &mut StokesState3<'_>,
    timestep: f64,
    work: &mut Stokes3Budget,
) -> Result<CenteredReading, Box<dyn Error>> {
    let op = state.current().velocity().operator();
    let force = op.force(vec![0.0; op.grid().face_count()])?;
    let outcome = state
        .prepare_centered_transport(force, timestep, centered_limits(op.grid().cells()), work)?
        .commit();
    let rates = outcome.enstrophy_rates()?;
    if rates.force != 0.0
        || rates.diffusion >= 0.0
        || rates.backward_euler >= 0.0
        || rates.residual.abs() > RATE_TOLERANCE
        || rates.defect.abs() > RATE_TOLERANCE
    {
        return Err(io::Error::other(format!(
            "centered enstrophy ledger failed at {:?}, dt={timestep} with {rates:?}",
            op.grid().shape()
        ))
        .into());
    }
    Ok(CenteredReading {
        rates,
        operations: outcome.receipt().operations(),
        iterations: outcome.receipt().iterations().len(),
    })
}

fn compare(
    op: &PeriodicStokes3,
    velocity: &[f64],
    label: &'static str,
    initial_stretching: f64,
    work: &mut Stokes3Budget,
) -> Result<Comparison, Box<dyn Error>> {
    let side = op.grid().shape()[0];
    let donor = budget::observe(op, velocity, STEP_SECONDS, work)?;
    let new_state = || op.state(velocity.to_vec(), vec![0.0; op.grid().cells()], 0.0);
    let mut full_step = new_state()?;
    let centered = centered_step(&mut full_step, STEP_SECONDS, work)?;
    let mut half_steps = new_state()?;
    let half = [
        centered_step(&mut half_steps, STEP_SECONDS / 2.0, work)?,
        centered_step(&mut half_steps, STEP_SECONDS / 2.0, work)?,
    ];
    let comparison = Comparison {
        side,
        label,
        initial_rate: initial_stretching + initial_diffusion_rate(side),
        donor,
        centered,
        half,
    };
    if comparison.donor.end != STEP_SECONDS
        || full_step.current().time() != STEP_SECONDS
        || half_steps.current().time() != STEP_SECONDS
        || (comparison.donor.stretching - initial_stretching).abs() > RATE_TOLERANCE
    {
        return Err(
            io::Error::other(format!("{side}³ {label} source or clock check failed")).into(),
        );
    }
    let centered = comparison.centered.rates.change;
    let refined = comparison.two_half_steps();
    if comparison.donor.rates.change >= 0.0
        || centered * comparison.initial_rate <= 0.0
        || refined * comparison.initial_rate <= 0.0
        || (centered - refined).abs() >= 0.005
    {
        return Err(io::Error::other(format!("{side}³ {label} signed rate check failed")).into());
    }
    Ok(comparison)
}

pub(super) fn run() -> Result<(), Box<dyn Error>> {
    let mut work = Stokes3Budget::new(WORK_CREDITS);
    let mut comparisons = Vec::new();
    for side in [8, 16] {
        let op = operator(side, ENSTROPHY_VISCOSITY)?;
        let [original, reversed] = signed_source(&op);
        let h = TAU / side as f64;
        let stretching = CONTINUUM_INITIAL * sinc(h).powi(3);
        comparisons.push(compare(&op, &original, "u", stretching, &mut work)?);
        comparisons.push(compare(&op, &reversed, "-u", -stretching, &mut work)?);
    }
    let (coarse, fine) = comparisons.split_at(2);
    for ((coarse, fine), reference) in coarse.iter().zip(fine).zip(CONTINUUM_DERIVATIVES) {
        if (fine.centered.rates.change - reference).abs()
            >= (coarse.centered.rates.change - reference).abs()
        {
            return Err(io::Error::other(
                "the refined centered rates moved away from the initial derivative",
            )
            .into());
        }
    }

    println!("Unforced periodic flow   ν={ENSTROPHY_VISCOSITY} m²/s   t=0 to {STEP_SECONDS:.9} s");
    println!("Enstrophy is half the cell mean squared centered curl. Rates are in s^-3.");
    println!(
        "Continuum initial derivative   u {:+.9}   -u {:+.9}",
        CONTINUUM_DERIVATIVES[0], CONTINUUM_DERIVATIVES[1]
    );
    println!(
        "Grid Field   Source stretching     Initial MAC       Donor change   Centered change    Two half steps   Extrapolated rate"
    );
    for row in &comparisons {
        let half = row.two_half_steps();
        let estimate = 2.0 * half - row.centered.rates.change;
        println!(
            "{:>2}³ {:>4}   {:+17.9}   {:+13.9}   {:+16.9}   {:+15.9}   {half:+15.9}   {estimate:+15.9}",
            row.side,
            row.label,
            row.donor.stretching,
            row.initial_rate,
            row.donor.rates.change,
            row.centered.rates.change,
        );
    }
    println!(
        "The MAC and continuum derivatives refer to t=0. Both half steps together reach the original endpoint."
    );
    println!(
        "The empirical time estimate is twice the two-half-step rate minus the single centered-step rate."
    );

    println!("\nFull-step advection, diffusion and temporal contributions [s^-3]");
    println!(
        "Grid Field Method              Advection       Diffusion       FE square       BE square"
    );
    for row in &comparisons {
        let donor = row.donor.rates;
        let centered = row.centered.rates;
        println!(
            "{:>2}³ {:>4}   donor-cell     {:+14.9}  {:+14.9}  {:+14.9}  {:+14.9}",
            row.side,
            row.label,
            donor.transport,
            donor.diffusion,
            donor.forward_euler,
            donor.backward_euler,
        );
        println!(
            "{:>2}³ {:>4}   centered BE    {:+14.9}  {:+14.9}  {:>14}  {:+14.9}",
            row.side,
            row.label,
            centered.advection,
            centered.diffusion,
            "n/a",
            centered.backward_euler,
        );
    }

    println!("\nSolver work [credits] and centered nonlinear iterations");
    println!("Grid Field        Donor     Centered   Iterations   Two half steps   Iterations");
    for row in &comparisons {
        println!(
            "{:>2}³ {:>4}   {:>10}   {:>10}   {:>10}   {:>14}   {:>10}",
            row.side,
            row.label,
            row.donor.operations,
            row.centered.operations,
            row.centered.iterations,
            row.half[0].operations + row.half[1].operations,
            row.half[0].iterations + row.half[1].iterations,
        );
    }
    Ok(())
}
