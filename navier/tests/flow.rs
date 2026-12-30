//! The fast incompressible solver against exact solutions, its own invariants,
//! and the certified solver.
use navier::flow::{
    Cells, Domain, Faces, Flow, FlowError, Length, Side, StepError, TimeStep, Viscosity, WallSpeed,
};
use num_rational::BigRational;

#[path = "flow/accuracy.rs"]
mod accuracy;
#[path = "flow/body_force.rs"]
mod body_force;
#[path = "flow/cases.rs"]
mod cases;
#[path = "flow/cavity.rs"]
mod cavity;
#[path = "flow/cell.rs"]
mod cell;
#[cfg(feature = "simulation")]
#[path = "flow/certified.rs"]
mod certified;
#[cfg(feature = "io")]
#[path = "flow/checkpoint.rs"]
mod checkpoint;
#[path = "flow/clock.rs"]
mod clock;
#[path = "flow/convection.rs"]
mod convection;
#[path = "flow/cylinder.rs"]
mod cylinder;
#[path = "flow/diagnostics.rs"]
mod diagnostics;
#[path = "flow/drag.rs"]
mod drag;
#[path = "flow/fork.rs"]
mod fork;
#[path = "flow/heat.rs"]
mod heat;
#[path = "flow/initial.rs"]
mod initial;
#[path = "flow/invariants.rs"]
mod invariants;
#[path = "flow/ledger.rs"]
mod ledger;
#[path = "flow/line.rs"]
mod line;
#[path = "flow/oscillation.rs"]
mod oscillation;
#[cfg(feature = "io")]
#[path = "flow/paraview.rs"]
mod paraview;
#[path = "flow/refusals.rs"]
mod refusals;
#[path = "flow/sampling.rs"]
mod sampling;
#[path = "flow/scalar.rs"]
mod scalar;
#[path = "flow/source.rs"]
mod source;
#[path = "flow/step_limit.rs"]
mod step_limit;
#[path = "flow/trace.rs"]
mod trace;
#[path = "flow/volume.rs"]
mod volume;
#[path = "flow/walls.rs"]
mod walls;

fn viscosity(value: f64) -> Viscosity {
    Viscosity::new(value).unwrap()
}

fn length(value: f64) -> Length {
    Length::new(value).unwrap()
}

fn speed(value: f64) -> WallSpeed {
    WallSpeed::new(value).unwrap()
}

/// Every velocity value, component by component, without ghosts.
fn values<const D: usize>(flow: &Flow<D>) -> Vec<f64> {
    let rows = flow.velocity().faces().rows();
    rows.flat_map(|(_, row)| row.iter().copied()).collect()
}

/// The bits of the state: velocity, time and step number.
fn bits<const D: usize>(flow: &Flow<D>) -> Vec<u64> {
    let clock = [flow.time().to_bits(), flow.steps()];
    let scalar = flow.scalar().map_or(&[][..], Cells::values);
    values(flow)
        .iter()
        .chain(scalar)
        .map(|u| u.to_bits())
        .chain(clock)
        .collect()
}

/// A new directory, removed when dropped.
#[cfg(feature = "io")]
struct Directory(std::path::PathBuf);

#[cfg(feature = "io")]
impl Directory {
    /// Not one that exists, which another process may be using. The path has no links.
    fn new(name: &str) -> Self {
        let mut number = 0;
        loop {
            let name = format!("{name}-{}-{number}", std::process::id());
            let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
            match std::fs::create_dir(&path) {
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => number += 1,
                made => return Self(made.and_then(|()| path.canonicalize()).unwrap()),
            }
        }
    }

    /// The names of all files, in order.
    fn names(&self) -> Vec<String> {
        let entries = std::fs::read_dir(&self.0).unwrap();
        let name = |entry: std::io::Result<std::fs::DirEntry>| entry.unwrap().file_name();
        let mut names: Vec<_> = entries.map(|e| name(e).into_string().unwrap()).collect();
        names.sort();
        names
    }
}

#[cfg(feature = "io")]
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn largest(values: impl IntoIterator<Item = f64>) -> f64 {
    values.into_iter().fold(0.0, |most, v| {
        if most.is_nan() || v.is_nan() {
            f64::NAN
        } else {
            most.max(v.abs())
        }
    })
}

/// The largest divergence of any cell, by its definition.
fn largest_divergence<const D: usize>(flow: &Flow<D>) -> f64 {
    let (faces, layout) = (flow.velocity().faces(), flow.velocity().layout());
    let (cells, spacing) = (layout.cells(), layout.spacing());
    largest((0..cells.iter().product()).map(|mut cell: usize| {
        let index = cells.map(|n| (cell % n, cell /= n).0);
        let through = |a: usize| {
            // Past the last cell comes the first face again. Between walls it
            // stands in for the upper wall: nothing passes through either.
            let mut above = index;
            above[a] = (index[a] + 1) % cells[a];
            let [lower, upper] = [index, above].map(|face| faces.get(a, face).unwrap());
            (1.0 / spacing[a]) * (upper - lower)
        };
        (0..D).map(through).sum()
    }))
}

fn finite_word() -> impl proptest::strategy::Strategy<Value = f64> {
    use proptest::prelude::*;
    (any::<bool>(), 0..=f64::MAX.to_bits()).prop_map(|(negative, bits)| {
        let value = f64::from_bits(bits);
        if negative { -value } else { value }
    })
}

fn rational(x: f64) -> BigRational {
    BigRational::from_float(x).unwrap()
}

/// A rounding cell includes a midpoint exactly when its significand is even.
/// The virtual encoding after MAX stands for 2^1024.
fn rounds_to(value: BigRational, result: f64) -> bool {
    if result.is_nan() || result.is_sign_negative() != (value < rational(0.0)) {
        return false;
    }
    let twice = if result.is_sign_negative() {
        -value
    } else {
        value
    } * rational(2.0);
    let overflow = rational(f64::MAX) + rational(2.0_f64.powi(971));
    let x = result.abs();
    if x.is_infinite() {
        return twice >= rational(f64::MAX) + overflow;
    }
    let bottom = rational(x.next_down()) + rational(x);
    let top = rational(x) + BigRational::from_float(x.next_up()).unwrap_or(overflow);
    if x.to_bits() & 1 == 0 {
        bottom <= twice && twice <= top
    } else {
        bottom < twice && twice < top
    }
}

fn root_mean_square(differences: impl ExactSizeIterator<Item = f64>) -> f64 {
    let n = differences.len() as f64;
    (differences.map(|d| d * d).sum::<f64>() / n).sqrt()
}

/// From `exact` to the velocity at every face.
fn errors<const D: usize>(flow: &Flow<D>, exact: impl Fn(usize, [f64; D]) -> f64) -> Vec<f64> {
    let exact = Faces::sample(flow.velocity().layout(), exact).unwrap();
    let exact = exact.rows().flat_map(|(_, row)| row);
    values(flow).iter().zip(exact).map(|(u, e)| u - e).collect()
}

/// Values in `[-1, 1)` with no smoothness at all, the same for the same seed.
fn noise<const D: usize>(seed: u64) -> impl FnMut(usize, [f64; D]) -> f64 {
    let mut state = seed;
    move |_, _| {
        // SplitMix64.
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) >> 11) as f64 / (1_u64 << 52) as f64 - 1.0
    }
}
