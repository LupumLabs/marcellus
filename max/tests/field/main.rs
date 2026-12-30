//! `max::field` against the exact solution of its own scheme and against what it
//! promises to conserve, admit and refuse.
#[cfg(feature = "field-io")]
use std::{env, fs, io, path::PathBuf, process};

use max::Axis;
use max::field::{Domain, Initial, Limits, Maxwell, Medium, Setup, TimeStep};

mod antennas;
#[cfg(feature = "field-io")]
mod checkpoints;
mod invariants;
mod materials;
mod modes;
mod openings;
#[cfg(feature = "field-io")]
mod paraview;
mod physics;
mod ports;
mod refusals;
mod rl;
mod scales;
mod symmetry;

/// A new directory, removed when dropped.
#[cfg(feature = "field-io")]
struct Directory(PathBuf);

#[cfg(feature = "field-io")]
impl Directory {
    /// Not one that exists, which another process may be using.
    fn new(name: &str) -> Self {
        let mut number = 0;
        loop {
            let name = format!("max-{name}-{}-{number}", process::id());
            let path = env::temp_dir().join(name);
            match fs::create_dir(&path) {
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => number += 1,
                made => return made.map(|()| Self(path)).unwrap(),
            }
        }
    }

    fn names(&self) -> Vec<String> {
        let entries = fs::read_dir(&self.0).unwrap();
        let names = entries.map(|entry| entry.unwrap().file_name().into_string().unwrap());
        let mut names: Vec<_> = names.collect();
        names.sort();
        names
    }
}

#[cfg(feature = "field-io")]
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// With a speed of light of one half.
fn medium() -> Medium {
    Medium::new(0.8, 5.0).unwrap()
}

/// `medium()` everywhere.
fn uniform<const D: usize>(_: [f64; D]) -> Medium {
    medium()
}

fn setup<const D: usize>(domain: Domain<D>, cells: [usize; D]) -> Setup<D> {
    Setup::new(
        domain,
        cells,
        TimeStep::Cfl(0.95),
        64.0,
        Limits::new(1 << 16),
    )
    .unwrap()
}

/// Uniform in `[-size, size)`, the same sequence every time.
fn noise(size: f64) -> impl FnMut() -> f64 {
    let mut state = 0x9E37_79B9_7F4A_7C15_u64;
    move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        size * ((state >> 11) as f64 / 2_f64.powi(52) - 1.0)
    }
}

/// Every component of both fields, at every cell and in every opening.
fn fields<const D: usize>(solver: &Maxwell<D>) -> Vec<f64> {
    let cells = solver.setup().cells();
    let mut all = Vec::new();
    for cell in indices(cells.map(|n| n + 1)) {
        // Beyond the last cell there is only what lies in an opening.
        let inside = cell.iter().zip(cells).all(|(&i, n)| i < n);
        for axis in Axis::ALL {
            for field in [solver.electric(axis, cell), solver.induction(axis, cell)] {
                assert!(field.is_some() || !inside, "{axis:?} {cell:?}");
                all.extend(field);
            }
        }
    }
    all
}

/// Every index below `cells`, the last axis fastest.
fn indices<const D: usize>(cells: [usize; D]) -> impl Iterator<Item = [usize; D]> {
    (0..cells.iter().product()).map(move |mut n: usize| {
        let mut index = [0; D];
        for axis in (0..D).rev() {
            index[axis] = n % cells[axis];
            n /= cells[axis];
        }
        index
    })
}

fn bits(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

/// Of an axis and a position.
type Function<const D: usize> = fn(Axis, [f64; D]) -> f64;

/// No field but what `electric` gives.
fn driven<const D: usize>(
    electric: impl FnMut(Axis, [f64; D]) -> f64,
) -> Initial<impl FnMut(Axis, [f64; D]) -> f64, Function<D>> {
    Initial {
        electric,
        potential: |_, _| 0.0,
    }
}

/// No field at all.
fn still<const D: usize>() -> Initial<Function<D>, Function<D>> {
    Initial {
        electric: |_, _| 0.0,
        potential: |_, _| 0.0,
    }
}
