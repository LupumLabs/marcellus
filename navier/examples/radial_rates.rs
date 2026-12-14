//! Exact words from public stagnant-sphere rate helpers for a radial comparison.

use std::{
    error::Error,
    io::{self, BufWriter, Write},
};

use navier::stokes::{dissolution_rate, series_mass_transfer, sherwood_mass_transfer};

fn main() -> Result<(), Box<dyn Error>> {
    if std::env::args_os().len() != 1 {
        return Err("usage: radial_rates".into());
    }
    let mut out = BufWriter::new(io::stdout().lock());
    writeln!(out, "{{\"schema\":\"navier-public-radial-rates-v1\"}}")?;
    for (radius, diffusivity) in [
        (1.0, 1.0),
        (1.0 / 1024.0, 1.0 / 1_048_576.0),
        (1.0 / 1_048_576.0, 1.0 / 1_073_741_824.0),
    ] {
        for damkohler in [None, Some(1.0 / 16.0), Some(1.0), Some(16.0)] {
            let surface_rate = damkohler.map(|number| number * diffusivity / radius);
            let film = sherwood_mass_transfer(diffusivity, radius, 2.0)?;
            let coefficient = match surface_rate {
                Some(surface) => series_mass_transfer(surface, film)?,
                None => film,
            };
            for bath in [0.0, 0.25, 1.0, 1.25] {
                let rate = dissolution_rate(coefficient, radius, 1.0, bath)?;
                write!(
                    out,
                    "{{\"radius\":\"{:016x}\",\"diffusivity\":\"{:016x}\",\"surface_rate\":",
                    radius.to_bits(),
                    diffusivity.to_bits(),
                )?;
                match surface_rate {
                    Some(surface) => write!(out, "\"{:016x}\"", surface.to_bits())?,
                    None => write!(out, "null")?,
                }
                writeln!(
                    out,
                    ",\"saturation\":\"{:016x}\",\"bath\":\"{:016x}\",\"rate\":\"{:016x}\"}}",
                    1.0f64.to_bits(),
                    bath.to_bits(),
                    rate.to_bits(),
                )?;
            }
        }
    }
    out.flush()?;
    Ok(())
}
