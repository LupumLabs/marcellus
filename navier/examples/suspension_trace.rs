//! Exact committed words for the bounded stationary coupled-error experiment.

use std::{
    error::Error,
    io::{self, BufWriter, Write},
};

use navier::{
    hybrid::{DelayBudget, MassTolerance, suspension::*},
    periodic::PeriodicTransport,
};

const LENGTH: f64 = 1.0 / 128.0;
const AREA: f64 = 1.0 / 134_217_728.0;
const AMOUNT: f64 = 1.0 / 1_099_511_627_776.0;
const AXIAL: f64 = 1.0 / 4_194_304.0;
const MOLECULAR: f64 = 1.0 / 1_073_741_824.0;
const ALIGNMENT: f64 = 1.0 / 1024.0;
const MAX_STEPS: u32 = 4096;

enum Stage {
    Initial,
    Flow,
    Event,
    Reset,
    Aligned,
}

fn state(out: &mut impl Write, stage: Stage, value: &SuspensionState) -> io::Result<()> {
    let kind = match stage {
        Stage::Initial => "initial",
        Stage::Flow => "flow",
        Stage::Event => "event",
        Stage::Reset => "reset",
        Stage::Aligned => "aligned",
    };
    write!(
        out,
        "{{\"kind\":\"{kind}\",\"time\":\"{:016x}\",\"field\":[",
        value.time().to_bits()
    )?;
    for (index, word) in value.dissolved().iter().enumerate() {
        if index != 0 {
            write!(out, ",")?;
        }
        write!(out, "\"{:016x}\"", word.to_bits())?;
    }
    write!(out, "],\"grains\":[")?;
    for (index, grain) in value.grains().iter().enumerate() {
        if index != 0 {
            write!(out, ",")?;
        }
        write!(
            out,
            "[{},\"{:016x}\",\"{:016x}\"]",
            grain.id.get(),
            grain.position.to_bits(),
            grain.stock.to_bits()
        )?;
    }
    writeln!(out, "]}}")
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 3 {
        return Err("usage: suspension_trace <8|16|32> <64|128|256> <0|1>".into());
    }
    let cells: u32 = args[0].parse()?;
    let inverse_cap: u32 = args[1].parse()?;
    let phase: u32 = args[2].parse()?;
    if ![8, 16, 32].contains(&cells) || ![64, 128, 256].contains(&inverse_cap) || phase > 1 {
        return Err("unsupported pilot configuration".into());
    }
    let cap = 1.0 / f64::from(inverse_cap);
    let model = Model::new(
        PeriodicTransport::new(cells as usize, LENGTH, AXIAL, 0.0)?,
        AREA,
        Solid::new(1.0, 8192.0)?,
        Fluid::new(1.0, 8192.0, 0.0, 300.0)?,
        AMOUNT,
        Stepping {
            max_substep: cap,
            max_cell_fraction: 0.5,
            event_time_tolerance: 1e-12,
            max_event_iterations: 64,
        },
    )?;
    let kinetics = Kinetics::MassTransfer {
        diffusivity: MOLECULAR,
        saturation: 1.0,
        surface_rate: None,
        sherwood: Sherwood::Stagnant,
    };
    let grains = [(0, 1.0 / 4096.0, 1.2), (1, 3.0 / 4096.0, 1.6)]
        .into_iter()
        .map(|(id, position, stock)| {
            Ok((
                Grain {
                    id: GrainId::new(id).ok_or("grain id")?,
                    position,
                    stock: stock * AMOUNT,
                },
                kinetics,
            ))
        })
        .collect::<Result<Vec<_>, Box<dyn Error>>>()?;
    let mut owner = Suspension::new(
        model,
        // Neutral buoyancy is deliberate; this pilot does not model Brownian motion.
        Regime {
            max_particle_reynolds: 0.1,
            max_radius_ratio: 0.1,
            min_brownian_peclet: 0.0,
        },
        vec![16.0 * AMOUNT / f64::from(cells); cells as usize],
        grains,
        2,
        DelayBudget {
            attempts: u64::from(MAX_STEPS) + 1,
            accepted: u64::from(MAX_STEPS) + 1,
        },
        MassTolerance {
            absolute: AMOUNT * 1e-9,
            relative: 1e-12,
        },
    )?;
    let mut out = BufWriter::new(io::stdout().lock());
    writeln!(
        out,
        "{{\"kind\":\"model\",\"schema\":1,\"cells\":{cells},\"inverse_cap\":{inverse_cap},\"phase\":{phase},\"law\":\"stationary-diffusion-limited\",\"length\":\"{:016x}\",\"area\":\"{:016x}\",\"axial\":\"{:016x}\",\"molecular\":\"{:016x}\",\"molar_density\":\"{:016x}\",\"saturation\":\"{:016x}\",\"residual\":\"{:016x}\"}}",
        LENGTH.to_bits(),
        AREA.to_bits(),
        AXIAL.to_bits(),
        MOLECULAR.to_bits(),
        owner.model().solid().molar_density().to_bits(),
        1.0_f64.to_bits(),
        AMOUNT.to_bits()
    )?;
    state(&mut out, Stage::Initial, owner.state())?;
    let mut work = SubstepBudget::new(20_000);
    for index in 0..MAX_STEPS {
        let duration = if index == 0 && phase == 1 {
            cap / 2.0
        } else {
            cap
        };
        let target = owner.state().time() + duration;
        if target > 12.0 {
            return Err("event not reached within pilot horizon".into());
        }
        let (_, receipt) = owner.prepare_until(target, &mut work)?.commit();
        if receipt.halvings != 0 || receipt.substeps != 1 {
            return Err("pilot expects one accepted scan step per delay".into());
        }
        match receipt.arrival {
            Arrival::Horizon { .. } => state(&mut out, Stage::Flow, owner.state())?,
            Arrival::Event {
                grain,
                bracket,
                pending,
                ..
            } => {
                if grain.get() != 0 || pending.len() != 1 {
                    return Err("unexpected pilot event".into());
                }
                state(&mut out, Stage::Event, owner.state())?;
                writeln!(
                    out,
                    "{{\"kind\":\"bracket\",\"lo\":\"{:016x}\",\"hi\":\"{:016x}\",\"stock_lo\":\"{:016x}\",\"stock_hi\":\"{:016x}\"}}",
                    bracket.lo.to_bits(),
                    bracket.hi.to_bits(),
                    bracket.stock_lo.to_bits(),
                    bracket.stock_hi.to_bits()
                )?;
                owner.prepare_extinguish(grain)?.commit();
                state(&mut out, Stage::Reset, owner.state())?;
                let target = owner.state().time() + ALIGNMENT;
                let (_, receipt) = owner.prepare_until(target, &mut work)?.commit();
                if !matches!(receipt.arrival, Arrival::Horizon { .. }) {
                    return Err("another event precedes alignment".into());
                }
                state(&mut out, Stage::Aligned, owner.state())?;
                out.flush()?;
                return Ok(());
            }
        }
    }
    Err("pilot step budget exhausted".into())
}
