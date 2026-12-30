//! Strict, complete ledgers from the two unit-grid Hall experiments.

use super::{FrameRef, number};
use alloc::vec::Vec;
use core::{fmt, str};
use hce::{BudgetExceeded, WorkMeter, WorkUsage};

/// Byte ceiling for a complete two- or three-run ledger.
pub const MAX_LEDGER_BYTES: usize = 65_536;

const SHEET: &str =
    "case,d_H,peak_Bz_T,quadrupole_T,odd_defect,psi_Wb,delta_psi_Wb,axial_y_Wb2,Bz_origin_T,";
const PACKET: &str = "case,d_H_outer,d_H_target,peak_Bz_T,target_magnetic_J,downstream_magnetic_J,rotation_x,Bz_origin_T,";
const COMMON: &str = "step,time_s,peak_cell_J_A_m2,max_abs_p_Pa,max_div_B_Wb,max_div_u_m3_s,kinetic_J,magnetic_J,viscous_J,ohmic_J,defect_J,pairing_J,velocity_residual_m_s,magnetic_residual_Wb,segment_defect_J,native_ct_work";

/// One recorded experiment with fixed mesh, Hall lengths and sampling times.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Run {
    /// Reconnection control, Hall length zero.
    Resistive,
    /// Reconnection with Hall length 3 m.
    Hall,
    /// Alfvén wave control.
    Alfven,
    /// Whistler with uniform Hall length 1.5 m.
    Uniform,
    /// Whistler with Hall length 3 m inside the target and 1.5 m outside.
    Inclusion,
}

impl Run {
    /// Case string in the producer's CSV.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Resistive => "resistive",
            Self::Hall => "hall",
            Self::Alfven => "alfven",
            Self::Uniform => "uniform",
            Self::Inclusion => "inclusion",
        }
    }

    /// Number of recorded frames, including the initial state.
    pub const fn frames(self) -> u8 {
        if self.is_sheet() { 33 } else { 21 }
    }

    /// The reconnection arms have a single cell along z.
    pub const fn is_sheet(self) -> bool {
        matches!(self, Self::Resistive | Self::Hall)
    }

    /// Cell counts on the unit mesh.
    pub const fn extents(self) -> [u32; 3] {
        if self.is_sheet() {
            [64, 64, 1]
        } else {
            [32, 16, 16]
        }
    }
}

/// Run-specific values as reported by the producer.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Signal {
    /// Reconnection sheet.
    Sheet {
        /// Signed quadrupole mean in T.
        quadrupole: f64,
        /// Native X-to-O flux in Wb.
        flux: f64,
        /// Change from the initial X-to-O flux in Wb.
        change: f64,
        /// Axial helicity in Wb².
        axial_y: f64,
    },
    /// Wave packet.
    Packet {
        /// Magnetic perturbation energy in the target, in J.
        target: f64,
        /// Magnetic perturbation energy downstream, in J.
        downstream: f64,
        /// Signed rotation about the x axis.
        rotation: f64,
    },
}

/// A copy of producer telemetry. Values are reports, without certification.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Report {
    /// Run-specific observables.
    pub signal: Signal,
    /// Peak absolute axial field in T.
    pub peak_bz: f64,
    /// Bound on absolute net magnetic flux per cell in Wb.
    pub max_div_b: f64,
    /// Kinetic energy in J.
    pub kinetic: f64,
    /// Magnetic energy in J.
    pub magnetic: f64,
    /// Total energy defect for the last step in J.
    pub defect: f64,
    /// Drift over the recorded segment in J.
    pub segment_defect: f64,
    /// Whether the producer reported paired quantized tangent work.
    pub reported_paired: bool,
}

pub(super) struct Row {
    pub run: Run,
    pub step: u8,
    pub report: Report,
    pub bz_origin: f64,
    pub peak_pressure: f64,
    pub peak_current: f64,
}

/// Refusals during Hall table admission or measurement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ObservationError {
    /// Unsupported header, size or row count.
    Document,
    /// One-based line with invalid values or a misplaced run or step.
    Row(usize),
    /// No matching run, frame basename and time.
    Identity,
    /// Grid or measured field summaries disagree with the selected row.
    Samples,
    /// The budget did not cover the requested operation.
    Budget(BudgetExceeded),
    /// Bounded table storage was unavailable.
    Allocation,
}

impl fmt::Display for ObservationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Document => f.write_str("invalid Hall table framing"),
            Self::Row(n) => write!(f, "invalid Hall table row at line {n}"),
            Self::Identity => f.write_str("unmatched Hall run or frame"),
            Self::Samples => f.write_str("Hall field and ledger disagree"),
            Self::Budget(reason) => reason.fmt(f),
            Self::Allocation => f.write_str("Hall table allocation failed"),
        }
    }
}

impl core::error::Error for ObservationError {}

/// A complete, ordered ledger for one experiment.
pub struct Ledger(Vec<Row>);

impl Ledger {
    /// Parses the exact header, run order, step sequence and time grid.
    ///
    /// # Errors
    ///
    /// Refuses oversized or incomplete tables, non-finite measurements,
    /// unsupported run parameters and insufficient work.
    pub fn decode(bytes: &[u8], meter: &mut WorkMeter) -> Result<Self, ObservationError> {
        use ObservationError as Error;
        if bytes.len() > MAX_LEDGER_BYTES {
            return Err(Error::Document);
        }
        meter
            .charge(WorkUsage {
                read_words: (bytes.len() as u64).div_ceil(8),
                rounds: 1,
                actions: 0,
            })
            .map_err(Error::Budget)?;
        let mut lines = str::from_utf8(bytes).map_err(|_| Error::Document)?.lines();
        let runs: &[Run] = match lines.next().and_then(|header| header.strip_suffix(COMMON)) {
            Some(SHEET) => &[Run::Resistive, Run::Hall],
            Some(PACKET) => &[Run::Alfven, Run::Uniform, Run::Inclusion],
            _ => return Err(Error::Document),
        };
        let count = runs.len() * usize::from(runs[0].frames());
        meter
            .charge(WorkUsage {
                read_words: 0,
                rounds: 1,
                actions: count as u64,
            })
            .map_err(Error::Budget)?;
        let mut rows = Vec::new();
        rows.try_reserve_exact(count)
            .map_err(|_| Error::Allocation)?;
        for &run in runs {
            for step in 0..run.frames() {
                let text = lines.next().ok_or(Error::Document)?;
                let row = parse(text, run, step).ok_or(Error::Row(rows.len() + 2))?;
                rows.push(row);
            }
        }
        if lines.next().is_some() {
            return Err(Error::Document);
        }
        Ok(Self(rows))
    }

    pub(super) fn matching(&self, run: Run, entry: FrameRef<'_>) -> Option<&Row> {
        let digits = entry.file().strip_prefix("frame-")?.strip_suffix(".vti")?;
        if digits.len() != 4 || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let step = digits.parse::<u8>().ok()?;
        if entry.time() != f64::from(step) * 0.25 {
            return None;
        }
        self.0.iter().find(|row| row.run == run && row.step == step)
    }
}

fn parse(text: &str, run: Run, step: u8) -> Option<Row> {
    let mut words = text.split(',');
    if words.next()? != run.name() {
        return None;
    }
    let mut read = || number(words.next()?);
    let (outer, inner) = match run {
        Run::Resistive | Run::Alfven => (0., 0.),
        Run::Hall => (3., 3.),
        Run::Uniform => (1.5, 1.5),
        Run::Inclusion => (1.5, 3.),
    };
    if read()? != outer || (!run.is_sheet() && read()? != inner) {
        return None;
    }
    let peak_bz = nonnegative(read()?)?;
    // The resistive control is planar at every recorded instant.
    if run == Run::Resistive && peak_bz != 0. {
        return None;
    }
    let signal = if run.is_sheet() {
        let quadrupole = read()?;
        nonnegative(read()?)?; // Odd symmetry defect.
        Signal::Sheet {
            quadrupole,
            flux: read()?,
            change: read()?,
            axial_y: read()?,
        }
    } else {
        Signal::Packet {
            target: nonnegative(read()?)?,
            downstream: nonnegative(read()?)?,
            rotation: read()?,
        }
    };
    let bz_origin = read()?;
    if bz_origin.abs() > peak_bz {
        return None;
    }
    let ordinal = words.next()?;
    if !ordinal.bytes().all(|b| b.is_ascii_digit())
        || ordinal.parse::<u8>().ok()? != step
        || number(words.next()?)? != f64::from(step) * 0.25
    {
        return None;
    }
    let mut value = || nonnegative(number(words.next()?)?);
    let peak_current = value()?;
    let peak_pressure = value()?;
    let max_div_b = value()?;
    // Magnetic divergence limit used by the two recorded evolutions.
    if max_div_b > 1e-10 {
        return None;
    }
    value()?; // Max velocity divergence.
    let kinetic = value()?;
    let magnetic = value()?;
    value()?; // Viscous dissipation.
    value()?; // Ohmic dissipation.
    let defect = value()?;
    value()?; // Work pairing defect.
    value()?; // Velocity residual.
    value()?; // Magnetic residual.
    let segment_defect = value()?;
    let reported_paired = match words.next()? {
        "paired" => true,
        "disabled" => false,
        _ => return None,
    };
    if words.next().is_some() {
        return None;
    }
    let report = Report {
        signal,
        peak_bz,
        max_div_b,
        kinetic,
        magnetic,
        defect,
        segment_defect,
        reported_paired,
    };
    Some(Row {
        run,
        step,
        report,
        bz_origin,
        peak_pressure,
        peak_current,
    })
}

fn nonnegative(value: f64) -> Option<f64> {
    (value >= 0.).then_some(value)
}
