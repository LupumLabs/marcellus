//! Signed fluxes through cuts that survive spatial averaging.
//!
//! Adjacent pairs on the sheet and 2 by 2 tiles in the packet cancel
//! the unknown alternating face modes. The residual is half the signed
//! sum of cell imbalances, plus rounding of the stored cell averages.

use super::ledger::Row;
use super::{Frame, FrameRef, Ledger, ObservationError as Error, Report, Run, Samples};
use hce::{ExactSum64, WorkMeter, WorkUsage};

/// A binary64 flux in Wb with an outward absolute error radius.
/// The bound compares against the sum of stored native faces. It assumes
/// correctly rounded cell means and the submitted cell imbalance ceiling.
/// It excludes physical, discretization and decimal presentation errors.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FluxEstimate {
    /// Nearest binary64 to the signed stencil sum, in Wb.
    pub center: f64,
    /// Maximum deviation from the center, in Wb.
    pub radius: f64,
}

/// Field samples and producer telemetry matched to one recording instant.
pub struct Observation<'a> {
    row: &'a Row,
    frame: &'a Frame,
    cut: Cut,
    magnetic: &'a [[f64; 3]],
}

impl Ledger {
    /// Checks run, frame ordinal, time, mesh, axial field and scalar peaks.
    /// The caller must authenticate the PVD, VTI and CSV as one recording.
    /// Matching summaries detect mix-ups but cannot establish provenance.
    ///
    /// Each magnetic component must be within ±2 T. The nonnegative current
    /// peak may differ by at most 8 × binary64 epsilon in A/m². Reserves
    /// two rounds, five reads and one action per cell plus a read and an
    /// action per cut term (64 on sheets, 48 on packets).
    ///
    /// # Errors
    ///
    /// Rejects an unknown frame, inconsistent samples or insufficient work.
    pub fn observe<'a>(
        &'a self,
        run: Run,
        entry: FrameRef<'_>,
        frame: &'a Frame,
        meter: &mut WorkMeter,
    ) -> Result<Observation<'a>, Error> {
        let row = self.matching(run, entry).ok_or(Error::Identity)?;
        if frame.grid().extents() != run.extents()
            || frame.origin() != [0.; 3]
            || frame.spacing() != [1.; 3]
        {
            return Err(Error::Samples);
        }
        let (Some(Samples::Vector(b)), Some(Samples::Scalar(p)), Some(Samples::Scalar(j))) = (
            frame.samples("magnetic_field"),
            frame.samples("pressure"),
            frame.samples("current_density_magnitude"),
        ) else {
            return Err(Error::Samples);
        };
        let cells = b.len() as u64;
        let terms = if run.is_sheet() { 64 } else { 48 };
        meter
            .charge(WorkUsage {
                read_words: 5 * cells + terms,
                rounds: 2,
                actions: cells + terms,
            })
            .map_err(Error::Budget)?;
        let (mut axial, mut pressure, mut current) = (0_f64, 0_f64, 0_f64);
        for (index, ((v, p), &j)) in b.iter().zip(p).zip(j).enumerate() {
            if (index == 0 && v[2] != row.bz_origin) || v.iter().any(|x| x.abs() > 2.) || j < 0. {
                return Err(Error::Samples);
            }
            axial = axial.max(v[2].abs());
            pressure = pressure.max(p.abs());
            current = current.max(j);
        }
        // The CSV recomputes J from centered differences. VTI averages
        // the four edges with a different rounding order.
        if axial != row.report.peak_bz
            || pressure != row.peak_pressure
            || (current - row.peak_current).abs() > 8. * f64::EPSILON
        {
            return Err(Error::Samples);
        }
        let cut = Cut::measure(run, b, row.report.max_div_b);
        Ok(Observation {
            row,
            frame,
            cut,
            magnetic: b,
        })
    }
}

impl<'a> Observation<'a> {
    /// Arm of the experiment.
    pub const fn run(&self) -> Run {
        self.row.run
    }

    /// Zero-based frame ordinal.
    pub const fn step(&self) -> u8 {
        self.row.step
    }

    /// Matched VTI samples.
    pub const fn frame(&self) -> &'a Frame {
        self.frame
    }

    pub(super) fn magnetic(&self) -> &'a [[f64; 3]] {
        self.magnetic
    }

    /// Producer telemetry for this instant.
    pub const fn report(&self) -> Report {
        self.row.report
    }

    /// Negative y-flux at y = 16 m over 0 ≤ x < 32 m on a sheet.
    /// For a packet this is positive x-flux at x = 28 m over 6 ≤ y,z < 10 m.
    pub fn flux(&self) -> FluxEstimate {
        self.cut.rounded()
    }

    /// Subtracts the uniform run from the inclusion before rounding.
    /// Returns `None` for any other pairing or unsynchronized steps.
    pub fn inclusion_minus_uniform(&self, other: &Self) -> Option<FluxEstimate> {
        if (self.run(), other.run()) != (Run::Inclusion, Run::Uniform)
            || self.step() != other.step()
        {
            return None;
        }
        let mut difference = self.cut;
        difference
            .center
            .sub_exact(&other.cut.center)
            .expect("two bounded cuts");
        difference
            .radius
            .add_exact(&other.cut.radius)
            .expect("two bounded radii");
        Some(difference.rounded())
    }
}

#[derive(Clone, Copy)]
struct Cut {
    center: ExactSum64,
    radius: ExactSum64,
}

impl Cut {
    fn measure(run: Run, cells: &[[f64; 3]], ceiling: f64) -> Self {
        let mut cut = Self {
            center: ExactSum64::ZERO,
            radius: ExactSum64::ZERO,
        };
        let half_area = if run.is_sheet() {
            for x in (0..32).step_by(2) {
                let i = x + 64 * 16;
                cut.term(-cells[i][1]);
                cut.term(-cells[i + 1][1]);
                cut.term(cells[i][0]);
                cut.term(-cells[i + 1][0]);
            }
            16.
        } else {
            for z in 6..10 {
                for y in 6..10 {
                    let [a, b, c] = cells[28 + 32 * (y + 16 * z)];
                    cut.term(a);
                    cut.term(if y % 2 == 0 { -b } else { b });
                    cut.term(if z % 2 == 0 { -c } else { c });
                }
            }
            8.
        };
        cut.radius
            .add_product(half_area, ceiling)
            .expect("bounded net flux");
        cut
    }

    fn term(&mut self, value: f64) {
        // Exact products retain half a subnormal. At a power of two
        // the larger adjacent spacing bounds rounding from both sides.
        let ulp = value.abs().next_up() - value.abs();
        self.center.add(value).expect("at most 64 finite terms");
        self.radius.add_product(0.5, ulp).expect("bounded half ulp");
    }

    fn rounded(mut self) -> FluxEstimate {
        let center = self.center.to_f64();
        self.center.sub(center).expect("finite center");
        if self.center.is_negative() {
            self.center.negate().expect("bounded rounding error");
        }
        self.radius.add_exact(&self.center).expect("bounded radius");
        FluxEstimate {
            center,
            radius: self.radius.to_f64_bounds().1,
        }
    }
}
