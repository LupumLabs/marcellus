//! R2 readings of the wind lane's port and stored kernels, one cell each.
//!
//! The kernels bind no time word and return radii a caller could also
//! admit, so each producer here makes the cell call and the kernel calls
//! itself on one packet: the window is that packet's cell, and every word
//! the caller supplies enters as a named premise. A next cell's prior is a
//! premise again; no reading installs a history.

use super::{
    Closure, Ground, JointErrorRoot, LedgerRefusal, Medium, Premise, Premises, Reading,
    WindClosure, WindSpeed, Window,
};
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
use crate::free_surface::response::piecewise_flow::charge::DualNodeWords;
use crate::free_surface::response::piecewise_flow::charge::kernel::evaluate_cell;
use crate::free_surface::response::piecewise_flow::charge::radius::DimensionalRadius;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::allowance::{
    AllowanceCandidates, PortReferenceV2, evaluate_port_allowance,
};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::stored::{
    StoredAssessment, StoredCandidates, StoredCornerV1, StoredRadius, StoredReadoutCandidates,
    evaluate_stored_port_radius, evaluate_stored_readout,
};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{
    PortAssessment, PortCandidates, PortCornerV1, evaluate_port_radius,
};

/// The words of one port cell.
#[derive(Clone, Copy, Debug)]
pub struct PortCellWords<'a> {
    /// The reference packet of the cell, with its dual.
    pub packet: &'a PiecewiseCellWordsV1,
    pub dual: &'a DualNodeWords,
    /// Premise [`Premise::CellEntry`].
    pub prior: &'a DimensionalRadius,
    /// Premise [`Premise::ResponseCorners`].
    pub corners: &'a [PortCornerV1; MODES],
    /// Premise [`Premise::NormalDefect`].
    pub allowance: &'a DimensionalRadius,
    pub candidates: &'a PortCandidates,
}

/// The words of one stored cell under the three-term air law.
#[derive(Clone, Copy, Debug)]
pub struct StoredCellWords<'a> {
    /// The reference packet of the cell, with its dual.
    pub packet: &'a PiecewiseCellWordsV1,
    pub dual: &'a DualNodeWords,
    /// The prescribed normal load at the cell's ends: premise
    /// [`Premise::ExternalLoad`].
    pub external: &'a [[[u64; 2]; MODES]; 2],
    /// The reference air law and its spreads: premise [`Premise::LawSpreads`].
    pub references: &'a [PortReferenceV2; MODES],
    pub allowance: &'a AllowanceCandidates,
    /// Premise [`Premise::ResponseCorners`].
    pub corners: &'a [StoredCornerV1; MODES],
    /// Premise [`Premise::OmittedDefect`].
    pub residual: &'a DimensionalRadius,
    pub step: &'a StoredCandidates,
}

fn cell(packet: &PiecewiseCellWordsV1) -> Window {
    Window::Cell {
        start: packet.start,
        duration: packet.duration,
    }
}

impl Reading<JointErrorRoot, WindClosure> {
    /// Lean `port_cell_successful` on one packet: `evaluate_cell` of the
    /// packet and its dual, then `evaluate_port_radius` with the packet's
    /// parameter and duration words and that charge, so the hypotheses
    /// `cellCall` and `portCall` hold with `start` the packet's start word.
    /// The reading bounds the joint error root on every time of the cell,
    /// at Lean theorem authority. Returns the port assessment as well.
    ///
    /// ```
    /// use navier::free_surface::response::enclosure::*;
    /// use navier::free_surface::response::piecewise_flow::charge::DualNodeWords;
    /// use navier::free_surface::response::piecewise_flow::charge::radius::{
    ///     DimensionalRadius, RadiusWordsV1,
    /// };
    /// use navier::free_surface::response::piecewise_flow::charge::radius::kernel::port::{
    ///     PortCandidates, PortCornerV1,
    /// };
    /// use navier::free_surface::response::piecewise_flow::{
    ///     DepthDescriptorV1, PiecewiseCellWordsV1, PiecewiseModeWords,
    /// };
    /// use navier::free_surface::response::{Parameters, WAVES};
    ///
    /// // A silent cell of one second at rest: every charge is zero, so the next
    /// // radius is the allowance, here 2^-10.
    /// let zero = PiecewiseModeWords { poloidal: [[0; 2]; 54], transverse: [[0; 2]; 54], height: [0; 2] };
    /// let packet = PiecewiseCellWordsV1 {
    ///     descriptor: DepthDescriptorV1,
    ///     parameters: Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]).unwrap().bits(),
    ///     integer_waves: WAVES,
    ///     start: 0,
    ///     duration: 1.0_f64.to_bits(),
    ///     stage_times: [(1.0_f64 / 3.0).to_bits(), 1.0_f64.to_bits()],
    ///     source: [zero; 3],
    ///     stages: [[zero; 3]; 2],
    ///     endpoint_load: [[[[0; 2]; 3]; 3]; 2],
    ///     stage_load: [[[[0; 2]; 3]; 3]; 2],
    /// };
    /// let one = RadiusWordsV1 { significand: 1 << 63, exponent: -63 };
    /// let allowance = RadiusWordsV1 { significand: 1 << 63, exponent: -73 };
    /// let wave = RadiusWordsV1 { significand: 1 << 63, exponent: -61 };
    /// let words = PortCellWords {
    ///     packet: &packet,
    ///     dual: &DualNodeWords::ZERO,
    ///     prior: &DimensionalRadius::ZERO,
    ///     corners: &[PortCornerV1::silent(wave); 3],
    ///     allowance: &DimensionalRadius::admit(allowance).unwrap(),
    ///     candidates: &PortCandidates {
    ///         rate: RadiusWordsV1::ZERO,
    ///         growth: one,
    ///         combined_root: RadiusWordsV1::ZERO,
    ///         kinematic_root: RadiusWordsV1::ZERO,
    ///         next: allowance,
    ///     },
    /// };
    /// let wind = WindSpeed::new(10.0).unwrap();
    /// let (reading, _) = Reading::port_cell(wind, &words).unwrap();
    /// assert_eq!(
    ///     reading.to_string(),
    ///     "joint error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
    ///      on [0, 1] s: <= 9.766e-4 sqrt(J/m^2) \
    ///      | R2 port law at U10 = 10 m/s \
    ///      | Lean theorem (contact PortProducer.port_cell_successful) \
    ///      | premises: weak solution; time-invariant coefficients; response corners; \
    ///      normal-load defect; cell entry"
    /// );
    /// assert_eq!(
    ///     reading.raised(Physical::new(Site::Sea)).to_string(),
    ///     "joint error root (h, rho, mu, g, gamma, k0 = 1, 1000, 0.001, 9.81, 0.072, 0.7) \
    ///      on [0, 1] s: unbounded | R3 physical sea \
    ///      | no gap supplier reaches this rung"
    /// );
    /// ```
    pub fn port_cell(
        wind: WindSpeed,
        words: &PortCellWords<'_>,
    ) -> Result<(Self, PortAssessment), LedgerRefusal> {
        let packet = words.packet;
        let charge = evaluate_cell(packet, words.dual)?;
        let assessment = evaluate_port_radius(
            words.prior,
            &packet.parameters,
            packet.duration,
            &charge,
            words.corners,
            words.allowance,
            words.candidates,
        )?;
        let closure = Closure::Port(wind);
        let premises = closure.premises().union(Premises::of(&[
            Premise::ResponseCorners,
            Premise::NormalDefect,
            Premise::CellEntry,
        ]));
        let reading = Self::bounded(
            WindClosure(closure),
            Medium::new(packet.parameters),
            cell(packet),
            assessment.radius().words(),
            Ground::PortCellSuccessful,
            premises,
        );
        Ok((reading, assessment))
    }
}

/// A checked stored step on one packet under the three-term air law,
/// before its readout: `evaluate_cell`, the three-term allowance on the same
/// packet at the prior's air density (so the allowance and the charge are
/// this cell's), and `evaluate_stored_port_radius` with the packet's
/// parameter and duration words. Its radius is a next cell's prior.
#[derive(Clone, Copy, Debug)]
pub struct StoredCell {
    step: StoredAssessment,
    parameters: [u64; 6],
    window: Window,
    closure: Closure,
}

impl StoredCell {
    pub fn step(
        wind: WindSpeed,
        prior: &StoredRadius,
        words: &StoredCellWords<'_>,
    ) -> Result<Self, LedgerRefusal> {
        let packet = words.packet;
        let air = prior.air_density();
        let charge = evaluate_cell(packet, words.dual)?;
        let allowance = evaluate_port_allowance(
            packet,
            words.external,
            air,
            words.references,
            words.allowance,
        )?;
        let step = evaluate_stored_port_radius(
            prior,
            &packet.parameters,
            air,
            packet.duration,
            &charge,
            words.corners,
            &allowance,
            words.residual,
            words.step,
        )?;
        Ok(Self {
            step,
            parameters: packet.parameters,
            window: cell(packet),
            closure: Closure::ThreeTermAir(wind),
        })
    }

    pub const fn assessment(&self) -> &StoredAssessment {
        &self.step
    }

    /// `evaluate_stored_readout` of the step's radius. Lean
    /// `mass_wind_outward_cell_bound` bounds the stored root on every time
    /// of the cell and `mass_readout` turns it into the joint error root, at
    /// certified-computation authority: these kernels are not extracted.
    pub fn readout(
        &self,
        candidates: &StoredReadoutCandidates,
    ) -> Result<Reading<JointErrorRoot, WindClosure>, LedgerRefusal> {
        let stored = self.step.radius();
        let plain =
            evaluate_stored_readout(&stored, &self.parameters, stored.air_density(), candidates)?;
        let premises = self.closure.premises().union(Premises::of(&[
            Premise::ResponseCorners,
            Premise::ExternalLoad,
            Premise::LawSpreads,
            Premise::OmittedDefect,
            Premise::StoredEntry,
        ]));
        Ok(Reading::bounded(
            WindClosure(self.closure),
            Medium::new(self.parameters),
            self.window,
            plain.words(),
            Ground::MassWindCell,
            premises,
        ))
    }
}
