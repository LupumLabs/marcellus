//! Exact physical data of a periodic terminal traction problem.

use super::CertificateRefusal;
use super::arithmetic::{Capacity, CertificateRational};
use super::identity::ProblemId;
use crate::cartesian::{Axis3, ExactRational3, InitialSineMode3, RationalTurn3};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

/// The pressure representative fixed by the problem.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GaugeRule {
    /// The kinematic pressure has zero spatial mean at every time.
    MeanZero,
}

/// How the time-independent forcing is defined.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForcingConvention {
    /// `f = -nu Delta U + grad P`: `(U, P)` is the stationary Stokes solution.
    StationaryLinearReference,
}

/// The coefficient class asserted for the velocity fields the bridge consumes.
///
/// `Real` asserts conjugate symmetry, `c(-l) = conj c(l)`, of the exact
/// solution, the reference and their difference: the fields are real, as
/// the sine data are. The pressure bounds `(P, gamma_q) = (1, 1/2)` also
/// require both fields to be solenoidal and mean-zero. The mild solution
/// and the admitted reference meet those conditions. See
/// `pressure_sub_le_real` in Lean.
/// `Complex` asserts nothing beyond the data; every other multiplier is
/// valid for both.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldClass {
    /// No conjugate symmetry is assumed.
    Complex,
    /// Conjugate-symmetric coefficients: real fields.
    Real,
}

/// One sine mode of `U` and its matching cosine term of `P`.
///
/// With `xi = x/L` and `theta = 2*pi*(k·xi + phi)`, it contributes
/// `v sin(theta)` m/s to `U` and `p cos(theta)` m^2/s^2 to `P`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalMode3 {
    sine: InitialSineMode3,
    pressure: ExactRational3,
}

impl TerminalMode3 {
    pub fn new(sine: InitialSineMode3, pressure: ExactRational3) -> Self {
        Self { sine, pressure }
    }
    pub fn sine(self) -> InitialSineMode3 {
        self.sine
    }
    pub fn pressure(self) -> ExactRational3 {
        self.pressure
    }
}

/// The axis term `A cos(2*pi*(x_a/L_a + psi))` of `P`, in m^2/s^2.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AxisPressure3 {
    amplitude: ExactRational3,
    phase: RationalTurn3,
}

impl AxisPressure3 {
    pub fn new(amplitude: ExactRational3, phase: RationalTurn3) -> Self {
        Self { amplitude, phase }
    }
    pub fn amplitude(self) -> ExactRational3 {
        self.amplitude
    }
    pub fn phase(self) -> RationalTurn3 {
        self.phase
    }
}

/// Exact data of the periodic incompressible problem on the torus with
/// lengths `L` (m), viscosity `nu` (m^2/s) and terminal time `T` (s):
/// `u_t - nu Delta u + (u·grad)u + grad p = f`, `div u = 0`, `u(0) = U`.
///
/// Construction admits only positive lengths, viscosity and time, nonzero
/// frequency vectors, and modes with exact physical solenoidality
/// `sum_a k_a v_a / L_a = 0`. Phases are [`RationalTurn3`] residues in
/// `[0, 1)`. The [`FieldClass`] is a typed premise on the solution class and
/// part of the identity. Method parameters such as an analytic radius belong to a
/// supplier and are not part of the problem or its identity.
///
/// The [`ProblemId`] is canonical for the written representation, not for
/// the field: permuting modes, or rewriting a mode as `(-k, -v, -phi mod 1)`,
/// gives a different id. That fails safe, as a `ProblemMismatch`.
#[derive(Debug, Clone)]
pub struct TerminalProblem3 {
    lengths: [ExactRational3; 3],
    viscosity: ExactRational3,
    time: ExactRational3,
    modes: [TerminalMode3; 3],
    axis_pressure: [AxisPressure3; 3],
    gauge: GaugeRule,
    forcing: ForcingConvention,
    field: FieldClass,
    id: ProblemId,
}

fn positive(value: ExactRational3) -> bool {
    value.numerator() > 0
}

fn divergence(mode: InitialSineMode3, lengths: [ExactRational3; 3]) -> Result<bool, Capacity> {
    let mut sum = CertificateRational::zero();
    for ((k, v), length) in mode
        .frequency()
        .into_iter()
        .zip(mode.velocity())
        .zip(lengths)
    {
        let term = CertificateRational::integer(i64::from(k))
            .multiply(&CertificateRational::exact(v))?
            .multiply(&reciprocal(length))?;
        sum = sum.add(&term)?;
    }
    Ok(sum.is_zero())
}

/// Requires a positive value.
fn reciprocal(value: ExactRational3) -> CertificateRational {
    CertificateRational::exact(
        ExactRational3::new(value.denominator(), value.numerator())
            .unwrap_or_else(|_| unreachable!("a positive reduced rational inverts")),
    )
}

impl TerminalProblem3 {
    #[expect(
        clippy::too_many_arguments,
        reason = "Each datum of the problem identity is an explicit argument."
    )]
    pub fn new(
        lengths: [ExactRational3; 3],
        viscosity: ExactRational3,
        time: ExactRational3,
        modes: [TerminalMode3; 3],
        axis_pressure: [AxisPressure3; 3],
        gauge: GaugeRule,
        forcing: ForcingConvention,
        field: FieldClass,
    ) -> Result<Self, CertificateRefusal> {
        for (axis, length) in AXES.into_iter().zip(lengths) {
            if !positive(length) {
                return Err(CertificateRefusal::NonPositiveLength { axis });
            }
        }
        if !positive(viscosity) {
            return Err(CertificateRefusal::NonPositiveViscosity);
        }
        if !positive(time) {
            return Err(CertificateRefusal::NonPositiveTime);
        }
        for (mode, entry) in modes.iter().enumerate() {
            if entry.sine.frequency() == [0; 3] {
                return Err(CertificateRefusal::ZeroFrequency { mode });
            }
            if !divergence(entry.sine, lengths)? {
                return Err(CertificateRefusal::Divergence { mode });
            }
        }
        let id = encode(
            lengths,
            viscosity,
            time,
            &modes,
            &axis_pressure,
            gauge,
            forcing,
            field,
        )?;
        Ok(Self {
            lengths,
            viscosity,
            time,
            modes,
            axis_pressure,
            gauge,
            forcing,
            field,
            id,
        })
    }

    pub fn lengths(&self) -> [ExactRational3; 3] {
        self.lengths
    }
    pub fn viscosity(&self) -> ExactRational3 {
        self.viscosity
    }
    pub fn time(&self) -> ExactRational3 {
        self.time
    }
    pub fn modes(&self) -> &[TerminalMode3; 3] {
        &self.modes
    }
    pub fn axis_pressure(&self) -> &[AxisPressure3; 3] {
        &self.axis_pressure
    }
    pub fn gauge(&self) -> GaugeRule {
        self.gauge
    }
    pub fn forcing(&self) -> ForcingConvention {
        self.forcing
    }
    pub fn field_class(&self) -> FieldClass {
        self.field
    }
    pub fn id(&self) -> &ProblemId {
        &self.id
    }
}

/// Field order: lengths, viscosity, time, mode count, then per mode the
/// frequency, velocity, phase and pressure, then the axis amplitudes and
/// phases, then the gauge, forcing and field class bytes.
#[expect(
    clippy::too_many_arguments,
    reason = "The encoder takes the constructor's data in field order."
)]
fn encode(
    lengths: [ExactRational3; 3],
    viscosity: ExactRational3,
    time: ExactRational3,
    modes: &[TerminalMode3; 3],
    axis_pressure: &[AxisPressure3; 3],
    gauge: GaugeRule,
    forcing: ForcingConvention,
    field: FieldClass,
) -> Result<ProblemId, Capacity> {
    let mut out = ProblemId::encoder()?;
    for length in lengths {
        out.rational(&CertificateRational::exact(length))?;
    }
    out.rational(&CertificateRational::exact(viscosity))?;
    out.rational(&CertificateRational::exact(time))?;
    out.byte(modes.len() as u8)?;
    for mode in modes {
        for k in mode.sine.frequency() {
            out.integer(k)?;
        }
        for v in mode.sine.velocity() {
            out.rational(&CertificateRational::exact(v))?;
        }
        out.rational(&CertificateRational::turn(mode.sine.phase()))?;
        out.rational(&CertificateRational::exact(mode.pressure))?;
    }
    for term in axis_pressure {
        out.rational(&CertificateRational::exact(term.amplitude))?;
        out.rational(&CertificateRational::turn(term.phase))?;
    }
    out.byte(match gauge {
        GaugeRule::MeanZero => 1,
    })?;
    out.byte(match forcing {
        ForcingConvention::StationaryLinearReference => 1,
    })?;
    out.byte(match field {
        FieldClass::Complex => 1,
        FieldClass::Real => 2,
    })?;
    Ok(ProblemId::new(&out))
}
