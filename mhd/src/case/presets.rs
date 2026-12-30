//! Convert finite SI scales and physical groups before allocating a grid field.
//! The dimensionless identities hold before projection to binary64.

use max::{Axis, Circuit, Face, Limits, Node};
use num_rational::BigRational as Q;

use super::{Case, scaling};
use crate::{
    Axis3, Grid3, binary64,
    eddy::{EddyError, EddyModel, MAX_LINKS},
    hall_ct::{
        HallCtGridLimits,
        coupled::{CoupledHallError, CoupledHallSpec},
    },
};

#[cfg(test)]
mod tests;

/// Failure to resolve a physical setup or construct the native model.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum PresetError {
    /// An input was nonfinite or outside the documented physical range.
    #[error("invalid {0}")]
    Input(&'static str),
    /// A positive SI result rounded to zero or overflowed.
    #[error("unrepresentable {0}")]
    Range(&'static str),
    /// Number of cells cannot form a supported ring.
    #[error("expected 2..={MAX_LINKS} ring segments, received {0}")]
    Segments(usize),
    /// Native quasi-static model construction failed.
    #[error(transparent)]
    Periodic(#[from] crate::Error),
    /// Native Hall specification failed.
    #[error(transparent)]
    Hall(#[from] CoupledHallError),
    /// The conductor geometry or material failed Max admission.
    #[error(transparent)]
    Circuit(#[from] max::Error),
    /// Inductive coupling failed admission.
    #[error(transparent)]
    Eddy(#[from] EddyError),
}

/// Positive SI scales held fixed across mesh refinements.
/// The characteristic length need not equal a box side.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Reference {
    /// Characteristic length L in m.
    pub length: f64,
    /// Speed U in m/s.
    pub speed: f64,
    /// Mass density ρ in kg/m³.
    pub density: f64,
}

impl Reference {
    fn scales(self) -> Result<(Q, Q, Q), PresetError> {
        Ok((
            positive("length", self.length)?,
            positive("speed", self.speed)?,
            positive("density", self.density)?,
        ))
    }
}

/// Periodic quasi-static experiment with a uniform positive-axis field.
/// Uses `Ha² = σ B² L²/(ρ ν)` and `N = σ B² L/(ρ U)`, hence `Re = Ha²/N`.
/// There are no solid Hartmann walls in this periodic model.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Hartmann {
    /// Reference scales.
    pub reference: Reference,
    /// Positive Hartmann number Ha.
    pub hartmann: f64,
    /// Positive interaction parameter N.
    pub interaction: f64,
    /// Positive electrical conductivity σ in S/m.
    pub conductivity: f64,
    /// Direction of the imposed induction.
    pub axis: Axis3,
}

impl Hartmann {
    /// Resolve kinematic viscosity in m²/s and imposed induction in T.
    pub fn coefficients(self) -> Result<(f64, [f64; 3]), PresetError> {
        let (length, speed, density) = self.reference.scales()?;
        let (nu, b2) = scaling::hartmann(
            &length,
            &speed,
            &density,
            &positive("Hartmann number", self.hartmann)?,
            &positive("interaction parameter", self.interaction)?,
            &positive("conductivity", self.conductivity)?,
        );
        Ok((
            round("viscosity", nu)?,
            aligned(self.axis, root("induction", b2)?),
        ))
    }

    /// Compile the uniform model on the supplied mesh.
    pub fn build(self, grid: Grid3) -> Result<Case, PresetError> {
        let (viscosity, induction) = self.coefficients()?;
        Ok(Case::uniform(
            grid,
            self.reference.density,
            viscosity,
            self.conductivity,
            induction,
        )?)
    }
}

/// Uniform Hall-Alfven experiment. The magnetic diffusivity η is in m²/s.
/// Uses `Rm = U L/η`, `S = v_A L/η` and `v_A = B₀/√(μρ)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HallWave {
    /// Reference scales.
    pub reference: Reference,
    /// Positive magnetic Reynolds number Rm.
    pub magnetic_reynolds: f64,
    /// Positive Lundquist number S.
    pub lundquist: f64,
    /// Nonnegative ion inertial length dᵢ in m. Zero disables Hall induction.
    pub hall_length: f64,
    /// Positive permeability μ in H/m.
    pub permeability: f64,
    /// Nonnegative kinematic viscosity in m²/s.
    pub viscosity: f64,
    /// Direction of the guide field.
    pub axis: Axis3,
}

impl HallWave {
    /// Resolve an ordinary fixed-guide specification. Its `induction` field
    /// alone gives the Hall-CT specification with coefficient dᵢ/√(μρ).
    /// Supply the initial face flux separately, including any guide flux.
    /// The native model build checks spacing and geometric admissibility.
    pub fn spec(
        self,
        extents: [usize; 3],
        spacing: [f64; 3],
        limits: HallCtGridLimits,
    ) -> Result<CoupledHallSpec, PresetError> {
        let (length, speed, density) = self.reference.scales()?;
        let rm = positive("magnetic Reynolds number", self.magnetic_reynolds)?;
        let eta = scaling::diffusivity(&length, &speed, &rm);
        let (guide2, hall2) = scaling::wave(
            &speed,
            &density,
            &rm,
            &positive("Lundquist number", self.lundquist)?,
            &nonnegative("Hall length", self.hall_length)?,
            &positive("permeability", self.permeability)?,
        );
        nonnegative("viscosity", self.viscosity)?;
        Ok(CoupledHallSpec::uniform(
            extents,
            spacing,
            aligned(self.axis, root("guide field", guide2)?),
            self.reference.density,
            self.permeability,
            self.viscosity,
            root("Hall coefficient", hall2)?,
            round("magnetic diffusivity", eta)?,
            limits,
        )?)
    }
}

/// A uniform one-turn conducting ring with given total inductance.
/// `Rm = μ σ U L` uses the circumference as L. The reference speed
/// sets the material scale. It applies no drive or motional voltage.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EddyRing {
    /// Positive circumference in m.
    pub length: f64,
    /// Positive cross-sectional area in m².
    pub area: f64,
    /// Positive reference speed in m/s.
    pub speed: f64,
    /// Positive permeability in H/m.
    pub permeability: f64,
    /// Positive magnetic Reynolds number.
    pub magnetic_reynolds: f64,
    /// Positive total inductance in H, independent of segmentation.
    pub inductance: f64,
}

impl EddyRing {
    /// Electrical conductivity in S/m, independent of the mesh.
    pub fn conductivity(self) -> Result<f64, PresetError> {
        round(
            "conductivity",
            scaling::conductivity(
                &positive("magnetic Reynolds number", self.magnetic_reynolds)?,
                &positive("permeability", self.permeability)?,
                &positive("speed", self.speed)?,
                &positive("length", self.length)?,
            ),
        )
    }

    /// Compile a periodic line with one physical link from i to i+1 mod n.
    /// Supply one voltage per segment. The effective resistance uses Max's
    /// rounded conductances. Near underflow, subdivision can change it by
    /// a large fraction even when all conductances remain positive.
    pub fn build(self, segments: usize) -> Result<EddyModel, PresetError> {
        if !(2..=MAX_LINKS).contains(&segments) {
            return Err(PresetError::Segments(segments));
        }
        let conductivity = self.conductivity()?;
        positive("inductance", self.inductance)?;
        let area = positive("area", self.area)?;
        let dx = positive("length", self.length)? / Q::from_integer(segments.into());
        let volume = round("segment volume", &dx * area)?;
        let distance = round("segment length", dx)?;
        let faces = (0..segments)
            .map(|i| Face {
                tail: Node::Cell(i),
                head: Node::Cell((i + 1) % segments),
                axis: Axis::X,
                distance,
                area: self.area,
                conductivity,
            })
            .collect();
        let limits = Limits {
            cells: segments,
            electrodes: 0,
            faces: segments,
        };
        let circuit = Circuit::new(vec![volume; segments], 0, faces, limits)?;
        Ok(EddyModel::new(
            &circuit,
            &[&vec![1; segments]],
            &[&[self.inductance]],
        )?)
    }
}

fn aligned(axis: Axis3, magnitude: f64) -> [f64; 3] {
    let mut v = [0.0; 3];
    v[axis.index()] = magnitude;
    v
}

impl scaling::Scalar for Q {
    fn times(&self, rhs: &Self) -> Self {
        self * rhs
    }
    fn over(&self, rhs: &Self) -> Self {
        self / rhs
    }
}

fn positive(name: &'static str, x: f64) -> Result<Q, PresetError> {
    Q::from_float(x)
        .filter(|_| x > 0.0)
        .ok_or(PresetError::Input(name))
}

fn nonnegative(name: &'static str, x: f64) -> Result<Q, PresetError> {
    Q::from_float(x)
        .filter(|_| x >= 0.0)
        .ok_or(PresetError::Input(name))
}

fn checked(name: &'static str, x: f64) -> Result<f64, PresetError> {
    if x.is_finite() && x > 0.0 {
        Ok(x)
    } else {
        Err(PresetError::Range(name))
    }
}

fn round(name: &'static str, value: Q) -> Result<f64, PresetError> {
    let (n, d) = value.into_raw();
    checked(name, binary64::nearest(n, d.magnitude(), 0))
}

// Search the ordered positive words, then compare against the exact squared
// midpoint. This avoids rounding or overflowing the square before its root.
fn root(name: &'static str, square: Q) -> Result<f64, PresetError> {
    if square == Q::default() {
        return Ok(0.0);
    }
    let word = |bits| {
        Q::from_float(f64::from_bits(bits)).unwrap_or_else(|| {
            // The upper neighbour of MAX for nearest-even rounding is 2^1024.
            Q::from_integer(num_bigint::BigInt::from(1) << 1024_usize)
        })
    };
    let mut lo = 0;
    let mut hi = f64::INFINITY.to_bits();
    while hi - lo > 1 {
        let mid = lo.midpoint(hi);
        let x = word(mid);
        if &x * &x <= square {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let half = (word(lo) + word(hi)) / num_bigint::BigInt::from(2);
    let boundary = &half * &half;
    let up = square > boundary || (square == boundary && !lo.is_multiple_of(2));
    checked(name, f64::from_bits(if up { hi } else { lo }))
}
