//! Constant-viscosity staggered channel with stationary no-slip transverse walls.

use super::{
    Axis, Boundary, FaceVelocity, Grid2, GridError, GridLimits, Projection2, ProjectionError,
};
use crate::scaled::Scaled;

mod certificate;
pub use certificate::{
    ChannelCheckBudget, ChannelCheckConclusion, ChannelCheckError, ChannelCheckLimits,
    ChannelHistory, ChannelMomentumWitness, ChannelStep, ChannelStepCertificate,
    ChannelStepEvidence,
};

mod step;
pub use step::{
    ChannelEndpoint, ChannelEndpointPressure, ChannelState, ChannelStepError, ChannelStepOutcome,
    ChannelStepPolicy, ChannelStepProposal, ChannelStepReceipt, PreparedChannelStep,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelWall {
    Lower,
    Upper,
}

impl ChannelWall {
    fn index(self) -> usize {
        match self {
            Self::Lower => 0,
            Self::Upper => 1,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelStage {
    Difference,
    LinkFlux,
    Accumulation,
    WallFlux,
    Dissipation,
    WallMomentum,
    VolumeWeight,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum ChannelError {
    #[error(transparent)]
    Grid(#[from] GridError),
    #[error(transparent)]
    Projection(#[from] ProjectionError),
    #[error("channel viscosity must be finite and positive")]
    Viscosity,
    #[error("unrepresentable channel viscous rate on {axis:?}")]
    Rate { axis: Axis },
    #[error("channel acceleration allocation failed")]
    Allocation,
    #[error("channel arithmetic failed during {0:?}")]
    Arithmetic(ChannelStage),
}

/// Periodic in x, stationary no-slip walls in y. Kinematic viscosity is in m²/s.
#[derive(Debug)]
pub struct Channel2 {
    projection: Projection2,
    viscosity: f64,
    lengths: [f64; 2],
    rates: [f64; 2],
    tangential_wall_rate: f64,
}

/// Finite signed velocities, in the channel's existing projection-face order.
#[derive(Debug)]
pub struct ChannelVelocity<'a> {
    channel: &'a Channel2,
    field: FaceVelocity<'a>,
}

#[derive(Debug)]
pub struct ViscousAcceleration<'a> {
    channel: &'a Channel2,
    values: Vec<f64>,
    receipt: ViscousReceipt,
}

/// Cell-area-weighted measurements, per density and per unit omitted depth.
/// Dissipation is positive loss; wall momentum rates are forces on the fluid.
#[derive(Debug, Clone, Copy)]
pub struct ViscousReceipt {
    interior_dissipation: f64,
    wall_dissipation: f64,
    dissipation: f64,
    wall_momentum: [[f64; 2]; 2],
}

impl ViscousReceipt {
    pub fn interior_dissipation(self) -> f64 {
        self.interior_dissipation
    }
    pub fn wall_dissipation(self) -> f64 {
        self.wall_dissipation
    }
    pub fn dissipation(self) -> f64 {
        self.dissipation
    }
    pub fn wall_momentum_rate(self, wall: ChannelWall, axis: Axis) -> f64 {
        self.wall_momentum[wall.index()][axis.index()]
    }
}

struct WallTerm {
    face: usize,
    axis: Axis,
    wall: ChannelWall,
    rate: f64,
}

impl Channel2 {
    pub fn new(
        shape: [usize; 2],
        lengths: [f64; 2],
        viscosity: f64,
        limits: GridLimits,
    ) -> Result<Self, ChannelError> {
        if !viscosity.is_finite() || viscosity <= 0.0 {
            return Err(ChannelError::Viscosity);
        }
        let grid = Grid2::new(
            shape,
            lengths,
            [Boundary::Periodic, Boundary::Insulated],
            limits,
        )?;
        let mut rates = [0.0; 2];
        for axis in [Axis::X, Axis::Y] {
            let i = axis.index();
            let h = grid.spacing()[i];
            rates[i] = Scaled::new(viscosity)
                .div(Scaled::new(h))
                .div(Scaled::new(h))
                .round()
                .map_err(|_| ChannelError::Rate { axis })?;
        }
        let tangential_wall_rate = 2.0 * rates[1];
        if !tangential_wall_rate.is_finite() {
            return Err(ChannelError::Rate { axis: Axis::Y });
        }
        Ok(Self {
            projection: Projection2::new(grid)?,
            viscosity,
            lengths,
            rates,
            tangential_wall_rate,
        })
    }

    pub fn projection(&self) -> &Projection2 {
        &self.projection
    }
    pub fn grid(&self) -> &Grid2 {
        self.projection.grid()
    }
    /// Original dyadic length inputs, before spacing rounding.
    pub fn lengths(&self) -> [f64; 2] {
        self.lengths
    }
    pub fn viscosity(&self) -> f64 {
        self.viscosity
    }
    pub fn rate(&self, axis: Axis) -> f64 {
        self.rates[axis.index()]
    }
    pub fn velocity(&self, values: Vec<f64>) -> Result<ChannelVelocity<'_>, ChannelError> {
        Ok(ChannelVelocity {
            channel: self,
            field: self.projection.velocity(values)?,
        })
    }

    fn index(&self, axis: Axis, x: usize, y: usize) -> usize {
        let [nx, ny] = self.grid().shape();
        // All earlier rows contain both components; the last contains only x.
        let row = nx * y * 2;
        match axis {
            Axis::X if y + 1 == ny => row + x,
            Axis::X => row + 2 * x,
            Axis::Y => row + 2 * x + 1,
        }
    }

    fn links(&self) -> impl Iterator<Item = (usize, usize, f64)> + '_ {
        let [nx, ny] = self.grid().shape();
        self.grid()
            .faces()
            .enumerate()
            .flat_map(move |(index, face)| {
                let x = face.tail() % nx;
                let y = face.tail() / nx;
                let rows = ny - usize::from(face.axis() == Axis::Y);
                let right = self.index(face.axis(), (x + 1) % nx, y);
                let above = (y + 1 < rows).then(|| self.index(face.axis(), x, y + 1));
                [
                    Some((index, right, self.rates[0])),
                    above.map(|j| (index, j, self.rates[1])),
                ]
                .into_iter()
                .flatten()
            })
    }

    fn walls(&self) -> impl Iterator<Item = WallTerm> + '_ {
        let [nx, ny] = self.grid().shape();
        (0..nx).flat_map(move |x| {
            let term = |axis, y, wall, rate| WallTerm {
                face: self.index(axis, x, y),
                axis,
                wall,
                rate,
            };
            [
                Some(term(
                    Axis::X,
                    0,
                    ChannelWall::Lower,
                    self.tangential_wall_rate,
                )),
                Some(term(
                    Axis::X,
                    ny - 1,
                    ChannelWall::Upper,
                    self.tangential_wall_rate,
                )),
                (ny > 1).then(|| term(Axis::Y, 0, ChannelWall::Lower, self.rates[1])),
                (ny > 1).then(|| term(Axis::Y, ny - 2, ChannelWall::Upper, self.rates[1])),
            ]
            .into_iter()
            .flatten()
        })
    }
}

impl<'a> ChannelVelocity<'a> {
    pub fn channel(&self) -> &'a Channel2 {
        self.channel
    }
    pub fn as_slice(&self) -> &[f64] {
        self.field.as_slice()
    }
    pub fn face_velocity(&self) -> &FaceVelocity<'a> {
        &self.field
    }

    /// One bounded traversal; no partial acceleration or receipt escapes refusal.
    pub fn viscous(&self) -> Result<ViscousAcceleration<'a>, ChannelError> {
        let source = self.as_slice();
        let mut values = Vec::new();
        values
            .try_reserve_exact(source.len())
            .map_err(|_| ChannelError::Allocation)?;
        values.resize(source.len(), 0.0);
        let mut interior = 0.0;
        let mut wall_loss = 0.0;
        let mut wall_momentum = [[0.0; 2]; 2];
        for (tail, head, rate) in self.channel.links() {
            let difference = finite(source[head] - source[tail], ChannelStage::Difference)?;
            let flux = finite(rate * difference, ChannelStage::LinkFlux)?;
            values[tail] = finite(values[tail] + flux, ChannelStage::Accumulation)?;
            values[head] = finite(values[head] - flux, ChannelStage::Accumulation)?;
            interior = finite(interior + flux * difference, ChannelStage::Dissipation)?;
        }
        for term in self.channel.walls() {
            let flux = finite(term.rate * source[term.face], ChannelStage::WallFlux)?;
            values[term.face] = finite(values[term.face] - flux, ChannelStage::Accumulation)?;
            wall_loss = finite(
                wall_loss + flux * source[term.face],
                ChannelStage::Dissipation,
            )?;
            let force = &mut wall_momentum[term.wall.index()][term.axis.index()];
            *force = finite(*force - flux, ChannelStage::WallMomentum)?;
        }
        let area = self.channel.grid().cell_area();
        let interior_dissipation = finite(area * interior, ChannelStage::VolumeWeight)?;
        let wall_dissipation = finite(area * wall_loss, ChannelStage::VolumeWeight)?;
        let dissipation = finite(
            interior_dissipation + wall_dissipation,
            ChannelStage::Dissipation,
        )?;
        for forces in &mut wall_momentum {
            for force in forces {
                *force = finite(area * *force, ChannelStage::VolumeWeight)?;
            }
        }
        Ok(ViscousAcceleration {
            channel: self.channel,
            values,
            receipt: ViscousReceipt {
                interior_dissipation,
                wall_dissipation,
                dissipation,
                wall_momentum,
            },
        })
    }
}

impl<'a> ViscousAcceleration<'a> {
    pub fn channel(&self) -> &'a Channel2 {
        self.channel
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
    pub fn receipt(&self) -> ViscousReceipt {
        self.receipt
    }
}

fn finite(value: f64, stage: ChannelStage) -> Result<f64, ChannelError> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(ChannelError::Arithmetic(stage))
    }
}
