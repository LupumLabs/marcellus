use navier_core::staggered::{Boundary, Ends, Layout, LayoutError, Wall};

use super::FlowError;

/// Kinematic viscosity in m²/s, finite and not negative.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Viscosity(f64);

impl Viscosity {
    /// That of inviscid flow.
    pub const ZERO: Self = Self(0.0);

    pub fn new(value: f64) -> Result<Self, FlowError> {
        if value.is_finite() && value >= 0.0 {
            Ok(Self(value))
        } else {
            Err(FlowError::Viscosity(value))
        }
    }

    pub fn get(self) -> f64 {
        self.0
    }
}

/// The finite speed in m/s of a wall that slides in its own plane. The sign is
/// the direction.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct WallSpeed(f64);

impl WallSpeed {
    pub fn new(value: f64) -> Result<Self, FlowError> {
        if value.is_finite() {
            Ok(Self(value))
        } else {
            Err(FlowError::WallSpeed(value))
        }
    }

    pub fn get(self) -> f64 {
        self.0
    }
}

/// A length in metres, finite and above zero.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Length(f64);

impl Length {
    pub fn new(value: f64) -> Result<Self, FlowError> {
        if value.is_finite() && value > 0.0 {
            Ok(Self(value))
        } else {
            Err(FlowError::Length(value))
        }
    }

    pub fn get(self) -> f64 {
        self.0
    }
}

/// A box of `D` axes, 2 or 3, and what bounds each of them.
///
/// Lengths are in metres. The box starts at the origin.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Domain<const D: usize> {
    lengths: [f64; D],
    ends: [Ends<D>; D],
}

impl<const D: usize> Domain<D> {
    /// Any mix of periodic axes and walls, each wall with its own velocity.
    pub fn new(lengths: [f64; D], ends: [Ends<D>; D]) -> Result<Self, FlowError> {
        let domain = Self { lengths, ends };
        // Any grid applies every rule on lengths and walls. The spacing is left to
        // the cells, which come later: this grid may be too coarse for the box.
        match domain.layout([3; D]) {
            Err(FlowError::Layout(LayoutError::Spacing { .. } | LayoutError::Volume)) | Ok(_) => {
                Ok(domain)
            }
            Err(error) => Err(error),
        }
    }

    /// Periodic along every axis.
    pub fn periodic(lengths: [f64; D]) -> Result<Self, FlowError> {
        Self::new(lengths, [Ends::Periodic; D])
    }

    /// Still walls across axis 1, periodic along the others.
    pub fn channel(lengths: [f64; D]) -> Result<Self, FlowError> {
        let mut ends = [Ends::Periodic; D];
        ends[1] = still();
        Self::new(lengths, ends)
    }

    /// Stress-free (free-slip, impermeable) walls across axis 1, periodic along the others.
    pub fn free_slip_channel(lengths: [f64; D]) -> Result<Self, FlowError> {
        let mut ends = [Ends::Periodic; D];
        ends[1] = Ends::Mixed {
            lower: Boundary::FreeSlip,
            upper: Boundary::FreeSlip,
        };
        Self::new(lengths, ends)
    }

    /// Symmetry half-channel: still no-slip lower wall and free-slip upper wall across
    /// axis 1, periodic along the others.
    pub fn half_channel(lengths: [f64; D]) -> Result<Self, FlowError> {
        let mut ends = [Ends::Periodic; D];
        ends[1] = Ends::Mixed {
            lower: Boundary::NoSlip([0.0; D]),
            upper: Boundary::FreeSlip,
        };
        Self::new(lengths, ends)
    }

    /// A channel whose upper wall slides along axis 0.
    pub fn couette(lengths: [f64; D], speed: WallSpeed) -> Result<Self, FlowError> {
        let mut ends = [Ends::Periodic; D];
        ends[1] = sliding(speed);
        Self::new(lengths, ends)
    }

    /// Walls on every side. The upper wall of axis 1, the lid, slides along
    /// axis 0; the others are still.
    pub fn cavity(lengths: [f64; D], lid: WallSpeed) -> Result<Self, FlowError> {
        let mut ends = [still(); D];
        ends[1] = sliding(lid);
        Self::new(lengths, ends)
    }

    pub fn lengths(&self) -> [f64; D] {
        self.lengths
    }

    pub fn ends(&self) -> [Ends<D>; D] {
        self.ends
    }

    pub(super) fn layout(&self, cells: [usize; D]) -> Result<Layout<D>, FlowError> {
        Ok(Layout::new(cells, self.lengths, self.ends)?)
    }

    pub(super) fn with_wall_velocity(
        mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<Self, FlowError> {
        if axis >= D {
            return Err(FlowError::Layout(LayoutError::Axis {
                axis,
                dimensions: D,
            }));
        }
        let slot = match &mut self.ends[axis] {
            Ends::Periodic => {
                return Err(FlowError::Layout(LayoutError::NotNoSlipWall { axis, wall }));
            }
            Ends::Walls { lower, upper } => match wall {
                Wall::Lower => lower,
                Wall::Upper => upper,
            },
            Ends::Mixed { lower, upper } => {
                let target = match wall {
                    Wall::Lower => lower,
                    Wall::Upper => upper,
                };
                match target {
                    Boundary::NoSlip(slot) => slot,
                    Boundary::FreeSlip => {
                        return Err(FlowError::Layout(LayoutError::NotNoSlipWall { axis, wall }));
                    }
                }
            }
        };
        if velocity[axis] != 0.0 || !velocity.iter().all(|w| w.is_finite()) {
            return Err(FlowError::Layout(LayoutError::Wall { axis }));
        }
        *slot = velocity;
        Ok(self)
    }
}

fn still<const D: usize>() -> Ends<D> {
    Ends::Walls {
        lower: [0.0; D],
        upper: [0.0; D],
    }
}

fn sliding<const D: usize>(speed: WallSpeed) -> Ends<D> {
    let mut upper = [0.0; D];
    upper[0] = speed.get();
    Ends::Walls {
        lower: [0.0; D],
        upper,
    }
}
