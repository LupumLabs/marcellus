//! Raw-word expansion of four times the complete original scaled H row.
use super::*;

const ONE: u64 = 0x3ff0_0000_0000_0000;
const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct QuarticTerm3 {
    pub(super) coefficient: i16,
    pub(super) factors: [u64; 4],
}

impl QuarticTerm3 {
    const ZERO: Self = Self {
        coefficient: 0,
        factors: [0; 4],
    };
}

#[derive(Debug, Clone, Copy)]
pub(super) enum FluxWords3 {
    Interior([u64; 4]),
    Cut(u64),
    Closed,
}

pub(super) struct RowWords3 {
    old: u64,
    first: u64,
    second: u64,
    selected: u64,
    force: u64,
    timestep: u64,
    inverse: [u64; 3],
    rates: [u64; 3],
    pressure: [u64; 2],
    component: usize,
    flux: [FluxWords3; 6],
    neighbors: [Option<u64>; 6],
    walls: [i16; 2],
}

impl RowWords3 {
    fn flux(
        grid: &ChannelLayout3,
        u: &[f64],
        face: usize,
        axis: Axis3,
        forward: bool,
    ) -> Option<FluxWords3> {
        Some(match grid.centered_boundary(face, axis, forward)? {
            CenteredBoundary3::Interior {
                minus,
                plus,
                advector_minus,
                advector_plus,
            } => FluxWords3::Interior([
                u[advector_minus].to_bits(),
                u[advector_plus].to_bits(),
                u[minus].to_bits(),
                u[plus].to_bits(),
            ]),
            CenteredBoundary3::NormalCut { face, .. } => FluxWords3::Cut(u[face].to_bits()),
            CenteredBoundary3::ClosedTangentialWall { .. } => FluxWords3::Closed,
        })
    }
    // Keep explicit branches in the extracted word capture.
    #[allow(clippy::too_many_arguments, clippy::manual_map)]
    pub(super) fn capture(
        grid: &ChannelLayout3,
        old: &[f64],
        first: &[f64],
        second: &[f64],
        selected: &[f64],
        pressure: &[f64],
        force: &[f64],
        inverse: &[f64; 3],
        rates: &[f64; 3],
        dt: f64,
        face: usize,
    ) -> Option<Self> {
        let decoded = grid.face(face)?;
        let mut flux = [FluxWords3::Closed; 6];
        let mut neighbors = [None; 6];
        let mut slot = 0;
        while slot < 6 {
            let direction = slot / 2;
            let axis = AXES[direction];
            let forward = slot % 2 == 1;
            flux[slot] = Self::flux(grid, selected, face, axis, forward)?;
            neighbors[slot] = match grid.component_neighbor(face, axis, forward) {
                Some(neighbor) => Some(selected[neighbor].to_bits()),
                None => None,
            };
            slot += 1;
        }
        let mut walls = [0; 2];
        let mut side = 0;
        while side < 2 {
            walls[side] = match grid.wall(face, side == 0) {
                Some(WallCoefficient3::One) => 1,
                Some(WallCoefficient3::Two) => 2,
                None => 0,
            };
            side += 1;
        }
        Some(Self {
            old: old[face].to_bits(),
            first: first[face].to_bits(),
            second: second[face].to_bits(),
            selected: selected[face].to_bits(),
            force: force[face].to_bits(),
            timestep: dt.to_bits(),
            inverse: [
                inverse[0].to_bits(),
                inverse[1].to_bits(),
                inverse[2].to_bits(),
            ],
            rates: [rates[0].to_bits(), rates[1].to_bits(), rates[2].to_bits()],
            pressure: [
                pressure[decoded.tail()].to_bits(),
                pressure[decoded.head()].to_bits(),
            ],
            component: decoded.axis().index(),
            flux,
            neighbors,
            walls,
        })
    }

    /// Slots 0..42 cover every term; the last four are fixed zero padding.
    pub(super) fn terms(&self, temporal: Temporal3, stage: usize) -> [QuarticTerm3; 46] {
        let mut terms = [QuarticTerm3::ZERO; 46];
        terms[0] = QuarticTerm3 {
            coefficient: 4 * temporal.coefficient(stage, 0),
            factors: [self.first, ONE, ONE, ONE],
        };
        terms[1] = QuarticTerm3 {
            coefficient: 4 * temporal.coefficient(stage, 1),
            factors: [self.second, ONE, ONE, ONE],
        };
        terms[2] = QuarticTerm3 {
            coefficient: -4 * temporal.source(stage),
            factors: [self.old, ONE, ONE, ONE],
        };
        let scale = temporal.scale();
        let mut direction = 0;
        while direction < 3 {
            let mut side = 0;
            while side < 2 {
                let slot = 2 * direction + side;
                let sign = if side == 0 { -scale } else { scale };
                let start = 3 + 4 * slot;
                let flux = self.flux[slot];
                match flux {
                    FluxWords3::Interior([a, b, m, p]) => {
                        terms[start] = QuarticTerm3 {
                            coefficient: sign,
                            factors: [self.timestep, self.inverse[direction], a, m],
                        };
                        terms[start + 1] = QuarticTerm3 {
                            coefficient: sign,
                            factors: [self.timestep, self.inverse[direction], a, p],
                        };
                        terms[start + 2] = QuarticTerm3 {
                            coefficient: sign,
                            factors: [self.timestep, self.inverse[direction], b, m],
                        };
                        terms[start + 3] = QuarticTerm3 {
                            coefficient: sign,
                            factors: [self.timestep, self.inverse[direction], b, p],
                        };
                    }
                    FluxWords3::Cut(value) => {
                        terms[start] = QuarticTerm3 {
                            coefficient: sign,
                            factors: [self.timestep, self.inverse[direction], value, value],
                        };
                    }
                    FluxWords3::Closed => {}
                }
                let start = 27 + 2 * slot;
                let neighbor = self.neighbors[slot];
                match neighbor {
                    Some(value) => {
                        terms[start] = QuarticTerm3 {
                            coefficient: 4 * scale,
                            factors: [self.timestep, self.rates[direction], self.selected, ONE],
                        };
                        terms[start + 1] = QuarticTerm3 {
                            coefficient: -4 * scale,
                            factors: [self.timestep, self.rates[direction], value, ONE],
                        };
                    }
                    None => {
                        if direction == 1 {
                            terms[start] = QuarticTerm3 {
                                coefficient: 4 * scale * self.walls[side],
                                factors: [self.timestep, self.rates[direction], self.selected, ONE],
                            };
                        }
                    }
                }
                side += 1;
            }
            direction += 1;
        }
        terms[39] = QuarticTerm3 {
            coefficient: -4 * scale,
            factors: [
                self.timestep,
                self.inverse[self.component],
                self.pressure[0],
                ONE,
            ],
        };
        terms[40] = QuarticTerm3 {
            coefficient: 4 * scale,
            factors: [
                self.timestep,
                self.inverse[self.component],
                self.pressure[1],
                ONE,
            ],
        };
        terms[41] = QuarticTerm3 {
            coefficient: -4 * scale,
            factors: [self.timestep, self.force, ONE, ONE],
        };
        terms
    }
}
