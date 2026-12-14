use super::super::grid3::stretching::StretchingSites3;
use super::{Axis3, FaceVelocity3, Grid3, Scaled, Stokes3Error, WorkSum};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
const CYCLIC_PAIRS: [(usize, usize); 3] = [(1, 2), (2, 0), (0, 1)];
pub(super) type Curl = [Option<Scaled>; 3];

impl FaceVelocity3<'_> {
    /// Signed spatial mean of `ωᵀ (∇u) ω`, in s⁻³.
    ///
    /// At each cell center the normal gradient uses its two faces, and each
    /// cross gradient averages the four surrounding edge differences. The curl
    /// uses the same collocated gradient. Each cell has equal weight.
    ///
    /// This floating measurement uses one cell traversal and constant workspace.
    /// It returns an arithmetic error if the carried mean overflows or rounds
    /// from a nonzero value to zero.
    pub fn mean_vortex_stretching(&self) -> Result<f64, Stokes3Error> {
        let grid = &self.operator.grid;
        let inverse_spacing = grid.spacing().map(|h| Scaled::ONE.div(Scaled::new(h)));
        let stencil = CenteredGradient::new(grid, inverse_spacing);
        let sum = Scaled::total((0..grid.cells()).map(|cell| {
            let gradient = AXES.map(|component| {
                AXES.map(|direction| {
                    stencil.derivative(
                        |face| Scaled::word(self.values[face]),
                        cell,
                        component,
                        direction,
                    )
                })
            });
            vortex_stretching(gradient)
        }));
        // Keep the exponent and compensation through normalization. A local
        // contribution or the unnormalized sum can exceed binary64 range.
        WorkSum(sum.map(|value| value.div(Scaled::new(grid.cells() as f64)))).round()
    }
}

pub(super) struct CenteredGradient<'a> {
    grid: &'a Grid3,
    inverse_spacing: [Scaled; 3],
    inverse_edge_spacing: [Scaled; 3],
}

impl<'a> CenteredGradient<'a> {
    pub(super) fn new(grid: &'a Grid3, inverse_spacing: [Scaled; 3]) -> Self {
        Self {
            grid,
            inverse_spacing,
            inverse_edge_spacing: inverse_spacing.map(|inverse| inverse.mul(Scaled::new(0.25))),
        }
    }

    fn derivative(
        &self,
        value: impl Fn(usize) -> Option<Scaled>,
        cell: usize,
        component: Axis3,
        direction: Axis3,
    ) -> Option<Scaled> {
        let sites = self
            .grid
            .stretching_sites(cell, component, direction)
            .expect("admitted vortex-stretching cell");
        let jump = |anchor, forward| {
            let pair = self
                .grid
                .stress_velocity_pair(anchor, component, direction, forward)
                .expect("admitted velocity difference");
            Scaled::total([
                value(pair.positive()),
                value(pair.negative()).map(Scaled::neg),
            ])
        };
        let axis = direction.index();
        match sites {
            StretchingSites3::Normal { cell } => {
                jump(cell, false).map(|value| value.mul(self.inverse_spacing[axis]))
            }
            StretchingSites3::PairEdges {
                here,
                back_component,
                back_direction,
                back_both,
            } => Scaled::total(
                [here, back_direction, back_component, back_both].map(|anchor| jump(anchor, true)),
            )
            .map(|value| value.mul(self.inverse_edge_spacing[axis])),
        }
    }

    pub(super) fn curl(&self, values: &[f64], cell: usize) -> Curl {
        self.curl_from(cell, |face| Scaled::word(values[face]))
    }

    pub(super) fn curl_from(&self, cell: usize, value: impl Fn(usize) -> Option<Scaled>) -> Curl {
        curl_components(|i, j| self.derivative(&value, cell, AXES[i], AXES[j]))
    }
}

pub(super) fn curl_difference(left: Curl, right: Curl) -> Curl {
    std::array::from_fn(|i| Scaled::total([left[i], right[i].map(Scaled::neg)]))
}

pub(super) fn curl_dot(left: Curl, right: Curl) -> Option<Scaled> {
    Scaled::total(
        left.into_iter()
            .zip(right)
            .map(|(a, b)| a.zip(b).map(|(a, b)| a.mul(b))),
    )
}

fn curl_components(mut entry: impl FnMut(usize, usize) -> Option<Scaled>) -> Curl {
    CYCLIC_PAIRS.map(|(j, k)| Scaled::total([entry(k, j), entry(j, k).map(Scaled::neg)]))
}

fn vortex_stretching(gradient: [[Option<Scaled>; 3]; 3]) -> Option<Scaled> {
    let curl = curl_components(|i, j| gradient[i][j]);
    let diagonal = (0..3).map(|i| {
        curl[i]
            .zip(gradient[i][i])
            .map(|(omega, entry)| omega.mul(omega).mul(entry))
    });
    // Pair the two off-diagonal terms before multiplying by the curl.
    let off_diagonal = CYCLIC_PAIRS.map(|(i, j)| {
        let pair = Scaled::total([gradient[i][j], gradient[j][i]]);
        curl[i]
            .zip(curl[j])
            .zip(pair)
            .map(|((omega_i, omega_j), entry)| omega_i.mul(omega_j).mul(entry))
    });
    Scaled::total(diagonal.chain(off_diagonal))
}

#[cfg(test)]
mod tests {
    use super::super::{PeriodicStokes3, Stokes3Stage};
    use super::*;
    use crate::cartesian::{Grid3, GridLimits};

    fn operator() -> PeriodicStokes3 {
        let grid = Grid3::new(
            [3; 3],
            [3.0; 3],
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        PeriodicStokes3::new(grid, 1.0).unwrap()
    }

    #[test]
    fn stretching_sites_refuse_invalid_ordinals_for_both_gradient_kinds() {
        let operator = operator();
        let grid = operator.grid();
        for cell in [grid.cells(), usize::MAX] {
            assert_eq!(grid.stretching_sites(cell, Axis3::X, Axis3::X), None);
            assert_eq!(grid.stretching_sites(cell, Axis3::Y, Axis3::Z), None);
        }
    }

    #[test]
    fn pure_shear_can_have_a_large_face_jump_and_zero_stretching() {
        let operator = operator();
        let grid = operator.grid();
        let mut words = vec![0.0; grid.face_count()];
        for (cell, word) in words[..grid.cells()].iter_mut().enumerate() {
            *word = if grid.coordinates(cell).unwrap()[1] == 0 {
                f64::MAX
            } else {
                -f64::MAX
            };
        }
        let velocity = operator.velocity(words).unwrap();
        assert_eq!(velocity.mean_vortex_stretching(), Ok(0.0));
    }

    #[test]
    fn normalize_stretching_before_rounding_and_refuse_final_overflow() {
        // Per xy plane there is one nonzero contribution, amplitude³/8.
        assert_eq!(measure_amplitude(1.0), Ok(1.0 / 72.0));
        assert_eq!(
            measure_amplitude(2.0_f64.powi(343)),
            Ok(2.0_f64.powi(1023) * (8.0 / 9.0))
        );
        assert_eq!(
            measure_amplitude(2.0_f64.powi(344)),
            Err(Stokes3Error::Arithmetic(Stokes3Stage::Work))
        );
    }

    #[test]
    fn stretching_preserves_subnormals_and_refuses_final_underflow() {
        assert_eq!(measure_amplitude(2.0_f64.powi(-355)), Ok(f64::from_bits(7)));
        assert_eq!(
            measure_amplitude(2.0_f64.powi(-360)),
            Err(Stokes3Error::Arithmetic(Stokes3Stage::Work))
        );
    }

    fn measure_amplitude(amplitude: f64) -> Result<f64, Stokes3Error> {
        let operator = operator();
        let grid = operator.grid();
        let mut words = vec![0.0; grid.face_count()];
        for cell in 0..grid.cells() {
            let [x, y, _] = grid.coordinates(cell).unwrap();
            if y == 1 {
                words[grid.face_index(cell, Axis3::X).unwrap()] = amplitude;
            }
            if (x, y) == (0, 0) || (x, y) == (1, 1) {
                words[grid.face_index(cell, Axis3::Z).unwrap()] = amplitude;
            }
        }
        operator.velocity(words).unwrap().mean_vortex_stretching()
    }
}
