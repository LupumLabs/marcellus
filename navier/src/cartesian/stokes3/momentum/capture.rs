use crate::cartesian::grid3::stencil::MomentumStencil3;
use crate::reference::momentum::MomentumWords;

/// Shared numerical projections of the retained prepared pair.
///
/// The caller binds these slices to one preparation. This view carries no
/// installation authority and copies only the selected row's stored words.
pub(in super::super) struct MomentumFields3<'a> {
    pub(super) velocity: &'a [f64],
    pub(super) source: &'a [f64],
    pub(super) force: &'a [f64],
    pub(super) pressure: &'a [f64],
    pub(super) timestep: f64,
    pub(super) inverse_spacing: &'a [f64; 3],
    pub(super) rates: &'a [f64; 3],
}

impl MomentumFields3<'_> {
    /// Admitted field shapes and the source-backed stencil justify each read.
    pub(in super::super) fn words(&self, stencil: &MomentumStencil3) -> MomentumWords {
        let face = stencil.face();
        let component = stencil.component();
        let ahead = stencil.ahead();
        let back = stencil.back();
        MomentumWords {
            velocity: self.velocity[face].to_bits(),
            source: self.source[face].to_bits(),
            force: self.force[face].to_bits(),
            timestep: self.timestep.to_bits(),
            inverse_spacing: self.inverse_spacing[component].to_bits(),
            rates: [
                self.rates[0].to_bits(),
                self.rates[1].to_bits(),
                self.rates[2].to_bits(),
            ],
            ahead: [
                self.velocity[ahead[0]].to_bits(),
                self.velocity[ahead[1]].to_bits(),
                self.velocity[ahead[2]].to_bits(),
            ],
            back: [
                self.velocity[back[0]].to_bits(),
                self.velocity[back[1]].to_bits(),
                self.velocity[back[2]].to_bits(),
            ],
            pressure_head: self.pressure[stencil.head()].to_bits(),
            pressure_tail: self.pressure[stencil.tail()].to_bits(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cartesian::{Grid3, GridLimits};
    use proptest::prelude::*;

    fn neighbor(cell: usize, direction: usize, forward: bool) -> usize {
        let mut point = [cell % 3, cell / 3 % 4, cell / 12];
        let shape = [3, 4, 5];
        point[direction] = if forward {
            (point[direction] + 1) % shape[direction]
        } else {
            (point[direction] + shape[direction] - 1) % shape[direction]
        };
        point[0] + 3 * (point[1] + 4 * point[2])
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        #[test]
        fn arbitrary_stored_bits_follow_all_component_and_seam_reads(
            words in proptest::collection::vec(any::<u64>(), 607),
        ) {
            let velocity: Vec<_> = words[..180].iter().copied().map(f64::from_bits).collect();
            let source: Vec<_> = words[180..360].iter().copied().map(f64::from_bits).collect();
            let force: Vec<_> = words[360..540].iter().copied().map(f64::from_bits).collect();
            let pressure: Vec<_> = words[540..600].iter().copied().map(f64::from_bits).collect();
            let inverse = [words[601], words[602], words[603]].map(f64::from_bits);
            let rates = [words[604], words[605], words[606]].map(f64::from_bits);
            let fields = MomentumFields3 {
                velocity: &velocity, source: &source, force: &force, pressure: &pressure,
                timestep: f64::from_bits(words[600]), inverse_spacing: &inverse, rates: &rates,
            };
            let grid = Grid3::new([3, 4, 5], [1.0; 3], GridLimits { cells: 60, faces: 180 }).unwrap();
            for face in 0..180 {
                let stencil = grid.momentum_stencil(face).unwrap();
                let captured = fields.words(&stencil);
                let component = face / 60;
                let cell = face % 60;
                prop_assert_eq!(captured.velocity, words[face]);
                prop_assert_eq!(captured.source, words[180 + face]);
                prop_assert_eq!(captured.force, words[360 + face]);
                prop_assert_eq!(captured.timestep, words[600]);
                prop_assert_eq!(captured.inverse_spacing, words[601 + component]);
                prop_assert_eq!(captured.rates, [words[604], words[605], words[606]]);
                for direction in 0..3 {
                    prop_assert_eq!(captured.ahead[direction],
                        words[component * 60 + neighbor(cell, direction, true)]);
                    prop_assert_eq!(captured.back[direction],
                        words[component * 60 + neighbor(cell, direction, false)]);
                }
                prop_assert_eq!(captured.pressure_head, words[540 + neighbor(cell, component, true)]);
                prop_assert_eq!(captured.pressure_tail, words[540 + cell]);
            }
        }
    }

    #[test]
    fn capture_preserves_signed_zero_subnormal_infinity_and_nan_payloads() {
        let patterns = [
            0,
            1 << 63,
            1,
            0x7ff0000000000000,
            0xfff0000000000000,
            0x7ff0000000000001,
            0xfff8000000000042,
        ];
        let grid = Grid3::new(
            [3; 3],
            [1.0; 3],
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        let stencil = grid.momentum_stencil(80).unwrap();
        for bits in patterns {
            let values = [f64::from_bits(bits); 81];
            let coefficients = [f64::from_bits(bits); 3];
            let fields = MomentumFields3 {
                velocity: &values,
                source: &values,
                force: &values,
                pressure: &values[..27],
                timestep: f64::from_bits(bits),
                inverse_spacing: &coefficients,
                rates: &coefficients,
            };
            let words = fields.words(&stencil);
            assert_eq!(
                [
                    words.velocity,
                    words.source,
                    words.force,
                    words.timestep,
                    words.inverse_spacing,
                    words.pressure_head,
                    words.pressure_tail
                ],
                [bits; 7]
            );
            assert_eq!(words.rates, [bits; 3]);
            assert_eq!(words.ahead, [bits; 3]);
            assert_eq!(words.back, [bits; 3]);
        }
    }
}
