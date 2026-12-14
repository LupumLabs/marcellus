//! Integer descriptor shared by native stage evaluation and exact row capture.
use super::ChannelMethod3;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Temporal3 {
    stages: usize,
    scale: i16,
    matrix: [[i16; 2]; 2],
    source: [i16; 2],
    weights: [u8; 2],
    weight_denominator: u8,
}

impl ChannelMethod3 {
    pub(super) fn descriptor(self) -> Temporal3 {
        match self {
            Self::BackwardEuler => Temporal3 {
                stages: 1,
                scale: 1,
                matrix: [[1, 0], [0, 0]],
                source: [1, 0],
                weights: [1, 0],
                weight_denominator: 1,
            },
            Self::RadauIIA => Temporal3 {
                stages: 2,
                scale: 2,
                matrix: [[3, 1], [-9, 5]],
                source: [4, -4],
                weights: [3, 1],
                weight_denominator: 4,
            },
        }
    }
}

impl Temporal3 {
    pub(super) fn stages(self) -> usize {
        self.stages
    }

    pub(super) fn scale(self) -> i16 {
        self.scale
    }

    pub(super) fn coefficient(self, row: usize, column: usize) -> i16 {
        self.matrix[row][column]
    }

    pub(super) fn source(self, stage: usize) -> i16 {
        self.source[stage]
    }

    pub(super) fn weight(self, stage: usize) -> u8 {
        self.weights[stage]
    }

    pub(super) fn weight_denominator(self) -> u8 {
        self.weight_denominator
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn channel3_accuracy_descriptor_inverse_tableau_source_and_quadrature_invariants() {
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            let descriptor = method.descriptor();
            // Independent forward tableaux: A*M = sigma*I, and A's last row
            // is the stiffly accurate quadrature rule installed at the endpoint.
            let (a, denominator) = match method {
                ChannelMethod3::BackwardEuler => ([[1, 0], [0, 0]], 1),
                ChannelMethod3::RadauIIA => ([[5, -1], [9, 3]], 12),
            };
            let count = descriptor.stages();
            assert_eq!(count, method.stages());
            assert_eq!(
                f64::from(descriptor.scale()).to_bits(),
                method.scale().to_bits()
            );
            let mut weight_sum = 0;
            for (row, tableau_row) in a[..count].iter().enumerate() {
                let mut source = 0;
                for column in 0..count {
                    let product: i32 = (0..count)
                        .map(|index| {
                            tableau_row[index] * i32::from(descriptor.coefficient(index, column))
                        })
                        .sum();
                    assert_eq!(
                        product,
                        if row == column {
                            denominator * i32::from(descriptor.scale())
                        } else {
                            0
                        }
                    );
                    source += descriptor.coefficient(row, column);
                    assert_eq!(
                        f64::from(descriptor.coefficient(row, column)).to_bits(),
                        method.temporal(row, column).to_bits()
                    );
                }
                assert_eq!(source, descriptor.source(row));
                assert_eq!(f64::from(source).to_bits(), method.source(row).to_bits());
                assert_eq!(
                    i32::from(descriptor.weight(row)) * denominator,
                    i32::from(descriptor.weight_denominator()) * a[count - 1][row]
                );
                assert_eq!(
                    (f64::from(descriptor.weight(row))
                        / f64::from(descriptor.weight_denominator()))
                    .to_bits(),
                    method.weight(row).to_bits()
                );
                weight_sum += descriptor.weight(row);
            }
            assert_eq!(weight_sum, descriptor.weight_denominator());
            if method == ChannelMethod3::RadauIIA {
                // Exact first and second moments at nodes 1/3 and 1.
                let first = i32::from(descriptor.weight(0)) + 3 * i32::from(descriptor.weight(1));
                let second = i32::from(descriptor.weight(0)) + 9 * i32::from(descriptor.weight(1));
                assert_eq!(2 * first, 3 * i32::from(descriptor.weight_denominator()));
                assert_eq!(3 * second, 9 * i32::from(descriptor.weight_denominator()));
            }
        }
    }
}
