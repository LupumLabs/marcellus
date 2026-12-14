//! Pure raw-word assembly of one timestep-scaled periodic Stokes momentum row.
//!
//! Capturing the actual fields and stored coefficients belongs to the native
//! adapter. This helper performs no floating arithmetic and grants no custody.

use super::triple::Term;

const ONE: u64 = 0x3ff0000000000000;

#[derive(Debug, Clone, Copy)]
pub(crate) struct MomentumWords {
    pub(crate) velocity: u64,
    pub(crate) source: u64,
    pub(crate) force: u64,
    pub(crate) timestep: u64,
    pub(crate) inverse_spacing: u64,
    pub(crate) rates: [u64; 3],
    pub(crate) ahead: [u64; 3],
    pub(crate) back: [u64; 3],
    pub(crate) pressure_head: u64,
    pub(crate) pressure_tail: u64,
}

impl MomentumWords {
    /// Repeated center terms retain the uncombined stored coefficient words.
    pub(crate) fn terms(&self) -> [Term; 17] {
        [
            Term {
                factors: [ONE, ONE, self.velocity],
                subtract: false,
            },
            Term {
                factors: [ONE, ONE, self.source],
                subtract: true,
            },
            Term {
                factors: [self.timestep, self.rates[0], self.ahead[0]],
                subtract: true,
            },
            Term {
                factors: [self.timestep, self.rates[0], self.velocity],
                subtract: false,
            },
            Term {
                factors: [self.timestep, self.rates[0], self.back[0]],
                subtract: true,
            },
            Term {
                factors: [self.timestep, self.rates[0], self.velocity],
                subtract: false,
            },
            Term {
                factors: [self.timestep, self.rates[1], self.ahead[1]],
                subtract: true,
            },
            Term {
                factors: [self.timestep, self.rates[1], self.velocity],
                subtract: false,
            },
            Term {
                factors: [self.timestep, self.rates[1], self.back[1]],
                subtract: true,
            },
            Term {
                factors: [self.timestep, self.rates[1], self.velocity],
                subtract: false,
            },
            Term {
                factors: [self.timestep, self.rates[2], self.ahead[2]],
                subtract: true,
            },
            Term {
                factors: [self.timestep, self.rates[2], self.velocity],
                subtract: false,
            },
            Term {
                factors: [self.timestep, self.rates[2], self.back[2]],
                subtract: true,
            },
            Term {
                factors: [self.timestep, self.rates[2], self.velocity],
                subtract: false,
            },
            Term {
                factors: [self.timestep, self.inverse_spacing, self.pressure_head],
                subtract: false,
            },
            Term {
                factors: [self.timestep, self.inverse_spacing, self.pressure_tail],
                subtract: true,
            },
            Term {
                factors: [self.timestep, ONE, self.force],
                subtract: true,
            },
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn momentum_row_has_exact_seventeen_slots() {
        let words = MomentumWords {
            velocity: 1,
            source: 2,
            force: 3,
            timestep: 4,
            inverse_spacing: 5,
            rates: [6, 7, 8],
            ahead: [9, 10, 11],
            back: [12, 13, 14],
            pressure_head: 15,
            pressure_tail: 16,
        };
        let terms = words.terms();
        let expected = [
            ([ONE, ONE, 1], false),
            ([ONE, ONE, 2], true),
            ([4, 6, 9], true),
            ([4, 6, 1], false),
            ([4, 6, 12], true),
            ([4, 6, 1], false),
            ([4, 7, 10], true),
            ([4, 7, 1], false),
            ([4, 7, 13], true),
            ([4, 7, 1], false),
            ([4, 8, 11], true),
            ([4, 8, 1], false),
            ([4, 8, 14], true),
            ([4, 8, 1], false),
            ([4, 5, 15], false),
            ([4, 5, 16], true),
            ([4, ONE, 3], true),
        ];
        for (index, (term, (factors, subtract))) in terms.iter().zip(expected).enumerate() {
            assert_eq!(term.factors, factors, "slot {index}");
            assert_eq!(term.subtract, subtract, "slot {index}");
        }
        assert!(super::super::triple::evaluate(&terms).is_ok());
    }
}
