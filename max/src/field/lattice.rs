/// Bits between the quantum and the least power of two above the bound.
const BITS: i32 = 49;

/// The unit in which flux is counted, a power of two in webers.
///
/// Sums and differences of whole multiples of the quantum are exact in `f64` while
/// they stay within `2^53` of them. Flux changes only by rounded impulses, so the
/// impulse of an edge leaves one face as the very number that enters the next, and
/// the net flux out of a cell stays exactly zero.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct Quantum {
    unit: f64,
    /// `1.5 * 2^52` quanta. Adding it leaves no bits below one quantum.
    shift: f64,
}

impl Quantum {
    /// Resolves `bound`, which lies below `2^49` quanta. None unless
    /// `bound` is above zero and squares of fluxes stay far from both ends of `f64`.
    pub(super) fn new(bound: f64) -> Option<Self> {
        if !(bound.is_normal() && bound > 0.0) {
            return None;
        }
        let exponent = ((bound.to_bits() >> 52) as i32) - 1023;
        let unit = 2_f64.powi(exponent + 1 - BITS);
        let shift = 1.5 * 2_f64.powi(52) * unit;
        ((unit * unit).is_normal() && (shift * shift).is_finite()).then_some(Self { unit, shift })
    }

    /// One quantum.
    pub(super) fn unit(self) -> f64 {
        self.unit
    }

    /// The nearest multiple of the quantum, for a value below `2^51` quanta.
    pub(super) fn round(self, value: f64) -> f64 {
        shifted(value, self.shift)
    }

    /// As [`round`](Self::round) for any value, at a higher cost.
    pub(super) fn round_any(self, value: f64) -> f64 {
        if value.abs() <= self.shift {
            (value / self.unit).round_ties_even() * self.unit
        } else {
            // From 2^52 quanta on, every `f64` is a whole multiple.
            value
        }
    }

    /// Whether a difference of two multiples that came out as `value` is exact.
    pub(super) fn is_exact(self, value: f64) -> bool {
        value.abs() <= self.shift
    }

    #[cfg(any(test, feature = "field-io"))]
    pub(super) fn divides(self, value: f64) -> bool {
        let quanta = value / self.unit;
        // The quotient rounds to zero for what is far less than one quantum.
        quanta.fract() == 0.0 && quanta * self.unit == value
    }

    /// The quanta in a multiple below `2^63` of them.
    pub(super) fn count(self, multiple: f64) -> i64 {
        (multiple / self.unit) as i64
    }
}

/// Operate at the spacing of the shift, then recover the signed impulse.
fn shifted<T>(value: T, shift: T) -> T
where
    T: Copy + std::ops::Add<Output = T> + std::ops::Sub<Output = T>,
{
    (value + shift) - shift
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rounding_gives_the_nearest_whole_multiple() {
        // The bound lies in [1, 2), so the quantum is 2^-48.
        for bound in [1.0, 1.7] {
            let (lattice, quantum) = (Quantum::new(bound).unwrap(), 2_f64.powi(-48));
            for value in [
                0.0,
                0.3,
                -1.0 / 3.0,
                1.9,
                -3.99,
                quantum * 0.49,
                quantum * 0.51,
            ] {
                let rounded = lattice.round(value);
                assert_eq!((rounded / quantum).fract(), 0.0, "{value}");
                assert!((rounded - value).abs() <= quantum / 2.0, "{value}");
            }
        }
    }

    #[test]
    fn both_signs_round_halfway_impulses_to_even_at_every_admitted_scale() {
        let cap = 15.0 * 2_f64.powi(47);
        for exponent in -511..=459 {
            let unit = 2_f64.powi(exponent);
            let bound = 2_f64.powi(exponent + 49).next_down();
            let quantum = Quantum::new(bound).unwrap();
            assert_eq!(quantum.unit(), unit);
            for count in [0.5, 1.5, 2.5, cap - 1.5, cap - 0.5, cap] {
                let impulse = count * unit;
                let expected = count.round_ties_even() * unit;
                assert_eq!(quantum.round(impulse), expected);
                assert_eq!(quantum.round(-impulse), -expected);
            }
            assert_eq!(quantum.round(-0.5 * unit).to_bits(), 0);
        }
    }

    #[test]
    fn four_reinforcing_edges_reverse_from_the_last_exact_count() {
        for exponent in [-511, -48, 0, 459] {
            let bound = 2_f64.powi(exponent + 49).next_down();
            let quantum = Quantum::new(bound).unwrap();
            let impulse = 15.0 * 2_f64.powi(47) * quantum.unit();
            let change = |u| {
                let a = quantum.round(u) - quantum.round(-u);
                let b = quantum.round(-u) - quantum.round(u);
                a - b
            };
            for sign in [-1.0, 1.0] {
                let before = sign * (2_f64.powi(49) - 1.0) * quantum.unit();
                let after = before + change(sign * impulse);
                assert_eq!(quantum.count(after), sign as i64 * ((1_i64 << 53) - 1));
                let restored = after + change(-sign * impulse);
                assert_eq!(restored.to_bits(), before.to_bits());
            }
        }
    }

    #[test]
    fn only_whole_multiples_divide() {
        for bound in [2_f64.powi(-400), 1.0, 2_f64.powi(49), 2_f64.powi(400)] {
            let lattice = Quantum::new(bound).unwrap();
            let unit = lattice.unit();
            for value in [0.0, unit, -3.0 * unit, 16.0 * bound] {
                assert!(lattice.divides(value), "{bound} {value}");
            }
            let least = f64::from_bits(1);
            for value in [least, -least, 0.5 * unit, unit.next_up(), f64::INFINITY] {
                assert!(!lattice.divides(value), "{bound} {value}");
            }
        }
    }

    #[test]
    fn a_wider_lattice_is_part_of_a_finer_one() {
        let (fine, wide) = (Quantum::new(1.0).unwrap(), Quantum::new(1000.0).unwrap());
        let value = wide.round(0.123_456_789);
        assert_ne!(value, fine.round(0.123_456_789));
        assert_eq!(fine.round(value), value);
    }

    #[test]
    fn bounds_without_a_usable_quantum_are_refused() {
        for bound in [0.0, -1.0, f64::NAN, f64::INFINITY, 1e-300, 1e-150, 1e160] {
            assert_eq!(Quantum::new(bound), None, "{bound}");
        }
    }
}
