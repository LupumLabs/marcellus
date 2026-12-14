//! Sign-preserving binary encoding and exact product-unit rounding.
//!
//! Native floating primitive semantics remain a separate obligation.

use super::{NonZeroRegister, Register};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryFormat {
    Binary32,
    Binary64,
}

impl BinaryFormat {
    /// Rounds `numerator * 2^-2148` to nearest, with ties to even.
    ///
    /// Every 66-limb magnitude has an output, including signed zero and infinity.
    /// This is a reference integer computation, not a native floating operation.
    pub fn round_product_units(self, sign: Sign, numerator: &Register<66>) -> BinaryWord {
        let (fraction_bits, max_scale) = self.parameters();
        let minimum_shift = match self {
            Self::Binary32 => 1999,
            Self::Binary64 => 1074,
        };
        let highest = match numerator.highest_bit() {
            Some(position) => 64 * position.limb + position.bit as usize,
            None => 0,
        };
        let normal_floor = minimum_shift + fraction_bits as usize;
        if highest > normal_floor + usize::from(max_scale) {
            return LatticePoint {
                lattice: BinaryLattice {
                    format: self,
                    scale: max_scale,
                },
                significand: 2_u64 << fraction_bits,
            }
            .encode(sign);
        }
        let scale = highest.saturating_sub(normal_floor);
        let shift = minimum_shift + scale;
        let mut denominator = Register::ZERO;
        denominator.limbs[shift / 64] = 1_u64 << (shift % 64);
        let rounded = numerator.div_round_ties_even(&NonZeroRegister(denominator));
        LatticePoint {
            lattice: BinaryLattice {
                format: self,
                scale: scale as u16,
            },
            significand: rounded.limbs[0],
        }
        .encode(sign)
    }

    fn parameters(self) -> (u32, u16) {
        match self {
            Self::Binary32 => (23, 253),
            Self::Binary64 => (52, 2045),
        }
    }
}

/// Arithmetic signs retain the distinction between both zero encodings.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Positive,
    Negative,
}

/// Stored output words, including infinities produced by rounding overflow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryWord {
    Binary32(u32),
    Binary64(u64),
}

impl BinaryWord {
    /// Returns the stored word, zero-extending binary32 to 64 bits.
    pub fn to_bits(self) -> u64 {
        match self {
            Self::Binary32(bits) => u64::from(bits),
            Self::Binary64(bits) => bits,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum EncodingError {
    #[error("binary lattice scale exceeds the format's finite range")]
    Scale,
    #[error("rounded significand exceeds the format's carry limit")]
    Significand,
    #[error("rounded significand is below the selected normal lattice")]
    Unnormalized,
}

/// A lattice spacing of `2^scale` minimum subnormal units.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryLattice {
    format: BinaryFormat,
    scale: u16,
}

impl BinaryLattice {
    pub fn new(format: BinaryFormat, scale: u16) -> Result<Self, EncodingError> {
        if scale > format.parameters().1 {
            return Err(EncodingError::Scale);
        }
        Ok(Self { format, scale })
    }

    /// Rounds `numerator / denominator` in this lattice's units, then encodes it.
    ///
    /// Refuses a result outside the selected binade instead of changing lattices
    /// or rounding twice. Work is bounded by register division and limb scans.
    pub fn round<const LIMBS: usize>(
        self,
        sign: Sign,
        numerator: &Register<LIMBS>,
        denominator: &NonZeroRegister<LIMBS>,
    ) -> Result<BinaryWord, EncodingError> {
        let rounded = numerator.div_round_ties_even(denominator);
        let mut index = 1;
        while index < LIMBS {
            if rounded.limbs[index] != 0 {
                return Err(EncodingError::Significand);
            }
            index += 1;
        }
        let point = self.point(rounded.limbs[0])?;
        Ok(point.encode(sign))
    }

    pub fn point(self, significand: u64) -> Result<LatticePoint, EncodingError> {
        let fraction_bits = self.format.parameters().0;
        let hidden = 1_u64 << fraction_bits;
        if significand > 2 * hidden {
            return Err(EncodingError::Significand);
        }
        if self.scale != 0 && significand < hidden {
            return Err(EncodingError::Unnormalized);
        }
        Ok(LatticePoint {
            lattice: self,
            significand,
        })
    }
}

/// A representable lattice index, including the single carry into the next binade.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LatticePoint {
    lattice: BinaryLattice,
    significand: u64,
}

impl LatticePoint {
    pub fn encode(self, sign: Sign) -> BinaryWord {
        let fraction_bits = self.lattice.format.parameters().0;
        // The hidden bit and a significand carry become exponent bits directly.
        let magnitude = (u64::from(self.lattice.scale) << fraction_bits) + self.significand;
        match self.lattice.format {
            BinaryFormat::Binary32 => {
                let sign = match sign {
                    Sign::Positive => 0,
                    Sign::Negative => 1_u32 << 31,
                };
                BinaryWord::Binary32(sign | magnitude as u32)
            }
            BinaryFormat::Binary64 => {
                let sign = match sign {
                    Sign::Positive => 0,
                    Sign::Negative => 1_u64 << 63,
                };
                BinaryWord::Binary64(sign | magnitude)
            }
        }
    }
}
