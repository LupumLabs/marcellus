use super::{CellCharge, Chart, Error, Parameters24};

pub(super) const AMPLITUDE: u64 = 23 << 31;
pub(super) const CELL_SLEW: u64 = 1 << 27;
pub(super) const HEIGHT_COMPONENT: u64 = 1 << 36;

// Outward four-event full-box bound 1999117391/2^48, divided by four.
// Its continuum interpretation requires the stored-shape mass/transport proof.
pub(super) const EVENT_JUMP_Q64: u64 = 32_753_539_334_144;

impl Parameters24 {
    pub fn new(ratios: [[u32; 2]; 5]) -> Result<Self, Error> {
        let mut index = 0;
        while index < 5 {
            let numerator = u64::from(ratios[index][0]);
            let denominator = u64::from(ratios[index][1]);
            if numerator == 0
                || denominator == 0
                || numerator >= 1 << 24
                || denominator >= 1 << 24
                || 200 * numerator < 199 * denominator
                || 200 * numerator > 201 * denominator
            {
                return Err(Error::Parameter);
            }
            index += 1;
        }
        let rho_n = u128::from(ratios[1][0]);
        let rho_d = u128::from(ratios[1][1]);
        let g_n = u128::from(ratios[3][0]);
        let g_d = u128::from(ratios[3][1]);
        let gamma_n = u128::from(ratios[4][0]);
        let gamma_d = u128::from(ratios[4][1]);
        // Three 24-bit factors and one addition fit within 73 bits.
        let kappa_numerator = rho_n * g_n * gamma_d + gamma_n * rho_d * g_d;
        let kappa_denominator = rho_d * g_d * gamma_d;
        Ok(Self {
            ratios,
            kappa_numerator,
            kappa_denominator,
        })
    }

    pub const fn ratios(self) -> [[u32; 2]; 5] {
        self.ratios
    }

    pub const fn kappa_ratio(self) -> (u128, u128) {
        (self.kappa_numerator, self.kappa_denominator)
    }
}

impl Chart {
    /// Actual Q48 signed coefficients, in powers y^2, y^3, y^4, y^5.
    pub const fn coefficients_q48(self) -> [i64; 4] {
        match self {
            Self::Cubic => [59_939_059_067_282, -26_107_962_246_151, 0, 0],
            Self::Quintic => [
                64_193_253_237_371,
                -37_439_189_723_354,
                9_968_134_676_579,
                -2_863_337_990_938,
            ],
        }
    }

    pub const fn beta_q48(self) -> u64 {
        match self {
            Self::Cubic => 33_831_096_821_131,
            Self::Quintic => 33_858_860_199_658,
        }
    }

    pub(super) const fn swapped(self) -> Self {
        match self {
            Self::Cubic => Self::Quintic,
            Self::Quintic => Self::Cubic,
        }
    }

    pub(super) const fn charge(self, swap: bool) -> CellCharge {
        let (residual_squared, kinematic) = match self {
            Self::Cubic => (199_424_442_726_489, 829_518_518_227),
            Self::Quintic => (138_013_731_186_640, 830_572_410_819),
        };
        CellCharge {
            forcing_squared: 36_877_368_136_023_967,
            residual_squared,
            kinematic,
            jump: if swap { EVENT_JUMP_Q64 } else { 0 },
            events: if swap { 1 } else { 0 },
        }
    }
}
