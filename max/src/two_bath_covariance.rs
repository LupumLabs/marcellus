use std::{
    fmt,
    num::{NonZeroU16, NonZeroU32},
};

mod kernel;

/// Named bath inputs, following the two exterior ports in the reference frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bath {
    /// Reference port 2, with the smaller variance.
    Cold,
    /// Reference port 3, with the larger variance.
    Hot,
}

/// Proposed variances of centered, uncorrelated bath input waves.
///
/// Both variances use the same units, the square of the power-normalized
/// wave amplitude. Certification requires `cold < hot`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoBathVariances {
    /// Cold variance numerator, which may be zero.
    pub cold: u16,
    /// Hot variance numerator.
    pub hot: u16,
    /// Common positive variance denominator.
    pub denominator: NonZeroU16,
}

/// Proposed dimensionless hot direction Gram in the registered bath coordinates.
///
/// Certification checks that this symmetric matrix has trace one and
/// determinant zero. Its complement in the identity is the cold Gram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoBathHotGram {
    /// Numerator of the diagonal entry for reference bath coordinate 0.
    pub first: u32,
    /// Signed numerator of both off-diagonal entries.
    pub cross: i32,
    /// Numerator of the diagonal entry for reference bath coordinate 1.
    pub second: u32,
    /// Common positive denominator.
    pub denominator: NonZeroU32,
}

/// Refusal to register a reference or certify a two-bath covariance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TwoBathCovarianceError {
    /// A column norm or distinct column dot product differs from its target.
    FrameColumnDotMismatch {
        /// Index of the first column.
        left: usize,
        /// Index of the second column.
        right: usize,
    },
    /// The block from the reference bath inputs to the exterior is singular.
    SingularEmission,
    /// The named cold variance is greater than or equal to the hot variance.
    VarianceOrder {
        /// Proposed cold numerator.
        cold: u16,
        /// Proposed hot numerator.
        hot: u16,
    },
    /// The submitted hot Gram fails the trace-one or determinant-zero check.
    InvalidHotGram,
    /// The proposed integer square root failed exact verification.
    InvalidSquareProposal,
}

impl fmt::Display for TwoBathCovarianceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FrameColumnDotMismatch { left, right } => {
                write!(
                    f,
                    "reference columns {left} and {right} fail the orthogonality check"
                )
            }
            Self::SingularEmission => f.write_str("reference bath-to-exterior block is singular"),
            Self::VarianceOrder { cold, hot } => {
                write!(
                    f,
                    "cold variance numerator {cold} must be less than hot numerator {hot}"
                )
            }
            Self::InvalidHotGram => {
                f.write_str("hot Gram must have trace one and determinant zero")
            }
            Self::InvalidSquareProposal => {
                f.write_str("integer square-root proposal failed the exact floor check")
            }
        }
    }
}

impl std::error::Error for TwoBathCovarianceError {}

/// Checked rational orthogonal reference in a power-normalized port basis.
///
/// Rows are outgoing coordinates and columns are incoming coordinates.
/// Their common order is exterior 0, exterior 1, cold bath, hot bath.
/// A bath-input rotation can realize a submitted Gram while preserving the
/// two signed exterior-input columns fixed by this reference.
#[derive(Debug)]
pub struct TwoBathFrame {
    columns: [[i32; 4]; 4],
    denominator: NonZeroU32,
}

impl TwoBathFrame {
    /// Register columns over one positive denominator.
    ///
    /// Checks all column norms and pairwise dot products and requires an
    /// invertible bath-input-to-exterior block.
    pub fn register(
        columns: [[i32; 4]; 4],
        denominator: NonZeroU32,
    ) -> Result<Self, TwoBathCovarianceError> {
        for (right, right_column) in columns.iter().enumerate() {
            for (left, left_column) in columns[..=right].iter().enumerate() {
                if !kernel::pair_matches(
                    *left_column,
                    *right_column,
                    denominator.get(),
                    left == right,
                ) {
                    return Err(TwoBathCovarianceError::FrameColumnDotMismatch { left, right });
                }
            }
        }
        let frame = Self {
            columns,
            denominator,
        };
        let [left, right] = frame.emission_rows();
        if !kernel::emission_invertible(left, right) {
            return Err(TwoBathCovarianceError::SingularEmission);
        }
        Ok(frame)
    }

    /// Return the exact signed reference column numerators.
    pub const fn columns(&self) -> &[[i32; 4]; 4] {
        &self.columns
    }

    /// Return the common positive reference denominator.
    pub const fn denominator(&self) -> NonZeroU32 {
        self.denominator
    }

    const fn emission_rows(&self) -> [[i32; 2]; 2] {
        let cold = self.columns[2];
        let hot = self.columns[3];
        [[cold[0], hot[0]], [cold[1], hot[1]]]
    }

    /// Bind ordered bath variances and a hot Gram to this reference.
    ///
    /// Successful replay establishes compatibility with real orthogonal and
    /// Gaussian-rational unitary completions in the stated port model. The
    /// receipt also decides existence of a real-rational orthogonal
    /// completion. An actual device's coupling and bath statistics need
    /// independent evidence.
    pub fn certify(
        &self,
        variances: TwoBathVariances,
        hot_gram: TwoBathHotGram,
    ) -> Result<TwoBathCovarianceReceipt<'_>, TwoBathCovarianceError> {
        let TwoBathVariances {
            cold,
            hot,
            denominator: variance_scale,
        } = variances;
        if cold >= hot {
            return Err(TwoBathCovarianceError::VarianceOrder { cold, hot });
        }
        let TwoBathHotGram {
            first,
            cross,
            second,
            denominator: projector_scale,
        } = hot_gram;
        let projector_scale = projector_scale.get();
        if !kernel::check_projector(first, cross, second, projector_scale) {
            return Err(TwoBathCovarianceError::InvalidHotGram);
        }

        // Two u32 words have an exact u64 product. Replay checks the proposal.
        let product = u64::from(first) * u64::from(projector_scale);
        let root = u32::try_from(product.isqrt())
            .map_err(|_| TwoBathCovarianceError::InvalidSquareProposal)?;
        let real_rational = kernel::check_square(first, projector_scale, root)
            .ok_or(TwoBathCovarianceError::InvalidSquareProposal)?;

        let [row0, row1] = self.emission_rows();
        let entry = |left, right| {
            kernel::read_entry(
                left,
                right,
                first,
                cross,
                second,
                projector_scale,
                cold,
                hot,
            )
        };
        let (cold00, hot00, covariance00) = entry(row0, row0);
        let (cold01, hot01, covariance01) = entry(row0, row1);
        let (cold11, hot11, covariance11) = entry(row1, row1);
        let (gram_scale, covariance_scale) = kernel::read_scales(
            self.denominator.get(),
            projector_scale,
            variance_scale.get(),
        );

        Ok(TwoBathCovarianceReceipt {
            frame: self,
            variances,
            hot_gram,
            real_rational,
            cold_exterior: TwoBathExteriorForm {
                numerators: [cold00, cold01, cold11],
                denominator: gram_scale,
            },
            hot_exterior: TwoBathExteriorForm {
                numerators: [hot00, hot01, hot11],
                denominator: gram_scale,
            },
            covariance: TwoBathExteriorForm {
                numerators: [covariance00, covariance01, covariance11],
                denominator: covariance_scale,
            },
        })
    }
}

/// Exact symmetric two-port form in the signed exterior basis.
///
/// The upper triangular entries share a positive, unreduced denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoBathExteriorForm {
    numerators: [i128; 3],
    denominator: u128,
}

impl TwoBathExteriorForm {
    /// Return the signed numerators in `[00, 01, 11]` order.
    pub const fn numerators(&self) -> [i128; 3] {
        self.numerators
    }

    /// Return the common positive, unreduced denominator.
    pub const fn denominator(&self) -> u128 {
        self.denominator
    }
}

/// A validated joint exterior covariance bound to one immutable reference.
#[derive(Debug)]
pub struct TwoBathCovarianceReceipt<'frame> {
    frame: &'frame TwoBathFrame,
    variances: TwoBathVariances,
    hot_gram: TwoBathHotGram,
    real_rational: bool,
    cold_exterior: TwoBathExteriorForm,
    hot_exterior: TwoBathExteriorForm,
    covariance: TwoBathExteriorForm,
}

impl<'frame> TwoBathCovarianceReceipt<'frame> {
    /// Return the exact reference borrowed by the receipt.
    pub const fn frame(&self) -> &'frame TwoBathFrame {
        self.frame
    }

    /// Return the original ordered variance words.
    pub const fn variances(&self) -> TwoBathVariances {
        self.variances
    }

    /// Return the original hot Gram words in the reference bath coordinates.
    pub const fn hot_gram(&self) -> TwoBathHotGram {
        self.hot_gram
    }

    /// Whether a real orthogonal completion can use only rational entries.
    ///
    /// This is decided by the exact square check on the first hot diagonal,
    /// including the zero-pivot case. Real and Gaussian-rational compatible
    /// completions exist for every certified receipt.
    pub const fn has_real_rational_completion(&self) -> bool {
        self.real_rational
    }

    /// Return the selected bath's dimensionless exterior Gram.
    ///
    /// For the reference emission block `L0` and hot projector `P`, the cold
    /// and hot Grams are `L0 (I - P) L0^T` and `L0 P L0^T`.
    pub const fn exterior_gram(&self, bath: Bath) -> TwoBathExteriorForm {
        match bath {
            Bath::Cold => self.cold_exterior,
            Bath::Hot => self.hot_exterior,
        }
    }

    /// Return the sum of the two exterior Grams weighted by their named variances.
    ///
    /// Entries have the units of a centered covariance in the power-normalized
    /// exterior wave basis. The signed cross entry uses its registered polarity.
    pub const fn covariance(&self) -> TwoBathExteriorForm {
        self.covariance
    }
}

#[cfg(test)]
mod tests {
    use super::kernel::check_square;

    #[test]
    fn proposed_root_must_satisfy_both_floor_bounds() {
        assert_eq!(check_square(5, 5, 4), None);
        assert_eq!(check_square(5, 5, 6), None);
        assert_eq!(check_square(5, 5, 5), Some(true));
        assert_eq!(check_square(5, 6, 5), Some(false));
        assert_eq!(check_square(0, u32::MAX, 0), Some(true));
    }
}
