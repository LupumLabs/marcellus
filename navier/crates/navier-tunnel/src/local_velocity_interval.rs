/// The common denominator `3 * 2^24` for candidates, voxel fractions and radii.
pub const LOCAL_VELOCITY_SCALE: u32 = 50_331_648;

/// An exact interval in units of the common inlet speed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalVelocityBounds {
    lower: i128,
    upper: i128,
}

impl LocalVelocityBounds {
    /// Closed interval endpoints over [`Self::DENOMINATOR`].
    pub fn numerators(self) -> [i128; 2] {
        [self.lower, self.upper]
    }

    pub const DENOMINATOR: i128 = LOCAL_VELOCITY_SCALE as i128 * LOCAL_VELOCITY_SCALE as i128;
}

/// Checks a radius over `D` for a centre over `D²` and energies over `2D²`.
pub(crate) fn check_local_velocity_interval(
    center: i64,
    primal_energy_twice: u128,
    dual_energy_twice: u128,
    radius: u32,
) -> Option<LocalVelocityBounds> {
    let extent = u128::from(radius) * u128::from(LOCAL_VELOCITY_SCALE);
    let doubled = 2 * extent;
    let square = doubled * doubled;
    // The energy product may exceed u128 even when each energy fits.
    if dual_energy_twice != 0 && primal_energy_twice > square / dual_energy_twice {
        return None;
    }
    let center = i128::from(center);
    let extent = extent as i128;
    Some(LocalVelocityBounds {
        lower: center - extent,
        upper: center + extent,
    })
}

/// Twice the energy numerator of one current through a unit or grounded edge.
pub(crate) fn current_energy_twice(magnitude: u64, ground: bool) -> Option<u128> {
    let current = u128::from(magnitude);
    let square = current * current;
    if ground {
        Some(square)
    } else if square <= u128::MAX / 2 {
        Some(2 * square)
    } else {
        None
    }
}

pub(crate) fn exact_local_velocity_interval(center: i64) -> LocalVelocityBounds {
    let center = i128::from(center);
    LocalVelocityBounds {
        lower: center,
        upper: center,
    }
}

/// Combines two checked single-observation intervals in coarse-minus-fine order.
pub(crate) fn subtract_local_velocity_bounds(
    coarse: LocalVelocityBounds,
    fine: LocalVelocityBounds,
) -> LocalVelocityBounds {
    // Each single-observation endpoint has magnitude below 2^64. Its centre
    // is an i64 and its extent is at most u32::MAX times the common scale.
    LocalVelocityBounds {
        lower: coarse.lower - fine.upper,
        upper: coarse.upper - fine.lower,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        LOCAL_VELOCITY_SCALE, check_local_velocity_interval, subtract_local_velocity_bounds,
    };

    #[test]
    fn subtraction_encloses_extreme_centres_with_unequal_radii() {
        let coarse_radius = u32::MAX;
        let fine_radius = u32::MAX / 3;
        let coarse = check_local_velocity_interval(i64::MAX, 1, 1, coarse_radius).unwrap();
        let fine = check_local_velocity_interval(i64::MIN, 1, 1, fine_radius).unwrap();
        let center = i128::from(i64::MAX) - i128::from(i64::MIN);
        let extent = i128::from(LOCAL_VELOCITY_SCALE)
            * (i128::from(coarse_radius) + i128::from(fine_radius));
        assert_eq!(
            subtract_local_velocity_bounds(coarse, fine).numerators(),
            [center - extent, center + extent]
        );
        assert_eq!(
            subtract_local_velocity_bounds(fine, coarse).numerators(),
            [-center - extent, -center + extent]
        );
    }
}
