//! Rational six-layer Hall certificates. [`verify`] uses a common design.
//! [`verify_split`] allows the mixed coordinates to vary by mode.
//!
//! At any rate from 230 through 255 this one design works for every
//! representable contrast at or below 113/215. No larger contrast in
//! the profile grid admits a common matrix. At 113/215 the first rate
//! is 226 over the reals and 230 with the shared 16-bit denominator.
//!
//! ```
//! use mhd::certs::kyp_stein::hall_contrast::{Design, Profile, verify};
//!
//! let profile = Profile { contrast_num: 113, contrast_den: 215, rate: 230 };
//! let design = Design {
//!     x: 15063,
//!     y: -19694,
//!     z: 29711,
//!     difference: 20039,
//!     denominator: 58474,
//! };
//! assert_eq!(verify(profile, design), Ok(()));
//! ```
//!
//! The largest contrast accepted by [`verify_split`] is 43/81. At that
//! contrast the real minimum lies between 194.49 and 194.491. This
//! encoded witness works at 198. It fails at zero contrast.
//!
//! ```
//! use mhd::certs::kyp_stein::hall_contrast::{Design, Profile, SplitDesign, verify_split};
//!
//! let profile = Profile { contrast_num: 43, contrast_den: 81, rate: 198 };
//! let design = SplitDesign {
//!     slow: Design {
//!         x: 15055, y: -19894, z: 29710, difference: 19840, denominator: 58614,
//!     },
//!     fast_x: 14654,
//!     fast_y: -19710,
//! };
//! assert_eq!(verify_split(profile, design), Ok(()));
//! ```

mod kernel;

pub use kernel::{Design, Profile, Rejection, SplitDesign, verify, verify_split};

impl core::fmt::Display for Rejection {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ZeroDenominator => "contrast and design denominators must be positive",
            Self::RateBelowThree => "Hall storage replay requires a rate of at least three",
            Self::SlowMode => "slow mode fails strict positivity",
            Self::FastMode => "fast mode fails strict positivity",
        })
    }
}

impl core::error::Error for Rejection {}

#[cfg(test)]
mod tests;
