#![no_std]

// Keep the extraction namespaces stable while compiling the production kernels in place.
#[path = "../src/exact_limbs.rs"]
mod exact_limbs;

#[path = "../src/certs/kyp_stein/periodic_tw2"]
pub mod periodic_stein_kyp_tw2_cert {
    pub mod kernel;
}

#[path = "../src/certs/kyp_stein/finite_band_stokes_box"]
pub mod finite_band_kyp_stokes_box_cert {
    pub mod kernel;
}

#[path = "../src/certs/kyp_stein/critical_endpoint"]
pub mod critical_endpoint_kyp_stein_cert {
    pub mod kernel;
}

#[path = "../src/certs/kyp_stein/gyroscopic_peano_spline"]
pub mod gyroscopic_kyp_peano_spline_cert {
    pub mod kernel;
}

#[path = "../src/certs/kyp_stein/rank_one/grid_witness"]
pub mod grid_witness {
    pub mod kernel;
    pub use kernel::{Ratio, Symmetric4, Witness};
}

#[path = "../src/certs/kyp_stein/rank_one/wide_witness"]
pub mod wide_witness {
    pub mod gram;
    pub mod kernel;
    pub mod limbs;
}

#[path = "../src/certs/shock_stokes_spline/stokes_fortin_spline"]
pub mod stokes_fortin_spline_cert {
    pub mod kernel;
}

#[path = "../src/hall_ct/energy_replay"]
pub mod hall_ct_energy_replay {
    pub mod kernel;
    pub mod scalar;
}

#[path = "../src/certs/kyp_stein/rank_one/local_exclusion"]
pub mod local_exclusion {
    pub mod kernel;
}

#[path = "../src/certs/kyp_stein/rank_one/terminal_cover"]
pub mod terminal_cover {
    pub mod kernel;
}

#[path = "../src/certs/kyp_stein/rank_one/rotation"]
pub mod rotation {
    pub mod cell;
    pub mod exclusion;
    pub mod kernel;
}

#[path = "../src/certs/kyp_stein/rank_one/trace_support"]
pub mod trace_support {
    pub mod kernel;
}

#[path = "../src/certs/kyp_stein/rank_one/moment_cover"]
pub mod moment_cover {
    pub mod kernel;
    pub mod layout;
}

#[path = "../src/certs/kyp_stein/hall_contrast"]
pub mod hall_contrast {
    pub mod kernel;
}
