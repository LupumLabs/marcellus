use std::num::{NonZeroU32, NonZeroUsize};

use approx::assert_relative_eq;
use helena::Error;

use super::*;

fn nz_u32(value: u32) -> NonZeroU32 {
    NonZeroU32::new(value).unwrap()
}

fn nz_usize(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

mod active;
mod ood;
mod runtime;
mod sensitivity;
mod sweep;
