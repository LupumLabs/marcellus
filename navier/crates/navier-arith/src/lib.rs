//! Exact bounded integer arithmetic and polynomial sign-checking kernels.
//!
//! This crate holds `no_std`, zero-dependency verification kernels designed for
//! direct Charon/Aeneas extraction into Lean.
#![forbid(unsafe_code)]
#![no_std]

#[cfg(test)]
extern crate std;

pub mod hom_poly;
pub mod unit_sign;
