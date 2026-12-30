//! Structure-preserving geometry for scientific field visualization.
//!
//! Computations consume their plan and borrow the caller's work meter.
//! No renderer handle, clock or I/O capability enters the geometry kernel.

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(doctest, doc = include_str!("../README.md"))]

extern crate alloc;

pub mod geom;
pub mod mhd;
pub mod render;
