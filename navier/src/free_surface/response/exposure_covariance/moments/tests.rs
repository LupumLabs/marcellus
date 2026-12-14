//! Tests of the moment kernels against the rigorous reference in
//! [`super::reference`]: every enclosure must contain the whole reference
//! interval, and its width is measured against the stated bound.

mod producer;
mod sinc;
mod tables;
