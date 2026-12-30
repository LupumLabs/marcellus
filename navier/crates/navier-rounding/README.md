# navier-rounding

A utility crate of the `navier` workspace that converts an exact integer ratio
times a power of two to binary64. `Divisor::round` gives the nearest `f64`, ties
to even. `Divisor::bounds` gives the greatest `f64` at or below the exact value
and the least one at or above it.

```rust
use navier_rounding::Divisor;
use num_bigint::{BigInt, BigUint};

let (one, ten) = (BigInt::from(1), BigUint::from(10_u8));
let tenth = Divisor::new(&ten).expect("nonzero");
assert_eq!(tenth.round(&one, 0), Ok(0.1));
// The `f64` nearest to 1/10 lies above it.
assert_eq!(tenth.bounds(&one, 0), (0.1_f64.next_down(), 0.1));
```

A positive denominator is checked once. Zero is exact, while a nonzero input
rounding to zero and a finite input overflowing to infinity return distinct
signed errors. Callers can recover the IEEE result with
`RangeRefusal::ieee_word`. The bounds have no error case: past the largest finite
value the outer one is infinite.

The kernel uses `no_std` and allocating integers. Workspace is proportional
to operand size even at extreme exponents. Callers accepting untrusted input
must limit the input integer sizes.

Licensed under AGPL-3.0-only.
