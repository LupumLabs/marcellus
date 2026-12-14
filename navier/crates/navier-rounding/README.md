# navier-rounding

Round an exact integer ratio times a power of two to binary64, nearest with
ties to even. A positive denominator is checked once. Zero is exact, while a
nonzero input rounding to zero and a finite input overflowing to infinity
return distinct signed errors. Callers can recover the IEEE result with
`RangeRefusal::ieee_word`.

The kernel uses `no_std` and allocating integers. Workspace is proportional
to operand size even at extreme exponents. Callers accepting untrusted input
must limit the input integer sizes.

Licensed under AGPL-3.0-only.
