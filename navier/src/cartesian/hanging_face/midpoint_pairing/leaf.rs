const fn width_scales(level: u8) -> Option<(i128, i128)> {
    // The two factors are s² and 45s⁴/16, where s = 2^level.
    match level {
        1 => Some((4, 45)),
        2 => Some((16, 720)),
        3 => Some((64, 11_520)),
        4 => Some((256, 184_320)),
        5 => Some((1_024, 2_949_120)),
        6 => Some((4_096, 47_185_920)),
        _ => None,
    }
}

/// Check inclusive endpoint words over `2^45` against the oriented upper midpoint pairing.
pub(crate) const fn check(
    a: i64,
    c: i64,
    d: i64,
    level: u8,
    reverse: bool,
    lo: i64,
    hi: i64,
) -> bool {
    let Some((scale_squared, endpoint_scale)) = width_scales(level) else {
        return false;
    };

    // With signed 64-bit inputs the scaled pairing numerator has magnitude
    // below 2^93. Each scaled endpoint has magnitude below 2^89.
    let a = a as i128;
    let c = c as i128;
    let d = d as i128;
    let numerator = (23_040 * 4_294_967_296_i128 + 1_080 * d - 7_320 * c - 84_600 * a)
        * scale_squared
        + 7_293 * a;
    let oriented = if reverse { -numerator } else { numerator };
    lo as i128 * endpoint_scale <= oriented && oriented <= hi as i128 * endpoint_scale
}
