/// Check `primitive' = energy_scale * (derivative_scale * center' + rhs_scale * rhs)^2`.
///
/// Time is local to the slab. Signed scales absorb the clock, orientation
/// and common denominator. The endpoint difference divided by the positive
/// energy scale gives the exact integrated square in these units.
/// The primitive is an untrusted witness. Its additive constant is free.
pub fn check_residual_energy_primitive(
    center: &HomPoly,
    derivative_scale: I256,
    rhs: &HomPoly,
    rhs_scale: I256,
    primitive: &HomPoly,
    energy_scale: I256,
) -> HomStatus {
    if !i256_is_canonical(energy_scale) {
        return HomStatus::InvalidWord;
    }
    if energy_scale.negative || i256_mag_is_zero(energy_scale) {
        return HomStatus::InvalidScale;
    }
    let velocity = hom_deriv(center);
    if velocity.status != HomStatus::Ok {
        return velocity.status;
    }
    let defect = hom_add_aligned(&velocity.poly, derivative_scale, rhs, rhs_scale);
    if defect.status != HomStatus::Ok {
        return defect.status;
    }
    let square = hom_mul(&defect.poly, &defect.poly);
    if square.status != HomStatus::Ok {
        return square.status;
    }
    let energy = hom_add_aligned(&square.poly, energy_scale, &HOM_POLY_ZERO, I256_ZERO);
    if energy.status != HomStatus::Ok {
        return energy.status;
    }
    let density = hom_deriv(primitive);
    if density.status != HomStatus::Ok {
        return density.status;
    }
    hom_equal(&density.poly, &energy.poly)
}
