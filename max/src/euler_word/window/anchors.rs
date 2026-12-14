//! Exact rational checks for fitted moment anchors on shared support nodes.

use super::anchor_arithmetic::{SignedFraction, SignedRatio, power_bounds};
use super::arithmetic::{Fraction, taylor_lower};
use super::{
    Error, MAX_ANCHOR_DEGREES, MAX_ANCHOR_NODES, MAX_ANCHOR_PRECISION, MAX_TAYLOR_ORDER, Ratio,
};

/// Fitted columns and a checked inverse for a mixed-node Euler moment law.
///
/// With `m` listed degrees and `n` nodes, the mixing matrix is `n` by `m + 1`.
/// Both square matrices are `m + 1` by `m + 1`.
#[derive(Clone, Copy, Debug)]
pub struct AnchorCertificate<'a> {
    /// The positive, strictly increasing degrees of the covered rates.
    pub degrees: &'a [u64],
    /// Distinct, strictly increasing nodes with physical times
    /// `-ln(node) / spacing` in the checked window.
    pub nodes: &'a [Ratio],
    /// The nonnegative mixing matrix in node-major order. Each column sums
    /// to one, and every node has positive weight in at least one column.
    pub mix: &'a [Ratio],
    /// The fitted anchor matrix in row-major order, with a first row of ones
    /// and one row per listed degree after it.
    pub fitted: &'a [SignedRatio],
    /// The inverse of the fitted matrix, in row-major order.
    pub inverse: &'a [SignedRatio],
    /// The positive radius used for the facet and displacement inequalities when needed.
    pub radius: Ratio,
    /// The exponent of the uniform dyadic denominator for directed powers.
    pub precision: u32,
    /// The largest degree in the positive lower Taylor sum for the window.
    pub taylor_order: u32,
}

pub(super) fn check_anchor_shape(cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let degree_count = cert.degrees.len();
    let node_count = cert.nodes.len();
    if degree_count > MAX_ANCHOR_DEGREES
        || node_count > MAX_ANCHOR_NODES
        || cert.precision > MAX_ANCHOR_PRECISION
        || cert.taylor_order > MAX_TAYLOR_ORDER
    {
        return Err(Error::ProfileLimit);
    }
    if degree_count == 0 || node_count == 0 {
        return Err(Error::InvalidCertificate);
    }
    if node_count > 2 * degree_count {
        return Err(Error::ProfileLimit);
    }
    // The caps bound both the products here and the matrix offsets below.
    let width = degree_count + 1;
    if cert.mix.len() != node_count * width
        || cert.fitted.len() != width * width
        || cert.inverse.len() != width * width
    {
        return Err(Error::InvalidCertificate);
    }
    let mut coordinate = 0;
    let mut previous = 0;
    while coordinate < degree_count {
        let degree = cert.degrees[coordinate];
        if degree <= previous {
            return Err(Error::InvalidCertificate);
        }
        previous = degree;
        coordinate += 1;
    }
    Ok(())
}

pub(super) fn check_anchors(
    gamma: Fraction,
    span: Fraction,
    cert: AnchorCertificate<'_>,
) -> Result<(), Error> {
    if let Err(error) = check_anchor_shape(cert) {
        return Err(error);
    }
    if gamma.is_zero() || span.is_zero() {
        return Err(Error::InvalidCertificate);
    }
    let Some(radius) = Fraction::new(cert.radius) else {
        return Err(Error::InvalidCertificate);
    };
    if radius.is_zero() {
        return Err(Error::InvalidCertificate);
    }
    let square_fits = radius_square_fits(radius);
    if let Err(error) = check_anchor_support_and_mixing(span, cert) {
        return Err(radius_refusal(square_fits, error));
    }
    // A wide radius needs a successful geometry probe before the inverse check.
    if !square_fits && !check_geometry_probe(gamma, radius, cert) {
        return Err(Error::ArithmeticLimit);
    }
    if let Err(error) = check_inverse(cert) {
        return Err(radius_refusal(square_fits, error));
    }
    if !square_fits {
        return Ok(());
    }
    match check_squared_geometry(gamma, radius, cert) {
        Ok(()) => Ok(()),
        Err(error) => {
            if check_geometry_probe(gamma, radius, cert) {
                Ok(())
            } else {
                Err(error)
            }
        }
    }
}

fn check_squared_geometry(
    gamma: Fraction,
    radius: Fraction,
    cert: AnchorCertificate<'_>,
) -> Result<(), Error> {
    let Some(radius_squared) = radius.mul(radius) else {
        return Err(Error::ArithmeticLimit);
    };
    if let Err(error) = check_facets(gamma, radius_squared, cert) {
        return Err(error);
    }
    check_displacements(radius_squared, cert)
}

#[allow(
    clippy::collapsible_if,
    reason = "Keep the alternate replay stages explicit for extraction."
)]
fn check_geometry_probe(gamma: Fraction, radius: Fraction, cert: AnchorCertificate<'_>) -> bool {
    if let Ok(()) = check_zero_error(cert) {
        if let Ok(()) = check_fitted_masses(gamma, cert) {
            return true;
        }
    }
    // A scalar moment needs only the linear facet and displacement bounds.
    if cert.degrees.len() == 1 {
        if let Ok(()) = check_linear_facets(gamma, radius, cert) {
            if let Ok(()) = check_linear_displacements(radius, cert) {
                return true;
            }
        }
    }
    false
}

fn check_anchor_support_and_mixing(
    span: Fraction,
    cert: AnchorCertificate<'_>,
) -> Result<(), Error> {
    if let Err(error) = check_support(span, cert) {
        return Err(error);
    }
    check_mixing(cert)
}

fn radius_square_fits(radius: Fraction) -> bool {
    let ratio = radius.as_ratio();
    // The reduced words stay coprime when squared, and each square fits up to u64::MAX.
    let limit = u64::MAX as u128;
    ratio.numerator <= limit && ratio.denominator <= limit
}

fn radius_refusal(square_fits: bool, error: Error) -> Error {
    // Radius overflow preceded support, mixing, and inverse errors in squared replay.
    if square_fits {
        error
    } else {
        Error::ArithmeticLimit
    }
}

fn check_support(span: Fraction, cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let Some(lower) = taylor_lower(span, cert.taylor_order) else {
        return Err(Error::ArithmeticLimit);
    };
    // The Taylor sum is positive. Its reciprocal fits in the same words,
    // even when a node multiplied by the sum would overflow.
    let Some(cutoff) = Fraction::whole(1).div(lower) else {
        return Err(Error::ArithmeticLimit);
    };
    check_support_nodes(cutoff, cert)
}

fn check_support_nodes(cutoff: Fraction, cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let one = Fraction::whole(1);
    let mut previous = Fraction::whole(0);
    let mut j = 0;
    while j < cert.nodes.len() {
        let Some(node) = Fraction::new(cert.nodes[j]) else {
            return Err(Error::InvalidCertificate);
        };
        if !previous.lt(node) || !node.le(one) {
            return Err(Error::InvalidCertificate);
        }
        if !cutoff.le(node) {
            return Err(Error::InvalidCertificate);
        }
        previous = node;
        j += 1;
    }
    Ok(())
}

fn mix_column_mass(cert: AnchorCertificate<'_>, anchor: usize) -> Result<Fraction, Error> {
    let width = cert.degrees.len() + 1;
    let mut mass = Fraction::whole(0);
    let mut node = 0;
    while node < cert.nodes.len() {
        let Some(weight) = Fraction::new(cert.mix[node * width + anchor]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(sum) = mass.add(weight) else {
            return Err(Error::ArithmeticLimit);
        };
        mass = sum;
        node += 1;
    }
    Ok(mass)
}

fn mix_row_used(cert: AnchorCertificate<'_>, node: usize) -> Result<bool, Error> {
    let width = cert.degrees.len() + 1;
    let mut anchor = 0;
    while anchor < width {
        let Some(weight) = Fraction::new(cert.mix[node * width + anchor]) else {
            return Err(Error::InvalidCertificate);
        };
        if !weight.is_zero() {
            return Ok(true);
        }
        anchor += 1;
    }
    Ok(false)
}

fn check_mix_columns(cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let width = cert.degrees.len() + 1;
    let one = Fraction::whole(1);
    let mut anchor = 0;
    while anchor < width {
        let mass = match mix_column_mass(cert, anchor) {
            Ok(mass) => mass,
            Err(error) => return Err(error),
        };
        if !mass.same(one) {
            return Err(Error::InvalidCertificate);
        }
        anchor += 1;
    }
    Ok(())
}

fn check_mix_rows(cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let mut node = 0;
    while node < cert.nodes.len() {
        let used = match mix_row_used(cert, node) {
            Ok(used) => used,
            Err(error) => return Err(error),
        };
        if !used {
            return Err(Error::InvalidCertificate);
        }
        node += 1;
    }
    Ok(())
}

fn check_mixing(cert: AnchorCertificate<'_>) -> Result<(), Error> {
    if let Err(error) = check_mix_columns(cert) {
        return Err(error);
    }
    check_mix_rows(cert)
}

fn inverse_entry(
    cert: AnchorCertificate<'_>,
    row: usize,
    column: usize,
) -> Result<SignedFraction, Error> {
    let width = cert.degrees.len() + 1;
    let mut entry = SignedFraction::whole(0);
    let mut k = 0;
    while k < width {
        let Some(fitted) = SignedFraction::new(cert.fitted[row * width + k]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(inverse) = SignedFraction::new(cert.inverse[k * width + column]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(term) = fitted.mul(inverse) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(sum) = entry.add(term) else {
            return Err(Error::ArithmeticLimit);
        };
        entry = sum;
        k += 1;
    }
    Ok(entry)
}

fn check_inverse_row(cert: AnchorCertificate<'_>, row: usize) -> Result<(), Error> {
    let width = cert.degrees.len() + 1;
    let mut column = 0;
    while column < width {
        let entry = match inverse_entry(cert, row, column) {
            Ok(entry) => entry,
            Err(error) => return Err(error),
        };
        let expected = if row == column {
            SignedFraction::whole(1)
        } else {
            SignedFraction::whole(0)
        };
        if !entry.same(expected) {
            return Err(Error::InvalidCertificate);
        }
        column += 1;
    }
    Ok(())
}

fn check_fitted_constants(cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let width = cert.degrees.len() + 1;
    let one = SignedFraction::whole(1);
    let mut column = 0;
    while column < width {
        let Some(constant) = SignedFraction::new(cert.fitted[column]) else {
            return Err(Error::InvalidCertificate);
        };
        if !constant.same(one) {
            return Err(Error::InvalidCertificate);
        }
        column += 1;
    }
    Ok(())
}

fn check_inverse_product(cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let width = cert.degrees.len() + 1;
    let mut row = 0;
    while row < width {
        if let Err(error) = check_inverse_row(cert, row) {
            return Err(error);
        }
        row += 1;
    }
    Ok(())
}

fn check_inverse(cert: AnchorCertificate<'_>) -> Result<(), Error> {
    if let Err(error) = check_fitted_constants(cert) {
        return Err(error);
    }
    check_inverse_product(cert)
}

fn target(gamma: Fraction, degree: u64) -> Option<Fraction> {
    let one = Fraction::whole(1);
    let Some(scaled) = gamma.mul(Fraction::whole(degree as u128)) else {
        return None;
    };
    let Some(denominator) = one.add(scaled) else {
        return None;
    };
    one.div(denominator)
}

fn euler_targets(
    gamma: Fraction,
    cert: AnchorCertificate<'_>,
) -> Result<[Fraction; MAX_ANCHOR_DEGREES + 1], Error> {
    let mut targets = [Fraction::whole(1); MAX_ANCHOR_DEGREES + 1];
    let mut coordinate = 0;
    while coordinate < cert.degrees.len() {
        let Some(value) = target(gamma, cert.degrees[coordinate]) else {
            return Err(Error::ArithmeticLimit);
        };
        targets[coordinate + 1] = value;
        coordinate += 1;
    }
    Ok(targets)
}

fn fitted_mass(
    targets: &[Fraction; MAX_ANCHOR_DEGREES + 1],
    cert: AnchorCertificate<'_>,
    anchor: usize,
) -> Result<SignedFraction, Error> {
    let width = cert.degrees.len() + 1;
    let start = anchor * width;
    let Some(constant) = SignedFraction::new(cert.inverse[start]) else {
        return Err(Error::InvalidCertificate);
    };
    fitted_mass_sum(targets, cert, start, constant)
}

fn fitted_mass_sum(
    targets: &[Fraction; MAX_ANCHOR_DEGREES + 1],
    cert: AnchorCertificate<'_>,
    start: usize,
    mut mass: SignedFraction,
) -> Result<SignedFraction, Error> {
    let width = cert.degrees.len() + 1;
    let mut column = 1;
    while column < width {
        let Some(inverse) = SignedFraction::new(cert.inverse[start + column]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(term) = inverse.mul(SignedFraction::from_unsigned(targets[column])) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(sum) = mass.add(term) else {
            return Err(Error::ArithmeticLimit);
        };
        mass = sum;
        column += 1;
    }
    Ok(mass)
}

fn check_fitted_masses(gamma: Fraction, cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let targets = match euler_targets(gamma, cert) {
        Ok(targets) => targets,
        Err(error) => return Err(error),
    };
    check_positive_masses(&targets, cert)
}

fn check_positive_masses(
    targets: &[Fraction; MAX_ANCHOR_DEGREES + 1],
    cert: AnchorCertificate<'_>,
) -> Result<(), Error> {
    let width = cert.degrees.len() + 1;
    let mut anchor = 0;
    while anchor < width {
        let mass = match fitted_mass(targets, cert, anchor) {
            Ok(mass) => mass,
            Err(error) => return Err(error),
        };
        if !mass.is_positive() {
            return Err(Error::InvalidCertificate);
        }
        anchor += 1;
    }
    Ok(())
}

fn check_linear_facets(
    gamma: Fraction,
    radius: Fraction,
    cert: AnchorCertificate<'_>,
) -> Result<(), Error> {
    let targets = match euler_targets(gamma, cert) {
        Ok(targets) => targets,
        Err(error) => return Err(error),
    };
    check_linear_fitted_facets(&targets, radius, cert)
}

fn check_linear_fitted_facets(
    targets: &[Fraction; MAX_ANCHOR_DEGREES + 1],
    radius: Fraction,
    cert: AnchorCertificate<'_>,
) -> Result<(), Error> {
    let mut anchor = 0;
    while anchor < 2 {
        let mass = match fitted_mass(targets, cert, anchor) {
            Ok(mass) => mass,
            Err(error) => return Err(error),
        };
        if !mass.is_positive() {
            return Err(Error::InvalidCertificate);
        }
        let Some(slope) = SignedFraction::new(cert.inverse[2 * anchor + 1]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(scaled_slope) = radius.mul(slope.abs()) else {
            return Err(Error::ArithmeticLimit);
        };
        if !scaled_slope.le(mass.abs()) {
            return Err(Error::InvalidCertificate);
        }
        anchor += 1;
    }
    Ok(())
}

fn facet_mass_and_norm(
    targets: &[Fraction; MAX_ANCHOR_DEGREES + 1],
    cert: AnchorCertificate<'_>,
    anchor: usize,
) -> Result<(SignedFraction, Fraction), Error> {
    let width = cert.degrees.len() + 1;
    let start = anchor * width;
    let Some(constant) = SignedFraction::new(cert.inverse[start]) else {
        return Err(Error::InvalidCertificate);
    };
    facet_sum(targets, cert, start, constant)
}

fn facet_sum(
    targets: &[Fraction; MAX_ANCHOR_DEGREES + 1],
    cert: AnchorCertificate<'_>,
    start: usize,
    mut mass: SignedFraction,
) -> Result<(SignedFraction, Fraction), Error> {
    let width = cert.degrees.len() + 1;
    let mut norm = Fraction::whole(0);
    let mut column = 1;
    while column < width {
        let Some(inverse) = SignedFraction::new(cert.inverse[start + column]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(term) = inverse.mul(SignedFraction::from_unsigned(targets[column])) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(sum) = mass.add(term) else {
            return Err(Error::ArithmeticLimit);
        };
        let magnitude = inverse.abs();
        let Some(square) = magnitude.mul(magnitude) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(norm_sum) = norm.add(square) else {
            return Err(Error::ArithmeticLimit);
        };
        mass = sum;
        norm = norm_sum;
        column += 1;
    }
    Ok((mass, norm))
}

fn check_facets(
    gamma: Fraction,
    radius_squared: Fraction,
    cert: AnchorCertificate<'_>,
) -> Result<(), Error> {
    let targets = match euler_targets(gamma, cert) {
        Ok(targets) => targets,
        Err(error) => return Err(error),
    };
    check_fitted_facets(&targets, radius_squared, cert)
}

fn check_fitted_facets(
    targets: &[Fraction; MAX_ANCHOR_DEGREES + 1],
    radius_squared: Fraction,
    cert: AnchorCertificate<'_>,
) -> Result<(), Error> {
    let width = cert.degrees.len() + 1;
    let mut anchor = 0;
    while anchor < width {
        let (mass, norm) = match facet_mass_and_norm(targets, cert, anchor) {
            Ok(data) => data,
            Err(error) => return Err(error),
        };
        if !mass.is_positive() {
            return Err(Error::InvalidCertificate);
        }
        let magnitude = mass.abs();
        let Some(mass_squared) = magnitude.mul(magnitude) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(scaled_norm) = radius_squared.mul(norm) else {
            return Err(Error::ArithmeticLimit);
        };
        if !scaled_norm.le(mass_squared) {
            return Err(Error::InvalidCertificate);
        }
        anchor += 1;
    }
    Ok(())
}

fn node_bounds(
    cert: AnchorCertificate<'_>,
    degree: u64,
) -> Result<[(Fraction, Fraction); MAX_ANCHOR_NODES], Error> {
    let zero = Fraction::whole(0);
    let mut bounds = [(zero, zero); MAX_ANCHOR_NODES];
    let mut node = 0;
    while node < cert.nodes.len() {
        let Some(x) = Fraction::new(cert.nodes[node]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(interval) = power_bounds(x, degree, cert.precision) else {
            return Err(Error::ArithmeticLimit);
        };
        bounds[node] = interval;
        node += 1;
    }
    Ok(bounds)
}

fn mixed_bounds(
    cert: AnchorCertificate<'_>,
    anchor: usize,
    bounds: &[(Fraction, Fraction); MAX_ANCHOR_NODES],
) -> Result<(Fraction, Fraction), Error> {
    let width = cert.degrees.len() + 1;
    let mut lower = Fraction::whole(0);
    let mut upper = Fraction::whole(0);
    let mut node = 0;
    while node < cert.nodes.len() {
        let Some(weight) = Fraction::new(cert.mix[node * width + anchor]) else {
            return Err(Error::InvalidCertificate);
        };
        let (power_lower, power_upper) = bounds[node];
        let Some(weighted_lower) = weight.mul(power_lower) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(weighted_upper) = weight.mul(power_upper) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(lower_sum) = lower.add(weighted_lower) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(upper_sum) = upper.add(weighted_upper) else {
            return Err(Error::ArithmeticLimit);
        };
        lower = lower_sum;
        upper = upper_sum;
        node += 1;
    }
    Ok((lower, upper))
}

fn check_zero_coordinate_error(
    cert: AnchorCertificate<'_>,
    coordinate: usize,
    bounds: &[(Fraction, Fraction); MAX_ANCHOR_NODES],
) -> Result<(), Error> {
    let width = cert.degrees.len() + 1;
    let fitted_row = (coordinate + 1) * width;
    let mut anchor = 0;
    while anchor < width {
        let (lower, upper) = match mixed_bounds(cert, anchor, bounds) {
            Ok(bounds) => bounds,
            Err(error) => return Err(error),
        };
        let Some(fitted) = SignedFraction::new(cert.fitted[fitted_row + anchor]) else {
            return Err(Error::InvalidCertificate);
        };
        if !fitted.same(SignedFraction::from_unsigned(lower))
            || !fitted.same(SignedFraction::from_unsigned(upper))
        {
            return Err(Error::InvalidCertificate);
        }
        anchor += 1;
    }
    Ok(())
}

fn check_zero_error(cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let mut coordinate = 0;
    while coordinate < cert.degrees.len() {
        if let Err(error) = check_zero_coordinate(cert, coordinate) {
            return Err(error);
        }
        coordinate += 1;
    }
    Ok(())
}

fn check_zero_coordinate(cert: AnchorCertificate<'_>, coordinate: usize) -> Result<(), Error> {
    let bounds = match node_bounds(cert, cert.degrees[coordinate]) {
        Ok(bounds) => bounds,
        Err(error) => return Err(error),
    };
    check_zero_coordinate_error(cert, coordinate, &bounds)
}

fn check_linear_displacements(radius: Fraction, cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let Some(tolerance) = radius.div(Fraction::whole(2)) else {
        return Err(Error::ArithmeticLimit);
    };
    let bounds = match node_bounds(cert, cert.degrees[0]) {
        Ok(bounds) => bounds,
        Err(error) => return Err(error),
    };
    check_linear_displacement_bounds(cert, tolerance, &bounds)
}

fn check_linear_displacement_bounds(
    cert: AnchorCertificate<'_>,
    tolerance: Fraction,
    bounds: &[(Fraction, Fraction); MAX_ANCHOR_NODES],
) -> Result<(), Error> {
    let mut anchor = 0;
    while anchor < 2 {
        let (lower, upper) = match mixed_bounds(cert, anchor, bounds) {
            Ok(bounds) => bounds,
            Err(error) => return Err(error),
        };
        let Some(fitted) = SignedFraction::new(cert.fitted[2 + anchor]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(from_lower) = fitted.sub(SignedFraction::from_unsigned(lower)) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(from_upper) = SignedFraction::from_unsigned(upper).sub(fitted) else {
            return Err(Error::ArithmeticLimit);
        };
        if !from_lower.abs().le(tolerance) || !from_upper.abs().le(tolerance) {
            return Err(Error::InvalidCertificate);
        }
        anchor += 1;
    }
    Ok(())
}

fn coordinate_error_squared(
    fit: SignedFraction,
    lower: Fraction,
    upper: Fraction,
) -> Option<Fraction> {
    let Some(from_lower) = fit.sub(SignedFraction::from_unsigned(lower)) else {
        return None;
    };
    let Some(from_upper) = SignedFraction::from_unsigned(upper).sub(fit) else {
        return None;
    };
    let left = from_lower.abs();
    let right = from_upper.abs();
    let worst = if left.lt(right) { right } else { left };
    worst.mul(worst)
}

fn accumulate_displacement(
    cert: AnchorCertificate<'_>,
    coordinate: usize,
    squared_errors: [Fraction; MAX_ANCHOR_DEGREES + 1],
) -> Result<[Fraction; MAX_ANCHOR_DEGREES + 1], Error> {
    let bounds = match node_bounds(cert, cert.degrees[coordinate]) {
        Ok(bounds) => bounds,
        Err(error) => return Err(error),
    };
    accumulate_coordinate_errors(cert, coordinate, &bounds, squared_errors)
}

fn accumulate_coordinate_errors(
    cert: AnchorCertificate<'_>,
    coordinate: usize,
    bounds: &[(Fraction, Fraction); MAX_ANCHOR_NODES],
    mut squared_errors: [Fraction; MAX_ANCHOR_DEGREES + 1],
) -> Result<[Fraction; MAX_ANCHOR_DEGREES + 1], Error> {
    let width = cert.degrees.len() + 1;
    let fitted_row = (coordinate + 1) * width;
    let mut anchor = 0;
    while anchor < width {
        let (lower, upper) = match mixed_bounds(cert, anchor, bounds) {
            Ok(bounds) => bounds,
            Err(error) => return Err(error),
        };
        let Some(fitted) = SignedFraction::new(cert.fitted[fitted_row + anchor]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(square) = coordinate_error_squared(fitted, lower, upper) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(sum) = squared_errors[anchor].add(square) else {
            return Err(Error::ArithmeticLimit);
        };
        squared_errors[anchor] = sum;
        anchor += 1;
    }
    Ok(squared_errors)
}

fn displacement_totals(
    cert: AnchorCertificate<'_>,
) -> Result<[Fraction; MAX_ANCHOR_DEGREES + 1], Error> {
    let mut squared_errors = [Fraction::whole(0); MAX_ANCHOR_DEGREES + 1];
    let mut coordinate = 0;
    while coordinate < cert.degrees.len() {
        // Each node power is enclosed once for this coordinate, then shared
        // by every anchor. Only one coordinate of bounds is live at a time.
        squared_errors = match accumulate_displacement(cert, coordinate, squared_errors) {
            Ok(errors) => errors,
            Err(error) => return Err(error),
        };
        coordinate += 1;
    }
    Ok(squared_errors)
}

fn check_displacements(radius_squared: Fraction, cert: AnchorCertificate<'_>) -> Result<(), Error> {
    let Some(tolerance_squared) = radius_squared.div(Fraction::whole(4)) else {
        return Err(Error::ArithmeticLimit);
    };
    let squared_errors = match displacement_totals(cert) {
        Ok(errors) => errors,
        Err(error) => return Err(error),
    };
    check_displacement_totals(cert, tolerance_squared, &squared_errors)
}

fn check_displacement_totals(
    cert: AnchorCertificate<'_>,
    tolerance_squared: Fraction,
    squared_errors: &[Fraction; MAX_ANCHOR_DEGREES + 1],
) -> Result<(), Error> {
    let width = cert.degrees.len() + 1;
    let mut anchor = 0;
    while anchor < width {
        if !squared_errors[anchor].le(tolerance_squared) {
            return Err(Error::InvalidCertificate);
        }
        anchor += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const N: u128 = 1 << 64;

    const fn ratio(numerator: u128, denominator: u128) -> Ratio {
        Ratio {
            numerator,
            denominator,
        }
    }

    const fn signed(numerator: i128, denominator: u128) -> SignedRatio {
        SignedRatio {
            negative: numerator < 0,
            magnitude: ratio(numerator.unsigned_abs(), denominator),
        }
    }

    const ZERO: Ratio = ratio(0, 1);
    const ONE: Ratio = ratio(1, 1);
    const HALF: Ratio = ratio(1, 2);
    const EXACT: AnchorCertificate<'static> = AnchorCertificate {
        degrees: &[1],
        nodes: &[HALF, ONE],
        mix: &[ONE, ZERO, ZERO, ONE],
        fitted: &[signed(1, 1), signed(1, 1), signed(1, 2), signed(1, 1)],
        inverse: &[signed(2, 1), signed(-2, 1), signed(-1, 1), signed(2, 1)],
        radius: ratio(1, 2 * N),
        precision: 1,
        taylor_order: 1,
    };

    #[test]
    fn radius_square_preflight_uses_the_reduced_words() {
        for (input, fits) in [
            (ratio(N - 1, N - 2), true),
            (ratio(N - 2, N - 1), true),
            (ratio(N, 1), false),
            (ratio(1, N), false),
            (ratio(2 * (N - 1), 2 * (N - 2)), true),
            (ratio(u128::MAX, u128::MAX), true),
        ] {
            let radius = Fraction::new(input).unwrap();
            assert_eq!(radius_square_fits(radius), fits);
            assert_eq!(radius.mul(radius).is_some(), fits);
        }
    }

    #[test]
    fn exact_fit_accepts_the_sixty_six_bit_target_at_the_half_cutoff() {
        let gamma = Fraction::new(ratio(N - 1, N + 1)).unwrap();
        let span = Fraction::whole(1);
        let targets = euler_targets(gamma, EXACT).unwrap();
        assert_eq!(targets[1].as_ratio(), ratio(N + 1, 2 * N));
        assert_eq!(targets[1].as_ratio().denominator.ilog2() + 1, 66);
        let left = SignedFraction::new(signed(N as i128 - 1, N)).unwrap();
        let right = SignedFraction::new(signed(1, N)).unwrap();
        assert!(fitted_mass(&targets, EXACT, 0).unwrap().same(left));
        assert!(fitted_mass(&targets, EXACT, 1).unwrap().same(right));
        let radius = Fraction::new(EXACT.radius).unwrap();
        assert!(radius.mul(radius).is_none());
        check_zero_error(EXACT).unwrap();
        check_anchors(gamma, span, EXACT).unwrap();
        // With gamma = 1, the target lands on the lower node and the other mass is zero.
        assert_eq!(
            check_anchors(
                Fraction::whole(1),
                span,
                AnchorCertificate {
                    radius: HALF,
                    ..EXACT
                },
            ),
            Err(Error::InvalidCertificate)
        );
    }

    #[test]
    fn exact_fit_recovers_from_overflow_in_the_squared_displacement_tolerance() {
        let cert = AnchorCertificate {
            radius: ratio(1, N - 1),
            ..EXACT
        };
        let gamma = Fraction::new(HALF).unwrap();
        let span = Fraction::whole(1);
        let radius = Fraction::new(cert.radius).unwrap();
        let radius_squared = radius.mul(radius).unwrap();
        check_facets(gamma, radius_squared, cert).unwrap();
        assert_eq!(
            check_displacements(radius_squared, cert),
            Err(Error::ArithmeticLimit)
        );
        check_anchors(gamma, span, cert).unwrap();

        // This node misses the exact fit and exceeds the linear displacement bound.
        let mismatched = AnchorCertificate {
            nodes: &[ratio(3, 4), ONE],
            ..cert
        };
        assert_eq!(
            check_anchors(gamma, span, mismatched),
            Err(Error::ArithmeticLimit)
        );
    }

    #[test]
    fn scalar_linear_replay_accepts_perturbed_pure_and_mixed_fits_at_the_half_cutoff() {
        let gamma = Fraction::new(ratio(N - 1, N + 1)).unwrap();
        let span = Fraction::whole(1);
        let left_fit = signed(N as i128 - 1, 2 * N);
        let pure = AnchorCertificate {
            fitted: &[signed(1, 1), signed(1, 1), left_fit, signed(1, 1)],
            inverse: &[
                signed(2 * N as i128, N + 1),
                signed(-2 * N as i128, N + 1),
                signed(1 - N as i128, N + 1),
                signed(2 * N as i128, N + 1),
            ],
            radius: ratio(1, N),
            precision: 2,
            ..EXACT
        };
        let mixed = AnchorCertificate {
            mix: &[ONE, HALF, ZERO, HALF],
            fitted: &[signed(1, 1), signed(1, 1), left_fit, signed(3, 4)],
            inverse: &[
                signed(3 * (N / 2) as i128, N / 2 + 1),
                signed(-2 * N as i128, N / 2 + 1),
                signed(1 - N as i128, N / 2 + 1),
                signed(2 * N as i128, N / 2 + 1),
            ],
            ..pure
        };
        for cert in [pure, mixed] {
            let radius = Fraction::new(cert.radius).unwrap();
            assert!(radius.mul(radius).is_none());
            assert_eq!(check_zero_error(cert), Err(Error::InvalidCertificate));
            check_linear_facets(gamma, radius, cert).unwrap();
            check_linear_displacements(radius, cert).unwrap();
            check_anchors(gamma, span, cert).unwrap();
        }
    }

    #[test]
    fn scalar_linear_replay_accepts_a_mixed_degree_above_the_precision_cap() {
        const SCALE: u128 = 1 << 65;
        let gamma = Fraction::new(ratio(1, 65 * (SCALE - 1))).unwrap();
        let cert = AnchorCertificate {
            degrees: &[65],
            mix: &[ratio(2, SCALE), ZERO, ratio(SCALE - 2, SCALE), ONE],
            fitted: &[
                signed(1, 1),
                signed(1, 1),
                signed(4 * SCALE as i128 - 7, 4 * SCALE),
                signed(1, 1),
            ],
            inverse: &[
                signed(4 * SCALE as i128, 7),
                signed(-4 * SCALE as i128, 7),
                signed(7 - 4 * SCALE as i128, 7),
                signed(4 * SCALE as i128, 7),
            ],
            radius: ratio(1, 2 * SCALE),
            precision: 2,
            ..EXACT
        };

        let bounds = node_bounds(cert, 65).unwrap();
        let (lower, upper) = mixed_bounds(cert, 0, &bounds).unwrap();
        assert_eq!(lower.as_ratio(), ratio(SCALE / 2 - 1, SCALE / 2));
        assert_eq!(upper.as_ratio(), ratio(2 * SCALE - 3, 2 * SCALE));
        assert_eq!(check_zero_error(cert), Err(Error::InvalidCertificate));
        check_anchors(gamma, Fraction::whole(1), cert).unwrap();
    }

    #[test]
    fn maximum_degree_replay_checks_inverse_or_radius_overflow_as_needed() {
        const WIDTH: usize = MAX_ANCHOR_DEGREES + 1;
        let degrees: [u64; MAX_ANCHOR_DEGREES] = std::array::from_fn(|index| (index + 1) as u64);
        let mut fitted = [signed(0, 1); WIDTH * WIDTH];
        fitted[..WIDTH].fill(signed(1, 1));
        let mut inverse = [signed(0, 1); WIDTH * WIDTH];
        inverse[0] = signed(1, 1);
        inverse[1..WIDTH].fill(signed(-1, 1));
        for index in 1..WIDTH {
            fitted[index * WIDTH + index] = signed(1, 1);
            inverse[index * WIDTH + index] = signed(1, 1);
        }
        let cert = AnchorCertificate {
            degrees: &degrees,
            nodes: &[HALF],
            mix: &[ONE; WIDTH],
            fitted: &fitted,
            inverse: &inverse,
            ..EXACT
        };

        let span = Fraction::whole(1);
        check_anchor_shape(cert).unwrap();
        check_anchor_support_and_mixing(span, cert).unwrap();
        check_inverse(cert).unwrap();
        // The first fitted moment is zero, while its directed interval is exactly [1/2, 1/2].
        assert_eq!(check_zero_error(cert), Err(Error::InvalidCertificate));
        let radius = Fraction::new(cert.radius).unwrap();
        assert!(radius.mul(radius).is_none());
        assert_eq!(
            check_anchors(Fraction::whole(1), span, cert),
            Err(Error::ArithmeticLimit)
        );

        // Every fitted moment now matches the single node. The rank-one
        // matrix fails the inverse check, and the narrower radius fits.
        let degenerate = AnchorCertificate {
            nodes: &[ONE],
            fitted: &[signed(1, 1); WIDTH * WIDTH],
            radius: ratio(1, N - 1),
            ..cert
        };
        check_zero_error(degenerate).unwrap();
        assert_eq!(check_inverse(degenerate), Err(Error::InvalidCertificate));
        assert_eq!(
            check_anchors(Fraction::whole(1), span, degenerate),
            Err(Error::InvalidCertificate)
        );
    }
}
