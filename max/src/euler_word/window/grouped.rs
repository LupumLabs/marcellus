//! Exact checks for a grouped raw-moment witness on a common node table.

use super::arithmetic::{Fraction, taylor_lower};
use super::{Error, MAX_GROUPED_DEGREES, MAX_GROUPED_NODES, MAX_TAYLOR_ORDER, Ratio};

/// Pilot groups and exact correction for targets `a_i = 1 / (1 + duration * spacing * degree_i)`.
///
/// Each node contributes its power at each listed degree. The anchor group
/// is centered at the Euler target minus `scale` in every coordinate. Group
/// `i + 1` is centered at the target plus `scale` in coordinate `i` and at
/// the target in every other coordinate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupedCertificate<'a> {
    /// The positive, strictly increasing degrees of the covered rates.
    pub degrees: &'a [u64],
    /// Each `x = exp(-spacing * time)` has physical time `-ln(x) / spacing` in `[0, deadline]`.
    pub nodes: &'a [Ratio],
    /// Nonnegative weights in group-major order, with the anchor row first.
    /// There is one full node row for each of the `degrees.len() + 1` groups.
    /// Each row sums to one, and each node occurs with positive weight.
    pub local_weights: &'a [Ratio],
    /// The strictly positive group weights of the exact corrected law.
    pub corrected_weights: &'a [Ratio],
    /// The positive displacement from the target to the nominal groups.
    pub scale: Ratio,
    /// The coordinatewise pilot tolerance, at most `scale / (32 * m * (m + 1))`
    /// where `m` is the number of degrees.
    pub tolerance: Ratio,
    /// The greatest degree included in the lower Taylor polynomial.
    pub taylor_order: u32,
}

pub(super) fn check_group_shape(cert: GroupedCertificate<'_>) -> Result<(), Error> {
    let degree_count = cert.degrees.len();
    let node_count = cert.nodes.len();
    if degree_count > MAX_GROUPED_DEGREES
        || node_count > MAX_GROUPED_NODES
        || cert.taylor_order > MAX_TAYLOR_ORDER
    {
        return Err(Error::ProfileLimit);
    }
    if degree_count == 0 || node_count == 0 {
        return Err(Error::InvalidCertificate);
    }
    // The caps bound both the product here and the offsets into the local table.
    let group_count = degree_count + 1;
    if cert.local_weights.len() != group_count * node_count
        || cert.corrected_weights.len() != group_count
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

pub(super) fn check_grouped(
    gamma: Fraction,
    exponent: Fraction,
    cert: GroupedCertificate<'_>,
) -> Result<(), Error> {
    if let Err(error) = check_group_shape(cert) {
        return Err(error);
    }
    if gamma.is_zero() || exponent.is_zero() {
        return Err(Error::InvalidCertificate);
    }
    let Some(scale) = Fraction::new(cert.scale) else {
        return Err(Error::InvalidCertificate);
    };
    let Some(tolerance) = Fraction::new(cert.tolerance) else {
        return Err(Error::InvalidCertificate);
    };
    if scale.is_zero() {
        return Err(Error::InvalidCertificate);
    }
    let m = cert.degrees.len() as u128;
    let Some(scaled_tolerance) = tolerance.mul(Fraction::whole(32 * m * (m + 1))) else {
        return Err(Error::ArithmeticLimit);
    };
    if !scaled_tolerance.le(scale) {
        return Err(Error::InvalidCertificate);
    }
    if let Err(error) = check_nodes(exponent, cert) {
        return Err(error);
    }
    if let Err(error) = check_masses(cert) {
        return Err(error);
    }
    check_moments(gamma, scale, tolerance, cert)
}

fn check_nodes(exponent: Fraction, cert: GroupedCertificate<'_>) -> Result<(), Error> {
    let Some(lower) = taylor_lower(exponent, cert.taylor_order) else {
        return Err(Error::ArithmeticLimit);
    };
    let one = Fraction::whole(1);
    let mut j = 0;
    while j < cert.nodes.len() {
        let Some(node) = Fraction::new(cert.nodes[j]) else {
            return Err(Error::InvalidCertificate);
        };
        if node.is_zero() || !node.le(one) {
            return Err(Error::InvalidCertificate);
        }
        let Some(product) = node.mul(lower) else {
            return Err(Error::ArithmeticLimit);
        };
        if !one.le(product) {
            return Err(Error::InvalidCertificate);
        }
        j += 1;
    }
    Ok(())
}

fn sum_local_mass(
    cert: GroupedCertificate<'_>,
    group: usize,
    used: &mut [bool; MAX_GROUPED_NODES],
) -> Result<Fraction, Error> {
    let node_count = cert.nodes.len();
    let mut mass = Fraction::whole(0);
    let mut j = 0;
    while j < node_count {
        let Some(local) = Fraction::new(cert.local_weights[group * node_count + j]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(sum) = mass.add(local) else {
            return Err(Error::ArithmeticLimit);
        };
        mass = sum;
        if !local.is_zero() {
            used[j] = true;
        }
        j += 1;
    }
    Ok(mass)
}

fn sum_group_mass(
    cert: GroupedCertificate<'_>,
    used: &mut [bool; MAX_GROUPED_NODES],
) -> Result<Fraction, Error> {
    let one = Fraction::whole(1);
    let mut corrected_mass = Fraction::whole(0);
    let mut group = 0;
    while group < cert.corrected_weights.len() {
        let Some(weight) = Fraction::new(cert.corrected_weights[group]) else {
            return Err(Error::InvalidCertificate);
        };
        if weight.is_zero() {
            return Err(Error::InvalidCertificate);
        }
        let Some(sum) = corrected_mass.add(weight) else {
            return Err(Error::ArithmeticLimit);
        };
        corrected_mass = sum;

        let local_mass = match sum_local_mass(cert, group, used) {
            Ok(mass) => mass,
            Err(error) => return Err(error),
        };
        if !local_mass.same(one) {
            return Err(Error::InvalidCertificate);
        }
        group += 1;
    }
    Ok(corrected_mass)
}

fn check_masses(cert: GroupedCertificate<'_>) -> Result<(), Error> {
    let mut used = [false; MAX_GROUPED_NODES];
    let mass = match sum_group_mass(cert, &mut used) {
        Ok(mass) => mass,
        Err(error) => return Err(error),
    };
    if !mass.same(Fraction::whole(1)) {
        return Err(Error::InvalidCertificate);
    }
    let mut j = 0;
    while j < cert.nodes.len() {
        if !used[j] {
            return Err(Error::InvalidCertificate);
        }
        j += 1;
    }
    Ok(())
}

fn node_powers(nodes: &[Ratio], degree: u64) -> Result<[Fraction; MAX_GROUPED_NODES], Error> {
    let mut powers = [Fraction::whole(0); MAX_GROUPED_NODES];
    let mut j = 0;
    while j < nodes.len() {
        let Some(node) = Fraction::new(nodes[j]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(power) = node.pow(degree) else {
            return Err(Error::ArithmeticLimit);
        };
        powers[j] = power;
        j += 1;
    }
    Ok(powers)
}

fn pilot_mean(
    cert: GroupedCertificate<'_>,
    group: usize,
    powers: &[Fraction; MAX_GROUPED_NODES],
) -> Result<Fraction, Error> {
    let node_count = cert.nodes.len();
    let mut mean = Fraction::whole(0);
    let mut j = 0;
    while j < node_count {
        let Some(local) = Fraction::new(cert.local_weights[group * node_count + j]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(term) = local.mul(powers[j]) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(sum) = mean.add(term) else {
            return Err(Error::ArithmeticLimit);
        };
        mean = sum;
        j += 1;
    }
    Ok(mean)
}

fn corrected_moment(
    cert: GroupedCertificate<'_>,
    coordinate: usize,
    target: Fraction,
    scale: Fraction,
    tolerance: Fraction,
    powers: &[Fraction; MAX_GROUPED_NODES],
) -> Result<Fraction, Error> {
    let Some(displaced_target) = target.add(scale) else {
        return Err(Error::ArithmeticLimit);
    };
    let mut corrected = Fraction::whole(0);
    let mut group = 0;
    while group < cert.corrected_weights.len() {
        let mean = match pilot_mean(cert, group, powers) {
            Ok(mean) => mean,
            Err(error) => return Err(error),
        };
        let (actual, center) = if group == 0 {
            // Translate both sides to encode the anchor centered at target - scale.
            let Some(shifted) = mean.add(scale) else {
                return Err(Error::ArithmeticLimit);
            };
            (shifted, target)
        } else if group == coordinate + 1 {
            (mean, displaced_target)
        } else {
            (mean, target)
        };
        let Some(gap) = actual.abs_diff(center) else {
            return Err(Error::ArithmeticLimit);
        };
        if !gap.le(tolerance) {
            return Err(Error::InvalidCertificate);
        }

        let Some(weight) = Fraction::new(cert.corrected_weights[group]) else {
            return Err(Error::InvalidCertificate);
        };
        let Some(term) = weight.mul(mean) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(sum) = corrected.add(term) else {
            return Err(Error::ArithmeticLimit);
        };
        corrected = sum;
        group += 1;
    }
    Ok(corrected)
}

fn check_moments(
    gamma: Fraction,
    scale: Fraction,
    tolerance: Fraction,
    cert: GroupedCertificate<'_>,
) -> Result<(), Error> {
    let one = Fraction::whole(1);
    let mut coordinate = 0;
    while coordinate < cert.degrees.len() {
        let degree = cert.degrees[coordinate];
        let Some(gamma_degree) = gamma.mul(Fraction::whole(degree as u128)) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(denominator) = one.add(gamma_degree) else {
            return Err(Error::ArithmeticLimit);
        };
        let Some(target) = one.div(denominator) else {
            return Err(Error::ArithmeticLimit);
        };
        let powers = match node_powers(cert.nodes, degree) {
            Ok(powers) => powers,
            Err(error) => return Err(error),
        };
        let corrected = match corrected_moment(cert, coordinate, target, scale, tolerance, &powers)
        {
            Ok(moment) => moment,
            Err(error) => return Err(error),
        };
        // GroupBox.corrected_unique identifies the exact normalized solution.
        if !corrected.same(target) {
            return Err(Error::InvalidCertificate);
        }
        coordinate += 1;
    }
    Ok(())
}
