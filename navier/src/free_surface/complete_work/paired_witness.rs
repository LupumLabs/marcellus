//! Optional work witnesses for an already accepted, immutable cell.
//!
//! All coefficients use normalized time s=(t-start_time)/duration. The fixed
//! catalog has six distinct nonzero waves; there is no mode decoder. For
//! k=(kx,ky), p=(-ky,kx) and lambda=|k|^2, the two test sectors are
//!   transverse: (p*r*sin(k.x), 0),
//!   poloidal:   (-2*k*r*sin(k.x), lambda*r^2*cos(k.x)).
//! Their coefficients are affine Q48 words. Both sectors vanish at the bottom
//! and are divergence free. The poloidal top normal is retained.
//!
//! Trace removal changes a work-null witness tensor, not the candidate velocity
//! or the physical pressure. The returned endpoints bound the integrated raw
//! squared dual quantity; Young work charges are one half of these endpoints.

use super::*;

#[cfg(test)]
mod tests;

const Q48_DENOMINATOR: u64 = 1_u64 << 48;

/// (constant+slope*s)/2^48, with s the cell's normalized time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineQ48 {
    pub constant: i64,
    pub slope: i64,
}

impl AffineQ48 {
    pub const ZERO: Self = Self {
        constant: 0,
        slope: 0,
    };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModeTestQ48 {
    pub transverse: AffineQ48,
    pub poloidal: AffineQ48,
}

impl ModeTestQ48 {
    pub const ZERO: Self = Self {
        transverse: AffineQ48::ZERO,
        poloidal: AffineQ48::ZERO,
    };
}

/// Exactly 24 signed words in the fixed six-wave, two-sector catalog.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LowerTestQ48 {
    pub modes: [ModeTestQ48; 6],
}

impl LowerTestQ48 {
    pub const ZERO: Self = Self {
        modes: [ModeTestQ48::ZERO; 6],
    };
}

/// Witness endpoints for the exact accepted cell borrowed here. Private fields
/// prevent substituting a different candidate, absolute cell or test later.
#[derive(Debug)]
pub struct PairedWitness<'cell, 'input> {
    base: &'cell WorkCell<'input>,
    test: LowerTestQ48,
    lower: WorkBudget,
    upper: WorkBudget,
}

impl<'cell, 'input> PairedWitness<'cell, 'input> {
    pub const fn base(&self) -> &'cell WorkCell<'input> {
        self.base
    }
    pub const fn test(&self) -> &LowerTestQ48 {
        &self.test
    }
    pub const fn lower(&self) -> &WorkBudget {
        &self.lower
    }
    pub const fn upper(&self) -> &WorkBudget {
        &self.upper
    }
}

fn signed_word(value: i64) -> Signed {
    // Widen before negation, so i64::MIN is an ordinary admitted coefficient.
    let magnitude = if value < 0 {
        (-(value as i128)) as u64
    } else {
        value as u64
    };
    Signed::from_parts(value < 0, natural(magnitude))
}

fn test_coefficient(value: AffineQ48, time: usize) -> Signed {
    if time == 0 {
        signed_word(value.constant)
    } else {
        signed_word(value.slope)
    }
}

/// Numerator of 2*epsilon(v) over the shared Q48 denominator. Cosine phase
/// occurs in horizontal/normal entries, sine phase in cross entries, exactly
/// as for the accepted complete tensor. No boundary-normal term is discarded.
fn test_component(test: &LowerTestQ48, mode: usize, i: usize, j: usize) -> Check<TensorPolynomial> {
    let mut out = TensorPolynomial::zero();
    test_time(&mut out, test, mode, i, j, 0)?;
    test_time(&mut out, test, mode, i, j, 1)?;
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StrainFactors {
    transverse: i64,
    poloidal: i64,
}

/// Fixed integer factors of one depth coefficient of twice the test strain.
/// On the admitted catalog, |transverse|+|poloidal| is at most72.
fn test_factors(mode: usize, i: usize, j: usize, depth: usize) -> StrainFactors {
    let k = WAVES[mode];
    let p = [-k[1], k[0]];
    let lambda = i64::from(k[0]) * i64::from(k[0]) + i64::from(k[1]) * i64::from(k[1]);
    if i < 2 && j < 2 {
        if depth == 1 {
            StrainFactors {
                transverse: i64::from(p[i]) * i64::from(k[j]) + i64::from(p[j]) * i64::from(k[i]),
                poloidal: -4 * i64::from(k[i]) * i64::from(k[j]),
            }
        } else {
            StrainFactors {
                transverse: 0,
                poloidal: 0,
            }
        }
    } else if i == 2 && j == 2 {
        StrainFactors {
            transverse: 0,
            poloidal: if depth == 1 { 4 * lambda } else { 0 },
        }
    } else {
        let component = if i < 2 { i } else { j };
        if depth == 0 {
            StrainFactors {
                transverse: i64::from(p[component]),
                poloidal: -2 * i64::from(k[component]),
            }
        } else if depth == 2 {
            StrainFactors {
                transverse: 0,
                poloidal: -lambda * i64::from(k[component]),
            }
        } else {
            StrainFactors {
                transverse: 0,
                poloidal: 0,
            }
        }
    }
}

fn combine_test_coefficients(
    transverse: &Signed,
    poloidal: &Signed,
    factors: StrainFactors,
) -> Check<Signed> {
    add(
        &scale(transverse, factors.transverse, Stage::Tensor)?,
        &scale(poloidal, factors.poloidal, Stage::Tensor)?,
        Stage::Tensor,
    )
}

#[allow(clippy::too_many_arguments)]
fn test_entry(
    out: &mut TensorPolynomial,
    transverse: &Signed,
    poloidal: &Signed,
    mode: usize,
    i: usize,
    j: usize,
    time: usize,
    depth: usize,
) -> Check<()> {
    let coefficient =
        combine_test_coefficients(transverse, poloidal, test_factors(mode, i, j, depth))?;
    out.insert(time, depth, &coefficient)
}

fn test_time(
    out: &mut TensorPolynomial,
    test: &LowerTestQ48,
    mode: usize,
    i: usize,
    j: usize,
    time: usize,
) -> Check<()> {
    let transverse = test_coefficient(test.modes[mode].transverse, time);
    let poloidal = test_coefficient(test.modes[mode].poloidal, time);
    if i < 2 && j < 2 || i == 2 && j == 2 {
        test_entry(out, &transverse, &poloidal, mode, i, j, time, 1)?;
    } else {
        test_entry(out, &transverse, &poloidal, mode, i, j, time, 0)?;
        test_entry(out, &transverse, &poloidal, mode, i, j, time, 2)?;
    }
    Ok(())
}

/// Exact signed bilinear moment, including every cross term. The common
/// integer 151200 clears all time/depth divisors in the 15-by-15 product.
fn bilinear_moment(left: &TensorPolynomial, right: &TensorPolynomial) -> Check<Signed> {
    let mut sum = Ok(Signed::ZERO);
    let mut pair = 0;
    while pair < 225 {
        sum = match sum {
            Ok(value) => add_bilinear_pair(&value, left, right, pair),
            Err(error) => Err(error),
        };
        pair += 1;
    }
    sum
}

fn add_bilinear_pair(
    sum: &Signed,
    left: &TensorPolynomial,
    right: &TensorPolynomial,
    pair: usize,
) -> Check<Signed> {
    let first = pair / 15;
    let second = pair % 15;
    let ti = first / 5;
    let ri = first % 5;
    let tj = second / 5;
    let rj = second % 5;
    let value = multiply(
        &left.coefficients[ti][ri],
        &right.coefficients[tj][rj],
        Stage::Moment,
    )?;
    let divisor = ((ti + tj + 1) * (ri + rj + 1)) as u64;
    let value = checked(value.scale_word(MOMENT_LCM / divisor), Stage::Moment)?;
    add(sum, &value, Stage::Moment)
}

#[derive(Debug)]
struct WitnessMoments {
    trace: Signed,
    action: Signed,
    strain: Signed,
}

#[allow(clippy::too_many_arguments)]
fn component_moments(
    sum: WitnessMoments,
    affine: &[Affine; 3],
    rate: &[Signed; 3],
    nonlinear: &[Quadratic; 2],
    test: &LowerTestQ48,
    mode: usize,
    component: usize,
    rden: &Natural,
    qden: &Natural,
) -> Check<WitnessMoments> {
    let c = tensor_component(
        affine,
        rate,
        nonlinear,
        mode,
        component / 3,
        component % 3,
        rden,
        qden,
    )?;
    let e = test_component(test, mode, component / 3, component % 3)?;
    let trace = if component == 8 {
        add(&sum.trace, &c.square_moment()?, Stage::Moment)?
    } else {
        sum.trace
    };
    let action = add(&sum.action, &bilinear_moment(&c, &e)?, Stage::Moment)?;
    let strain = add(&sum.strain, &bilinear_moment(&e, &e)?, Stage::Moment)?;
    Ok(WitnessMoments {
        trace,
        action,
        strain,
    })
}

fn mode_moments(
    sum: WitnessMoments,
    affine: &[Affine; 3],
    rate: &[Signed; 3],
    test: &LowerTestQ48,
    mode: usize,
    rden: &Natural,
    qden: &Natural,
) -> Check<WitnessMoments> {
    let nonlinear = convection(affine, mode)?;
    let mut sum = Ok(sum);
    let mut component = 0;
    while component < 9 {
        sum = match sum {
            Ok(value) => component_moments(
                value, affine, rate, &nonlinear, test, mode, component, rden, qden,
            ),
            Err(error) => Err(error),
        };
        component += 1;
    }
    sum
}

fn all_moments(
    affine: &[Affine; 3],
    rate: &[Signed; 3],
    test: &LowerTestQ48,
    rden: &Natural,
    qden: &Natural,
) -> Check<WitnessMoments> {
    let mut sum = Ok(WitnessMoments {
        trace: Signed::ZERO,
        action: Signed::ZERO,
        strain: Signed::ZERO,
    });
    let mut mode = 0;
    while mode < 6 {
        sum = match sum {
            Ok(value) => mode_moments(value, affine, rate, test, mode, rden, qden),
            Err(error) => Err(error),
        };
        mode += 1;
    }
    sum
}

fn canonical_budget(numerator: Natural, denominator: &Natural) -> Check<WorkBudget> {
    let denominator = if numerator.is_zero() {
        natural(1)
    } else {
        denominator.clone()
    };
    Ok(WorkBudget {
        numerator,
        denominator: positive(denominator, Stage::Budget)?,
    })
}

/// Construct optional witnesses without consuming or mutating the accepted
/// cell. Failure leaves that cell and its original tolerance decision usable.
pub fn construct_paired_witness<'cell, 'input>(
    base: &'cell WorkCell<'input>,
    test: LowerTestQ48,
) -> Check<PairedWitness<'cell, 'input>> {
    let input = base.input;
    let duration = input.duration;
    let common = initial_common_denominator(input)?;
    let initial = scaled_initial(input)?;
    let rden = times(
        &product(&common, &common, Stage::EulerRate)?,
        20,
        Stage::EulerRate,
    )?;
    let qden = product(&rden, &natural(duration.denominator), Stage::Endpoint)?;
    let rate = euler_rates(&initial, &common)?;
    let (affine, _) = affine_endpoints(&initial, &rate, &common, duration)?;
    let tensor_den = times(
        &product(&rden, &product(&qden, &qden, Stage::Tensor)?, Stage::Tensor)?,
        24,
        Stage::Tensor,
    )?;
    let moments = all_moments(&affine, &rate, &test, &rden, &qden)?;
    // Braw's stored numerator is duration.num*M(C,C), also at canonical zero.
    let upper = add(
        &scale(
            &Signed::positive(base.budget.numerator.clone()),
            3,
            Stage::Budget,
        )?,
        &checked(moments.trace.scale_word(duration.numerator), Stage::Budget)?.negate(),
        Stage::Budget,
    )?;
    if upper.is_negative() {
        return Err(Refusal::ArithmeticInvariant(Stage::Budget));
    }
    let h = natural(Q48_DENOMINATOR);
    let h_squared = product(&h, &h, Stage::Budget)?;
    let upper = product(upper.magnitude(), &h_squared, Stage::Budget)?;
    // The sign is that of -C: 2*action-D = -(2H*M(C,E)+K*M(E,E))/(4L*K*H^2).
    let cross = checked(
        moments.action.scale_word(2 * Q48_DENOMINATOR),
        Stage::Budget,
    )?;
    let energy = checked(moments.strain.scale(&tensor_den), Stage::Budget)?;
    let minorant = add(&cross, &energy, Stage::Budget)?.negate();
    let lower = if minorant.is_negative() {
        natural(0)
    } else {
        let value = times(minorant.magnitude(), duration.numerator, Stage::Budget)?;
        times(
            &product(&value, &tensor_den, Stage::Budget)?,
            3,
            Stage::Budget,
        )?
    };
    // Shared denominator avoids a later cross multiplication of two large
    // independent ratios. Canonical zero remains 0/1 at the public endpoints.
    let denominator = product(&tensor_den, &tensor_den, Stage::Budget)?;
    let denominator = times(&denominator, duration.denominator, Stage::Budget)?;
    let denominator = times(&denominator, 12 * MOMENT_LCM, Stage::Budget)?;
    let denominator = product(&denominator, &h_squared, Stage::Budget)?;
    Ok(PairedWitness {
        base,
        test,
        lower: canonical_budget(lower, &denominator)?,
        upper: canonical_budget(upper, &denominator)?,
    })
}
