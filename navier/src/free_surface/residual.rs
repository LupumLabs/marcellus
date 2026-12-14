//! Exact arithmetic for one stored affine cell and one polynomial auxiliary.
//!
//! These evaluations are not certification authority before the separate
//! source-derived successful-call proof and closed native profile are accepted.
//! They do not change the producer's source admission or installed charges.
//!
//! Storage and work are fixed: 32 input words; 12 signed 4096-bit coefficients
//! per polynomial; 128-limb multiplication scratch. A primitive refuses a
//! nonzero degree-11 input rather than dropping degree 12. Products in moments
//! retain degree 22. There is no allocation, recursion, search, or callback.

mod arithmetic;
#[cfg(test)]
mod tests;

use super::{CellReceipt, CellReconstruction, Parameters24};
use arithmetic::{Natural, Positive, Signed};

const SPATIAL: usize = 12;
const PRIMITIVE_LCM: u64 = 27_720;
const MOMENT_LCM: u64 = 5_354_228_880;
const Q44: u64 = 1 << 44;
const Q48: u64 = 1 << 48;

/// One affine-time auxiliary, in Q48 monomials of normalized depth.
/// Index order is normalized-time coefficient, real phase, then degree 0..7.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuxiliaryQ48 {
    coefficients: [[[i64; 8]; 2]; 2],
}

impl AuxiliaryQ48 {
    pub const ZERO: Self = Self {
        coefficients: [[[0; 8]; 2]; 2],
    };

    pub const fn new(coefficients: [[[i64; 8]; 2]; 2]) -> Self {
        Self { coefficients }
    }

    pub const fn coefficients(&self) -> &[[[i64; 8]; 2]; 2] {
        &self.coefficients
    }
}

/// The bounded operation that could not be represented or validated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Mode,
    Parameters,
    Chart,
    Primitive,
    Curvature,
    Mass,
    Density,
    Auxiliary,
    Moment,
    TimeIntegral,
    Momentum,
    Kinematic,
}

/// Refusal says nothing about physical error or witness quality.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    ZeroMode,
    ParameterAdmission,
    ArithmeticCapacity(Stage),
    ArithmeticInvariant(Stage),
}

/// Exact nonnegative ratio. Nonzero ratios need not be reduced; zero is 0/1.
#[derive(Clone, Debug)]
pub struct NonnegativeRational {
    numerator: Natural,
    denominator: Positive,
}

impl NonnegativeRational {
    pub fn numerator(&self) -> &crate::reference::Register<64> {
        &self.numerator
    }

    pub fn denominator(&self) -> &crate::reference::NonZeroRegister<64> {
        &self.denominator
    }

    fn new(numerator: &Signed, denominator: Natural, stage: Stage) -> Check<Self> {
        if numerator.is_negative() {
            return Err(Refusal::ArithmeticInvariant(stage));
        }
        let denominator = positive(denominator, stage)?;
        if numerator.magnitude().is_zero() {
            return Ok(Self {
                numerator: Natural::ZERO,
                denominator: positive(arithmetic::natural(1), stage)?,
            });
        }
        Ok(Self {
            numerator: numerator.magnitude().clone(),
            denominator,
        })
    }
}

/// Input-bound arithmetic result for the modal lift of this stored candidate.
/// The momentum values bound the affine cell's squared temporal dual norm once
/// the source bridge is closed. Kinematic square is a separate plain integral.
#[derive(Debug)]
pub struct Completion<'r> {
    receipt: &'r CellReceipt,
    mode: [i32; 2],
    auxiliary: AuxiliaryQ48,
    momentum_lower: NonnegativeRational,
    momentum_upper: NonnegativeRational,
    kinematic_square: NonnegativeRational,
}

impl<'r> Completion<'r> {
    pub const fn receipt(&self) -> &'r CellReceipt {
        self.receipt
    }
    pub const fn mode(&self) -> [i32; 2] {
        self.mode
    }
    pub const fn auxiliary(&self) -> &AuxiliaryQ48 {
        &self.auxiliary
    }
    pub const fn momentum_lower(&self) -> &NonnegativeRational {
        &self.momentum_lower
    }
    pub const fn momentum_upper(&self) -> &NonnegativeRational {
        &self.momentum_upper
    }
    pub const fn kinematic_square(&self) -> &NonnegativeRational {
        &self.kinematic_square
    }
}

type Check<T> = Result<T, Refusal>;

fn checked<T>(value: Result<T, arithmetic::Capacity>, stage: Stage) -> Check<T> {
    match value {
        Ok(value) => Ok(value),
        Err(_) => Err(Refusal::ArithmeticCapacity(stage)),
    }
}

fn positive(value: Natural, stage: Stage) -> Check<Positive> {
    match Positive::new(value) {
        Some(value) => Ok(value),
        None => Err(Refusal::ArithmeticInvariant(stage)),
    }
}

// Separate shared arguments avoid a borrowed-reference array in extraction.
// Preserve the original ordered checked products, including the initial 1*f1.
fn product2(first: &Natural, second: &Natural, stage: Stage) -> Check<Natural> {
    let value = checked(arithmetic::multiply(&arithmetic::natural(1), first), stage)?;
    checked(arithmetic::multiply(&value, second), stage)
}

fn product3(first: &Natural, second: &Natural, third: &Natural, stage: Stage) -> Check<Natural> {
    let value = product2(first, second, stage)?;
    checked(arithmetic::multiply(&value, third), stage)
}

fn product4(
    first: &Natural,
    second: &Natural,
    third: &Natural,
    fourth: &Natural,
    stage: Stage,
) -> Check<Natural> {
    let value = product3(first, second, third, stage)?;
    checked(arithmetic::multiply(&value, fourth), stage)
}

fn square(value: &Natural, stage: Stage) -> Check<Natural> {
    checked(arithmetic::multiply(value, value), stage)
}

fn mode_square(mode: [i32; 2]) -> Check<u64> {
    let mut squared = 0_u64;
    let mut index = 0;
    while index < 2 {
        // Widen before negation, including i32::MIN. The sum is at most 2^63.
        let component = i64::from(mode[index]);
        let magnitude = if component < 0 {
            (-component) as u64
        } else {
            component as u64
        };
        let term = match magnitude.checked_mul(magnitude) {
            Some(term) => term,
            None => return Err(Refusal::ArithmeticCapacity(Stage::Mode)),
        };
        squared = match squared.checked_add(term) {
            Some(sum) => sum,
            None => return Err(Refusal::ArithmeticCapacity(Stage::Mode)),
        };
        index += 1;
    }
    nonzero_mode(squared)
}

fn nonzero_mode(squared: u64) -> Check<u64> {
    if squared == 0 {
        Err(Refusal::ZeroMode)
    } else {
        Ok(squared)
    }
}

#[derive(Clone, Debug)]
struct Polynomial {
    coefficients: [Signed; SPATIAL],
}

impl Polynomial {
    fn zero() -> Self {
        Self {
            coefficients: [const { Signed::ZERO }; SPATIAL],
        }
    }

    fn auxiliary(words: &[i64; 8]) -> Self {
        let mut value = Self::zero();
        let mut index = 0;
        while index < 8 {
            value.coefficients[index] = Signed::from_word(words[index] as u64);
            index += 1;
        }
        value
    }

    /// The returned integer coefficients denote L times the primitive of the
    /// input integer polynomial. No degree-12 term is silently discarded.
    fn primitive(&self, backward: bool) -> Check<Self> {
        if !self.coefficients[SPATIAL - 1].magnitude().is_zero() {
            return Err(Refusal::ArithmeticCapacity(Stage::Primitive));
        }
        let mut value = Self::zero();
        let mut index = 0;
        while index + 1 < SPATIAL {
            let coefficient = checked(
                self.coefficients[index].scale_word(PRIMITIVE_LCM / (index as u64 + 1)),
                Stage::Primitive,
            )?;
            if backward {
                value.coefficients[0] =
                    checked(value.coefficients[0].add(&coefficient), Stage::Primitive)?;
                value.coefficients[index + 1] = coefficient.negate();
            } else {
                value.coefficients[index + 1] = coefficient;
            }
            index += 1;
        }
        Ok(value)
    }

    fn add_scaled(
        &mut self,
        other: &Self,
        factor: &Natural,
        subtract: bool,
        stage: Stage,
    ) -> Check<()> {
        let mut index = 0;
        while index < SPATIAL {
            let term = checked(other.coefficients[index].scale(factor), stage)?;
            self.coefficients[index] = checked(
                if subtract {
                    self.coefficients[index].subtract(&term)
                } else {
                    self.coefficients[index].add(&term)
                },
                stage,
            )?;
            index += 1;
        }
        Ok(())
    }

    fn subtract(&self, other: &Self, stage: Stage) -> Check<Self> {
        let mut value = self.clone();
        value.add_scaled(other, &arithmetic::natural(1), true, stage)?;
        Ok(value)
    }
}

fn chart_data(words: [i64; 4]) -> Check<(Polynomial, Signed)> {
    let mut chart = Polynomial::zero();
    let mut beta = Signed::ZERO;
    let mut index = 0;
    while index < 4 {
        let word = Signed::from_word(words[index] as u64);
        beta = checked(beta.add(&word), Stage::Chart)?;
        chart.coefficients[index] = checked(
            word.scale_word((index as u64 + 2) * (index as u64 + 1)),
            Stage::Chart,
        )?;
        index += 1;
    }
    Ok((chart, beta))
}

fn mass_data(
    chart: &Polynomial,
    rho_n: &Natural,
    frequency: &Natural,
    a2: &Natural,
    b2: &Natural,
    l2: &Natural,
) -> Check<Polynomial> {
    let f = chart.primitive(false)?;
    let ff = f.primitive(false)?;
    let bff = ff.primitive(true)?;
    let bbff = bff.primitive(true)?;
    let bf = f.primitive(true)?;
    let first_mass_scale = product3(rho_n, frequency, a2, Stage::Mass)?;
    let second_mass_scale = product3(rho_n, b2, l2, Stage::Mass)?;
    let mut mass = Polynomial::zero();
    mass.add_scaled(&bbff, &first_mass_scale, false, Stage::Mass)?;
    mass.add_scaled(&bf, &second_mass_scale, false, Stage::Mass)?;
    Ok(mass)
}

struct Context {
    kappa_denominator: Natural,
    kappa_native: Natural,
    kappa_target: Natural,
    native_denominator: Natural,
    alpha_numerator: Natural,
    alpha_denominator: Natural,
    density_denominator: Natural,
    depth_denominator_fourth: Natural,
    depth_square_numerator: Natural,
    depth_square_denominator: Natural,
    density_load_scale: Natural,
    density_strain_scale: Natural,
    density_mass_scale: Natural,
    auxiliary_scale: Natural,
    chart: Polynomial,
    mass: Polynomial,
    beta: Signed,
}

impl Context {
    fn new(receipt: &CellReceipt, m: u64) -> Check<Self> {
        let r = receipt.reconstruction();
        let ratios = r.parameters().ratios();
        let parameters = match Parameters24::new(ratios) {
            Ok(parameters) => parameters,
            Err(_) => return Err(Refusal::ParameterAdmission),
        };
        if &parameters != r.parameters() {
            return Err(Refusal::ParameterAdmission);
        }
        let a = arithmetic::natural(u64::from(ratios[0][0]));
        let b = arithmetic::natural(u64::from(ratios[0][1]));
        let rho_n = arithmetic::natural(u64::from(ratios[1][0]));
        let rho_d = arithmetic::natural(u64::from(ratios[1][1]));
        let mu_n = arithmetic::natural(u64::from(ratios[2][0]));
        let mu_d = arithmetic::natural(u64::from(ratios[2][1]));
        let g_n = arithmetic::natural(u64::from(ratios[3][0]));
        let g_d = arithmetic::natural(u64::from(ratios[3][1]));
        let gamma_n = arithmetic::natural(u64::from(ratios[4][0]));
        let gamma_d = arithmetic::natural(u64::from(ratios[4][1]));
        let frequency = arithmetic::natural(m);
        let s44 = arithmetic::natural(Q44);
        let s48 = arithmetic::natural(Q48);
        let l2 = arithmetic::natural(PRIMITIVE_LCM * PRIMITIVE_LCM);
        let l4 = square(&l2, Stage::Parameters)?;
        let a2 = square(&a, Stage::Parameters)?;
        let a3 = product2(&a2, &a, Stage::Parameters)?;
        let b2 = square(&b, Stage::Parameters)?;
        let b3 = product2(&b2, &b, Stage::Parameters)?;
        let b4 = square(&b2, Stage::Parameters)?;
        let kappa_denominator = product3(&rho_d, &g_d, &gamma_d, Stage::Parameters)?;
        let gravity = product3(&rho_n, &g_n, &gamma_d, Stage::Parameters)?;
        let tension = product3(&gamma_n, &rho_d, &g_d, Stage::Parameters)?;
        let kappa_native = checked(arithmetic::add(&gravity, &tension), Stage::Parameters)?;
        let target_tension = checked(arithmetic::mul_word(&tension, m), Stage::Parameters)?;
        let kappa_target = checked(
            arithmetic::add(&gravity, &target_tension),
            Stage::Parameters,
        )?;
        let native_denominator = product2(&s44, &kappa_denominator, Stage::Parameters)?;
        let alpha_numerator = product2(&mu_n, &b3, Stage::Parameters)?;
        let alpha_denominator = product3(&mu_d, &frequency, &a3, Stage::Parameters)?;
        let curvature_denominator = product3(&s48, &l4, &b4, Stage::Parameters)?;
        let mass_factor = product4(&rho_d, &b, &frequency, &a, Stage::Parameters)?;
        // With h=a/b, S=2^48 and L=lcm(1..11), use Dk=S*L^4*b^4,
        // Da=2^44*rho_d*g_d*gamma_d, Dalpha=mu_d*m*a^3,
        // Dmass=rho_d*b*m*a, and Dg=Da*Dalpha*Dk*Dmass.
        // Every source/auxiliary contribution is scaled directly to Dg;
        // coefficient additions never multiply their denominators again.
        let density_denominator = product4(
            &native_denominator,
            &alpha_denominator,
            &curvature_denominator,
            &mass_factor,
            Stage::Parameters,
        )?;
        let density_load_scale = product3(
            &alpha_denominator,
            &curvature_denominator,
            &mass_factor,
            Stage::Parameters,
        )?;
        let density_strain_scale = product2(&alpha_numerator, &mass_factor, Stage::Parameters)?;
        let density_mass_scale = product2(&alpha_denominator, &b4, Stage::Parameters)?;
        let auxiliary_scale = product3(
            &alpha_numerator,
            &native_denominator,
            &mass_factor,
            Stage::Parameters,
        )?;
        let depth_square_numerator = checked(arithmetic::mul_word(&a2, m), Stage::Parameters)?;

        let (chart, beta) = chart_data(r.chart().coefficients_q48())?;
        let mass = mass_data(&chart, &rho_n, &frequency, &a2, &b2, &l2)?;
        Ok(Self {
            kappa_denominator,
            kappa_native,
            kappa_target,
            native_denominator,
            alpha_numerator,
            alpha_denominator,
            density_denominator,
            depth_denominator_fourth: b4,
            depth_square_numerator,
            depth_square_denominator: b2,
            density_load_scale,
            density_strain_scale,
            density_mass_scale,
            auxiliary_scale,
            chart,
            mass,
            beta,
        })
    }

    /// Integer numerator of K_Q p over S*L^4*b^4, for p with denominator S.
    fn curvature(&self, p: &Polynomial) -> Check<Polynomial> {
        let f = p.primitive(false)?;
        let ff = f.primitive(false)?;
        let bp = p.primitive(true)?;
        let bb = bp.primitive(true)?;
        let bf = f.primitive(true)?;
        let bff = ff.primitive(true)?;
        let bbff = bff.primitive(true)?;
        let l2 = arithmetic::natural(PRIMITIVE_LCM * PRIMITIVE_LCM);
        let l4 = square(&l2, Stage::Curvature)?;
        let identity_scale = product2(&l4, &self.depth_denominator_fourth, Stage::Curvature)?;
        let middle_scale = product3(
            &l2,
            &self.depth_square_numerator,
            &self.depth_square_denominator,
            Stage::Curvature,
        )?;
        let shear_scale = checked(arithmetic::mul_word(&middle_scale, 4), Stage::Curvature)?;
        let last_scale = square(&self.depth_square_numerator, Stage::Curvature)?;
        let mut value = Polynomial::zero();
        value.add_scaled(p, &identity_scale, false, Stage::Curvature)?;
        value.add_scaled(&ff, &middle_scale, false, Stage::Curvature)?;
        value.add_scaled(&bb, &middle_scale, false, Stage::Curvature)?;
        value.add_scaled(&bf, &shear_scale, false, Stage::Curvature)?;
        value.add_scaled(&bbff, &last_scale, false, Stage::Curvature)?;
        Ok(value)
    }

    fn endpoint(&self, force: u64, eta: u64, target: bool) -> Check<Signed> {
        let force = checked(
            Signed::from_word(force).scale(&self.kappa_denominator),
            Stage::Density,
        )?;
        let spring = checked(
            Signed::from_word(eta).scale(if target {
                &self.kappa_target
            } else {
                &self.kappa_native
            }),
            Stage::Density,
        )?;
        checked(force.subtract(&spring), Stage::Density)
    }

    fn density(
        &self,
        native: &Signed,
        target: &Signed,
        rate: &Signed,
        curvature: &Polynomial,
    ) -> Check<Polynomial> {
        let mut value = Polynomial::zero();
        let load = checked(target.scale(&self.density_load_scale), Stage::Density)?;
        value.coefficients[0] = load.clone();
        value.coefficients[1] = load.negate();
        let strain = checked(native.scale(&self.density_strain_scale), Stage::Density)?;
        let mass = checked(rate.scale(&self.density_mass_scale), Stage::Density)?;
        density_coefficients(value, &strain, &mass, curvature, &self.mass)
    }
}

fn density_coefficients(
    mut value: Polynomial,
    strain: &Signed,
    mass: &Signed,
    curvature: &Polynomial,
    mass_polynomial: &Polynomial,
) -> Check<Polynomial> {
    let mut index = 0;
    while index < SPATIAL {
        let strain = checked(
            curvature.coefficients[index].multiply(strain),
            Stage::Density,
        )?;
        let mass = checked(
            mass_polynomial.coefficients[index].multiply(mass),
            Stage::Density,
        )?;
        value.coefficients[index] =
            checked(value.coefficients[index].subtract(&strain), Stage::Density)?;
        value.coefficients[index] =
            checked(value.coefficients[index].subtract(&mass), Stage::Density)?;
        index += 1;
    }
    Ok(value)
}

/// Integer numerator of the spatial pairing, with one additional denominator T.
fn moment_row(first: usize, a: &Signed, b: &Polynomial, mut value: Signed) -> Check<Signed> {
    let mut second = 0;
    while second < SPATIAL {
        // Degrees at most 11 give a product degree at most 22.
        let term = checked(a.multiply(&b.coefficients[second]), Stage::Moment)?;
        let term = checked(
            term.scale_word(MOMENT_LCM / (first as u64 + second as u64 + 1)),
            Stage::Moment,
        )?;
        value = checked(value.add(&term), Stage::Moment)?;
        second += 1;
    }
    Ok(value)
}

fn moment_pair(a: &Polynomial, b: &Polynomial) -> Check<Signed> {
    let mut value = Signed::ZERO;
    let mut first = 0;
    while first < SPATIAL {
        value = moment_row(first, &a.coefficients[first], b, value)?;
        first += 1;
    }
    Ok(value)
}

/// Integer time-pair numerator, with additional denominator 6*T.
fn accumulate_time_pairs(pairs: [Signed; 4], mut value: Signed) -> Check<Signed> {
    let weights = [6, 3, 3, 2];
    let mut index = 0;
    while index < 4 {
        let term = checked(pairs[index].scale_word(weights[index]), Stage::TimeIntegral)?;
        value = checked(value.add(&term), Stage::TimeIntegral)?;
        index += 1;
    }
    Ok(value)
}

fn time_pair(
    a0: &[Polynomial; 2],
    a1: &[Polynomial; 2],
    b0: &[Polynomial; 2],
    b1: &[Polynomial; 2],
) -> Check<Signed> {
    let mut value = Signed::ZERO;
    let mut phase = 0;
    while phase < 2 {
        let pairs = [
            moment_pair(&a0[phase], &b0[phase])?,
            moment_pair(&a0[phase], &b1[phase])?,
            moment_pair(&a1[phase], &b0[phase])?,
            moment_pair(&a1[phase], &b1[phase])?,
        ];
        value = accumulate_time_pairs(pairs, value)?;
        phase += 1;
    }
    Ok(value)
}

fn kinematic_numerator(
    context: &Context,
    native0: &[Signed; 2],
    native1: &[Signed; 2],
    eta0: [u64; 2],
    eta1: [u64; 2],
    rate_scale: &Natural,
) -> Check<Signed> {
    let mut value = Signed::ZERO;
    let mut phase = 0;
    while phase < 2 {
        let height_rate = checked(
            Signed::from_word(eta1[phase]).subtract(&Signed::from_word(eta0[phase])),
            Stage::Kinematic,
        )?;
        let height_rate = checked(height_rate.scale_word(32), Stage::Kinematic)?;
        let height_rate = checked(height_rate.scale(rate_scale), Stage::Kinematic)?;
        let beta_q0 = checked(context.beta.multiply(&native0[phase]), Stage::Kinematic)?;
        let beta_q1 = checked(context.beta.multiply(&native1[phase]), Stage::Kinematic)?;
        let z0 = checked(height_rate.subtract(&beta_q0), Stage::Kinematic)?;
        let z1 = checked(beta_q0.subtract(&beta_q1), Stage::Kinematic)?;
        let first = checked(z0.multiply(&z0), Stage::Kinematic)?;
        let middle = checked(z0.multiply(&z1), Stage::Kinematic)?;
        let last = checked(z1.multiply(&z1), Stage::Kinematic)?;
        value = checked(
            value.add(&checked(first.scale_word(6), Stage::Kinematic)?),
            Stage::Kinematic,
        )?;
        value = checked(
            value.add(&checked(middle.scale_word(6), Stage::Kinematic)?),
            Stage::Kinematic,
        )?;
        value = checked(
            value.add(&checked(last.scale_word(2), Stage::Kinematic)?),
            Stage::Kinematic,
        )?;
        phase += 1;
    }
    Ok(value)
}

fn kinematic(
    context: &Context,
    receipt: &CellReceipt,
    native0: &[Signed; 2],
    native1: &[Signed; 2],
) -> Check<NonnegativeRational> {
    let r = receipt.reconstruction();
    let eta0 = r.eta_start().words();
    let eta1 = r.eta_end().words();
    let rate_scale = product2(
        &context.kappa_denominator,
        &arithmetic::natural(Q48),
        Stage::Kinematic,
    )?;
    let denominator = product2(
        &context.native_denominator,
        &arithmetic::natural(Q48),
        Stage::Kinematic,
    )?;
    let value = kinematic_numerator(context, native0, native1, eta0, eta1, &rate_scale)?;
    let denominator = checked(
        arithmetic::mul_word(&square(&denominator, Stage::Kinematic)?, 192),
        Stage::Kinematic,
    )?;
    NonnegativeRational::new(&value, denominator, Stage::Kinematic)
}

/// Checks exactly one auxiliary with fixed storage and bounded loops.
/// All nonzero i32 wavevectors are eligible; arithmetic exhaustion is explicit.
/// No operation mutates the receipt, producer, ledger, or caller's witness.
pub fn check_completion<'r>(
    receipt: &'r CellReceipt,
    mode: [i32; 2],
    auxiliary: &AuxiliaryQ48,
) -> Result<Completion<'r>, Refusal> {
    let m = mode_square(mode)?;
    let context = Context::new(receipt, m)?;
    let r = receipt.reconstruction();
    let curvature = context.curvature(&context.chart)?;
    let phase0 = phase_data(&context, r, auxiliary, &curvature, 0)?;
    let phase1 = phase_data(&context, r, auxiliary, &curvature, 1)?;
    let native0 = [phase0.native0, phase1.native0];
    let native1 = [phase0.native1, phase1.native1];
    let g0 = [phase0.g0, phase1.g0];
    let g1 = [phase0.g1, phase1.g1];
    let y0 = [phase0.y0, phase1.y0];
    let y1 = [phase0.y1, phase1.y1];
    let ay0 = [phase0.ay0, phase1.ay0];
    let ay1 = [phase0.ay1, phase1.ay1];
    let d0 = [phase0.d0, phase1.d0];
    let d1 = [phase0.d1, phase1.d1];
    finish_completion(
        receipt,
        mode,
        auxiliary,
        &context,
        [native0, native1],
        PolynomialSlab {
            g0,
            g1,
            y0,
            y1,
            ay0,
            ay1,
            d0,
            d1,
        },
    )
}

struct PhaseData {
    native0: Signed,
    native1: Signed,
    g0: Polynomial,
    g1: Polynomial,
    y0: Polynomial,
    y1: Polynomial,
    ay0: Polynomial,
    ay1: Polynomial,
    d0: Polynomial,
    d1: Polynomial,
}

fn phase_data(
    context: &Context,
    r: &CellReconstruction,
    auxiliary: &AuxiliaryQ48,
    curvature: &Polynomial,
    phase: usize,
) -> Check<PhaseData> {
    let f0 = r.force_start().words();
    let f1 = r.force_end().words();
    let eta0 = r.eta_start().words();
    let eta1 = r.eta_end().words();
    let native0 = context.endpoint(f0[phase], eta0[phase], false)?;
    let native1 = context.endpoint(f1[phase], eta1[phase], false)?;
    let rate = checked(native1.subtract(&native0), Stage::Density)?;
    let rate = checked(rate.scale_word(32), Stage::Density)?;
    let target0 = context.endpoint(f0[phase], eta0[phase], true)?;
    let target1 = context.endpoint(f1[phase], eta1[phase], true)?;
    let g0 = context.density(&native0, &target0, &rate, curvature)?;
    let end = context.density(&native1, &target1, &rate, curvature)?;
    let g1 = end.subtract(&g0, Stage::Density)?;
    let y0 = Polynomial::auxiliary(&auxiliary.coefficients[0][phase]);
    let y1 = Polynomial::auxiliary(&auxiliary.coefficients[1][phase]);
    let mut ay0 = Polynomial::zero();
    ay0.add_scaled(
        &context.curvature(&y0)?,
        &context.auxiliary_scale,
        false,
        Stage::Auxiliary,
    )?;
    let mut ay1 = Polynomial::zero();
    ay1.add_scaled(
        &context.curvature(&y1)?,
        &context.auxiliary_scale,
        false,
        Stage::Auxiliary,
    )?;
    let d0 = g0.subtract(&ay0, Stage::Auxiliary)?;
    let d1 = g1.subtract(&ay1, Stage::Auxiliary)?;
    Ok(PhaseData {
        native0,
        native1,
        g0,
        g1,
        y0,
        y1,
        ay0,
        ay1,
        d0,
        d1,
    })
}

struct PolynomialSlab {
    g0: [Polynomial; 2],
    g1: [Polynomial; 2],
    y0: [Polynomial; 2],
    y1: [Polynomial; 2],
    ay0: [Polynomial; 2],
    ay1: [Polynomial; 2],
    d0: [Polynomial; 2],
    d1: [Polynomial; 2],
}

fn finish_completion<'r>(
    receipt: &'r CellReceipt,
    mode: [i32; 2],
    auxiliary: &AuxiliaryQ48,
    context: &Context,
    native: [[Signed; 2]; 2],
    slab: PolynomialSlab,
) -> Result<Completion<'r>, Refusal> {
    let PolynomialSlab {
        g0,
        g1,
        y0,
        y1,
        ay0,
        ay1,
        d0,
        d1,
    } = slab;
    let load_pair = time_pair(&g0, &g1, &y0, &y1)?;
    let energy_pair = time_pair(&ay0, &ay1, &y0, &y1)?;
    let center = checked(
        checked(load_pair.scale_word(2), Stage::Momentum)?.subtract(&energy_pair),
        Stage::Momentum,
    )?;
    let center_denominator = product4(
        &context.density_denominator,
        &arithmetic::natural(Q48),
        &arithmetic::natural(MOMENT_LCM),
        &arithmetic::natural(192),
        Stage::Momentum,
    )?;
    let lower = NonnegativeRational::new(
        if center.is_negative() {
            &Signed::ZERO
        } else {
            &center
        },
        center_denominator.clone(),
        Stage::Momentum,
    )?;
    let defect = time_pair(&d0, &d1, &d0, &d1)?;
    if defect.is_negative() {
        return Err(Refusal::ArithmeticInvariant(Stage::Momentum));
    }
    let defect_denominator = product4(
        &context.density_denominator,
        &context.density_denominator,
        &arithmetic::natural(MOMENT_LCM),
        &arithmetic::natural(192),
        Stage::Momentum,
    )?;
    // Divide the exact squared defect by alpha * (118/125).
    let defect_numerator = checked(defect.scale(&context.alpha_denominator), Stage::Momentum)?;
    let defect_numerator = checked(defect_numerator.scale_word(125), Stage::Momentum)?;
    let defect_denominator = product3(
        &defect_denominator,
        &context.alpha_numerator,
        &arithmetic::natural(118),
        Stage::Momentum,
    )?;
    let upper_center = checked(center.scale(&defect_denominator), Stage::Momentum)?;
    let upper_defect = checked(defect_numerator.scale(&center_denominator), Stage::Momentum)?;
    let upper = checked(upper_center.add(&upper_defect), Stage::Momentum)?;
    let upper_denominator = product2(&center_denominator, &defect_denominator, Stage::Momentum)?;
    let upper = NonnegativeRational::new(&upper, upper_denominator, Stage::Momentum)?;
    let kinematic_square = kinematic(context, receipt, &native[0], &native[1])?;
    Ok(Completion {
        receipt,
        mode,
        auxiliary: auxiliary.clone(),
        momentum_lower: lower,
        momentum_upper: upper,
        kinematic_square,
    })
}
