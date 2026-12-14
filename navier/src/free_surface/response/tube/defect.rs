//! The exact continuum defect of one receipt cell, per mode and phase.
//!
//! Notation and identities are those of `docs/free-surface-response-tube.adoc`.
//! Polynomials are dense in increasing powers, `[theta power][r power]`.

use super::dual::{self, DualMap};
use super::envelope::{TubeBlock, TubePart};
use super::exact::{self, Capacity, Exact, Rational, is_zero, zero};
use crate::free_surface::response::{
    Budget, BudgetCoreFailure, Loads, MAX_VERTICAL, MODES, Method, Receipt, WAVES, basis,
};

/// Precharged work credits of one defect: one credit per exact rational
/// operation on operands within capacity. The unit tests check that the
/// largest admitted receipt (8/8 Radau) counts fewer.
pub const DEFECT_WORK_BOUND: u64 = 1 << 20;

/// Typed refusal; no claim that the physical data are excessive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefectRefusal {
    /// A nonfinite stored word; admitted receipts carry none.
    Nonfinite,
    /// An exact operand beyond the capacity bound.
    ArithmeticCapacity,
    Budget,
    Cancelled,
    /// An instant outside `[0, 1]` or a nonfinite instant word.
    Theta,
    Mode,
    Phase,
}

impl From<Capacity> for DefectRefusal {
    fn from(_: Capacity) -> Self {
        Self::ArithmeticCapacity
    }
}

/// The two defects of one cell: of the reference, and of its time derivative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TubeChannel {
    State,
    Rate,
}

impl TubeChannel {
    pub(super) const fn index(self) -> usize {
        match self {
            Self::State => 0,
            Self::Rate => 1,
        }
    }
}

pub(super) type Poly1 = Vec<Rational>;
pub(super) type Poly2 = Vec<Vec<Rational>>;

/// Exact `int_0^1` squared integrals of one channel's defect parts over
/// `theta` (and `r`), before the duration factor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseIntegrals {
    vertical: Rational,
    normal: Rational,
    shear: Rational,
    transverse: Rational,
    transverse_shear: Rational,
    kinematic: Rational,
    lebesgue: Rational,
    poloidal_dual: Rational,
    transverse_dual: Rational,
    dual: Rational,
}

impl PhaseIntegrals {
    /// `int int F^2`, in (N/m^2)^2 for the state channel.
    pub fn vertical(&self) -> &Rational {
        &self.vertical
    }
    /// `int G_n^2`.
    pub fn normal(&self) -> &Rational {
        &self.normal
    }
    /// `int G_s^2`.
    pub fn shear(&self) -> &Rational {
        &self.shear
    }
    /// `int int F_t^2`.
    pub fn transverse(&self) -> &Rational {
        &self.transverse
    }
    /// `int G_t^2`.
    pub fn transverse_shear(&self) -> &Rational {
        &self.transverse_shear
    }
    /// `int kappa^2`.
    pub fn kinematic(&self) -> &Rational {
        &self.kinematic
    }
    /// `int delta^2` from the `L^2` charge of `F` and `F_t`, W/m^2.
    pub fn lebesgue(&self) -> &Rational {
        &self.lebesgue
    }
    /// `int delta^2`, the adopted dual-norm bound: per poloidal and
    /// transverse part the smaller of the `L^2` charge and the polynomial
    /// certificate, so never above [`Self::lebesgue`], W/m^2.
    pub fn dual(&self) -> &Rational {
        &self.dual
    }
    /// The poloidal part of [`Self::dual`], from `F`, `G_n` and `G_s`.
    pub fn poloidal_dual(&self) -> &Rational {
        &self.poloidal_dual
    }
    /// The transverse part of [`Self::dual`], from `F_t` and `G_t`.
    pub fn transverse_dual(&self) -> &Rational {
        &self.transverse_dual
    }
}

/// The defect polynomials of one mode and phase, state channel.
#[derive(Clone, Debug)]
pub(super) struct PhasePolynomials {
    pub(super) vertical: Poly2,
    pub(super) transverse: Poly2,
    pub(super) normal: Poly1,
    pub(super) shear: Poly1,
    pub(super) transverse_shear: Poly1,
    pub(super) kinematic: Poly1,
}

/// One mode's exact constants: `q^2`, `Q = q^2 h^2`, `R`, `c_Q`, `k` and
/// the certificate maps.
#[derive(Clone, Debug)]
pub(super) struct ModeConstants {
    pub(super) square: Rational,
    pub(super) relative: Rational,
    pub(super) restoring: Rational,
    pub(super) shear_factor: Rational,
    wave: [Rational; 2],
    pub(super) dual: DualMap,
}

/// The six parameters as exact rationals, ordered h, rho, mu, g, gamma, k0.
#[derive(Clone, Debug)]
pub(super) struct Constants {
    pub(super) depth: Rational,
    pub(super) density: Rational,
    pub(super) viscosity: Rational,
    pub(super) modes: [ModeConstants; MODES],
}

impl Constants {
    pub(super) fn new(exact: &mut Exact, bits: [u64; 6]) -> Result<Self, DefectRefusal> {
        let mut values = Vec::with_capacity(6);
        for word in bits {
            values.push(exact::word(word).ok_or(DefectRefusal::Nonfinite)?);
        }
        let [h, rho, mu, g, gamma, k0] = [0, 1, 2, 3, 4, 5].map(|i| values[i].clone());
        let h2 = exact.mul(&h, &h)?;
        let k02 = exact.mul(&k0, &k0)?;
        let gravity = exact.mul(&rho, &g)?;
        let mut modes = Vec::with_capacity(MODES);
        for n in WAVES {
            let square = exact.mul(&k02, &exact::integer(i64::from(n[0] * n[0] + n[1] * n[1])))?;
            let relative = exact.mul(&square, &h2)?;
            let restoring = exact.fma(&gravity, &gamma, &square)?;
            let two = exact.mul(&relative, &exact::integer(2))?;
            let squared = exact.mul(&relative, &relative)?;
            let quarter = exact.div(&squared, &exact::integer(4))?;
            let shear_factor = if two >= quarter { two } else { quarter };
            let wave = [
                exact.mul(&k0, &exact::integer(i64::from(n[0])))?,
                exact.mul(&k0, &exact::integer(i64::from(n[1])))?,
            ];
            let dual = DualMap::new(exact, &relative)?;
            modes.push(ModeConstants {
                square,
                relative,
                restoring,
                shear_factor,
                wave,
                dual,
            });
        }
        let modes: [ModeConstants; MODES] = match modes.try_into() {
            Ok(modes) => modes,
            Err(_) => unreachable!("one constant per catalogue wave"),
        };
        Ok(Self {
            depth: h,
            density: rho,
            viscosity: mu,
            modes,
        })
    }
}

/// Exact coefficients of one field instant, `[mode][phase][slot]`; slots
/// `0..8` poloidal, `8..16` transverse, `16` height.
pub(super) type ExactField = Vec<Vec<Vec<Rational>>>;

pub(super) const SLOTS: usize = 2 * MAX_VERTICAL + 1;
const HEIGHT: usize = 2 * MAX_VERTICAL;

/// Original words identifying the physical cell, compared bitwise.
#[derive(Clone, Copy, Debug)]
pub(super) struct CellIdentity {
    pub(super) parameters: [u64; 6],
    pub(super) order: [usize; 2],
    pub(super) start: u64,
    pub(super) duration: u64,
    pub(super) end: u64,
    pub(super) start_load: Loads,
    pub(super) end_load: Loads,
}

/// The exact defect of one receipt in the continuum slab problem.
///
/// Owned and borrow-free: it records the receipt's identifying words and the
/// exact reference traces the tube needs at joins, so receipts of different
/// operators chain without sharing a lifetime.
#[derive(Clone, Debug)]
pub struct ResponseDefect {
    pub(super) identity: CellIdentity,
    pub(super) constants: Constants,
    pub(super) duration: Rational,
    pub(super) phases: Vec<[PhasePolynomials; 2]>,
    integrals: Vec<[[PhaseIntegrals; 2]; 2]>,
    /// The state channel's poloidal certificate `(alpha, beta)` per mode and
    /// phase, `[theta power][s power]`, for instant bounds.
    certificates: Vec<[[Poly2; 2]; 2]>,
    momentum: [Rational; 2],
    kinematic: [Rational; 2],
    /// `[channel][theta = 0, 1]`.
    pub(super) traces: [[ExactField; 2]; 2],
}

/// The exact instantaneous defect of one mode and phase, state channel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstantDefect {
    /// `||F(., theta)||^2`, (N/m^2)^2.
    pub vertical: Rational,
    /// `G_n(theta)`, Pa.
    pub normal: Rational,
    /// `G_s(theta)`, Pa.
    pub shear: Rational,
    /// `G_t(theta)`, Pa/m.
    pub transverse_shear: Rational,
    /// `d^2`, the smaller of `(h/mu)[(||F||^2 + 2 G_n^2)/2 + 2 c_Q G_s^2]`
    /// and the polynomial certificate, W/m^2.
    pub poloidal_dual: Rational,
}

impl ResponseDefect {
    /// The exact duration `D`, s.
    pub fn duration(&self) -> &Rational {
        &self.duration
    }

    /// `I = D sum int delta^2`: J/m^2 for the state channel, J/(m^2 s^2) for the rate.
    pub fn momentum(&self, channel: TubeChannel) -> &Rational {
        &self.momentum[channel.index()]
    }

    /// `K = D sum R int kappa^2`: J/(m^2 s) for the state channel.
    pub fn kinematic(&self, channel: TubeChannel) -> &Rational {
        &self.kinematic[channel.index()]
    }

    /// `(I_b, K_b)` of one block: `D int delta^2` of its part and, for the
    /// poloidal block, `D R int kappa^2`. Over all blocks they sum exactly
    /// to [`Self::momentum`] and [`Self::kinematic`].
    pub(super) fn block_charges(
        &self,
        exact: &mut Exact,
        channel: TubeChannel,
        block: TubeBlock,
    ) -> Result<(Rational, Rational), Capacity> {
        let integral = &self.integrals[block.mode][channel.index()][block.phase];
        Ok(match block.part {
            TubePart::Poloidal => {
                let restoring = &self.constants.modes[block.mode].restoring;
                let kinematic = exact.mul(restoring, &integral.kinematic)?;
                (
                    exact.mul(&self.duration, &integral.poloidal_dual)?,
                    exact.mul(&self.duration, &kinematic)?,
                )
            }
            TubePart::Transverse => (
                exact.mul(&self.duration, &integral.transverse_dual)?,
                zero(),
            ),
        })
    }

    pub fn integrals(
        &self,
        channel: TubeChannel,
        mode: usize,
        phase: usize,
    ) -> Option<&PhaseIntegrals> {
        self.integrals
            .get(mode)
            .and_then(|m| m[channel.index()].get(phase))
    }

    /// Original start and duration words of the cell.
    pub fn clock_words(&self) -> [u64; 2] {
        [self.identity.start, self.identity.duration]
    }

    /// The six original parameter words, ordered h, rho, mu, g, gamma, k0.
    pub fn parameter_words(&self) -> [u64; 6] {
        self.identity.parameters
    }

    /// The original recorded end-time word: the last stage time.
    pub fn end_word(&self) -> u64 {
        self.identity.end
    }

    /// The original affine loads at `theta = 0` and 1.
    pub fn loads(&self) -> [&Loads; 2] {
        [&self.identity.start_load, &self.identity.end_load]
    }

    /// Poloidal and transverse orders of the receipt's operator.
    pub fn order(&self) -> [usize; 2] {
        self.identity.order
    }

    /// The exact reference coefficients at `theta = 0` (`end = false`) or 1:
    /// slots `0..8` poloidal, `8..16` transverse, `16` height; the rate channel
    /// holds their physical-time derivatives.
    pub fn trace(
        &self,
        channel: TubeChannel,
        end: bool,
        mode: usize,
        phase: usize,
    ) -> Option<&[Rational]> {
        self.traces[channel.index()][usize::from(end)]
            .get(mode)?
            .get(phase)
            .map(Vec::as_slice)
    }

    /// The exact state defect at the normalised instant word `theta`.
    pub fn at(
        &self,
        theta: u64,
        mode: usize,
        phase: usize,
    ) -> Result<InstantDefect, DefectRefusal> {
        if mode >= MODES {
            return Err(DefectRefusal::Mode);
        }
        if phase >= 2 {
            return Err(DefectRefusal::Phase);
        }
        let theta = exact::unit(theta).ok_or(DefectRefusal::Theta)?;
        let mut exact = Exact::new(exact::CAPACITY_BITS);
        let polynomials = &self.phases[mode][phase];
        let constants = &self.constants;
        let profile = in_time(&mut exact, &polynomials.vertical, &theta)?;
        let vertical = exact::square_integral(&mut exact, &profile)?;
        let normal = exact::evaluate(&mut exact, &polynomials.normal, &theta)?;
        let shear = exact::evaluate(&mut exact, &polynomials.shear, &theta)?;
        let transverse_shear = exact::evaluate(&mut exact, &polynomials.transverse_shear, &theta)?;
        let normal_square = exact.mul(&normal, &normal)?;
        let shear_square = exact.mul(&shear, &shear)?;
        let lebesgue = poloidal_dual(
            &mut exact,
            constants,
            &constants.modes[mode],
            &vertical,
            &normal_square,
            &shear_square,
        )?;
        let [alpha, beta] = &self.certificates[mode][phase];
        let alpha = in_time(&mut exact, alpha, &theta)?;
        let beta = in_time(&mut exact, beta, &theta)?;
        let mode = &constants.modes[mode];
        let certificate =
            dual::poloidal_bound(&mut exact, &mode.relative, &vec![alpha], &vec![beta])?;
        let scale = exact.div(&constants.depth, &constants.viscosity)?;
        let certificate = exact.mul(&scale, &certificate)?;
        let poloidal_dual = lesser(lebesgue, certificate);
        Ok(InstantDefect {
            vertical,
            normal,
            shear,
            transverse_shear,
            poloidal_dual,
        })
    }
}

/// `p(theta, .)` as a polynomial in `r`.
pub(super) fn in_time(
    exact: &mut Exact,
    poly: &Poly2,
    theta: &Rational,
) -> Result<Poly1, Capacity> {
    let width = poly.first().map_or(0, Vec::len);
    let mut result = vec![zero(); width];
    let mut power = exact::integer(1);
    for row in poly {
        for (out, coefficient) in result.iter_mut().zip(row) {
            *out = exact.fma(out, coefficient, &power)?;
        }
        power = exact.mul(&power, theta)?;
    }
    Ok(result)
}

/// `(h/mu)[(f + 2 n)/2 + 2 c_Q s]` for squared parts `f`, `n`, `s`.
fn poloidal_dual(
    exact: &mut Exact,
    constants: &Constants,
    mode: &ModeConstants,
    vertical: &Rational,
    normal: &Rational,
    shear: &Rational,
) -> Result<Rational, Capacity> {
    let two = exact::integer(2);
    let inner = exact.fma(vertical, &two, normal)?;
    let inner = exact.div(&inner, &two)?;
    let factor = exact.mul(&mode.shear_factor, &two)?;
    let shear = exact.mul(&factor, shear)?;
    let inner = exact.add(&inner, &shear)?;
    let scale = exact.div(&constants.depth, &constants.viscosity)?;
    exact.mul(&scale, &inner)
}

fn lesser(a: Rational, b: Rational) -> Rational {
    if b < a { b } else { a }
}

/// Time basis per stored node, `[node][theta power]`.
fn lagrange(method: Method) -> Vec<Poly1> {
    match method {
        Method::BackwardEuler => vec![
            vec![exact::integer(1), exact::integer(-1)],
            vec![zero(), exact::integer(1)],
        ],
        Method::RadauIIA => vec![
            vec![exact::integer(1), exact::integer(-4), exact::integer(3)],
            vec![zero(), exact::ratio(9, 2), exact::ratio(-9, 2)],
            vec![zero(), exact::ratio(-1, 2), exact::ratio(3, 2)],
        ],
    }
}

pub(super) fn basis_coefficient(index: usize, power: usize, transverse: bool) -> Rational {
    let coefficient = if transverse {
        basis::transverse_coefficient(index, power)
    } else {
        basis::poloidal_coefficient(index, power)
    };
    coefficient.map_or_else(zero, |c| {
        exact::ratio(c.numerator, u64::from(c.denominator))
    })
}

const POLOIDAL_POWERS: usize = MAX_VERTICAL + 2;
const TRANSVERSE_POWERS: usize = MAX_VERTICAL + 1;

/// `d/dr` of each `theta` row.
fn radial(exact: &mut Exact, poly: &Poly2) -> Result<Poly2, Capacity> {
    let mut result = Vec::with_capacity(poly.len());
    for row in poly {
        let mut derived = exact::derivative(exact, row)?;
        derived.resize(row.len(), zero());
        result.push(derived);
    }
    Ok(result)
}

/// `d/dt = D^-1 d/dtheta`, keeping the row count.
fn temporal(exact: &mut Exact, poly: &Poly2, duration: &Rational) -> Result<Poly2, Capacity> {
    let width = poly.first().map_or(0, Vec::len);
    let mut result = vec![vec![zero(); width]; poly.len()];
    for (power, row) in poly.iter().enumerate().skip(1) {
        for (out, coefficient) in result[power - 1].iter_mut().zip(row) {
            let scaled = exact.mul(coefficient, &exact::integer(power as i64))?;
            *out = exact.div(&scaled, duration)?;
        }
    }
    Ok(result)
}

fn temporal1(exact: &mut Exact, poly: &Poly1, duration: &Rational) -> Result<Poly1, Capacity> {
    let mut result = vec![zero(); poly.len()];
    for (power, coefficient) in poly.iter().enumerate().skip(1) {
        let scaled = exact.mul(coefficient, &exact::integer(power as i64))?;
        result[power - 1] = exact.div(&scaled, duration)?;
    }
    Ok(result)
}

/// `sum_k p_(t,k)`: the trace at `r = 1`, a polynomial in `theta`.
fn top(exact: &mut Exact, poly: &Poly2) -> Result<Poly1, Capacity> {
    let mut result = Vec::with_capacity(poly.len());
    for row in poly {
        let mut sum = zero();
        for coefficient in row {
            sum = exact.add(&sum, coefficient)?;
        }
        result.push(sum);
    }
    Ok(result)
}

/// `sum_i a_i p_i` elementwise.
fn combine2(exact: &mut Exact, terms: &[(&Rational, &Poly2)]) -> Result<Poly2, Capacity> {
    let rows = terms[0].1.len();
    let width = terms[0].1[0].len();
    let mut result = vec![vec![zero(); width]; rows];
    for (scale, poly) in terms {
        if is_zero(scale) {
            continue;
        }
        for (out_row, row) in result.iter_mut().zip(poly.iter()) {
            for (out, coefficient) in out_row.iter_mut().zip(row) {
                *out = exact.fma(out, scale, coefficient)?;
            }
        }
    }
    Ok(result)
}

fn combine1(exact: &mut Exact, terms: &[(&Rational, &Poly1)]) -> Result<Poly1, Capacity> {
    let width = terms.iter().map(|(_, p)| p.len()).max().unwrap_or(0);
    let mut result = vec![zero(); width];
    for (scale, poly) in terms {
        if is_zero(scale) {
            continue;
        }
        for (out, coefficient) in result.iter_mut().zip(poly.iter()) {
            *out = exact.fma(out, scale, coefficient)?;
        }
    }
    Ok(result)
}

/// `int_0^1 int_0^1 p^2 dr dtheta`, through [`exact::square_integral2`].
fn square_integral2(exact: &mut Exact, poly: &Poly2) -> Result<Rational, Capacity> {
    exact::square_integral2(exact, poly)
}

/// The receipt's exact node coefficient, slot layout of [`ExactField`].
fn node_word(receipt: &Receipt<'_>, node: usize, mode: usize, phase: usize, slot: usize) -> u64 {
    let values = if node == 0 {
        &receipt.source[mode]
    } else {
        &receipt.stages[node - 1][mode]
    };
    if slot < MAX_VERTICAL {
        values.poloidal[slot][phase].to_bits()
    } else if slot < HEIGHT {
        values.transverse[slot - MAX_VERTICAL][phase].to_bits()
    } else {
        values.height[phase].to_bits()
    }
}

/// One mode and phase: coefficient time polynomials `[slot][theta power]`.
fn coefficient_polynomials(
    exact: &mut Exact,
    receipt: &Receipt<'_>,
    nodes: &[Poly1],
    mode: usize,
    phase: usize,
) -> Result<Vec<Poly1>, DefectRefusal> {
    let mut result = Vec::with_capacity(SLOTS);
    for slot in 0..SLOTS {
        let mut poly = vec![zero(); nodes[0].len()];
        for (node, weights) in nodes.iter().enumerate() {
            let value = exact::word(node_word(receipt, node, mode, phase, slot))
                .ok_or(DefectRefusal::Nonfinite)?;
            if is_zero(&value) {
                continue;
            }
            for (out, weight) in poly.iter_mut().zip(weights) {
                *out = exact.fma(out, &value, weight)?;
            }
        }
        result.push(poly);
    }
    Ok(result)
}

/// `sum_i c_i(theta) basis_i(r)` over the given slots.
fn field(
    exact: &mut Exact,
    coefficients: &[Poly1],
    offset: usize,
    count: usize,
    powers: usize,
    transverse: bool,
) -> Result<Poly2, Capacity> {
    let rows = coefficients[0].len();
    let mut result = vec![vec![zero(); powers]; rows];
    for index in 0..count {
        let poly = &coefficients[offset + index];
        if poly.iter().all(is_zero) {
            continue;
        }
        for power in 0..powers {
            let shape = basis_coefficient(index, power, transverse);
            if is_zero(&shape) {
                continue;
            }
            for (row, value) in result.iter_mut().zip(poly) {
                row[power] = exact.fma(&row[power], value, &shape)?;
            }
        }
    }
    Ok(result)
}

fn load_polynomial(start: f64, end: f64) -> Result<Poly1, DefectRefusal> {
    let start = exact::word(start.to_bits()).ok_or(DefectRefusal::Nonfinite)?;
    let end = exact::word(end.to_bits()).ok_or(DefectRefusal::Nonfinite)?;
    let slope = &end - &start;
    Ok(vec![start, slope])
}

#[allow(clippy::too_many_lines)] // One linear chain of the documented defect formulas.
fn phase_polynomials(
    exact: &mut Exact,
    receipt: &Receipt<'_>,
    constants: &Constants,
    duration: &Rational,
    nodes: &[Poly1],
    mode: usize,
    phase: usize,
) -> Result<(PhasePolynomials, Vec<Poly1>), DefectRefusal> {
    let constant = &constants.modes[mode];
    let (h, rho, mu) = (&constants.depth, &constants.density, &constants.viscosity);
    let order = receipt.operator.order;
    let coefficients = coefficient_polynomials(exact, receipt, nodes, mode, phase)?;
    let w = field(
        exact,
        &coefficients,
        0,
        order.poloidal,
        POLOIDAL_POWERS,
        false,
    )?;
    let b = field(
        exact,
        &coefficients,
        MAX_VERTICAL,
        order.transverse,
        TRANSVERSE_POWERS,
        true,
    )?;
    let eta = coefficients[HEIGHT].clone();
    let w1 = radial(exact, &w)?;
    let w2 = radial(exact, &w1)?;
    let w3 = radial(exact, &w2)?;
    let w4 = radial(exact, &w3)?;
    let wt = temporal(exact, &w, duration)?;
    let wt1 = radial(exact, &wt)?;
    let wt2 = radial(exact, &wt1)?;
    let big_q = &constant.relative;
    let mass = exact.mul(rho, h)?;
    let viscous = exact.div(mu, h)?;
    // F = rho h (W_t - W_t''/Q) + (mu/h)(W''''/Q - 2 W'' + Q W)
    let mass_over = exact.div(&mass, big_q)?;
    let viscous_over = exact.div(&viscous, big_q)?;
    let viscous_two = exact.mul(&viscous, &exact::integer(-2))?;
    let viscous_q = exact.mul(&viscous, big_q)?;
    let minus_mass_over = -mass_over.clone();
    let vertical = combine2(
        exact,
        &[
            (&mass, &wt),
            (&minus_mass_over, &wt2),
            (&viscous_over, &w4),
            (&viscous_two, &w2),
            (&viscous_q, &w),
        ],
    )?;
    // G_n = N - R eta - (rho h/Q) W_t'(1) - (mu/h)(3 W'(1) - W'''(1)/Q)
    let load = |load: &Loads| load[mode];
    let (start, end) = (load(&receipt.start_load), load(&receipt.end_load));
    let normal_load = load_polynomial(start.normal[phase], end.normal[phase])?;
    let top_wt1 = top(exact, &wt1)?;
    let top_w1 = top(exact, &w1)?;
    let top_w3 = top(exact, &w3)?;
    let one = exact::integer(1);
    let minus_restoring = -constant.restoring.clone();
    let minus_three_viscous = exact.mul(&viscous, &exact::integer(-3))?;
    let normal = combine1(
        exact,
        &[
            (&one, &normal_load),
            (&minus_restoring, &eta),
            (&minus_mass_over, &top_wt1),
            (&minus_three_viscous, &top_w1),
            (&viscous_over, &top_w3),
        ],
    )?;
    // G_s = S - (mu/(h Q))(W''(1) + Q W(1)), S = s_p (k . tau_(1-p))/(q^2 h)
    let other = 1 - phase;
    let wave = &constant.wave;
    let longitudinal =
        [0, 1].map(|axis| load_polynomial(start.shear[axis][other], end.shear[axis][other]));
    let [lx, ly] = longitudinal;
    let (lx, ly) = (lx?, ly?);
    let sign = exact::integer(if phase == 0 { -1 } else { 1 });
    let reach = exact.mul(&constant.square, h)?;
    let scale = exact.div(&sign, &reach)?;
    let sx = exact.mul(&scale, &wave[0])?;
    let sy = exact.mul(&scale, &wave[1])?;
    let top_w2 = top(exact, &w2)?;
    let top_w = top(exact, &w)?;
    let minus_viscous_over = -viscous_over.clone();
    let minus_viscous = -viscous.clone();
    let shear = combine1(
        exact,
        &[
            (&sx, &lx),
            (&sy, &ly),
            (&minus_viscous_over, &top_w2),
            (&minus_viscous, &top_w),
        ],
    )?;
    // F_t = q^2 (rho h B_t + (mu/h)(Q B - B''))
    let bt = temporal(exact, &b, duration)?;
    let b1 = radial(exact, &b)?;
    let b2 = radial(exact, &b1)?;
    let mass_t = exact.mul(&mass, &constant.square)?;
    let viscous_t = exact.mul(&viscous, &constant.square)?;
    let viscous_tq = exact.mul(&viscous_t, big_q)?;
    let minus_viscous_t = -viscous_t.clone();
    let transverse = combine2(
        exact,
        &[(&mass_t, &bt), (&viscous_tq, &b), (&minus_viscous_t, &b2)],
    )?;
    // G_t = k_perp . tau_p - (mu/h) q^2 B'(1), k_perp = (-k_y, k_x)
    let tx = load_polynomial(start.shear[0][phase], end.shear[0][phase])?;
    let ty = load_polynomial(start.shear[1][phase], end.shear[1][phase])?;
    let top_b1 = top(exact, &b1)?;
    let minus_ky = -wave[1].clone();
    let transverse_shear = combine1(
        exact,
        &[
            (&minus_ky, &tx),
            (&wave[0], &ty),
            (&minus_viscous_t, &top_b1),
        ],
    )?;
    // kappa = W(1) - eta_t
    let eta_t = temporal1(exact, &eta, duration)?;
    let minus_one = exact::integer(-1);
    let kinematic = combine1(exact, &[(&one, &top_w), (&minus_one, &eta_t)])?;
    Ok((
        PhasePolynomials {
            vertical,
            transverse,
            normal,
            shear,
            transverse_shear,
            kinematic,
        },
        coefficients,
    ))
}

fn integrals(
    exact: &mut Exact,
    constants: &Constants,
    mode: usize,
    polynomials: &PhasePolynomials,
) -> Result<(PhaseIntegrals, [Poly2; 2]), Capacity> {
    let constant = &constants.modes[mode];
    let vertical = square_integral2(exact, &polynomials.vertical)?;
    let normal = exact::square_integral(exact, &polynomials.normal)?;
    let shear = exact::square_integral(exact, &polynomials.shear)?;
    let transverse = square_integral2(exact, &polynomials.transverse)?;
    let transverse_shear = exact::square_integral(exact, &polynomials.transverse_shear)?;
    let kinematic = exact::square_integral(exact, &polynomials.kinematic)?;
    let poloidal = poloidal_dual(exact, constants, constant, &vertical, &normal, &shear)?;
    // (h/(mu q^2))(||F_t||^2 + 2 G_t^2)
    let inner = exact.fma(&transverse, &exact::integer(2), &transverse_shear)?;
    let resistance = exact.mul(&constants.viscosity, &constant.square)?;
    let scale = exact.div(&constants.depth, &resistance)?;
    let transverse_lebesgue = exact.mul(&scale, &inner)?;
    let lebesgue = exact.add(&poloidal, &transverse_lebesgue)?;
    let (alpha, beta) = dual::poloidal_pair(
        exact,
        &constant.dual,
        &constant.relative,
        &polynomials.vertical,
        &polynomials.normal,
        &polynomials.shear,
    )?;
    let poloidal_bound = dual::poloidal_bound(exact, &constant.relative, &alpha, &beta)?;
    let depth_scale = exact.div(&constants.depth, &constants.viscosity)?;
    let poloidal_bound = exact.mul(&depth_scale, &poloidal_bound)?;
    let transverse_bound = dual::transverse(
        exact,
        &constant.dual,
        &constant.relative,
        &polynomials.transverse,
        &polynomials.transverse_shear,
    )?;
    let transverse_bound = exact.mul(&scale, &transverse_bound)?;
    let poloidal_dual = lesser(poloidal, poloidal_bound);
    let transverse_dual = lesser(transverse_lebesgue, transverse_bound);
    let dual = exact.add(&poloidal_dual, &transverse_dual)?;
    Ok((
        PhaseIntegrals {
            vertical,
            normal,
            shear,
            transverse,
            transverse_shear,
            kinematic,
            lebesgue,
            poloidal_dual,
            transverse_dual,
            dual,
        },
        [alpha, beta],
    ))
}

fn differentiate(
    exact: &mut Exact,
    polynomials: &PhasePolynomials,
    duration: &Rational,
) -> Result<PhasePolynomials, Capacity> {
    Ok(PhasePolynomials {
        vertical: temporal(exact, &polynomials.vertical, duration)?,
        transverse: temporal(exact, &polynomials.transverse, duration)?,
        normal: temporal1(exact, &polynomials.normal, duration)?,
        shear: temporal1(exact, &polynomials.shear, duration)?,
        transverse_shear: temporal1(exact, &polynomials.transverse_shear, duration)?,
        kinematic: temporal1(exact, &polynomials.kinematic, duration)?,
    })
}

pub(super) fn assess(
    receipt: &Receipt<'_>,
    capacity: u64,
) -> Result<(ResponseDefect, u64), DefectRefusal> {
    let mut exact = Exact::new(capacity);
    let constants = Constants::new(&mut exact, receipt.operator.parameters.bits())?;
    let duration = exact::word(receipt.duration.to_bits()).ok_or(DefectRefusal::Nonfinite)?;
    let duration = exact.admitted(duration)?;
    let nodes = lagrange(receipt.method);
    let mut phases = Vec::with_capacity(MODES);
    let mut all_integrals = Vec::with_capacity(MODES);
    let mut certificates = Vec::with_capacity(MODES);
    let mut momentum = [zero(), zero()];
    let mut kinematic = [zero(), zero()];
    let blank = || vec![vec![vec![zero(); SLOTS]; 2]; MODES];
    let mut traces = [[blank(), blank()], [blank(), blank()]];
    let ends = [zero(), exact::integer(1)];
    let [[state_start, state_end], [rate_start, rate_end]] = &mut traces;
    for (mode, ((state_start, state_end), (rate_start, rate_end))) in state_start
        .iter_mut()
        .zip(state_end)
        .zip(rate_start.iter_mut().zip(rate_end))
        .enumerate()
    {
        let mut mode_polynomials = Vec::with_capacity(2);
        let mut mode_integrals: [Vec<PhaseIntegrals>; 2] = [Vec::new(), Vec::new()];
        let mut mode_certificates = Vec::with_capacity(2);
        for (phase, ((state_start, state_end), (rate_start, rate_end))) in state_start
            .iter_mut()
            .zip(state_end)
            .zip(rate_start.iter_mut().zip(rate_end))
            .enumerate()
        {
            let state_traces = [state_start, state_end];
            let rate_traces = [rate_start, rate_end];
            let (polynomials, coefficients) = phase_polynomials(
                &mut exact, receipt, &constants, &duration, &nodes, mode, phase,
            )?;
            let rate = differentiate(&mut exact, &polynomials, &duration)?;
            for (channel, part) in [&polynomials, &rate].into_iter().enumerate() {
                let (integral, pair) = integrals(&mut exact, &constants, mode, part)?;
                if channel == 0 {
                    mode_certificates.push(pair);
                }
                momentum[channel] = exact.add(&momentum[channel], &integral.dual)?;
                kinematic[channel] = exact.fma(
                    &kinematic[channel],
                    &constants.modes[mode].restoring,
                    &integral.kinematic,
                )?;
                mode_integrals[channel].push(integral);
            }
            for (slot, poly) in coefficients.iter().enumerate() {
                let rate = temporal1(&mut exact, poly, &duration)?;
                for (side, theta) in ends.iter().enumerate() {
                    state_traces[side][slot] = exact::evaluate(&mut exact, poly, theta)?;
                    rate_traces[side][slot] = exact::evaluate(&mut exact, &rate, theta)?;
                }
            }
            mode_polynomials.push(polynomials);
        }
        let [state, rate] = mode_integrals;
        let pair = |v: Vec<PhaseIntegrals>| -> [PhaseIntegrals; 2] {
            match v.try_into() {
                Ok(pair) => pair,
                Err(_) => unreachable!("two phases per mode"),
            }
        };
        all_integrals.push([pair(state), pair(rate)]);
        certificates.push(match mode_certificates.try_into() {
            Ok(pair) => pair,
            Err(_) => unreachable!("two phases per mode"),
        });
        phases.push(match mode_polynomials.try_into() {
            Ok(pair) => pair,
            Err(_) => unreachable!("two phases per mode"),
        });
    }
    for channel in 0..2 {
        momentum[channel] = exact.mul(&momentum[channel], &duration)?;
        kinematic[channel] = exact.mul(&kinematic[channel], &duration)?;
    }
    let ops = exact.ops;
    Ok((
        ResponseDefect {
            identity: CellIdentity {
                parameters: receipt.operator.parameters.bits(),
                order: [
                    receipt.operator.order.poloidal,
                    receipt.operator.order.transverse,
                ],
                start: receipt.start.to_bits(),
                duration: receipt.duration.to_bits(),
                end: receipt.stage_times[receipt.method.stages() - 1].to_bits(),
                start_load: receipt.start_load,
                end_load: receipt.end_load,
            },
            constants,
            duration,
            phases,
            integrals: all_integrals,
            certificates,
            momentum,
            kinematic,
            traces,
        },
        ops,
    ))
}

impl Receipt<'_> {
    /// Computes this cell's exact continuum defect, state and rate channels.
    ///
    /// Precharges [`DEFECT_WORK_BOUND`]; an insufficient budget is left
    /// unchanged, and cancellation is observed after the debit. The receipt
    /// is only read.
    pub fn continuum_defect(&self, budget: &mut Budget) -> Result<ResponseDefect, DefectRefusal> {
        match budget.charge_core(DEFECT_WORK_BOUND) {
            Ok(()) => (),
            Err(BudgetCoreFailure::Work) => return Err(DefectRefusal::Budget),
            Err(BudgetCoreFailure::Cancelled) => return Err(DefectRefusal::Cancelled),
        }
        assess(self, exact::CAPACITY_BITS).map(|(defect, _)| defect)
    }
}
