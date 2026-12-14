//! The fixed physical reconstruction; no producer-supplied residual is read.

use super::field::{Kernel, RationalField as R};
use super::polynomial::{Polynomial, natural128, signed128};
use super::{Check, CoefficientScale, Identity, Signed, TestInput, WorkLimit, arithmetic};

pub(super) struct Built {
    pub(super) candidate: [R; 3],
    pub(super) initial: [R; 3],
    pub(super) test: [R; 3],
    pub(super) strain: [[R; 3]; 3],
    pub(super) acceleration: [R; 3],
    pub(super) force: [R; 3],
    pub(super) load_density: [R; 3],
    pub(super) pressure: R,
    pub(super) residual: [R; 3],
    pub(super) reference_force: [R; 3],
    pub(super) reference_top: [R; 3],
    pub(super) flux: [R; 3],
    pub(super) energy: R,
    pub(super) action: R,
    pub(super) minorant: R,
    pub(super) kernel: Kernel,
}

fn monomial(powers: [u8; 6], negative: bool, scale: CoefficientScale) -> Check<R> {
    Ok(R::polynomial(Polynomial::monomial(
        powers,
        Signed::from_parts(negative, arithmetic::natural(1)),
        scale,
    )?))
}

fn gradient(k: &mut Kernel, v: &[R; 3], factors: &[R; 3]) -> Check<[[R; 3]; 3]> {
    Ok([
        [
            k.physical_partial(&v[0], 0, factors)?,
            k.physical_partial(&v[0], 1, factors)?,
            k.physical_partial(&v[0], 2, factors)?,
        ],
        [
            k.physical_partial(&v[1], 0, factors)?,
            k.physical_partial(&v[1], 1, factors)?,
            k.physical_partial(&v[1], 2, factors)?,
        ],
        [
            k.physical_partial(&v[2], 0, factors)?,
            k.physical_partial(&v[2], 1, factors)?,
            k.physical_partial(&v[2], 2, factors)?,
        ],
    ])
}

fn strain(k: &mut Kernel, g: &[[R; 3]; 3]) -> Check<[[R; 3]; 3]> {
    let xy = k.add(&g[0][1], &g[1][0])?.half()?;
    let xz = k.add(&g[0][2], &g[2][0])?.half()?;
    let yz = k.add(&g[1][2], &g[2][1])?.half()?;
    Ok([
        [g[0][0].clone(), xy.clone(), xz.clone()],
        [xy, g[1][1].clone(), yz.clone()],
        [xz, yz, g[2][2].clone()],
    ])
}

fn trace(k: &mut Kernel, g: &[[R; 3]; 3]) -> Check<R> {
    let horizontal = k.add(&g[0][0], &g[1][1])?;
    k.add(&horizontal, &g[2][2])
}

fn traction(k: &mut Kernel, e: &[[R; 3]; 3], pressure: &R, normal: &[R; 3]) -> Check<[R; 3]> {
    let xx = k.subtract(&e[0][0].scale_word(2)?, pressure)?;
    let yy = k.subtract(&e[1][1].scale_word(2)?, pressure)?;
    let zz = k.subtract(&e[2][2].scale_word(2)?, pressure)?;
    let row0 = [xx, e[0][1].scale_word(2)?, e[0][2].scale_word(2)?];
    let row1 = [e[1][0].scale_word(2)?, yy, e[1][2].scale_word(2)?];
    let row2 = [e[2][0].scale_word(2)?, e[2][1].scale_word(2)?, zz];
    Ok([
        k.dot(&row0, normal)?.at_depth(true)?,
        k.dot(&row1, normal)?.at_depth(true)?,
        k.dot(&row2, normal)?.at_depth(true)?,
    ])
}

fn acceleration(k: &mut Kernel, u: &R, rqx: &R, rqy: &R, vertical: &R, a_over_j: &R) -> Check<R> {
    let ut = k.partial(u, 3)?;
    let ux = k.partial(u, 0)?;
    let uy = k.partial(u, 1)?;
    let ur = k.partial(u, 2)?;
    let xx = k.multiply(rqx, &ux)?;
    let yy = k.multiply(rqy, &uy)?;
    let zz = k.multiply(vertical, &ur)?;
    let horizontal = k.add(&xx, &yy)?;
    let transport = k.add(&horizontal, &zz)?;
    let transport = k.multiply(a_over_j, &transport)?;
    k.add(&ut, &transport)
}

fn force(k: &mut Kernel, u: &R, acceleration: &R, factors: &[R; 3]) -> Check<R> {
    let laplacian = k.laplacian(u, factors)?;
    k.subtract(&laplacian, acceleration)
}

fn residual(
    k: &mut Kernel,
    force: &R,
    v: &R,
    pressure: &R,
    axis: usize,
    factors: &[R; 3],
) -> Check<R> {
    let laplacian = k.laplacian(v, factors)?;
    let pressure_gradient = k.physical_partial(pressure, axis, factors)?;
    let bulk = k.add(force, &laplacian)?;
    k.subtract(&bulk, &pressure_gradient)
}

fn check_flux(k: &mut Kernel, h: &R, f: &R, g: &R, component: u8) -> Check<()> {
    let derivative = k.partial(h, 2)?;
    k.require_equal(
        &derivative,
        &f.negate(),
        Identity::FluxDerivative(component),
    )?;
    k.require_equal(
        &h.at_depth(true)?,
        &g.negate(),
        Identity::FluxTop(component),
    )
}

struct Geometry {
    a: R,
    q: R,
    qx: R,
    qy: R,
    r: R,
    r2: R,
    eta: R,
    jac: R,
    inv_j: R,
    eta_x: R,
    eta_y: R,
    normal: [R; 3],
    r_eta_x: R,
    r_eta_y: R,
    factors: [R; 3],
    g: R,
    rqx: R,
    rqy: R,
    ar: R,
    at: R,
    initial: [R; 3],
}

fn geometry(input: &TestInput, limit: WorkLimit) -> Check<(Geometry, Kernel)> {
    let s = CoefficientScale::ONE;
    let a = CoefficientScale {
        powers: [0, 1, 0, 0],
    };
    let eta = monomial([1, 1, 0, 0, 0, 1], false, a)?;
    let denominator = natural128(input.denominator);
    let jacobian = Polynomial::word(1).add(&eta.numerator, &denominator)?;
    let mut k = Kernel::new(denominator, jacobian.clone(), limit);
    let eta_x = k.partial(&eta, 0)?;
    let eta_y = k.partial(&eta, 1)?;
    let normal = [eta_x.negate(), eta_y.negate(), R::one()];
    let r_eta_x = monomial([0, 1, 1, 0, 1, 1], true, a)?;
    let r_eta_y = monomial([1, 0, 0, 1, 1, 1], true, a)?;
    let inv_j = k.inverse_jacobian();
    let factors = [
        k.multiply(&r_eta_x, &inv_j)?,
        k.multiply(&r_eta_y, &inv_j)?,
        inv_j.clone(),
    ];
    let qx = monomial([0, 1, 1, 0, 0, 0], true, s)?;
    let qy = monomial([1, 0, 0, 1, 0, 0], true, s)?;
    let qx2 = k.multiply(&qx, &qx)?;
    let qy2 = k.multiply(&qy, &qy)?;
    let g = k.add(&qx2, &qy2)?;
    let initial = [
        monomial([0, 1, 1, 0, 1, 0], true, a)?,
        monomial([1, 0, 0, 1, 1, 0], true, a)?,
        monomial([1, 1, 0, 0, 2, 0], false, a)?,
    ];
    Ok((
        Geometry {
            a: monomial([0; 6], false, a)?,
            q: monomial([1, 1, 0, 0, 0, 0], false, s)?,
            qx,
            qy,
            r: monomial([0, 0, 0, 0, 1, 0], false, s)?,
            r2: monomial([0, 0, 0, 0, 2, 0], false, s)?,
            eta,
            jac: R::polynomial(jacobian),
            inv_j,
            eta_x,
            eta_y,
            normal,
            r_eta_x,
            r_eta_y,
            factors,
            g,
            rqx: monomial([0, 1, 1, 0, 1, 0], true, s)?,
            rqy: monomial([1, 0, 0, 1, 1, 0], true, s)?,
            ar: monomial([0, 0, 0, 0, 1, 0], false, a)?,
            at: monomial([0, 0, 0, 0, 0, 1], false, a)?,
            initial,
        },
        k,
    ))
}

fn candidate(k: &mut Kernel, g: &Geometry) -> Check<[R; 3]> {
    let ar2 = k.multiply(&g.a, &g.r2)?;
    let a2tr2 = k.multiply(&g.at, &ar2)?;
    let correction = k.multiply(&a2tr2, &g.g)?;
    let correction = k.multiply(&correction, &g.inv_j)?;
    Ok([
        k.multiply(&g.initial[0], &g.inv_j)?,
        k.multiply(&g.initial[1], &g.inv_j)?,
        k.add(&g.initial[2], &correction)?,
    ])
}

fn test_polynomial(input: &TestInput) -> Check<R> {
    let b = Polynomial {
        terms: Vec::new(),
        scale: CoefficientScale {
            powers: [0, 1, 1, 0],
        },
    };
    let mut result = Ok(b);
    let mut index = 0;
    while index < 9 {
        result = match result {
            Ok(b) => test_coefficient(b, index, input.coefficients[index]),
            Err(error) => Err(error),
        };
        index += 1;
    }
    Ok(R::polynomial(result?))
}

fn test_coefficient(
    mut polynomial: Polynomial,
    index: usize,
    word: super::Signed128,
) -> Check<Polynomial> {
    polynomial.insert([0, 0, 0, 0, (index + 2) as u8, 0], signed128(word))?;
    Ok(polynomial)
}

fn test(k: &mut Kernel, g: &Geometry, b: &R, bp: &R) -> Check<[R; 3]> {
    let horizontal_x = k.multiply(bp, &g.qx)?.half()?;
    let horizontal_y = k.multiply(bp, &g.qy)?.half()?;
    let vertical = k.multiply(b, &g.q)?;
    let at_r = k.multiply(&g.at, &g.r)?;
    let at_r_bp = k.multiply(&at_r, bp)?;
    let correction = k.multiply(&at_r_bp, &g.g)?.half()?;
    let correction = k.multiply(&correction, &g.inv_j)?;
    Ok([
        k.multiply(&horizontal_x, &g.inv_j)?,
        k.multiply(&horizontal_y, &g.inv_j)?,
        k.add(&vertical, &correction)?,
    ])
}

fn admission(
    k: &mut Kernel,
    g: &Geometry,
    candidate: &[R; 3],
    test: &[R; 3],
    cg: &[[R; 3]; 3],
    tg: &[[R; 3]; 3],
) -> Check<()> {
    let candidate_div = trace(k, cg)?;
    let test_div = trace(k, tg)?;
    k.require_equal(&candidate_div, &R::zero(), Identity::CandidateDivergence)?;
    k.require_equal(&test_div, &R::zero(), Identity::TestDivergence)?;
    k.require_equal(
        &candidate[0].at_depth(false)?,
        &R::zero(),
        Identity::CandidateBottom(0),
    )?;
    k.require_equal(
        &candidate[1].at_depth(false)?,
        &R::zero(),
        Identity::CandidateBottom(1),
    )?;
    k.require_equal(
        &candidate[2].at_depth(false)?,
        &R::zero(),
        Identity::CandidateBottom(2),
    )?;
    k.require_equal(
        &test[0].at_depth(false)?,
        &R::zero(),
        Identity::TestBottom(0),
    )?;
    k.require_equal(
        &test[1].at_depth(false)?,
        &R::zero(),
        Identity::TestBottom(1),
    )?;
    k.require_equal(
        &test[2].at_depth(false)?,
        &R::zero(),
        Identity::TestBottom(2),
    )?;
    let top_flux = k.dot(candidate, &g.normal)?.at_depth(true)?;
    let eta_t = k.partial(&g.eta, 3)?;
    k.require_equal(&top_flux, &eta_t, Identity::Kinematics)?;
    k.require_equal(
        &candidate[0].at_time_zero()?,
        &g.initial[0],
        Identity::InitialState(0),
    )?;
    k.require_equal(
        &candidate[1].at_time_zero()?,
        &g.initial[1],
        Identity::InitialState(1),
    )?;
    k.require_equal(
        &candidate[2].at_time_zero()?,
        &g.initial[2],
        Identity::InitialState(2),
    )
}

fn acceleration_vector(k: &mut Kernel, g: &Geometry, candidate: &[R; 3]) -> Check<[R; 3]> {
    let r2_minus_r = k.subtract(&g.r2, &g.r)?;
    let vertical = k.multiply(&r2_minus_r, &g.q)?;
    let a_over_j = k.multiply(&g.a, &g.inv_j)?;
    Ok([
        acceleration(k, &candidate[0], &g.rqx, &g.rqy, &vertical, &a_over_j)?,
        acceleration(k, &candidate[1], &g.rqx, &g.rqy, &vertical, &a_over_j)?,
        acceleration(k, &candidate[2], &g.rqx, &g.rqy, &vertical, &a_over_j)?,
    ])
}

fn force_vector(
    k: &mut Kernel,
    g: &Geometry,
    candidate: &[R; 3],
    acceleration: &[R; 3],
) -> Check<[R; 3]> {
    Ok([
        force(k, &candidate[0], &acceleration[0], &g.factors)?,
        force(k, &candidate[1], &acceleration[1], &g.factors)?,
        force(k, &candidate[2], &acceleration[2], &g.factors)?,
    ])
}

fn pressure(k: &mut Kernel, g: &Geometry, bp: &R) -> Check<R> {
    let bpp = k.partial(bp, 2)?;
    let bppp = k.partial(&bpp, 2)?;
    let profile = k.subtract(&bppp.half()?, bp)?;
    let profile = k.subtract(&profile, &g.ar.scale_word(2)?)?;
    k.multiply(&profile, &g.q)
}

fn residual_vector(
    k: &mut Kernel,
    g: &Geometry,
    force: &[R; 3],
    test: &[R; 3],
    pressure: &R,
) -> Check<[R; 3]> {
    Ok([
        residual(k, &force[0], &test[0], pressure, 0, &g.factors)?,
        residual(k, &force[1], &test[1], pressure, 1, &g.factors)?,
        residual(k, &force[2], &test[2], pressure, 2, &g.factors)?,
    ])
}

fn reference_force(k: &mut Kernel, g: &Geometry, residual: &[R; 3]) -> Check<[R; 3]> {
    let correction_x = k.multiply(&g.r_eta_x, &residual[2])?;
    let correction_y = k.multiply(&g.r_eta_y, &residual[2])?;
    Ok([
        k.add(&residual[0], &correction_x)?,
        k.add(&residual[1], &correction_y)?,
        k.multiply(&g.jac, &residual[2])?,
    ])
}

fn reference_top(k: &mut Kernel, g: &Geometry, e: &[[R; 3]; 3], pressure: &R) -> Check<[R; 3]> {
    let physical_top = traction(k, e, pressure, &g.normal)?;
    let correction_x = k.multiply(&g.eta_x, &physical_top[2])?;
    let correction_y = k.multiply(&g.eta_y, &physical_top[2])?;
    let x = k.add(&physical_top[0], &correction_x)?;
    let y = k.add(&physical_top[1], &correction_y)?;
    Ok([
        k.multiply(&g.inv_j, &x)?,
        k.multiply(&g.inv_j, &y)?,
        physical_top[2].clone(),
    ])
}

fn flux(k: &mut Kernel, force: &[R; 3], top: &[R; 3]) -> Check<[R; 3]> {
    let flux = [
        k.subtract(&force[0].primitive_to_top()?, &top[0])?,
        k.subtract(&force[1].primitive_to_top()?, &top[1])?,
        k.subtract(&force[2].primitive_to_top()?, &top[2])?,
    ];
    check_flux(k, &flux[0], &force[0], &top[0], 0)?;
    check_flux(k, &flux[1], &force[1], &top[1], 1)?;
    check_flux(k, &flux[2], &force[2], &top[2], 2)?;
    Ok(flux)
}

fn energy(k: &mut Kernel, g: &Geometry, e: &[[R; 3]; 3]) -> Check<R> {
    // All nine ordered entries remain, including both off-diagonal copies.
    let row0 = k.dot(&e[0], &e[0])?;
    let row1 = k.dot(&e[1], &e[1])?;
    let row2 = k.dot(&e[2], &e[2])?;
    let horizontal = k.add(&row0, &row1)?;
    let square = k.add(&horizontal, &row2)?;
    k.multiply(&g.jac, &square)?.scale_word(2)
}

fn action(k: &mut Kernel, g: &Geometry, force: &[R; 3], test: &[R; 3]) -> Check<R> {
    let pairing = k.dot(force, test)?;
    k.multiply(&g.jac, &pairing)
}

pub(super) fn build(input: &TestInput, limit: WorkLimit) -> Check<Built> {
    let (g, mut k) = geometry(input, limit)?;
    let candidate = candidate(&mut k, &g)?;
    let b = test_polynomial(input)?;
    let bp = k.partial(&b, 2)?;
    let test = test(&mut k, &g, &b, &bp)?;
    let cg = gradient(&mut k, &candidate, &g.factors)?;
    let tg = gradient(&mut k, &test, &g.factors)?;
    admission(&mut k, &g, &candidate, &test, &cg, &tg)?;
    let e_u = strain(&mut k, &cg)?;
    let e = strain(&mut k, &tg)?;
    // This fixed Cartesian density satisfies tau_g*dS=2*epsilon(U_c)*N*dX.
    let load_density = traction(&mut k, &e_u, &R::zero(), &g.normal)?;
    let acceleration = acceleration_vector(&mut k, &g, &candidate)?;
    let force = force_vector(&mut k, &g, &candidate, &acceleration)?;
    let pressure = pressure(&mut k, &g, &bp)?;
    let residual = residual_vector(&mut k, &g, &force, &test, &pressure)?;
    let reference_force = reference_force(&mut k, &g, &residual)?;
    let reference_top = reference_top(&mut k, &g, &e, &pressure)?;
    let flux = flux(&mut k, &reference_force, &reference_top)?;
    let energy = energy(&mut k, &g, &e)?;
    let action = action(&mut k, &g, &force, &test)?;
    let minorant = k.subtract(&action.scale_word(2)?, &energy)?;
    Ok(Built {
        candidate,
        initial: g.initial,
        test,
        strain: e,
        acceleration,
        force,
        load_density,
        pressure,
        residual,
        reference_force,
        reference_top,
        flux,
        energy,
        action,
        minorant,
        kernel: k,
    })
}
