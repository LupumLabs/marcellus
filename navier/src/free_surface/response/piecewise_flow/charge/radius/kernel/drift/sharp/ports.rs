//! Constant and port rows. The port rows are the rows `jet`, `lift` and
//! `surface` of Lean `SuppliedRows` (`DriftRows`) in physical form, on the
//! power-sum majorants of the report's trace audit (Q1 section 2.5,
//! half-space step) at the cell end `t1`. Every root enters as an untrusted
//! word checked by a power inequality.
//!
//! With `psi >= pi^(-1/2)`, `g0 >= (pi/2)^(1/4)`, `f0`, `aa`, `a2`,
//! `s3 >= sqrt 3`, `s15 >= sqrt 15`, `eta >= sqrt h` (constants) and
//! `sigma >= delta(t1)^(1/2)` (cell), so that `delta(t)^(j/2) <= sigma^j` for
//! `t <= t1`:
//!
//! ```text
//! aJ = g0 (s15 + 6 s3 psi)           >= g3 + 6 g2 / sqrt(pi)
//! aA = g0 (6 s3 psi + 18 + 12 psi)   >= 6 g2 / sqrt(pi) + 18 g1 + 12 g0 / sqrt(pi)
//! Jp = S (aJ sigma^7 / h^3 + q^2 f0 sigma^5)
//! Cp = nu S (q^2 g0 sigma + (aA sigma^3 + q^2 aJ sigma^7) / h^3)
//!    + q^2 eta nu S (q^2 sigma^4 + 24 psi sigma^6 / h^3)
//!    + alpha aa S^2 sigma^9 / h^3 + alpha q^2 eta a2 S^2 sigma^6
//! s^2 = 4 S^2 psi^2 nu t1
//! jet      alpha^4 Jp^4 <= k_J^4 q^2
//! lift     alpha^2 rho Cp^2 <= 4 k_C^2 q^2 R
//! surface  mu^2 alpha^4 q^2 (s^2)^2 <= 64 e2^2 R^2 k_s^2
//! ```
//!
//! The majorants `Jp` and `Cp` are also the ones the step layer's carry,
//! cross and lift rows read (layer.rs, Lean `jetMajorant`, `liftMajorant`).
//!
//! Premises of the caller, for `t <= t1`: `Jp >= ||j - q^2 F_f||_2`,
//! `Cp >= (q / alpha) ||K_C||_2` (physical norms on `[0, h]`) and
//! `s >= |U_s(t)| = 2 S sqrt(nu t / pi)`. At the model point of mode `n`
//! (depth `k0 h`, density `rho / k0`, viscosity `k0 mu`, `R` unchanged,
//! `windWave = 1`, `waveSquare = |n|^2`) each row is equivalent to its Lean
//! row at trace word `Tw = |n|` (`trace` with equality), `J = Jp / sqrt(h)`,
//! `C = Cp / sqrt(h)` (native norms) and `s_m = k0 s`:
//!
//! ```text
//! jet      1 * (k0 h) * |n| * J^2 <= k_J^2 |n|^2            times k0 / |n|, squared
//! lift     1 * (rho / k0) * (k0 h) * C^2 <= 4 k_C^2 |n|^2 R   times k0^2
//! surface  (k0 mu)^2 * 1 * |n|^2 * (k0 s)^4 <= 64 e2^2 R^2 k_s^2
//! ```
use super::setting::{Instant, Setting, copied, positive, power, reciprocal};
use super::{SHARP_MODES, Sharp, SharpConstant, SharpConstantsV1, SharpRateWordsV1, SharpRefusal};
use super::{SharpWord, setting::named};
use crate::free_surface::response::WAVES;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{
    Medium, scaled, unit,
};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Ratio, add, at_least, product, square,
};

/// Checked constant words and the majorant constants built from them.
pub(super) struct Constants {
    pub(super) psi: Ratio,
    g0: Ratio,
    f0: Ratio,
    aa: Ratio,
    a2: Ratio,
    root_depth: Ratio,
    /// `aJ`.
    jet: Ratio,
    /// `aA`.
    lift: Ratio,
}

/// One along-wind mode: `q^2` and `R`.
pub(super) struct Mode {
    pub(super) wave_square: Ratio,
    restoring: Ratio,
}

/// `word^n * factor >= target`, else `refusal`.
fn root_check(
    ctx: &mut Context,
    word: &Ratio,
    n: u32,
    factor: &Ratio,
    target: &Ratio,
    refusal: SharpRefusal,
) -> Sharp<()> {
    let raised = power(ctx, word, n)?;
    let supply = product(ctx, &raised, factor)?;
    let sufficient = at_least(ctx, &supply, target)?;
    if !sufficient {
        return Err(refusal);
    }
    Ok(())
}

fn integer(ctx: &mut Context, value: u64) -> Sharp<Ratio> {
    let one = unit(ctx)?;
    let out = scaled(ctx, &one, value)?;
    Ok(out)
}

/// The constant rows, in field order of `SharpConstantsV1`.
pub(super) fn constants(
    ctx: &mut Context,
    words: &SharpConstantsV1,
    pi_lower: &Ratio,
    pi_upper: &Ratio,
    depth: &Ratio,
) -> Sharp<Constants> {
    let refused = SharpRefusal::Constant;
    let psi = positive(
        ctx,
        words.inverse_root_pi,
        refused(SharpConstant::InverseRootPi),
    )?;
    let g0 = positive(ctx, words.g0, refused(SharpConstant::G0))?;
    let f0 = positive(ctx, words.f0, refused(SharpConstant::F0))?;
    let aa = positive(ctx, words.aa, refused(SharpConstant::Aa))?;
    let a2 = positive(ctx, words.a2, refused(SharpConstant::A2))?;
    let root_three = positive(ctx, words.root_three, refused(SharpConstant::RootThree))?;
    let root_fifteen = positive(ctx, words.root_fifteen, refused(SharpConstant::RootFifteen))?;
    let root_depth = positive(ctx, words.root_depth, refused(SharpConstant::RootDepth))?;
    let one = unit(ctx)?;
    root_check(
        ctx,
        &psi,
        2,
        pi_lower,
        &one,
        refused(SharpConstant::InverseRootPi),
    )?;
    let two = integer(ctx, 2)?;
    root_check(ctx, &g0, 4, &two, pi_upper, refused(SharpConstant::G0))?;
    let three = integer(ctx, 3)?;
    let current = scaled(ctx, &psi, 4)?;
    root_check(ctx, &f0, 2, &three, &current, refused(SharpConstant::F0))?;
    let cube = power(ctx, &psi, 3)?;
    let advection = scaled(ctx, &cube, 54)?;
    root_check(ctx, &aa, 2, &one, &advection, refused(SharpConstant::Aa))?;
    // (3 a2 + 8 psi)^2 >= 128 psi^2, so a2 >= 8 (sqrt 2 - 1) psi / 3.
    let tripled = scaled(ctx, &a2, 3)?;
    let eight_psi = scaled(ctx, &psi, 8)?;
    let shifted = add(ctx, &tripled, &eight_psi)?;
    let psi_square = square(ctx, &psi)?;
    let floor = scaled(ctx, &psi_square, 128)?;
    root_check(ctx, &shifted, 2, &one, &floor, refused(SharpConstant::A2))?;
    root_check(
        ctx,
        &root_three,
        2,
        &one,
        &three,
        refused(SharpConstant::RootThree),
    )?;
    let fifteen = integer(ctx, 15)?;
    let target = SharpConstant::RootFifteen;
    root_check(ctx, &root_fifteen, 2, &one, &fifteen, refused(target))?;
    root_check(
        ctx,
        &root_depth,
        2,
        &one,
        depth,
        refused(SharpConstant::RootDepth),
    )?;
    // aJ = g0 (s15 + 6 s3 psi), aA = g0 (6 s3 psi + 18 + 12 psi).
    let mixed = product(ctx, &root_three, &psi)?;
    let six_mixed = scaled(ctx, &mixed, 6)?;
    let inner = add(ctx, &root_fifteen, &six_mixed)?;
    let jet = product(ctx, &g0, &inner)?;
    let eighteen = integer(ctx, 18)?;
    let twelve_psi = scaled(ctx, &psi, 12)?;
    let outer = add(ctx, &six_mixed, &eighteen)?;
    let outer = add(ctx, &outer, &twelve_psi)?;
    let lift = product(ctx, &g0, &outer)?;
    Ok(Constants {
        psi,
        g0,
        f0,
        aa,
        a2,
        root_depth,
        jet,
        lift,
    })
}

/// `q^2 = k0^2 |n|^2` and `R = rho g + gamma q^2` of the mode at position
/// `position` of `SHARP_MODES`.
pub(super) fn mode(ctx: &mut Context, medium: &Medium, position: usize) -> Sharp<Mode> {
    let wave = WAVES[SHARP_MODES[position]];
    let count = (wave[0] * wave[0] + wave[1] * wave[1]) as u64;
    let wave_square = scaled(ctx, &medium.base_square, count)?;
    let capillary = product(ctx, &medium.tension, &wave_square)?;
    let restoring = add(ctx, &medium.weight, &capillary)?;
    Ok(Mode {
        wave_square,
        restoring,
    })
}

/// Shared factors of one cell: `1 / h^3` and `sigma^1..=9`.
pub(super) struct Factors {
    cube: Ratio,
    sigma: [Ratio; 9],
}

/// The factors at the cell's root word `sigma`.
pub(super) fn factors(ctx: &mut Context, setting: &Setting, root: &Ratio) -> Sharp<Factors> {
    let depth_cube = power(ctx, &setting.depth, 3)?;
    let cube = reciprocal(&depth_cube);
    let first = copied(root);
    let second = power(ctx, root, 2)?;
    let third = power(ctx, root, 3)?;
    let fourth = power(ctx, root, 4)?;
    let fifth = product(ctx, &fourth, root)?;
    let sixth = product(ctx, &fifth, root)?;
    let seventh = product(ctx, &sixth, root)?;
    let eighth = product(ctx, &seventh, root)?;
    let ninth = product(ctx, &eighth, root)?;
    Ok(Factors {
        cube,
        sigma: [
            first, second, third, fourth, fifth, sixth, seventh, eighth, ninth,
        ],
    })
}

/// `Jp = S (aJ sigma^7 / h^3 + q^2 f0 sigma^5)`, Lean `jetMajorant`.
pub(super) fn jet_majorant(
    ctx: &mut Context,
    setting: &Setting,
    mode: &Mode,
    f: &Factors,
) -> Sharp<Ratio> {
    let c = &setting.constants;
    let deep = product(ctx, &c.jet, &f.sigma[6])?;
    let deep = product(ctx, &deep, &f.cube)?;
    let current = product(ctx, &mode.wave_square, &c.f0)?;
    let current = product(ctx, &current, &f.sigma[4])?;
    let inner = add(ctx, &deep, &current)?;
    Ok(product(ctx, &setting.shear, &inner)?)
}

/// Jet, Lean `jet`: `alpha^4 Jp^4 <= k_J^4 q^2`.
fn jet(
    ctx: &mut Context,
    setting: &Setting,
    mode: &Mode,
    f: &Factors,
    word: &Ratio,
) -> Sharp<bool> {
    let majorant = jet_majorant(ctx, setting, mode, f)?;
    let lead = product(ctx, &setting.alpha, &majorant)?;
    let lead_square = square(ctx, &lead)?;
    let demand = square(ctx, &lead_square)?;
    let word_square = square(ctx, word)?;
    let fourth = square(ctx, &word_square)?;
    let supply = product(ctx, &fourth, &mode.wave_square)?;
    let covered = at_least(ctx, &supply, &demand)?;
    Ok(covered)
}

/// `Cp = nu S (q^2 g0 sigma + (aA sigma^3 + q^2 aJ sigma^7) / h^3)
/// + q^2 eta nu S (q^2 sigma^4 + 24 psi sigma^6 / h^3)
/// + alpha S^2 (aa sigma^9 / h^3 + q^2 eta a2 sigma^6)`, Lean
/// `liftMajorant`.
pub(super) fn lift_majorant(
    ctx: &mut Context,
    setting: &Setting,
    mode: &Mode,
    f: &Factors,
) -> Sharp<Ratio> {
    let c = &setting.constants;
    let q2 = &mode.wave_square;
    let viscous = product(ctx, &setting.kinematic, &setting.shear)?;
    let shear_square = square(ctx, &setting.shear)?;
    let advective = product(ctx, &setting.alpha, &shear_square)?;
    // nu S (q^2 g0 sigma + (aA sigma^3 + q^2 aJ sigma^7) / h^3)
    let near = product(ctx, q2, &c.g0)?;
    let near = product(ctx, &near, &f.sigma[0])?;
    let shallow = product(ctx, &c.lift, &f.sigma[2])?;
    let deep = product(ctx, q2, &c.jet)?;
    let deep = product(ctx, &deep, &f.sigma[6])?;
    let far = add(ctx, &shallow, &deep)?;
    let far = product(ctx, &far, &f.cube)?;
    let first = add(ctx, &near, &far)?;
    let first = product(ctx, &viscous, &first)?;
    // q^2 eta nu S (q^2 sigma^4 + 24 psi sigma^6 / h^3)
    let current = product(ctx, q2, &f.sigma[3])?;
    let psi_lift = scaled(ctx, &c.psi, 24)?;
    let psi_lift = product(ctx, &psi_lift, &f.sigma[5])?;
    let psi_lift = product(ctx, &psi_lift, &f.cube)?;
    let second = add(ctx, &current, &psi_lift)?;
    let lead = product(ctx, &viscous, q2)?;
    let lead = product(ctx, &lead, &c.root_depth)?;
    let second = product(ctx, &lead, &second)?;
    // alpha S^2 (aa sigma^9 / h^3 + q^2 eta a2 sigma^6)
    let cross = product(ctx, &c.aa, &f.sigma[8])?;
    let cross = product(ctx, &cross, &f.cube)?;
    let mean = product(ctx, q2, &c.root_depth)?;
    let mean = product(ctx, &mean, &c.a2)?;
    let mean = product(ctx, &mean, &f.sigma[5])?;
    let third = add(ctx, &cross, &mean)?;
    let third = product(ctx, &advective, &third)?;
    let majorant = add(ctx, &first, &second)?;
    Ok(add(ctx, &majorant, &third)?)
}

/// Lift, Lean `lift`: `alpha^2 rho Cp^2 <= 4 k_C^2 q^2 R`.
fn lift(
    ctx: &mut Context,
    setting: &Setting,
    mode: &Mode,
    f: &Factors,
    word: &Ratio,
) -> Sharp<bool> {
    let majorant = lift_majorant(ctx, setting, mode, f)?;
    let weight = product(ctx, &setting.alpha_square, &setting.density)?;
    let majorant_square = square(ctx, &majorant)?;
    let demand = product(ctx, &weight, &majorant_square)?;
    let word_square = square(ctx, word)?;
    let supply = product(ctx, &word_square, &mode.wave_square)?;
    let supply = product(ctx, &supply, &mode.restoring)?;
    let supply = scaled(ctx, &supply, 4)?;
    let covered = at_least(ctx, &supply, &demand)?;
    Ok(covered)
}

/// `s^2 = 4 S^2 psi^2 nu t1` at the cell end `end`, Lean `speedSquare`.
pub(super) fn speed_square(ctx: &mut Context, setting: &Setting, end: &Ratio) -> Sharp<Ratio> {
    let psi_square = square(ctx, &setting.constants.psi)?;
    let speed = square(ctx, &setting.shear)?;
    let speed = product(ctx, &speed, &psi_square)?;
    let speed = product(ctx, &speed, &setting.kinematic)?;
    let speed = product(ctx, &speed, end)?;
    Ok(scaled(ctx, &speed, 4)?)
}

/// Surface, Lean `surface`: `mu^2 alpha^4 q^2 (s^2)^2 <= 64 e2^2 R^2 k_s^2`
/// with `s^2 = 4 S^2 psi^2 nu t1`.
fn surface(
    ctx: &mut Context,
    setting: &Setting,
    mode: &Mode,
    now: &Instant,
    word: &Ratio,
) -> Sharp<bool> {
    let speed = speed_square(ctx, setting, &now.end)?;
    let work = product(ctx, &setting.viscosity, &setting.alpha_square)?;
    let work = square(ctx, &work)?;
    let work = product(ctx, &work, &mode.wave_square)?;
    let speed_square = square(ctx, &speed)?;
    let demand = product(ctx, &work, &speed_square)?;
    let share = product(ctx, &setting.surface, &mode.restoring)?;
    let share = product(ctx, &share, word)?;
    let share_square = square(ctx, &share)?;
    let supply = scaled(ctx, &share_square, 64)?;
    let covered = at_least(ctx, &supply, &demand)?;
    Ok(covered)
}

/// The jet, lift and surface rows of one mode on one cell; returns the three
/// checked words for the rate row.
pub(super) fn port_rows(
    ctx: &mut Context,
    setting: &Setting,
    now: &Instant,
    position: usize,
    cell: usize,
    words: &SharpRateWordsV1,
) -> Sharp<[Ratio; 3]> {
    let index = SHARP_MODES[position];
    let mode = &setting.modes[position];
    let jet_word = positive(ctx, words.jet, named(cell, SharpWord::Jet(index)))?;
    let coupling_word = positive(ctx, words.coupling, named(cell, SharpWord::Coupling(index)))?;
    let surface_word = positive(ctx, words.surface, named(cell, SharpWord::Surface(index)))?;
    let f = factors(ctx, setting, &now.root)?;
    if !jet(ctx, setting, mode, &f, &jet_word)? {
        return Err(SharpRefusal::Jet { cell, mode: index });
    }
    if !lift(ctx, setting, mode, &f, &coupling_word)? {
        return Err(SharpRefusal::Coupling { cell, mode: index });
    }
    if !surface(ctx, setting, mode, now, &surface_word)? {
        return Err(SharpRefusal::Surface { cell, mode: index });
    }
    Ok([jet_word, coupling_word, surface_word])
}
