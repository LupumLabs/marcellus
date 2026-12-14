//! The rows of the module documentation (allowance.rs) on exact quotients:
//! the model point, the model words of the layer, the per-mode rows and the
//! joint row.
use super::super::layer::{Fault, physical};
use super::readers::Moments;
use super::{Allowed, DriftAllowanceRefusal, DriftLayerWordsV1, DriftModeAllowanceV1};
use crate::free_surface::response::WAVES;
use crate::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::SHARP_MODES;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::radius::root_row;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::setting::reciprocal;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{
    parameter, scaled, unit,
};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Ratio, add, at_least, divided, duration, product, represented, square, sum_check,
};
use crate::free_surface::response::piecewise_flow::charge::radius::{RadiusRefusal, RadiusWordsV1};

/// The model point of the packet and its duration `D`.
pub(super) struct Point {
    depth: Ratio,
    density: Ratio,
    viscosity: Ratio,
    base: Ratio,
    base_square: Ratio,
    pub(super) duration: Ratio,
}

pub(super) fn point(ctx: &mut Context, packet: &PiecewiseCellWordsV1) -> Allowed<Point> {
    let depth = parameter(ctx, packet.parameters[0])?;
    let density = parameter(ctx, packet.parameters[1])?;
    let viscosity = parameter(ctx, packet.parameters[2])?;
    let base = parameter(ctx, packet.parameters[5])?;
    let base_square = square(ctx, &base)?;
    Ok(Point {
        depth: product(ctx, &base, &depth)?,
        density: product(ctx, &density, &reciprocal(&base))?,
        viscosity: product(ctx, &base, &viscosity)?,
        base,
        base_square,
        duration: duration(ctx, packet.duration)?,
    })
}

/// The model words of one mode (Lean `modelWords k0`) and the node of its
/// split level.
pub(super) struct Layer {
    pub(super) node: usize,
    weight: Ratio,
    carry: Ratio,
    cross: Ratio,
    speed: Ratio,
    speed_far: Ratio,
    shear: Ratio,
    shear_far: Ratio,
    mass: Ratio,
    lift: Ratio,
    surface: Ratio,
}

/// `k0^power word`.
fn model(ctx: &mut Context, point: &Point, value: Ratio, power: u32) -> Allowed<Ratio> {
    match power {
        2 => Ok(product(ctx, &point.base_square, &value)?),
        1 => Ok(product(ctx, &point.base, &value)?),
        _ => Ok(value),
    }
}

/// The level node and the words, physical (layer.rs), refused as `Level`
/// and `Layer`, then scaled to the model words.
pub(super) fn layer(
    ctx: &mut Context,
    point: &Point,
    words: &DriftLayerWordsV1,
    mode: usize,
) -> Allowed<Layer> {
    let w = physical(ctx, words).map_err(|fault| match fault {
        Fault::Level => DriftAllowanceRefusal::Level { mode },
        Fault::Word(word) => DriftAllowanceRefusal::Layer { mode, word },
        Fault::Arithmetic(inner) => DriftAllowanceRefusal::Radius(inner),
    })?;
    Ok(Layer {
        node: w.node,
        weight: model(ctx, point, w.weight, 2)?,
        carry: model(ctx, point, w.carry, 2)?,
        cross: model(ctx, point, w.cross, 2)?,
        speed: model(ctx, point, w.speed, 2)?,
        speed_far: model(ctx, point, w.speed_far, 2)?,
        shear: w.shear,
        shear_far: w.shear_far,
        mass: model(ctx, point, w.mass, 1)?,
        lift: w.lift,
        surface: model(ctx, point, w.surface, 1)?,
    })
}

/// `4 word^4 >= target`, refused as `short`.
fn fourth_row(
    ctx: &mut Context,
    target: &Ratio,
    word: RadiusWordsV1,
    short: DriftAllowanceRefusal,
) -> Allowed<Ratio> {
    let value = represented(ctx, word)?;
    let second = square(ctx, &value)?;
    let fourth = square(ctx, &second)?;
    let supply = scaled(ctx, &fourth, 4)?;
    if !at_least(ctx, &supply, target)? {
        return Err(short);
    }
    Ok(value)
}

/// The scalar rows of one mode: the duration, scale and traction roots, with
/// `|n|^2`, `omega` and `m`.
struct Weights {
    duration: Ratio,
    scale: Ratio,
    traction: Ratio,
    wave_square: Ratio,
    omega: Ratio,
    mass: Ratio,
}

fn weights(
    ctx: &mut Context,
    point: &Point,
    mode: usize,
    words: &DriftModeAllowanceV1,
) -> Allowed<Weights> {
    use DriftAllowanceRefusal as R;
    let wave = WAVES[mode];
    let one = unit(ctx)?;
    let wave_square = scaled(ctx, &one, (wave[0] * wave[0] + wave[1] * wave[1]) as u64)?;
    let duration = root_row(ctx, &point.duration, words.duration, R::Duration { mode })?;
    let reach = product(ctx, &wave_square, &point.depth)?;
    let target = product(ctx, &reach, &reciprocal(&point.density))?;
    let scale = root_row(ctx, &target, words.scale, R::Scale { mode })?;
    let viscous = square(ctx, &point.viscosity)?;
    let target = product(ctx, &viscous, &wave_square)?;
    let traction = fourth_row(ctx, &target, words.traction, R::Traction { mode })?;
    Ok(Weights {
        duration,
        scale,
        traction,
        omega: product(ctx, &point.density, &reciprocal(&reach))?,
        mass: product(ctx, &point.density, &point.depth)?,
        wave_square,
    })
}

/// `left * right`, from a borrowed and an owned quotient.
fn times(ctx: &mut Context, left: &Ratio, right: Ratio) -> Allowed<Ratio> {
    Ok(product(ctx, left, &right)?)
}

/// The rows of the mode at position `position` of `SHARP_MODES`, in the
/// order of the module documentation; returns the allowance word's value.
pub(super) fn mode_rows(
    ctx: &mut Context,
    point: &Point,
    position: usize,
    layer: &Layer,
    m: &Moments,
    words: &DriftModeAllowanceV1,
) -> Allowed<Ratio> {
    use DriftAllowanceRefusal as R;
    let mode = SHARP_MODES[position];
    let w = weights(ctx, point, mode, words)?;
    let slope = root_row(ctx, &m.slope, words.slope, R::Slope { mode })?;
    let value = root_row(ctx, &m.value, words.value, R::Value { mode })?;
    let slopes = root_row(ctx, &m.slopes, words.slopes, R::Slopes { mode })?;
    let height = root_row(ctx, &m.height, words.height, R::Height { mode })?;
    // omega^2 W M_a + 2 omega m X r_a r_z + m^2 V M_z.
    let first = square(ctx, &w.omega)?;
    let first = times(ctx, &layer.weight, first)?;
    let first = times(ctx, &m.slope, first)?;
    let second = product(ctx, &w.omega, &w.mass)?;
    let second = scaled(ctx, &second, 2)?;
    let second = times(ctx, &layer.cross, second)?;
    let second = times(ctx, &slope, second)?;
    let second = times(ctx, &value, second)?;
    let third = square(ctx, &w.mass)?;
    let third = times(ctx, &layer.carry, third)?;
    let third = times(ctx, &m.value, third)?;
    let gram = add(ctx, &first, &second)?;
    let gram = add(ctx, &gram, &third)?;
    let lead = root_row(ctx, &gram, words.lead, R::Lead { mode })?;
    let near = product(ctx, &layer.speed, &m.upper)?;
    let far = product(ctx, &layer.speed_far, &m.curvature)?;
    let target = add(ctx, &near, &far)?;
    let speed = root_row(ctx, &target, words.speed, R::Speed { mode })?;
    let near = product(ctx, &layer.shear, &m.upper)?;
    let far = product(ctx, &layer.shear_far, &m.curvature)?;
    let target = add(ctx, &near, &far)?;
    let target = divided(ctx, target, 2)?;
    let shear = root_row(ctx, &target, words.shear, R::Shear { mode })?;
    // r_T s r_eta + r_S r_D (r_L + omega (r_P + h_m r_R) + m (mass r_s)
    // + (rho_m / |n|^2) (C r_eta)).
    let surface = product(ctx, &w.traction, &layer.surface)?;
    let surface = times(ctx, &height, surface)?;
    let deep = product(ctx, &point.depth, &shear)?;
    let remainder = add(ctx, &speed, &deep)?;
    let remainder = times(ctx, &w.omega, remainder)?;
    let carried = product(ctx, &layer.mass, &slopes)?;
    let carried = times(ctx, &w.mass, carried)?;
    let lifted = product(ctx, &layer.lift, &height)?;
    let spread = product(ctx, &point.density, &reciprocal(&w.wave_square))?;
    let lifted = times(ctx, &spread, lifted)?;
    let bracket = add(ctx, &lead, &remainder)?;
    let bracket = add(ctx, &bracket, &carried)?;
    let bracket = add(ctx, &bracket, &lifted)?;
    let kinetic = product(ctx, &w.scale, &w.duration)?;
    let kinetic = times(ctx, &bracket, kinetic)?;
    sum_check(ctx, &surface, &kinetic, words.allowance).map_err(|refusal| match refusal {
        RadiusRefusal::InsufficientSum => R::Total { mode },
        other => other.into(),
    })?;
    Ok(represented(ctx, words.allowance)?)
}

/// `a_0^2 + a_2^2 <= 2 B^2`, refused as `Joint`.
pub(super) fn joint_row(
    ctx: &mut Context,
    allowances: [&Ratio; 2],
    word: RadiusWordsV1,
) -> Allowed<()> {
    let first = square(ctx, allowances[0])?;
    let second = square(ctx, allowances[1])?;
    let sum = add(ctx, &first, &second)?;
    let target = divided(ctx, sum, 2)?;
    root_row(ctx, &target, word, DriftAllowanceRefusal::Joint)?;
    Ok(())
}
