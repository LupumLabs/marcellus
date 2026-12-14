//! Integer-cleared polynomial assembly; every input comes from the retained owner.
use super::*;

pub(super) const L: u64 = 5_040;
pub(super) const P: u64 = 27_720;
pub(super) const MOMENT: u64 = 321_253_732_800;

#[derive(Debug)]
pub(super) struct Inputs {
    /// h,rho,mu,g,gamma,k0,dt,S, all in the same canonical chart.
    pub(super) values: [Register<4>; 8],
    pub(super) fractional_bits: u32,
}

#[derive(Debug)]
pub(super) struct Factors {
    pub(super) p: [Register<64>; 7],
    pub(super) t: [Register<64>; 4],
    pub(super) s4: Register<64>,
    pub(super) a: Register<64>,
    pub(super) k: Register<64>,
    pub(super) s3: Register<64>,
    pub(super) charge_p: Register<64>,
    pub(super) charge_t: Register<64>,
    pub(super) charge_k: Register<128>,
}
impl Factors {
    pub(super) const ZERO: Self = Self {
        p: [const { Register::ZERO }; 7],
        t: [const { Register::ZERO }; 4],
        s4: Register::ZERO,
        a: Register::ZERO,
        k: Register::ZERO,
        s3: Register::ZERO,
        charge_p: Register::ZERO,
        charge_t: Register::ZERO,
        charge_k: Register::ZERO,
    };
}

fn factor<const N: usize>(inputs: &Inputs, powers: [u8; 8], coefficient: u64) -> Calc<Register<N>> {
    let mut result = arithmetic::natural(coefficient)?;
    let mut i = 0;
    while i < 8 {
        result = multiply_repeated(result, &inputs.values[i], powers[i])?;
        i += 1;
    }
    Ok(result)
}

// Preserve the original left-associated product and refusal order. A separate
// real loop avoids an early-return edge crossing two source loop scopes.
fn multiply_repeated<const N: usize>(
    mut accumulator: Register<N>,
    value: &Register<4>,
    count: u8,
) -> Calc<Register<N>> {
    if count > 19 {
        return Err(arithmetic::Capacity);
    }
    let mut j = 0;
    while j < count {
        accumulator = arithmetic::multiply(&accumulator, value)?;
        j += 1;
    }
    Ok(accumulator)
}

pub(super) fn denominator(inputs: &Inputs) -> Calc<Register<160>> {
    // 2 L² D*20*mu*k0²*h³*S^19*P⁴*MOMENT.
    let mut value = factor(inputs, [3, 0, 1, 0, 0, 2, 1, 19], 40)?;
    let words = [L, L, P, P, P, P, MOMENT];
    let mut i = 0;
    while i < 7 {
        value = arithmetic::mul_word(&value, words[i])?;
        i += 1;
    }
    Ok(value)
}

pub(super) fn factors(inputs: &Inputs, m: u64) -> Calc<Factors> {
    if m != 1 && m != 4 && m != 5 {
        return Err(arithmetic::Capacity);
    }
    let k = arithmetic::add(
        &factor(inputs, [0, 1, 0, 1, 0, 0, 0, 1], 1)?,
        &factor(inputs, [0, 0, 0, 0, 1, 2, 0, 0], m)?,
    )?;
    let charge_p = arithmetic::mul_word(
        &arithmetic::add(
            &factor(inputs, [0, 0, 0, 0, 0, 0, 0, 4], 4)?,
            &factor(inputs, [2, 0, 0, 0, 0, 2, 0, 0], m)?,
        )?,
        20 / m,
    )?;
    let charge_t = factor(inputs, [2, 0, 0, 0, 0, 0, 0, 6], 2 * (20 / m) * P * P)?;
    let charge_k: Register<128> = factor(inputs, [3, 0, 1, 0, 0, 2, 0, 13], 40)?;
    let charge_k = arithmetic::multiply(&charge_k, &k)?;
    let charge_k = arithmetic::mul_word(&arithmetic::mul_word(&charge_k, P * P)?, P * P)?;
    Ok(Factors {
        p: [
            factor(inputs, [4, 1, 0, 0, 0, 2, 0, 3], m)?,
            factor(inputs, [2, 1, 0, 0, 0, 0, 0, 7], P)?,
            factor(inputs, [2, 0, 1, 0, 0, 2, 1, 4], 4 * m * P)?,
            factor(inputs, [0, 0, 1, 0, 0, 0, 1, 4], P * P)?,
            factor(inputs, [2, 0, 1, 0, 0, 2, 1, 0], m)?,
            factor(inputs, [3, 0, 0, 0, 0, 2, 1, 1], m * P * P)?,
            factor(inputs, [2, 0, 0, 0, 0, 1, 1, 6], P * P)?,
        ],
        t: [
            factor(inputs, [2, 1, 0, 0, 0, 2, 0, 3], m)?,
            factor(inputs, [0, 0, 1, 0, 0, 2, 1, 4], m * P)?,
            factor(inputs, [2, 0, 1, 0, 0, 4, 1, 0], m * m)?,
            factor(inputs, [1, 0, 0, 0, 0, 1, 1, 5], P)?,
        ],
        s4: factor(inputs, [0, 0, 0, 0, 0, 0, 0, 4], 1)?,
        a: factor(inputs, [2, 0, 0, 0, 0, 2, 0, 0], m)?,
        k,
        s3: factor(inputs, [0, 0, 0, 0, 0, 0, 0, 3], 1)?,
        charge_p,
        charge_t,
        charge_k,
    })
}

fn time_weight(method: Method, power: usize, stage: usize) -> (i64, u64) {
    match method {
        Method::BackwardEuler => match (power, stage) {
            (0, 0) | (1, 1) => (1, 1),
            (1, 0) => (-1, 1),
            _ => (0, 1),
        },
        Method::RadauIIA => match (power, stage) {
            (0, 0) => (1, 1),
            (1, 0) => (-4, 1),
            (1, 1) => (9, 2),
            (1, 2) => (-1, 2),
            (2, 0) => (3, 1),
            (2, 1) => (-9, 2),
            (2, 2) => (3, 2),
            _ => (0, 1),
        },
    }
}

fn signed_scale(value: &Small, coefficient: i64) -> Calc<Small> {
    let magnitude = if coefficient < 0 {
        (-coefficient) as u64
    } else {
        coefficient as u64
    };
    let value = value.scale_word(magnitude)?;
    Ok(if coefficient < 0 {
        value.negate()
    } else {
        value
    })
}

fn reconstruction_word(
    receipt: &Receipt<'_>,
    mode: usize,
    phase: usize,
    component: usize,
    index: usize,
    stage: usize,
) -> u64 {
    let raw = if stage == 0 {
        receipt.source[mode]
    } else {
        receipt.stages[stage - 1][mode]
    };
    if component == 0 {
        raw.poloidal[index][phase].to_bits()
    } else if component == 1 {
        raw.transverse[index][phase].to_bits()
    } else {
        raw.height[phase].to_bits()
    }
}

pub(super) fn reconstruct(
    receipt: &Receipt<'_>,
    inputs: &Inputs,
    mode: usize,
    phase: usize,
    component: usize,
    power: usize,
    depth: usize,
) -> Calc<Small> {
    let mut result = Small::ZERO;
    let count = if component == 0 {
        receipt.operator.order.poloidal
    } else if component == 1 {
        receipt.operator.order.transverse
    } else {
        1
    };
    let stages = receipt.method.stages() + 1;
    let mut cursor = 0;
    while cursor < count * stages {
        let i = cursor / stages;
        let stage = cursor % stages;
        let (numerator, denominator) = if component == 2 {
            (1, 1)
        } else {
            let coefficient = if component == 0 {
                basis::poloidal_coefficient(i, depth)
            } else {
                basis::transverse_coefficient(i, depth)
            };
            match coefficient {
                Some(c) => (c.numerator, u64::from(c.denominator)),
                None => return Err(arithmetic::Capacity),
            }
        };
        let (weight, time_denominator) = time_weight(receipt.method, power, stage);
        let word = reconstruction_word(receipt, mode, phase, component, i, stage);
        let value = scaled_word(word, inputs.fractional_bits)?;
        if !L.is_multiple_of(denominator * time_denominator) {
            return Err(arithmetic::Capacity);
        }
        let coefficient = numerator * weight * (L / (denominator * time_denominator)) as i64;
        result = result.add(&signed_scale(&value, coefficient)?)?;
        cursor += 1;
    }
    Ok(result)
}

/// Coefficients of a spatial derivative and, optionally, a theta derivative.
fn coefficient<const N: usize>(
    polynomial: &[[Small; N]; 3],
    time: usize,
    depth: usize,
    derivative: usize,
    time_derivative: bool,
) -> Calc<Small> {
    let t = time + usize::from(time_derivative);
    let p = depth + derivative;
    if t >= 3 || p >= N {
        return Ok(Small::ZERO);
    }
    let mut scale = if time_derivative { t as u64 } else { 1 };
    let mut d = 0;
    while d < derivative {
        scale *= (p - d) as u64;
        d += 1;
    }
    polynomial[t][p].scale_word(scale)
}

/// P*J or P²*J², with every constant/boundary contribution retained.
fn primitive<const N: usize>(
    polynomial: &[[Small; N]; 3],
    time: usize,
    depth: usize,
    derivative: usize,
    time_derivative: bool,
    twice: bool,
) -> Calc<Small> {
    let mut result = Small::ZERO;
    if depth == 0 || (twice && depth == 1) {
        let mut j = 0;
        while j < N {
            let denominator = if twice && depth == 0 { j + 2 } else { j + 1 } as u64;
            let scale = if twice { P * P } else { P };
            if !scale.is_multiple_of(denominator) {
                return Err(arithmetic::Capacity);
            }
            let term = coefficient(polynomial, time, j, derivative, time_derivative)?
                .scale_word(scale / denominator)?;
            result = result.add(&term)?;
            j += 1;
        }
        if twice && depth == 1 {
            result = result.negate();
        }
    } else if twice {
        let denominator = (depth * (depth - 1)) as u64;
        if !(P * P).is_multiple_of(denominator) {
            return Err(arithmetic::Capacity);
        }
        result = coefficient(polynomial, time, depth - 2, derivative, time_derivative)?
            .scale_word(P * P / denominator)?;
    } else {
        if !P.is_multiple_of(depth as u64) {
            return Err(arithmetic::Capacity);
        }
        result = coefficient(polynomial, time, depth - 1, derivative, time_derivative)?
            .scale_word(P / depth as u64)?
            .negate();
    }
    Ok(result)
}

fn load(
    receipt: &Receipt<'_>,
    inputs: &Inputs,
    mode: usize,
    phase: usize,
    time: usize,
    component: usize,
) -> Calc<Small> {
    if time >= 2 {
        return Ok(Small::ZERO);
    }
    let first = receipt.start_load[mode];
    let last = receipt.end_load[mode];
    let first = if component == 0 {
        first.normal[phase]
    } else {
        first.shear[component - 1][phase]
    };
    let last = if component == 0 {
        last.normal[phase]
    } else {
        last.shear[component - 1][phase]
    };
    let first = scaled_word(first.to_bits(), inputs.fractional_bits)?.scale_word(L)?;
    if time == 0 {
        Ok(first)
    } else {
        scaled_word(last.to_bits(), inputs.fractional_bits)?
            .scale_word(L)?
            .subtract(&first)
    }
}

fn projected_load(
    receipt: &Receipt<'_>,
    inputs: &Inputs,
    mode: usize,
    phase: usize,
    time: usize,
    transverse: bool,
) -> Calc<Small> {
    let wave = WAVES[mode];
    let coefficients = if transverse {
        [-wave[1], wave[0]]
    } else {
        wave
    };
    let first = signed_scale(
        &load(receipt, inputs, mode, phase, time, 1)?,
        i64::from(coefficients[0]),
    )?;
    let last = signed_scale(
        &load(receipt, inputs, mode, phase, time, 2)?,
        i64::from(coefficients[1]),
    )?;
    first.add(&last)
}

fn poloidal_interior(workspace: &Workspace, time: usize, depth: usize) -> Calc<Small> {
    let f = &workspace.factors;
    let w = &workspace.w;
    let mut result = primitive(w, time, depth, 0, true, true)?.scale(&f.p[0])?;
    result = result.add(&primitive(w, time, depth, 1, true, false)?.scale(&f.p[1])?)?;
    result = result.add(&primitive(w, time, depth, 1, false, false)?.scale(&f.p[2])?)?;
    let u: Small = coefficient(w, time, depth, 2, false)?
        .scale(&f.s4)?
        .add(&coefficient(w, time, depth, 0, false)?.scale(&f.a)?)?;
    result = result.add(&u.scale(&f.p[3])?)?;
    let jju: Small = primitive(w, time, depth, 2, false, true)?
        .scale(&f.s4)?
        .add(&primitive(w, time, depth, 0, false, true)?.scale(&f.a)?)?;
    result = result.add(&jju.scale(&f.p[4])?)?;
    Ok(result)
}

pub(super) fn poloidal(
    receipt: &Receipt<'_>,
    inputs: &Inputs,
    workspace: &Workspace,
    mode: usize,
    phase: usize,
    time: usize,
    depth: usize,
) -> Calc<Small> {
    let f = &workspace.factors;
    let mut result = poloidal_interior(workspace, time, depth)?;
    if depth < 2 {
        let normal: Small = workspace.eta[time]
            .scale(&f.k)?
            .subtract(&load(receipt, inputs, mode, phase, time, 0)?.scale(&f.s3)?)?;
        let normal = normal.scale(&f.p[5])?;
        result = if depth == 0 {
            result.add(&normal)?
        } else {
            result.subtract(&normal)?
        };
    }
    if depth == 0 {
        let shear =
            projected_load(receipt, inputs, mode, 1 - phase, time, false)?.scale(&f.p[6])?;
        result = if phase == 0 {
            result.add(&shear)?
        } else {
            result.subtract(&shear)?
        };
    }
    Ok(result)
}

pub(super) fn transverse(
    receipt: &Receipt<'_>,
    inputs: &Inputs,
    workspace: &Workspace,
    mode: usize,
    phase: usize,
    time: usize,
    depth: usize,
) -> Calc<Small> {
    let f = &workspace.factors;
    let x = &workspace.chi;
    let mut result = primitive(x, time, depth, 0, true, false)?.scale(&f.t[0])?;
    result = result.add(&coefficient(x, time, depth, 1, false)?.scale(&f.t[1])?)?;
    result = result.add(&primitive(x, time, depth, 0, false, false)?.scale(&f.t[2])?)?;
    if depth == 0 {
        result = result
            .subtract(&projected_load(receipt, inputs, mode, phase, time, true)?.scale(&f.t[3])?)?;
    }
    Ok(result)
}

pub(super) fn kinematic(inputs: &Inputs, workspace: &Workspace, time: usize) -> Calc<Small> {
    let rate = if time < 2 {
        workspace.eta[time + 1].scale_word((time + 1) as u64)?
    } else {
        Small::ZERO
    };
    let mut top = Small::ZERO;
    let mut i = 0;
    while i < 10 {
        top = top.add(&workspace.w[time][i])?;
        i += 1;
    }
    rate.scale(&inputs.values[7])?
        .subtract(&top.scale(&inputs.values[6])?)
}
