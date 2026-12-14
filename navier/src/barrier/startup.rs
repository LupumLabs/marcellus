use num_rational::BigRational as Rat;

use super::{
    Boundary, Budget, CheckError, Graph, InputError, MAX_PATCHES, MAX_SLABS, Mesh, Pair, Problem,
    Proposal, Role, Scalar, Slab,
    arithmetic::{Arithmetic, integer},
    model::Segment,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum StartupError {
    #[error("startup requires positive smoothing and 1..=32 positive durations")]
    Request,
    #[error("startup geometry does not fit for {0:?}")]
    Geometry(Role),
    #[error("startup requires more than 32 patches for {0:?}")]
    Patches(Role),
    #[error("an exact startup coefficient does not fit the input encoding")]
    Encoding,
    #[error(transparent)]
    Input(#[from] InputError),
    /// Construction uses only the operation and arithmetic capacity errors.
    #[error(transparent)]
    Work(#[from] CheckError),
}

/// Constructs ordered, displaced startup proposals using a box-averaged trace.
///
/// Durations are never shortened and coefficients are never rounded. Rational
/// add/subtract/multiply/divide operations consume caller credits; boxes are
/// untouched. Conversion and comparison are bounded by the admitted word sizes.
/// The returned pair still requires `evaluate`. Conservative startup speeds
/// generally retain the physical fallback width, with a reusable endpoint graph.
pub fn propose_startup(
    problem: &Problem,
    smoothing: Scalar,
    durations: &[Scalar],
    budget: &mut Budget,
) -> Result<Pair, StartupError> {
    if smoothing <= Scalar::ZERO
        || !(1..=MAX_SLABS).contains(&durations.len())
        || durations.iter().any(|duration| *duration <= Scalar::ZERO)
    {
        return Err(StartupError::Request);
    }
    let a = &mut Arithmetic(budget);
    let mut horizon = integer(0);
    for duration in durations {
        horizon = a.add(&horizon, &duration.exact())?;
    }
    let rho = smoothing.exact();
    let floor2 = a.pow(&problem.floor, 2)?;
    let scale = a.mul(&problem.d, &floor2)?;
    let twice_scale = a.mul(&integer(2), &scale)?;
    let offset = a.div(&rho, &twice_scale)?;
    let upper_radius = a.sub(&integer(1), &offset)?;
    let lower_radius = a.add(&integer(1), &offset)?;
    let upper_deficit = construct(
        problem,
        Role::UpperDeficit,
        &rho,
        upper_radius,
        durations,
        &horizon,
        a,
    )?;
    let lower_deficit = construct(
        problem,
        Role::LowerDeficit,
        &rho,
        lower_radius,
        durations,
        &horizon,
        a,
    )?;
    Ok(Pair {
        upper_deficit,
        lower_deficit,
    })
}

struct Hinge {
    left: Rat,
    right: Rat,
    jump: Rat,
}

struct Trace {
    mesh: Mesh,
    patches: Vec<[Rat; 4]>,
    curvature: Rat,
    length: Rat,
}

struct Smoothing {
    slope: Rat,
    rho: Rat,
    hinges: Vec<Hinge>,
}

impl Smoothing {
    fn new(segments: &[Segment], rho: &Rat, a: &mut Arithmetic<'_>) -> Result<Self, StartupError> {
        let mut hinges = Vec::with_capacity(segments.len().saturating_sub(1));
        for pair in segments.windows(2) {
            if pair[0].slope != pair[1].slope {
                hinges.push(Hinge {
                    left: a.sub(&pair[1].start, rho)?,
                    right: a.add(&pair[1].start, rho)?,
                    jump: a.sub(&pair[1].slope, &pair[0].slope)?,
                });
            }
        }
        Ok(Self {
            slope: segments[0].slope.clone(),
            rho: rho.clone(),
            hinges,
        })
    }

    fn value(&self, x: &Rat, a: &mut Arithmetic<'_>) -> Result<Rat, StartupError> {
        let b0 = a.div(&integer(1), &integer(3))?;
        let distance = a.sub(x, &b0)?;
        let mut value = a.mul(&self.slope, &distance)?;
        let denominator = a.mul(&integer(4), &self.rho)?;
        for hinge in &self.hinges {
            let left = a.sub(x, &hinge.left)?.max(integer(0));
            let right = a.sub(x, &hinge.right)?.max(integer(0));
            let left2 = a.pow(&left, 2)?;
            let right2 = a.pow(&right, 2)?;
            let difference = a.sub(&left2, &right2)?;
            let scaled = a.mul(&hinge.jump, &difference)?;
            let term = a.div(&scaled, &denominator)?;
            value = a.add(&value, &term)?;
        }
        Ok(value)
    }

    fn derivative(&self, x: &Rat, a: &mut Arithmetic<'_>) -> Result<[Rat; 2], StartupError> {
        let mut slope = self.slope.clone();
        let mut curvature = integer(0);
        let denominator = a.mul(&integer(2), &self.rho)?;
        for hinge in &self.hinges {
            let left = a.sub(x, &hinge.left)?.max(integer(0));
            let right = a.sub(x, &hinge.right)?.max(integer(0));
            let difference = a.sub(&left, &right)?;
            let jump = a.div(&hinge.jump, &denominator)?;
            let term = a.mul(&jump, &difference)?;
            slope = a.add(&slope, &term)?;
            if x >= &hinge.left && x < &hinge.right {
                curvature = a.add(&curvature, &jump)?;
            }
        }
        Ok([slope, curvature])
    }
}

fn insert_knot(knots: &mut Vec<Rat>, value: Rat, role: Role) -> Result<(), StartupError> {
    if value <= knots[0] || value >= knots[knots.len() - 1] {
        return Ok(());
    }
    if let Err(index) = knots.binary_search(&value) {
        if knots.len() == MAX_PATCHES + 1 {
            return Err(StartupError::Patches(role));
        }
        knots.insert(index, value);
    }
    Ok(())
}

fn trace(
    problem: &Problem,
    role: Role,
    rho: &Rat,
    beta: &Rat,
    a: &mut Arithmetic<'_>,
) -> Result<Trace, StartupError> {
    let smoothing = Smoothing::new(problem.initial(role), rho, a)?;
    let initial_value = smoothing.value(beta, a)?;
    let error = a.div(rho, &integer(4))?;
    let ordered = match role {
        Role::UpperDeficit => a.add(&initial_value, &error)? <= integer(0),
        Role::LowerDeficit => a.sub(&initial_value, &error)? >= integer(0),
    };
    if !ordered {
        return Err(StartupError::Geometry(role));
    }
    let length = a.sub(&problem.x, beta)?;
    let wall = match problem.parameters().boundary {
        Boundary::Closed => None,
        Boundary::Controlled(_) => {
            let start = a.sub(&problem.x, rho)?;
            if start <= *beta {
                return Err(StartupError::Geometry(role));
            }
            Some(start)
        }
    };
    let mut knots = Vec::with_capacity(MAX_PATCHES + 1);
    knots.extend([beta.clone(), problem.x.clone()]);
    for hinge in &smoothing.hinges {
        insert_knot(&mut knots, hinge.left.clone(), role)?;
        insert_knot(&mut knots, hinge.right.clone(), role)?;
    }
    if let Some(start) = &wall {
        insert_knot(&mut knots, start.clone(), role)?;
    }
    let mut breaks = Vec::with_capacity(knots.len());
    for knot in &knots {
        let distance = a.sub(knot, beta)?;
        breaks.push(encode(&a.div(&distance, &length)?)?);
    }
    let mesh = Mesh::new(breaks)?;
    let mut patches = Vec::with_capacity(knots.len() - 1);
    let mut carried = integer(0);
    let mut curvature = integer(0);
    for pair in knots.windows(2) {
        let width = a.sub(&pair[1], &pair[0])?;
        let [slope, second] = smoothing.derivative(&pair[0], a)?;
        let mut derivative = [slope, second, integer(0)];
        if let Some(start) = &wall
            && pair[0] >= *start
        {
            let distance = a.sub(&pair[0], start)?;
            let t = a.div(&distance, rho)?;
            let complement = a.sub(&integer(1), &t)?;
            let target = match role {
                Role::UpperDeficit => &problem.inverse_eps,
                Role::LowerDeficit => &problem.d,
            };
            let correction = a.sub(target, &derivative[0])?;
            let corrected_slope = a.mul(&t, &correction)?;
            let slope = a.add(&derivative[0], &corrected_slope)?;
            let second = a.mul(&complement, &derivative[1])?;
            let correction = a.div(&correction, rho)?;
            let second = a.add(&second, &correction)?;
            let negative = a.sub(&integer(0), &derivative[1])?;
            derivative = [slope, second, a.div(&negative, rho)?];
        }
        let [slope, second, quadratic] = derivative;
        let twice_quadratic = a.mul(&integer(2), &quadratic)?;
        let change = a.mul(&twice_quadratic, &width)?;
        let end_curvature = a.add(&second, &change)?;
        for value in [&second, &end_curvature] {
            let absolute = if value < &integer(0) {
                a.sub(&integer(0), value)?
            } else {
                value.clone()
            };
            curvature = curvature.max(absolute);
        }
        let coefficients = [
            carried,
            slope,
            a.div(&second, &integer(2))?,
            a.div(&quadratic, &integer(3))?,
        ];
        let mut local = std::array::from_fn(|_| integer(0));
        let mut power = integer(1);
        for (j, coefficient) in coefficients.iter().enumerate() {
            local[j] = a.mul(coefficient, &power)?;
            if j != 3 {
                power = a.mul(&power, &width)?;
            }
        }
        carried = integer(0);
        for value in &local {
            carried = a.add(&carried, value)?;
        }
        patches.push(local);
    }
    Ok(Trace {
        mesh,
        patches,
        curvature,
        length,
    })
}

fn construct(
    problem: &Problem,
    role: Role,
    rho: &Rat,
    radius: Rat,
    durations: &[Scalar],
    horizon: &Rat,
    a: &mut Arithmetic<'_>,
) -> Result<Proposal, StartupError> {
    if radius < problem.floor || radius >= problem.outer {
        return Err(StartupError::Geometry(role));
    }
    let cube = a.pow(&radius, 3)?;
    let beta = a.div(&cube, &integer(3))?;
    let trace = trace(problem, role, rho, &beta, a)?;
    let outer4 = a.pow(&problem.outer, 4)?;
    let numerator = a.mul(&outer4, &trace.curvature)?;
    let floor2 = a.pow(&problem.floor, 2)?;
    let denominator = a.mul(&problem.d, &floor2)?;
    let speed = a.div(&numerator, &denominator)?;
    let velocity = match role {
        Role::UpperDeficit => {
            let kinetic = a.mul(&problem.eps, &problem.kappa)?;
            a.sub(&integer(0), &speed.max(kinetic))?
        }
        Role::LowerDeficit => a.mul(&integer(2), &speed)?,
    };
    let travel = a.mul(&velocity, horizon)?;
    let end = a.add(&radius, &travel)?;
    if end < problem.floor || end >= problem.outer {
        return Err(StartupError::Geometry(role));
    }
    if role == Role::LowerDeficit {
        let cube = a.pow(&end, 3)?;
        let beta = a.div(&cube, &integer(3))?;
        let length = a.sub(&problem.x, &beta)?;
        let twice_length = a.mul(&integer(2), &length)?;
        if twice_length < trace.length {
            return Err(StartupError::Geometry(role));
        }
    }
    let initial_radius = encode(&radius)?;
    let mut start = radius;
    let mut slabs = Vec::with_capacity(durations.len());
    for duration in durations {
        let delta = a.mul(&velocity, &duration.exact())?;
        let end = a.add(&start, &delta)?;
        let mut lengths = std::array::from_fn::<_, 4, _>(|_| integer(0));
        let cube = a.pow(&start, 3)?;
        let beta = a.div(&cube, &integer(3))?;
        lengths[0] = a.sub(&problem.x, &beta)?;
        let start2 = a.pow(&start, 2)?;
        let first = a.mul(&start2, &delta)?;
        lengths[1] = a.sub(&integer(0), &first)?;
        let delta2 = a.pow(&delta, 2)?;
        let second = a.mul(&start, &delta2)?;
        lengths[2] = a.sub(&integer(0), &second)?;
        let delta3 = a.mul(&delta2, &delta)?;
        let third = a.div(&delta3, &integer(3))?;
        lengths[3] = a.sub(&integer(0), &third)?;
        for length in &mut lengths {
            *length = a.div(length, &trace.length)?;
        }
        let mut patches = Vec::with_capacity(trace.patches.len());
        for profile in &trace.patches {
            let mut coefficients = [[Scalar::ZERO; 4]; 4];
            for (i, length) in lengths.iter().enumerate() {
                for (j, coefficient) in profile.iter().enumerate() {
                    coefficients[i][j] = encode(&a.mul(length, coefficient)?)?;
                }
            }
            patches.push(Graph::new(coefficients));
        }
        slabs.push(Slab::new(*duration, encode(&end)?, patches)?);
        start = end;
    }
    // Shape is established by the bounded request, mesh and slab constructors.
    Ok(Proposal {
        initial_radius,
        mesh: trace.mesh,
        slabs,
        horizon: horizon.clone(),
    })
}

fn encode(value: &Rat) -> Result<Scalar, StartupError> {
    let numerator = value
        .numer()
        .try_into()
        .map_err(|_| StartupError::Encoding)?;
    let denominator = value
        .denom()
        .try_into()
        .map_err(|_| StartupError::Encoding)?;
    Ok(Scalar::ratio(numerator, denominator)?)
}
