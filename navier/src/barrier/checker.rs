use num_rational::BigRational as Rat;

use super::{
    Boundary, Budget, CheckError, Pair, Problem, Proposal, ReleaseInterval, Role, Stage,
    arithmetic::{Arithmetic, Bounds, integer},
    polynomial::{Axis, Bernstein, Poly, unit},
};

const MAX_DEPTH: u8 = 12;
const ROOT_STEPS: usize = 24;

#[derive(Clone, Copy)]
struct Location {
    role: Role,
    slab: usize,
    patch: usize,
}

impl Location {
    fn violated(self, stage: Stage) -> CheckError {
        CheckError::Violated {
            role: self.role,
            slab: self.slab,
            patch: self.patch,
            stage,
        }
    }

    fn unresolved(self, stage: Stage) -> CheckError {
        CheckError::Unresolved {
            role: self.role,
            slab: self.slab,
            patch: self.patch,
            stage,
        }
    }
}

#[derive(Clone, Copy)]
enum Sign {
    Nonnegative,
    Nonpositive,
}

impl Sign {
    fn for_role(role: Role) -> Self {
        match role {
            Role::UpperDeficit => Self::Nonnegative,
            Role::LowerDeficit => Self::Nonpositive,
        }
    }

    fn reversed(self) -> Self {
        match self {
            Self::Nonnegative => Self::Nonpositive,
            Self::Nonpositive => Self::Nonnegative,
        }
    }

    fn established(self, bounds: &Bounds) -> bool {
        match self {
            Self::Nonnegative => bounds.lo >= integer(0),
            Self::Nonpositive => bounds.hi <= integer(0),
        }
    }

    fn excluded(self, bounds: &Bounds) -> bool {
        match self {
            Self::Nonnegative => bounds.hi < integer(0),
            Self::Nonpositive => bounds.lo > integer(0),
        }
    }
}

struct Geometry {
    length: Poly,
    beta_z: Poly,
    minimum_radius: Rat,
}

impl Geometry {
    fn new(
        problem: &Problem,
        start: &Rat,
        end: &Rat,
        a: &mut Arithmetic<'_>,
    ) -> Result<Self, CheckError> {
        let delta = a.sub(end, start)?;
        let radius = Poly::constant(start.clone()).add(&Poly::time().scale(&delta, a)?, a)?;
        let beta = radius
            .pow(3, a)?
            .scale(&a.div(&integer(1), &integer(3))?, a)?;
        Ok(Self {
            length: Poly::constant(problem.x.clone()).sub(&beta, a)?,
            beta_z: beta.derivative(Axis::Time, a)?,
            minimum_radius: start.clone().min(end.clone()),
        })
    }
}

pub(super) fn check(
    problem: &Problem,
    pair: &Pair,
    budget: &mut Budget,
) -> Result<ReleaseInterval, CheckError> {
    let mut a = Arithmetic(budget);
    history(problem, &pair.upper_deficit, Role::UpperDeficit, &mut a)?;
    history(problem, &pair.lower_deficit, Role::LowerDeficit, &mut a)?;
    let endpoint = |proposal: &Proposal| {
        proposal
            .slabs
            .last()
            .expect("admitted nonempty history")
            .end_radius
            .exact()
    };
    Ok(ReleaseInterval {
        lower: problem.release_at(&endpoint(&pair.lower_deficit), &mut a)?,
        upper: problem.release_at(&endpoint(&pair.upper_deficit), &mut a)?,
    })
}

fn history(
    problem: &Problem,
    proposal: &Proposal,
    role: Role,
    a: &mut Arithmetic<'_>,
) -> Result<(), CheckError> {
    let sign = Sign::for_role(role);
    let mut start = proposal.initial_radius.exact();
    if matches!(role, Role::UpperDeficit) && start > integer(1)
        || matches!(role, Role::LowerDeficit) && start < integer(1)
    {
        return Err(Location {
            role,
            slab: 0,
            patch: 0,
        }
        .violated(Stage::Initial));
    }
    for (slab_index, slab) in proposal.slabs.iter().enumerate() {
        let mut location = Location {
            role,
            slab: slab_index,
            patch: 0,
        };
        let end = slab.end_radius.exact();
        if start < problem.floor
            || end < problem.floor
            || start >= problem.outer
            || end >= problem.outer
        {
            return Err(location.violated(Stage::Radius));
        }
        let geometry = Geometry::new(problem, &start, &end, a)?;
        let delta = a.sub(&end, &start)?;
        let duration = slab.duration.exact();
        let mut previous: Option<(Poly, Rat)> = None;
        for (patch_index, graph) in slab.patches.iter().enumerate() {
            location.patch = patch_index;
            let p = Poly::graph(graph);
            let p_y = p.derivative(Axis::Space, a)?;
            let left = proposal.mesh.breaks[patch_index].exact();
            let right = proposal.mesh.breaks[patch_index + 1].exact();
            let width = a.sub(&right, &left)?;
            let lw = geometry.length.scale(&width, a)?;
            let lower_slope = p_y.sub(&lw.scale(&problem.d, a)?, a)?;
            let upper_slope = lw.scale(&problem.inverse_eps, a)?.sub(&p_y, a)?;
            polynomial(
                &lower_slope,
                Sign::Nonnegative,
                unit(),
                location,
                Stage::Slope,
                a,
            )?;
            polynomial(
                &upper_slope,
                Sign::Nonnegative,
                unit(),
                location,
                Stage::Slope,
                a,
            )?;

            if patch_index == 0 {
                if p.at_space(&integer(0), a)? != Poly::zero() {
                    return Err(location.violated(Stage::Zero));
                }
                let kinetic_slope = lower_slope.at_space(&integer(0), a)?;
                let rate = a.mul(&problem.eps, &problem.kappa)?;
                let rate = a.mul(&duration, &rate)?;
                let kinetic = lw
                    .scale(&delta, a)?
                    .add(&kinetic_slope.scale(&rate, a)?, a)?;
                polynomial(
                    &kinetic,
                    sign.reversed(),
                    unit(),
                    location,
                    Stage::Kinetic,
                    a,
                )?;
            }
            if let Some((previous_p, previous_width)) = previous {
                let same_value =
                    previous_p.at_space(&integer(1), a)? == p.at_space(&integer(0), a)?;
                let previous_slope = previous_p
                    .derivative(Axis::Space, a)?
                    .at_space(&integer(1), a)?
                    .scale(&width, a)?;
                let next_slope = p_y.at_space(&integer(0), a)?.scale(&previous_width, a)?;
                if !same_value || previous_slope != next_slope {
                    return Err(location.violated(Stage::SpatialJoin));
                }
            }
            if slab_index > 0 {
                let old = Poly::graph(&proposal.slabs[slab_index - 1].patches[patch_index]);
                if old.at_time(&integer(1), a)? != p.at_time(&integer(0), a)? {
                    return Err(location.violated(Stage::TemporalJoin));
                }
            } else {
                initial(problem, &start, &p, &left, &width, location, a)?;
            }
            if patch_index + 1 == slab.patches.len() {
                let outer = match problem.parameters().boundary {
                    Boundary::Controlled(theta) => {
                        let slope = a.sub(&problem.inverse_eps, &theta.exact())?;
                        p_y.at_space(&integer(1), a)?
                            .sub(&lw.scale(&slope, a)?, a)?
                    }
                    Boundary::Closed => p
                        .at_space(&integer(1), a)?
                        .sub(&Poly::constant(problem.closed_value(role).clone()), a)?,
                };
                polynomial(&outer, sign, unit(), location, Stage::OuterBoundary, a)?;
            }
            bulk(
                problem, &geometry, &p, &p_y, &left, &width, &duration, location, a,
            )?;
            previous = Some((p, width));
        }
        start = end;
    }
    Ok(())
}

fn initial(
    problem: &Problem,
    initial_radius: &Rat,
    p: &Poly,
    left: &Rat,
    width: &Rat,
    location: Location,
    a: &mut Arithmetic<'_>,
) -> Result<(), CheckError> {
    let cube = a.pow(initial_radius, 3)?;
    let b0 = a.div(&cube, &integer(3))?;
    let length = a.sub(&problem.x, &b0)?;
    let offset = a.mul(&length, left)?;
    let x_left = a.add(&b0, &offset)?;
    let dx = a.mul(&length, width)?;
    let x_right = a.add(&x_left, &dx)?;
    let p0 = p.at_time(&integer(0), a)?;
    for segment in problem.initial(location.role) {
        let lo = x_left.clone().max(segment.start.clone());
        let hi = x_right.clone().min(segment.end.clone());
        if lo > hi {
            continue;
        }
        let displacement = a.sub(&x_left, &segment.start)?;
        let value = a.mul(&segment.slope, &displacement)?;
        let value = a.add(&segment.value, &value)?;
        let slope = a.mul(&segment.slope, &dx)?;
        let line = Poly::constant(value).add(&Poly::space().scale(&slope, a)?, a)?;
        let difference = p0.sub(&line, a)?;
        let eta_lo = a.sub(&lo, &x_left)?;
        let eta_hi = a.sub(&hi, &x_left)?;
        let bounds = Bounds {
            lo: a.div(&eta_lo, &dx)?,
            hi: a.div(&eta_hi, &dx)?,
        };
        polynomial(
            &difference,
            Sign::for_role(location.role),
            bounds,
            location,
            Stage::Initial,
            a,
        )?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn bulk(
    problem: &Problem,
    geometry: &Geometry,
    p: &Poly,
    p_y: &Poly,
    left: &Rat,
    width: &Rat,
    duration: &Rat,
    location: Location,
    a: &mut Arithmetic<'_>,
) -> Result<(), CheckError> {
    let y = Poly::constant(left.clone()).add(&Poly::space().scale(width, a)?, a)?;
    let one_minus_y = Poly::constant(integer(1)).sub(&y, a)?;
    let lw = geometry.length.scale(width, a)?;
    let time_term = lw.pow(2, a)?.mul(&p.derivative(Axis::Time, a)?, a)?;
    let moving_term = geometry
        .beta_z
        .mul(&lw, a)?
        .mul(&one_minus_y, a)?
        .mul(p_y, a)?;
    let transport = time_term.sub(&moving_term, a)?;
    let curvature = p_y.derivative(Axis::Space, a)?.scale(duration, a)?;
    let x = Poly::constant(problem.x.clone()).sub(&geometry.length.mul(&one_minus_y, a)?, a)?;
    let residual = Residual::Bulk {
        transport: &transport,
        curvature: &curvature,
        x: &x,
        minimum_radius: &geometry.minimum_radius,
        outer_radius: &problem.outer,
    };
    verify(
        residual,
        Sign::for_role(location.role),
        unit(),
        location,
        Stage::Bulk,
        a,
    )
}

#[derive(Clone, Copy)]
enum Residual<'a> {
    Polynomial(&'a Poly),
    Bulk {
        transport: &'a Poly,
        curvature: &'a Poly,
        x: &'a Poly,
        minimum_radius: &'a Rat,
        outer_radius: &'a Rat,
    },
}

impl Residual<'_> {
    #[cfg(test)]
    fn range(
        &self,
        time: &Bounds,
        space: &Bounds,
        a: &mut Arithmetic<'_>,
    ) -> Result<Bounds, CheckError> {
        match self {
            Self::Polynomial(p) => p.range(time, space, a),
            Self::Bulk {
                transport,
                curvature,
                x,
                minimum_radius,
                outer_radius,
            } => {
                if **curvature == Poly::zero() {
                    return transport.range(time, space, a);
                }
                let coordinates = x.range(time, space, a)?;
                let coefficients = diffusion_bounds(coordinates, minimum_radius, outer_radius, a)?;
                coefficient_range(transport, curvature, &coefficients, time, space, a)
            }
        }
    }
}

fn diffusion_bounds(
    coordinates: Bounds,
    minimum_radius: &Rat,
    outer_radius: &Rat,
    a: &mut Arithmetic<'_>,
) -> Result<Bounds, CheckError> {
    let minimum_cube = a.pow(minimum_radius, 3)?;
    let maximum_cube = a.pow(outer_radius, 3)?;
    let low_cube = a.mul(&integer(3), &coordinates.lo)?.max(minimum_cube);
    let high_cube = a.mul(&integer(3), &coordinates.hi)?.min(maximum_cube);
    if low_cube > high_cube {
        return Err(CheckError::Arithmetic);
    }
    let low_root = cube_root(&low_cube, minimum_radius, outer_radius, a)?;
    let high_root = cube_root(&high_cube, minimum_radius, outer_radius, a)?;
    Ok(Bounds {
        lo: a.pow(&low_root.lo, 4)?,
        hi: a.pow(&high_root.hi, 4)?,
    })
}

enum RestrictedResidual<'a> {
    Polynomial(Bernstein),
    Bulk {
        transport: &'a Poly,
        curvature: &'a Poly,
        transport_local: Poly,
        curvature_local: Poly,
        coordinate_grid: Bernstein,
        minimum_radius: &'a Rat,
        outer_radius: &'a Rat,
    },
}

impl<'a> RestrictedResidual<'a> {
    fn new(
        residual: Residual<'a>,
        time: &Bounds,
        space: &Bounds,
        a: &mut Arithmetic<'_>,
    ) -> Result<Self, CheckError> {
        match residual {
            Residual::Polynomial(p) => Ok(Self::Polynomial(
                p.restrict(time, space, a)?.bernstein_coefficients(a)?,
            )),
            Residual::Bulk {
                transport,
                curvature,
                x,
                minimum_radius,
                outer_radius,
            } => {
                if *curvature == Poly::zero() {
                    return Ok(Self::Polynomial(
                        transport
                            .restrict(time, space, a)?
                            .bernstein_coefficients(a)?,
                    ));
                }
                Ok(Self::Bulk {
                    transport,
                    curvature,
                    transport_local: transport.restrict(time, space, a)?,
                    curvature_local: curvature.restrict(time, space, a)?,
                    coordinate_grid: x.restrict(time, space, a)?.bernstein_coefficients(a)?,
                    minimum_radius,
                    outer_radius,
                })
            }
        }
    }

    fn range(&self, a: &mut Arithmetic<'_>) -> Result<Bounds, CheckError> {
        match self {
            Self::Polynomial(grid) => grid.range(),
            Self::Bulk {
                transport_local,
                curvature_local,
                coordinate_grid,
                minimum_radius,
                outer_radius,
                ..
            } => {
                let coefficients =
                    diffusion_bounds(coordinate_grid.range()?, minimum_radius, outer_radius, a)?;
                transport_local.coefficient_range(curvature_local, &coefficients, a)
            }
        }
    }

    fn into_cached(self, a: &mut Arithmetic<'_>) -> Result<CachedResidual<'a>, CheckError> {
        match self {
            Self::Polynomial(grid) => Ok(CachedResidual::Polynomial(grid)),
            Self::Bulk {
                transport,
                curvature,
                transport_local,
                curvature_local,
                coordinate_grid,
                minimum_radius,
                outer_radius,
            } => {
                let degrees = (
                    transport_local.degrees().0.max(curvature_local.degrees().0),
                    transport_local.degrees().1.max(curvature_local.degrees().1),
                );
                Ok(CachedResidual::Bulk {
                    transport,
                    curvature,
                    transport_grid: transport_local.bernstein_at_degrees(degrees, a)?,
                    curvature_grid: curvature_local.bernstein_at_degrees(degrees, a)?,
                    coordinate_grid,
                    minimum_radius,
                    outer_radius,
                })
            }
        }
    }
}

enum CachedResidual<'a> {
    Polynomial(Bernstein),
    Bulk {
        transport: &'a Poly,
        curvature: &'a Poly,
        transport_grid: Bernstein,
        curvature_grid: Bernstein,
        coordinate_grid: Bernstein,
        minimum_radius: &'a Rat,
        outer_radius: &'a Rat,
    },
}

impl CachedResidual<'_> {
    fn degrees(&self) -> (usize, usize) {
        match self {
            Self::Polynomial(grid) => grid.degrees(),
            Self::Bulk {
                transport_grid,
                curvature_grid,
                coordinate_grid,
                ..
            } => [transport_grid, curvature_grid, coordinate_grid]
                .into_iter()
                .map(|grid| grid.degrees())
                .fold((0, 0), |(t, y), (n, m)| (t.max(n), y.max(m))),
        }
    }

    fn range(
        &self,
        time: &Bounds,
        space: &Bounds,
        a: &mut Arithmetic<'_>,
    ) -> Result<Bounds, CheckError> {
        match self {
            Self::Polynomial(grid) => grid.range(),
            Self::Bulk {
                transport,
                curvature,
                transport_grid,
                curvature_grid,
                coordinate_grid,
                minimum_radius,
                outer_radius,
            } => {
                let coefficients =
                    diffusion_bounds(coordinate_grid.range()?, minimum_radius, outer_radius, a)?;
                if time.lo < time.hi && space.lo < space.hi {
                    // Nondegenerate affine maps preserve the original degree pair.
                    let low = transport.sub(&curvature.scale(&coefficients.lo, a)?, a)?;
                    let high = transport.sub(&curvature.scale(&coefficients.hi, a)?, a)?;
                    if low.degrees() == transport_grid.degrees()
                        && high.degrees() == transport_grid.degrees()
                    {
                        return transport_grid.coefficient_range(curvature_grid, &coefficients, a);
                    }
                }
                coefficient_range(transport, curvature, &coefficients, time, space, a)
            }
        }
    }

    fn bisect(self, axis: Axis, a: &mut Arithmetic<'_>) -> Result<[Self; 2], CheckError> {
        match self {
            Self::Polynomial(grid) => {
                let [first, second] = grid.bisect(axis, a)?;
                Ok([Self::Polynomial(first), Self::Polynomial(second)])
            }
            Self::Bulk {
                transport,
                curvature,
                transport_grid,
                curvature_grid,
                coordinate_grid,
                minimum_radius,
                outer_radius,
            } => {
                let [f0, f1] = transport_grid.bisect(axis, a)?;
                let [g0, g1] = curvature_grid.bisect(axis, a)?;
                let [x0, x1] = coordinate_grid.bisect(axis, a)?;
                Ok([
                    Self::Bulk {
                        transport,
                        curvature,
                        transport_grid: f0,
                        curvature_grid: g0,
                        coordinate_grid: x0,
                        minimum_radius,
                        outer_radius,
                    },
                    Self::Bulk {
                        transport,
                        curvature,
                        transport_grid: f1,
                        curvature_grid: g1,
                        coordinate_grid: x1,
                        minimum_radius,
                        outer_radius,
                    },
                ])
            }
        }
    }
}

struct Cell<'a> {
    time: Bounds,
    space: Bounds,
    depth: u8,
    residual: CachedResidual<'a>,
}

impl Cell<'_> {
    fn bisect(self, a: &mut Arithmetic<'_>) -> Result<[Self; 2], CheckError> {
        if self.depth >= MAX_DEPTH {
            return Err(CheckError::Arithmetic);
        }
        let (time_degree, space_degree) = self.residual.degrees();
        let axis = if space_degree == 0 {
            Axis::Time
        } else if time_degree == 0 || self.depth.is_multiple_of(2) {
            Axis::Space
        } else {
            Axis::Time
        };
        let bounds = match axis {
            Axis::Time => &self.time,
            Axis::Space => &self.space,
        };
        let sum = a.add(&bounds.lo, &bounds.hi)?;
        let mid = a.div(&sum, &integer(2))?;
        let first = Bounds {
            lo: bounds.lo.clone(),
            hi: mid.clone(),
        };
        let second = Bounds {
            lo: mid,
            hi: bounds.hi.clone(),
        };
        let [r0, r1] = self.residual.bisect(axis, a)?;
        let depth = self.depth + 1;
        let [first, second] = match axis {
            Axis::Time => [
                Self {
                    time: first,
                    space: self.space.clone(),
                    depth,
                    residual: r0,
                },
                Self {
                    time: second,
                    space: self.space,
                    depth,
                    residual: r1,
                },
            ],
            Axis::Space => [
                Self {
                    time: self.time.clone(),
                    space: first,
                    depth,
                    residual: r0,
                },
                Self {
                    time: self.time,
                    space: second,
                    depth,
                    residual: r1,
                },
            ],
        };
        Ok([first, second])
    }
}

fn coefficient_range(
    transport: &Poly,
    curvature: &Poly,
    coefficients: &Bounds,
    time: &Bounds,
    space: &Bounds,
    a: &mut Arithmetic<'_>,
) -> Result<Bounds, CheckError> {
    // Restriction is linear, so both coefficient endpoints share these transforms.
    let transport = transport.restrict(time, space, a)?;
    let curvature = curvature.restrict(time, space, a)?;
    // F-A(x)G lies between these two polynomials at each point.
    transport.coefficient_range(&curvature, coefficients, a)
}

fn cube_root(
    value: &Rat,
    lo: &Rat,
    hi: &Rat,
    a: &mut Arithmetic<'_>,
) -> Result<Bounds, CheckError> {
    let (mut lo, mut hi) = (lo.clone(), hi.clone());
    for endpoint in [&lo, &hi] {
        if a.pow(endpoint, 3)? == *value {
            return Ok(Bounds {
                lo: endpoint.clone(),
                hi: endpoint.clone(),
            });
        }
    }
    for _ in 0..ROOT_STEPS {
        let sum = a.add(&lo, &hi)?;
        let middle = a.div(&sum, &integer(2))?;
        match a.pow(&middle, 3)?.cmp(value) {
            std::cmp::Ordering::Less => lo = middle,
            std::cmp::Ordering::Greater => hi = middle,
            std::cmp::Ordering::Equal => {
                return Ok(Bounds {
                    lo: middle.clone(),
                    hi: middle,
                });
            }
        }
    }
    Ok(Bounds { lo, hi })
}

fn polynomial(
    p: &Poly,
    sign: Sign,
    space: Bounds,
    location: Location,
    stage: Stage,
    a: &mut Arithmetic<'_>,
) -> Result<(), CheckError> {
    verify(Residual::Polynomial(p), sign, space, location, stage, a)
}

fn verify(
    residual: Residual<'_>,
    sign: Sign,
    space: Bounds,
    location: Location,
    stage: Stage,
    a: &mut Arithmetic<'_>,
) -> Result<(), CheckError> {
    a.0.visit()?;
    let time = unit();
    let restricted = RestrictedResidual::new(residual, &time, &space, a)?;
    let mut range = restricted.range(a)?;
    if sign.established(&range) {
        return Ok(());
    }
    if sign.excluded(&range) {
        return Err(location.violated(stage));
    }
    let cached = restricted.into_cached(a)?;
    let mut current = Cell {
        time,
        space,
        depth: 0,
        residual: cached,
    };
    let mut pending = Vec::with_capacity(usize::from(MAX_DEPTH) + 1);
    loop {
        if !sign.established(&range) {
            if sign.excluded(&range) {
                return Err(location.violated(stage));
            }
            if current.depth == MAX_DEPTH {
                // A final point enclosure can disprove a sign hidden by its hull.
                a.0.visit()?;
                let midpoint = |bounds: &Bounds, a: &mut Arithmetic<'_>| {
                    let sum = a.add(&bounds.lo, &bounds.hi)?;
                    let middle = a.div(&sum, &integer(2))?;
                    Ok::<_, CheckError>(Bounds {
                        lo: middle.clone(),
                        hi: middle,
                    })
                };
                let time = midpoint(&current.time, a)?;
                let space = midpoint(&current.space, a)?;
                let point = RestrictedResidual::new(residual, &time, &space, a)?.range(a)?;
                return Err(if sign.excluded(&point) {
                    location.violated(stage)
                } else {
                    location.unresolved(stage)
                });
            }
            let [first, second] = current.bisect(a)?;
            pending.push(second);
            pending.push(first);
        }
        let Some(next) = pending.pop() else {
            return Ok(());
        };
        a.0.visit()?;
        current = next;
        range = current.residual.range(&current.time, &current.space, a)?;
    }
}

#[cfg(test)]
mod tests;
