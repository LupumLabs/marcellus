//! Conservative transport and Cartesian operators.

use std::sync::Arc;

use navier::{
    NumericalError,
    cartesian::{
        Axis, Boundary, Diffusion2, DiffusionError, Grid2, GridLimits, Projection2,
        ProjectionBudget, ProjectionError, ProjectionLimits, ProjectionReceipt,
    },
    periodic::PeriodicTransport,
};
use neon::{prelude::*, types::buffer::TypedArray};

use crate::{
    Boxed, Native,
    convert::{count, number, tag, uint},
    worker::{self, Cancelled, Stop},
};

const MAX_CELLS: usize = 1 << 20;
type Ring = Boxed<Arc<PeriodicTransport>>;
type Projection = Boxed<Arc<Projection2>>;

fn numerical<T>(cx: &mut Cx, err: NumericalError) -> NeonResult<T> {
    match err {
        NumericalError::Parameter(_)
        | NumericalError::Negative { .. }
        | NumericalError::Shape { .. } => cx.throw_range_error(err.to_string()),
        _ => cx.throw_error(err.to_string()),
    }
}

fn diffusion_error<T>(cx: &mut Cx, err: DiffusionError) -> NeonResult<T> {
    match err {
        DiffusionError::Numerical(inner) => numerical(cx, inner),
        _ => cx.throw_error(err.to_string()),
    }
}

fn projection_error<T>(cx: &mut Cx, err: ProjectionError) -> NeonResult<T> {
    match err {
        ProjectionError::Limits
        | ProjectionError::Gauge
        | ProjectionError::Shape { .. }
        | ProjectionError::Nonfinite { .. } => cx.throw_range_error(err.to_string()),
        _ => cx.throw_error(err.to_string()),
    }
}

fn field(cx: &mut FunctionContext, expected: usize) -> NeonResult<Vec<f64>> {
    let value = cx.argument::<JsValue>(1)?;
    if let Ok(view) = value.downcast::<JsFloat64Array, _>(cx) {
        // Borrow only ordinary ArrayBuffer storage, never concurrently writable memory.
        let buffer: Handle<JsValue> = view.buffer(cx).upcast();
        if !buffer.is_a::<JsArrayBuffer, _>(cx) {
            return cx.throw_type_error("shared fields are unsupported");
        }
        if view.len(cx) != expected {
            return cx.throw_range_error(format!("expected {expected} field values"));
        }
        return Ok(view.as_slice(cx).to_vec());
    }
    let values = value.downcast_or_throw::<JsArray, _>(cx)?;
    if values.len(cx) as usize != expected {
        return cx.throw_range_error(format!("expected {expected} field values"));
    }
    (0..expected as u32)
        .map(|i| values.prop(cx, i).get::<f64>())
        .collect()
}

fn ring(mut cx: FunctionContext) -> JsResult<Ring> {
    let cells = uint(&mut cx, 0, "cells")? as usize;
    let max_cells = uint(&mut cx, 4, "maxCells")? as usize;
    if cells > max_cells.min(MAX_CELLS) {
        return cx.throw_range_error(format!("cells exceeds limit {}", max_cells.min(MAX_CELLS)));
    }
    let ring = PeriodicTransport::new(
        cells,
        number(&mut cx, 1)?,
        number(&mut cx, 2)?,
        number(&mut cx, 3)?,
    )
    .or_else(|e| numerical(&mut cx, e))?;
    Ok(cx.boxed(Native(Arc::new(ring))))
}

fn ambipolar(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let d = PeriodicTransport::ambipolar(number(&mut cx, 0)?, number(&mut cx, 1)?)
        .or_else(|e| numerical(&mut cx, e))?;
    Ok(cx.number(d))
}

fn rhs(mut cx: FunctionContext) -> JsResult<JsFloat64Array> {
    let ring = cx.argument::<Ring>(0)?;
    let values = field(&mut cx, ring.0.cells())?;
    let out = ring.0.rhs(&values).or_else(|e| numerical(&mut cx, e))?;
    JsFloat64Array::from_slice(&mut cx, &out)
}

fn evolve(mut cx: FunctionContext) -> JsResult<JsPromise> {
    let permit = worker::Permit::acquire(&mut cx)?;
    let ring = Arc::clone(&cx.argument::<Ring>(0)?.0);
    let values = field(&mut cx, ring.cells())?;
    let dt = number(&mut cx, 2)?;
    let diagnostic = cx.argument::<JsBoolean>(3)?.value(&mut cx);
    permit.schedule(
        &mut cx,
        move || {
            if diagnostic {
                ring.spectral_heat_diagnostic(&values, dt)
            } else {
                ring.evolve(&values, dt)
            }
        },
        |mut cx, result| {
            let out = result.or_else(|e| numerical(&mut cx, e))?;
            JsFloat64Array::from_slice(&mut cx, &out)
        },
    )
}

fn pair<'a>(cx: &mut FunctionContext<'a>, index: usize, name: &str) -> JsResult<'a, JsArray> {
    let pair = cx.argument::<JsArray>(index)?;
    if pair.len(cx) != 2 {
        return cx.throw_range_error(format!("{name} must contain two entries"));
    }
    Ok(pair)
}

fn grid(mut cx: FunctionContext) -> JsResult<JsObject> {
    let shape = pair(&mut cx, 0, "shape")?;
    let lengths = pair(&mut cx, 1, "lengths")?;
    let boundaries = pair(&mut cx, 2, "boundaries")?;
    let mut dims = [0; 2];
    let mut lens = [0.0; 2];
    let mut kinds = [Boundary::Periodic; 2];
    for i in 0..2 {
        let dim = shape.prop(&mut cx, i as u32).get()?;
        dims[i] = count(&mut cx, dim, "shape")? as usize;
        lens[i] = lengths.prop(&mut cx, i as u32).get()?;
        let name = boundaries.prop(&mut cx, i as u32).get()?;
        kinds[i] = match tag(&mut cx, name)?.as_str() {
            "periodic" => Boundary::Periodic,
            "insulated" => Boundary::Insulated,
            _ => return cx.throw_range_error("expected periodic or insulated boundary"),
        };
    }
    let limits = GridLimits {
        cells: (uint(&mut cx, 3, "maxCells")? as usize).min(MAX_CELLS),
        faces: uint(&mut cx, 4, "maxFaces")? as usize,
    };
    let grid =
        Grid2::new(dims, lens, kinds, limits).or_else(|e| cx.throw_range_error(e.to_string()))?;
    let out = cx.empty_object();
    let shape = JsArray::new(&mut cx, 2);
    let spacing = JsArray::new(&mut cx, 2);
    let boundaries = JsArray::new(&mut cx, 2);
    for i in 0..2 {
        shape.prop(&mut cx, i as u32).set(grid.shape()[i] as u32)?;
        spacing.prop(&mut cx, i as u32).set(grid.spacing()[i])?;
        boundaries
            .prop(&mut cx, i as u32)
            .set(match grid.boundaries()[i] {
                Boundary::Periodic => "periodic",
                Boundary::Insulated => "insulated",
            })?;
    }
    out.prop(&mut cx, "shape").set(shape)?;
    out.prop(&mut cx, "spacing").set(spacing)?;
    out.prop(&mut cx, "boundaries").set(boundaries)?;
    out.prop(&mut cx, "cells").set(grid.cells() as u32)?;
    out.prop(&mut cx, "faceCount")
        .set(grid.face_count() as u32)?;
    let handle = cx.boxed(Native(grid));
    out.prop(&mut cx, "handle").set(handle)?;
    Ok(out)
}

fn diffusion(mut cx: FunctionContext) -> JsResult<Boxed<Diffusion2>> {
    let grid = cx.argument::<Boxed<Grid2>>(0)?;
    let op = Diffusion2::new(grid.0.clone(), number(&mut cx, 1)?)
        .or_else(|e| diffusion_error(&mut cx, e))?;
    Ok(cx.boxed(Native(op)))
}

fn rates(mut cx: FunctionContext) -> JsResult<JsArray> {
    let op = cx.argument::<Boxed<Diffusion2>>(0)?;
    let out = JsArray::new(&mut cx, 2);
    for (i, axis) in [Axis::X, Axis::Y].into_iter().enumerate() {
        out.prop(&mut cx, i as u32).set(op.0.rate(axis))?;
    }
    Ok(out)
}

fn diffusion_rhs(mut cx: FunctionContext) -> JsResult<JsFloat64Array> {
    let op = cx.argument::<Boxed<Diffusion2>>(0)?;
    let values = field(&mut cx, op.0.grid().cells())?;
    let amounts =
        op.0.amounts(values)
            .or_else(|e| diffusion_error(&mut cx, e))?;
    let out = amounts.rhs().or_else(|e| diffusion_error(&mut cx, e))?;
    JsFloat64Array::from_slice(&mut cx, out.as_slice())
}

fn projection(mut cx: FunctionContext) -> JsResult<Projection> {
    let grid = cx.argument::<Boxed<Grid2>>(0)?;
    let op = Projection2::new(grid.0.clone()).or_else(|e| projection_error(&mut cx, e))?;
    Ok(cx.boxed(Native(Arc::new(op))))
}

fn divergence(mut cx: FunctionContext) -> JsResult<JsFloat64Array> {
    let op = cx.argument::<Projection>(0)?;
    let values = field(&mut cx, op.0.grid().face_count())?;
    let velocity =
        op.0.velocity(values)
            .or_else(|e| projection_error(&mut cx, e))?;
    let out = velocity
        .divergence()
        .or_else(|e| projection_error(&mut cx, e))?;
    JsFloat64Array::from_slice(&mut cx, out.as_slice())
}

struct Projected {
    velocity: Vec<f64>,
    potential: Vec<f64>,
    receipt: ProjectionReceipt,
}

fn solve(
    op: &Projection2,
    values: Vec<f64>,
    limits: ProjectionLimits,
    mut budget: ProjectionBudget,
    stop: Stop,
) -> Result<Option<Projected>, ProjectionError> {
    let mut velocity = op.velocity(values)?;
    let candidate =
        match velocity.prepare_with_checkpoint(limits, &mut budget, || stop.checkpoint()) {
            Err(Cancelled) => return Ok(None),
            Ok(result) => result?,
        };
    let outcome = candidate.commit();
    Ok(Some(Projected {
        velocity: velocity.as_slice().to_vec(),
        potential: outcome.potential.as_slice().to_vec(),
        receipt: outcome.receipt,
    }))
}

fn project(mut cx: FunctionContext) -> JsResult<JsPromise> {
    let permit = worker::Permit::acquire(&mut cx)?;
    let op = Arc::clone(&cx.argument::<Projection>(0)?.0);
    let values = field(&mut cx, op.grid().face_count())?;
    let iterations = uint(&mut cx, 4, "maxIterations")?;
    let phases = if cx.argument::<JsValue>(5)?.is_a::<JsUndefined, _>(&mut cx) {
        let Some(phases) = iterations.checked_mul(2).and_then(|n| n.checked_add(2)) else {
            return cx.throw_range_error("default budgetPhases exceeds u32");
        };
        phases
    } else {
        uint(&mut cx, 5, "budgetPhases")?
    };
    let limits = ProjectionLimits::new(number(&mut cx, 2)?, number(&mut cx, 3)?, iterations)
        .or_else(|e| projection_error(&mut cx, e))?;
    let stop = cx.argument::<Boxed<Stop>>(6)?.0.clone();
    permit.schedule(
        &mut cx,
        move || solve(&op, values, limits, ProjectionBudget::new(phases), stop),
        |mut cx, result| {
            let Some(projected) = result.or_else(|e| projection_error(&mut cx, e))? else {
                return cx.throw_error("projection cancelled");
            };
            let r = projected.receipt;
            let out = cx.empty_object();
            let velocity = JsFloat64Array::from_slice(&mut cx, &projected.velocity)?;
            let potential = JsFloat64Array::from_slice(&mut cx, &projected.potential)?;
            out.prop(&mut cx, "velocity").set(velocity)?;
            out.prop(&mut cx, "potential").set(potential)?;
            out.prop(&mut cx, "iterations").set(r.iterations())?;
            out.prop(&mut cx, "phases").set(r.phases())?;
            out.prop(&mut cx, "initialDivergence")
                .set(r.initial_divergence())?;
            out.prop(&mut cx, "finalDivergence")
                .set(r.final_divergence())?;
            out.prop(&mut cx, "relativeEnergyChange")
                .set(r.relative_energy_change())?;
            Ok(out)
        },
    )
}

pub fn register(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("ring", ring)?;
    cx.export_function("ambipolar", ambipolar)?;
    cx.export_function("rhs", rhs)?;
    cx.export_function("evolve", evolve)?;
    cx.export_function("grid", grid)?;
    cx.export_function("diffusion", diffusion)?;
    cx.export_function("rates", rates)?;
    cx.export_function("diffusionRhs", diffusion_rhs)?;
    cx.export_function("projection", projection)?;
    cx.export_function("divergence", divergence)?;
    cx.export_function("project", project)
}
