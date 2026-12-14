//! Node-API bindings for Navier. Only owned Rust data crosses the worker boundary.

use neon::prelude::*;

mod action;
mod convert;
mod hom_poly;
mod simulation;
mod unit_sign;
mod worker;

struct Native<T>(T);
impl<T> Finalize for Native<T> {}
type Boxed<T> = JsBox<Native<T>>;

#[neon::main]
fn main(mut cx: ModuleContext) -> NeonResult<()> {
    worker::register(&mut cx)?;
    simulation::register(&mut cx)?;
    hom_poly::register(&mut cx)?;
    unit_sign::register(&mut cx)?;
    cx.export_function("certifyActionBenchmark", action::certify)
}
