//! Bound queued snapshots as well as running jobs. Node owns the worker pool.

use neon::prelude::*;
use std::sync::{
    Arc,
    atomic::{AtomicBool, AtomicUsize, Ordering},
};

use crate::{Boxed, Native};

const MAX_PENDING: usize = 16;
static PENDING: AtomicUsize = AtomicUsize::new(0);

pub struct Permit(());

impl Drop for Permit {
    fn drop(&mut self) {
        PENDING.fetch_sub(1, Ordering::Relaxed);
    }
}

impl Permit {
    pub fn acquire(cx: &mut Cx) -> NeonResult<Self> {
        if PENDING
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
                (n < MAX_PENDING).then_some(n + 1)
            })
            .is_err()
        {
            let err = cx.error("Navier worker queue full")?;
            err.prop(cx, "code").set("ERR_NAVIER_BUSY")?;
            return cx.throw(err);
        }
        Ok(Self(()))
    }

    pub fn schedule<'a, T: Send + 'static, V: Value>(
        self,
        cx: &mut FunctionContext<'a>,
        work: impl FnOnce() -> T + Send + 'static,
        finish: impl FnOnce(Cx, T) -> JsResult<V> + 'static,
    ) -> JsResult<'a, JsPromise> {
        // Keep the permit until settlement, including completed, undelivered results.
        Ok(cx.task(work).promise(move |cx, result| {
            let _permit = self;
            finish(cx, result)
        }))
    }
}

#[derive(Clone, Default)]
pub struct Stop(Arc<AtomicBool>);

impl Stop {
    fn cancel(&self) {
        self.0.store(true, Ordering::Relaxed);
    }

    pub fn checkpoint(&self) -> Result<(), Cancelled> {
        if self.0.load(Ordering::Relaxed) {
            Err(Cancelled)
        } else {
            Ok(())
        }
    }
}

pub struct Cancelled;

pub fn register(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("stopToken", |mut cx| Ok(cx.boxed(Native(Stop::default()))))?;
    cx.export_function("cancel", |mut cx| {
        let stop = cx.argument::<Boxed<Stop>>(0)?;
        stop.0.cancel();
        Ok(cx.undefined())
    })
}
