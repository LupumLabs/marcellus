//! Exact live and standalone integer Hall midpoint certification (`verify_midpoint` bridge).

use std::array;

use crate::signed_current_replay::native_ct::helicity::{
    self, Checkpoint, Duration, Grid, GuideHistory, MidpointLedger, MidpointReceipt,
    verify_midpoint,
};

use super::super::HallCtState;
use super::{
    CertifyError,
    scaled_bounds::{alloc_buf, exact_f64_equals_ratio, exact_f64_to_i16, exact_spacing_u8},
};

/// Provenance of the `before` checkpoint's [`GuideHistory`] in an origin-anchored
/// live integer midpoint certification chain.
#[derive(Clone, Copy, Debug)]
pub enum IntegerHistoryAnchor<'a> {
    /// Run origin (`step_before == 0`): requires zero guide history (`GuideHistory::from_sixteenths(0)`).
    RunOrigin,
    /// Continuation from an immediately preceding verified live integer midpoint receipt
    /// from the same origin-anchored run.
    Predecessor(&'a LiveIntegerMidpointCertification),
}

/// Inputs for binding a committed live unforced pure-Hall step on `live_state`
/// to the Tier-1 exact integer midpoint verifier.
///
/// `live_state` carries the opaque run identity, committed step index, committed
/// duration, unforced-control flag, model, and installed after-step flux, preventing
/// cross-run predecessor grafting, duration forgery, or post-clone/restore replay.
#[derive(Clone, Copy, Debug)]
pub struct LiveIntegerMidpointStep<'a> {
    /// Live `HallCtState` immediately after committing the step to certify.
    pub live_state: &'a HallCtState,
    /// Exact bounded rational step duration (must equal `live_state`'s committed binary64 timestep).
    pub duration: Duration,
    /// Exact integer guide flux `[gx, gy, gz]` shared by both endpoints.
    pub guide: [i16; 3],
    /// Live before-step face fluxes (must match exact `i16` values without rounding).
    pub before_flux: &'a [[f64; 3]],
    /// Exact `i16` edge vector potential before the step.
    pub before_potential: &'a [[i16; 3]],
    /// Exact `i16` edge vector potential after the step.
    pub after_potential: &'a [[i16; 3]],
    /// Origin or predecessor binding establishing the `before` checkpoint's [`GuideHistory`].
    pub history_anchor: IntegerHistoryAnchor<'a>,
    /// Declared [`GuideHistory`] after the step (verified by Tier-1 [`verify_midpoint`]).
    pub after_history: GuideHistory,
}

/// Origin-anchored live integer midpoint certification produced by [`certify_live_integer_midpoint`].
///
/// All bound receipt fields (including the opaque live run identity) are private and exposed via
/// read-only accessors so callers cannot mutate verified step indices, terminal checkpoints,
/// model coefficients, or `GuideHistory` or graft receipts across distinct live runs.
#[derive(Clone, Debug)]
pub struct LiveIntegerMidpointCertification {
    ledger: MidpointLedger,
    emf_numerators: Vec<[i128; 3]>,
    grid: Grid,
    guide: [i16; 3],
    duration: Duration,
    step_after: u64,
    after_history: GuideHistory,
    run_id: u64,
    coefficient: Vec<i16>,
    terminal_flux: Vec<[i16; 3]>,
    terminal_potential: Vec<[i16; 3]>,
}

impl LiveIntegerMidpointCertification {
    /// Verified Tier-1 exact midpoint ledger.
    pub const fn ledger(&self) -> MidpointLedger {
        self.ledger
    }
    /// Verified exact `i128` Hall EMF numerators (`2048 V^3` denominator).
    pub fn emf_numerators(&self) -> &[[i128; 3]] {
        &self.emf_numerators
    }
    /// Bound integer replay grid.
    pub const fn grid(&self) -> Grid {
        self.grid
    }
    /// Bound integer guide flux `[gx, gy, gz]`.
    pub const fn guide(&self) -> [i16; 3] {
        self.guide
    }
    /// Bound exact rational duration verified equal to the live binary64 timestep.
    pub const fn duration(&self) -> Duration {
        self.duration
    }
    /// Monotone step index after this verified step (`step_before + 1`).
    pub const fn step_after(&self) -> u64 {
        self.step_after
    }
    /// Verified terminal [`GuideHistory`] anchored to zero at `step == 0`.
    pub const fn after_history(&self) -> GuideHistory {
        self.after_history
    }
    /// Verified per-cell integer Hall coefficients bound to this run.
    pub fn coefficient(&self) -> &[i16] {
        &self.coefficient
    }
    /// Verified terminal integer face fluxes bound for predecessor chaining.
    pub fn terminal_flux(&self) -> &[[i16; 3]] {
        &self.terminal_flux
    }
    /// Verified terminal integer edge potentials bound for predecessor chaining.
    pub fn terminal_potential(&self) -> &[[i16; 3]] {
        &self.terminal_potential
    }
}

/// Bind and verify a committed live unforced pure-Hall step on `step.live_state`
/// through the Tier-1 exact integer midpoint checker [`verify_midpoint`], enforcing
/// exact model/state/duration correspondence, opaque run-identity continuity, and
/// origin-anchored [`GuideHistory`] chaining.
///
/// Refuses without rounding whenever the model is resistive, the committed step had
/// nonzero external EMF, `live_state` has no committed transition (or was freshly
/// cloned/restored), any spacing/coefficient/flux lacks exact integer representation,
/// `live_state`'s committed binary64 duration differs mathematically from `step.duration`,
/// or `step.history_anchor` does not match either step 1 from origin (`GuideHistory = 0`)
/// or an immediately preceding verified receipt from the same `HallCtState` run.
pub fn certify_live_integer_midpoint(
    step: LiveIntegerMidpointStep<'_>,
) -> Result<LiveIntegerMidpointCertification, CertifyError> {
    let live = step.live_state;
    let model = live.model();
    if model.resistivity() != 0.0 {
        return Err(CertifyError::NonzeroResistivity);
    }
    let Some(live_dt) = live.last_step_duration() else {
        return Err(CertifyError::UncommittedStep);
    };
    let Some(committed_prev_flux) = live.previous_flux() else {
        return Err(CertifyError::UncommittedStep);
    };
    if !live.last_step_unforced() {
        return Err(CertifyError::NonzeroExternalEmf);
    }
    if !exact_f64_equals_ratio(
        live_dt,
        u64::from(step.duration.numerator()),
        u64::from(step.duration.denominator()),
    ) {
        return Err(CertifyError::TimestepMismatch);
    }

    let sites = model.site_count();
    let axis_lengths = exact_spacing_u8(model.spacing())?;
    let grid = Grid::new(model.extents(), axis_lengths, helicity::MAX_SITES)?;

    if step.before_flux.len() != sites {
        return Err(CertifyError::FieldShape {
            expected: sites,
            actual: step.before_flux.len(),
        });
    }
    if step.before_potential.len() != sites {
        return Err(CertifyError::FieldShape {
            expected: sites,
            actual: step.before_potential.len(),
        });
    }
    if step.after_potential.len() != sites {
        return Err(CertifyError::FieldShape {
            expected: sites,
            actual: step.after_potential.len(),
        });
    }
    if !step
        .before_flux
        .iter()
        .zip(committed_prev_flux.iter())
        .all(|(a, b)| a[0] == b[0] && a[1] == b[1] && a[2] == b[2])
    {
        return Err(CertifyError::HistoryOriginMismatch);
    }

    let mut coeff_i16 = alloc_buf(sites, 0_i16)?;
    for (dst, &src) in coeff_i16.iter_mut().zip(model.hall_coefficient().iter()) {
        *dst = exact_f64_to_i16(src)?;
    }

    let mut before_i16 = alloc_buf(sites, [0_i16; 3])?;
    for (dst, src) in before_i16.iter_mut().zip(step.before_flux.iter()) {
        *dst = [
            exact_f64_to_i16(src[0])?,
            exact_f64_to_i16(src[1])?,
            exact_f64_to_i16(src[2])?,
        ];
    }

    let mut after_i16 = alloc_buf(sites, [0_i16; 3])?;
    for (dst, src) in after_i16.iter_mut().zip(live.flux().iter()) {
        *dst = [
            exact_f64_to_i16(src[0])?,
            exact_f64_to_i16(src[1])?,
            exact_f64_to_i16(src[2])?,
        ];
    }

    let step_after = live.step();
    let run_id = live.run_id();
    let before_history = match step.history_anchor {
        IntegerHistoryAnchor::RunOrigin => {
            if step_after != 1 {
                return Err(CertifyError::HistoryOriginMismatch);
            }
            GuideHistory::from_sixteenths(0)
        }
        IntegerHistoryAnchor::Predecessor(pred) => {
            if pred.run_id != run_id
                || pred.step_after.checked_add(1) != Some(step_after)
                || pred.grid != grid
                || pred.guide != step.guide
                || pred.coefficient != coeff_i16
                || pred.terminal_flux != before_i16
                || pred.terminal_potential != step.before_potential
            {
                return Err(CertifyError::HistoryOriginMismatch);
            }
            pred.after_history
        }
    };

    let before = Checkpoint {
        flux: &before_i16,
        potential: step.before_potential,
        history: before_history,
    };
    let after = Checkpoint {
        flux: &after_i16,
        potential: step.after_potential,
        history: step.after_history,
    };
    let (ledger, emf_numerators) =
        verify_exact_integer_midpoint(grid, step.guide, &coeff_i16, step.duration, before, after)?;

    let mut terminal_potential = alloc_buf(sites, [0_i16; 3])?;
    terminal_potential.copy_from_slice(step.after_potential);

    Ok(LiveIntegerMidpointCertification {
        ledger,
        emf_numerators,
        grid,
        guide: step.guide,
        duration: step.duration,
        step_after,
        after_history: step.after_history,
        run_id,
        coefficient: coeff_i16,
        terminal_flux: after_i16,
        terminal_potential,
    })
}

/// Standalone replay helper: compute exact `i128` Hall EMF numerators (`2048 V^3` denominator)
/// and verify a pre-built integer [`Checkpoint`] pair through Tier-1 [`verify_midpoint`].
///
/// For live `HallCt` runs with exact model correspondence and origin-anchored history chaining,
/// use [`certify_live_integer_midpoint`].
pub fn verify_exact_integer_midpoint(
    grid: Grid,
    guide: [i16; 3],
    coefficient: &[i16],
    duration: Duration,
    before: Checkpoint<'_>,
    after: Checkpoint<'_>,
) -> Result<(MidpointLedger, Vec<[i128; 3]>), CertifyError> {
    let sites = grid.site_count();
    if coefficient.len() != sites {
        return Err(CertifyError::Helicity(helicity::Error::CountMismatch {
            input: helicity::Input::Coefficient,
            expected: sites,
            actual: coefficient.len(),
        }));
    }
    if before.flux.len() != sites {
        return Err(CertifyError::Helicity(helicity::Error::CountMismatch {
            input: helicity::Input::Flux(helicity::Endpoint::Before),
            expected: sites,
            actual: before.flux.len(),
        }));
    }
    if after.flux.len() != sites {
        return Err(CertifyError::Helicity(helicity::Error::CountMismatch {
            input: helicity::Input::Flux(helicity::Endpoint::After),
            expected: sites,
            actual: after.flux.len(),
        }));
    }

    let emf_numerators =
        compute_exact_hall_emf_numerators(grid, coefficient, before.flux, after.flux)?;
    let receipt = MidpointReceipt {
        before,
        after,
        emf_numerators: &emf_numerators,
    };
    let ledger = verify_midpoint(grid, guide, coefficient, duration, receipt)?;
    Ok((ledger, emf_numerators))
}

/// Standalone helper: compute the exact `i128` edge EMF numerators expected by [`verify_midpoint`].
pub fn compute_exact_hall_emf_numerators(
    grid: Grid,
    coefficient: &[i16],
    before_flux: &[[i16; 3]],
    after_flux: &[[i16; 3]],
) -> Result<Vec<[i128; 3]>, CertifyError> {
    let sites = grid.site_count();
    if coefficient.len() != sites {
        return Err(CertifyError::Helicity(helicity::Error::CountMismatch {
            input: helicity::Input::Coefficient,
            expected: sites,
            actual: coefficient.len(),
        }));
    }
    if before_flux.len() != sites {
        return Err(CertifyError::Helicity(helicity::Error::CountMismatch {
            input: helicity::Input::Flux(helicity::Endpoint::Before),
            expected: sites,
            actual: before_flux.len(),
        }));
    }
    if after_flux.len() != sites {
        return Err(CertifyError::Helicity(helicity::Error::CountMismatch {
            input: helicity::Input::Flux(helicity::Endpoint::After),
            expected: sites,
            actual: after_flux.len(),
        }));
    }

    let [nx, ny, nz] = grid.extents();
    let plane = nx * ny;
    let lengths = grid.axis_lengths().map(i64::from);
    let volume: i128 = lengths.into_iter().map(i128::from).product();
    let hodge = lengths.map(|h| h * h);

    let neighbors = |site: usize| -> ([usize; 3], [usize; 3]) {
        let x = site % nx;
        let y = (site / nx) % ny;
        let z = site / plane;
        let xm = if x == 0 { nx - 1 } else { x - 1 };
        let xp = if x + 1 == nx { 0 } else { x + 1 };
        let ym = if y == 0 { ny - 1 } else { y - 1 };
        let yp = if y + 1 == ny { 0 } else { y + 1 };
        let zm = if z == 0 { nz - 1 } else { z - 1 };
        let zp = if z + 1 == nz { 0 } else { z + 1 };
        (
            [
                xm + nx * y + plane * z,
                x + nx * ym + plane * z,
                x + nx * y + plane * zm,
            ],
            [
                xp + nx * y + plane * z,
                x + nx * yp + plane * z,
                x + nx * y + plane * zp,
            ],
        )
    };

    let midpoint_sum = |site: usize| -> [i64; 3] {
        array::from_fn(|a| i64::from(before_flux[site][a]) + i64::from(after_flux[site][a]))
    };

    let mut current = alloc_buf(sites, [0_i64; 3])?;
    for (site, slot) in current.iter_mut().enumerate() {
        let ([xm, ym, zm], _) = neighbors(site);
        let w = |q| {
            let s = midpoint_sum(q);
            [hodge[0] * s[0], hodge[1] * s[1], hodge[2] * s[2]]
        };
        let c = w(site);
        let x = w(xm);
        let y = w(ym);
        let z = w(zm);
        *slot = [
            (c[2] - y[2]) - (c[1] - z[1]),
            (c[0] - z[0]) - (c[2] - x[2]),
            (c[1] - x[1]) - (c[0] - y[0]),
        ];
    }

    let mut face_gather = alloc_buf(sites, [0_i64; 3])?;
    for (site, slot) in face_gather.iter_mut().enumerate() {
        let (_, plus) = neighbors(site);
        let c = midpoint_sum(site);
        *slot = array::from_fn(|a| c[a] + midpoint_sum(plus[a])[a]);
    }

    let transverse = |field: &[[i64; 3]], site: usize, forward: bool| -> [i64; 3] {
        let step = |q| {
            let (m, p) = neighbors(q);
            if forward { p } else { m }
        };
        let adj = step(site);
        array::from_fn(|a| {
            let j = (a + 1) % 3;
            let k = (a + 2) % 3;
            field[site][a] + field[adj[j]][a] + field[adj[k]][a] + field[step(adj[j])[k]][a]
        })
    };

    let mut pairing = alloc_buf(sites, [0_i64; 3])?;
    for (site, slot) in pairing.iter_mut().enumerate() {
        *slot = transverse(&face_gather, site, false);
    }
    drop(face_gather);

    let mut cell_emf = alloc_buf(sites, [0_i128; 3])?;
    for (site, slot) in cell_emf.iter_mut().enumerate() {
        let j = transverse(&current, site, true).map(i128::from);
        let b = transverse(&pairing, site, true).map(i128::from);
        let k = i128::from(coefficient[site]);
        *slot = [
            k * (j[1] * b[2] - j[2] * b[1]),
            k * (j[2] * b[0] - j[0] * b[2]),
            k * (j[0] * b[1] - j[1] * b[0]),
        ];
    }
    drop(current);
    drop(pairing);

    let mut edge_emf = alloc_buf(sites, [0_i128; 3])?;
    for (site, slot) in edge_emf.iter_mut().enumerate() {
        let (minus, _) = neighbors(site);
        *slot = array::from_fn(|a| {
            let j = (a + 1) % 3;
            let k = (a + 2) % 3;
            let (mj, _) = neighbors(minus[j]);
            let sum = cell_emf[site][a]
                + cell_emf[minus[j]][a]
                + cell_emf[minus[k]][a]
                + cell_emf[mj[k]][a];
            volume * sum
        });
    }
    Ok(edge_emf)
}
