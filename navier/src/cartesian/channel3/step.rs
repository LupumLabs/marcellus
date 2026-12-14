use super::*;

pub(super) fn times(
    source: f64,
    method: ChannelMethod3,
    dt: f64,
) -> Result<(ChannelTimes3, [Option<clock::Discrepancy>; 2]), Error> {
    timestep(dt)?;
    let end = source + dt;
    let first = if method == ChannelMethod3::RadauIIA {
        source + dt / 3.0
    } else {
        end
    };
    if !source.is_finite()
        || !first.is_finite()
        || !end.is_finite()
        || source >= first
        || (method == ChannelMethod3::RadauIIA && first >= end)
    {
        return Err(Error::Time);
    }
    let a = clock::difference(
        first,
        source,
        dt,
        if method == ChannelMethod3::RadauIIA {
            3
        } else {
            1
        },
    )
    .map_err(clock_error)?;
    let b = if method == ChannelMethod3::RadauIIA {
        Some(clock::difference(end, source, dt, 1).map_err(clock_error)?)
    } else {
        None
    };
    let t = ChannelTimes3 {
        source,
        stages: [first, if b.is_some() { end } else { 0.0 }],
        rounding: [a.reading, b.as_ref().map_or(0.0, |v| v.reading)],
        rounding_nonzero: [a.nonzero, b.as_ref().is_some_and(|v| v.nonzero)],
        method,
    };
    Ok((t, [Some(a), b]))
}

impl ChannelStokes3 {
    /// Worst-case work admission and live numerical-slot bound, before FFT
    /// plan-specific scratch is known. Actual scratch is checked before buffers.
    pub fn cost(&self, method: ChannelMethod3) -> Result<ChannelCost3, Error> {
        let s = method.stages() as u64;
        let b = 4 * s + 1;
        let [nx, ny, nz] = self.shape();
        let n = u64::try_from(self.cells()).map_err(|_| Error::StorageOverflow)?;
        let modes = u64::try_from(nx.checked_mul(nz).ok_or(Error::StorageOverflow)?)
            .map_err(|_| Error::StorageOverflow)?;
        let rows = s
            .checked_mul(
                (ny as u64)
                    .checked_mul(4)
                    .and_then(|n| n.checked_sub(1))
                    .ok_or(Error::StorageOverflow)?,
            )
            .ok_or(Error::StorageOverflow)?;
        let band = 2 * b * b + 8 * b + 32;
        let transforms = ((3 + 7 * s) * (ny as u64) - (1 + 2 * s))
            .checked_mul(
                (nx as u64)
                    .checked_add(nz as u64)
                    .ok_or(Error::StorageOverflow)?,
            )
            .ok_or(Error::StorageOverflow)?;
        let worst_case_operations = modes
            .checked_mul(rows)
            .and_then(|n| n.checked_mul(band))
            .and_then(|v| n.checked_mul(32 * s + 16).and_then(|n| v.checked_add(n)))
            .and_then(|v| v.checked_add(transforms))
            .ok_or(Error::StorageOverflow)?;
        Ok(ChannelCost3 {
            worst_case_operations,
            minimum_workspace_values: spectral::workspace(self, method, 0)?,
        })
    }
    fn measurement_workspace(&self, method: ChannelMethod3, limit: usize) -> Result<(), Error> {
        let requested = self
            .face_count()
            .checked_add(self.cells())
            .and_then(|v| v.checked_mul(2 * method.stages()))
            .and_then(|v| v.checked_add(4096))
            .ok_or(Error::StorageOverflow)?;
        storage(requested, limit)?;
        Ok(())
    }
    /// Inspect any owned candidate. This measures the full original-source
    /// equations and grants no installation authority or field-error enclosure.
    #[allow(clippy::too_many_arguments)]
    pub fn measure_backward_euler(
        &self,
        source: &ChannelVelocity3<'_>,
        velocity: &ChannelVelocity3<'_>,
        pressure: &ChannelPressure3<'_>,
        force: &ChannelAcceleration3<'_>,
        dt: f64,
        workspace_values: usize,
        budget: &mut ChannelBudget3,
    ) -> Result<ChannelDiagnostics3, Error> {
        for owner in [
            source.operator,
            velocity.operator,
            pressure.operator,
            force.operator,
        ] {
            self.owner(owner)?;
        }
        timestep(dt)?;
        self.measurement_workspace(ChannelMethod3::BackwardEuler, workspace_values)?;
        // Borrowed assessment avoids copying the supplied external force.
        measure::assess_fields(
            self,
            &source.values,
            &[(&velocity.values, &pressure.values)],
            ChannelMethod3::BackwardEuler,
            &[&force.values],
            dt,
            budget,
        )
    }
    #[allow(clippy::too_many_arguments)]
    pub fn measure_radau(
        &self,
        source: &ChannelVelocity3<'_>,
        stages: [(&ChannelVelocity3<'_>, &ChannelPressure3<'_>); 2],
        forcing: [&ChannelAcceleration3<'_>; 2],
        dt: f64,
        workspace_values: usize,
        budget: &mut ChannelBudget3,
    ) -> Result<ChannelDiagnostics3, Error> {
        self.owner(source.operator)?;
        for i in 0..2 {
            self.owner(stages[i].0.operator)?;
            self.owner(stages[i].1.operator)?;
            self.owner(forcing[i].operator)?;
        }
        timestep(dt)?;
        self.measurement_workspace(ChannelMethod3::RadauIIA, workspace_values)?;
        measure::assess_fields(
            self,
            &source.values,
            &[
                (&stages[0].0.values, &stages[0].1.values),
                (&stages[1].0.values, &stages[1].1.values),
            ],
            ChannelMethod3::RadauIIA,
            &[&forcing[0].values, &forcing[1].values],
            dt,
            budget,
        )
    }
}

impl ChannelLimits3 {
    fn gate(self, d: &ChannelDiagnostics3) -> Result<(), Error> {
        use ChannelQuantity3 as Q;
        gate(
            None,
            Q::SourceDivergence,
            d.source_divergence,
            self.source_divergence,
        )?;
        for (i, stage) in d.stages.iter().enumerate() {
            for (q, x, l) in [
                (Q::Momentum, stage.maximum_momentum(), self.momentum),
                (Q::Divergence, stage.maximum_divergence(), self.divergence),
                (
                    Q::VelocityImaginary,
                    stage.velocity_imaginary,
                    self.velocity_imaginary,
                ),
                (
                    Q::PressureImaginary,
                    stage.pressure_imaginary,
                    self.pressure_imaginary,
                ),
                (Q::Gauge, stage.pressure_gauge, 0.0),
                (Q::Reconstruction, stage.reconstruction, self.reconstruction),
                (
                    Q::DerivativeRounding,
                    stage.derivative_rounding,
                    self.derivative_rounding,
                ),
            ] {
                gate(Some(i), q, x, l)?;
            }
            for wall_momentum in &stage.work.wall_momentum {
                gate(
                    Some(i),
                    Q::WallMomentum,
                    maximum(wall_momentum),
                    self.wall_momentum,
                )?;
            }
        }
        let w = &d.work;
        for (q, x, l) in [
            (
                Q::ResidualWork,
                w.absolute_residual_work,
                self.residual_work,
            ),
            (
                Q::PressureWork,
                w.absolute_pressure_work,
                self.pressure_work,
            ),
            (
                Q::ExternalWork,
                w.absolute_external_work,
                self.external_work,
            ),
            (Q::TemporalLoss, w.temporal_loss, self.temporal_loss),
            (
                Q::ViscousLoss,
                w.interior_loss + w.wall_loss,
                self.viscous_loss,
            ),
            (
                Q::MomentumBalance,
                maximum(&w.momentum_defect),
                self.momentum_balance,
            ),
            (Q::WorkBalance, w.defect, self.work_balance),
        ] {
            gate(None, q, x, l)?;
        }
        Ok(())
    }
}

impl<'a> ChannelState3<'a> {
    pub fn stage_times(&self, method: ChannelMethod3, dt: f64) -> Result<ChannelTimes3, Error> {
        Ok(times(self.current.time(), method, dt)?.0)
    }

    pub fn prepare_backward_euler<'s>(
        &'s mut self,
        force: ChannelAcceleration3<'a>,
        dt: f64,
        limits: ChannelLimits3,
        budget: &mut ChannelBudget3,
    ) -> Result<PreparedChannel3<'s, 'a>, Error> {
        self.prepare(ChannelForcing3::BackwardEuler(force), dt, limits, budget)
    }
    /// Prepare both physical stage pairs, installing only the endpoint on commit.
    /// The source cannot be read or edited while its preparation is alive.
    ///
    /// ```compile_fail
    /// use navier::cartesian::{ChannelState3,ChannelAcceleration3,ChannelLimits3,ChannelBudget3};
    /// fn overlapping<'a>(state:&mut ChannelState3<'a>, first:ChannelAcceleration3<'a>,
    ///     last:ChannelAcceleration3<'a>, limits:ChannelLimits3, work:&mut ChannelBudget3) {
    ///     let prepared=state.prepare_radau(first,last,0.125,limits,work).unwrap();
    ///     let _=state.current();
    ///     drop(prepared);
    /// }
    /// ```
    pub fn prepare_radau<'s>(
        &'s mut self,
        one_third: ChannelAcceleration3<'a>,
        endpoint: ChannelAcceleration3<'a>,
        dt: f64,
        limits: ChannelLimits3,
        budget: &mut ChannelBudget3,
    ) -> Result<PreparedChannel3<'s, 'a>, Error> {
        self.prepare(
            ChannelForcing3::RadauIIA {
                one_third,
                endpoint,
            },
            dt,
            limits,
            budget,
        )
    }
    fn prepare<'s>(
        &'s mut self,
        forcing: ChannelForcing3<'a>,
        dt: f64,
        limits: ChannelLimits3,
        budget: &mut ChannelBudget3,
    ) -> Result<PreparedChannel3<'s, 'a>, Error> {
        limits.validate()?;
        let method = forcing.method();
        let s = method.stages();
        let op = self.current.velocity().operator;
        for i in 0..s {
            op.owner(forcing.at(i).expect("concrete stage").operator)?;
        }
        let next_step = self.current.step.checked_add(1).ok_or(Error::Time)?;
        let (times, errors) = times(self.current.time(), method, dt)?;
        for (i, e) in errors.iter().enumerate() {
            if let Some(e) = e
                && e.exceeds(limits.clock_error).map_err(clock_error)?
            {
                return Err(Error::Clock {
                    stage: i,
                    reading: e.reading,
                    limit: limits.clock_error,
                });
            }
        }
        let cost = op.cost(method)?;
        storage(cost.minimum_workspace_values, limits.workspace_values)?;
        if budget.remaining() < cost.worst_case_operations {
            return Err(Error::WorkAdmission {
                required: cost.worst_case_operations,
                available: budget.remaining(),
            });
        }
        budget.charge(0)?;
        let before = budget.remaining();
        let source = &self.current.velocity().values;
        let source_divergence = maximum(&measure::divergence(op, source, budget)?);
        gate(
            None,
            ChannelQuantity3::SourceDivergence,
            source_divergence,
            limits.source_divergence,
        )?;
        let mut solved =
            spectral::solve(op, source, &forcing, dt, limits.workspace_values, budget)?;
        let mut refs: [(&[f64], &[f64]); 2] = [(&[], &[]); 2];
        for (i, (u, p)) in solved.pairs.iter().enumerate() {
            refs[i] = (u, p);
        }
        let mut diagnostics = measure::assess(op, source, &refs[..s], &forcing, dt, budget)?;
        for (i, im) in solved.imaginary.iter().enumerate() {
            diagnostics.stages[i].velocity_imaginary = im[0];
            diagnostics.stages[i].pressure_imaginary = im[1];
        }
        limits.gate(&diagnostics)?;
        let (u, p) = solved.pairs.pop().expect("concrete endpoint");
        let candidate = ChannelFrame3 {
            pair: ChannelPair3 {
                velocity: op.velocity(u)?,
                pressure: op.pressure(p)?,
                time: times.stages[s - 1],
            },
            step: next_step,
        };
        let intermediate = if let Some((u, p)) = solved.pairs.pop() {
            Some(ChannelPair3 {
                velocity: op.velocity(u)?,
                pressure: op.pressure(p)?,
                time: times.stages[0],
            })
        } else {
            None
        };
        let receipt = ChannelReceipt3 {
            forcing,
            intermediate,
            timestep: dt,
            times,
            limits,
            diagnostics,
            operations: before - budget.remaining(),
            workspace_values: solved.workspace,
        };
        Ok(PreparedChannel3 {
            state: self,
            candidate,
            receipt,
        })
    }
}
