use super::*;

#[cfg(test)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CapturedTrial {
    Raw(usize),
    Refined(usize),
}
#[cfg(test)]
#[derive(Debug, Clone, Copy)]
pub(super) enum CapturedRefinement {
    Correction,
    Linear,
    Original,
}
#[cfg(test)]
pub(super) struct CapturedMeasurement<'a> {
    pub trial: CapturedTrial,
    pub diagnostics: &'a ChannelTransportDiagnostics3,
    pub previous_residual: f64,
    pub residual: [f64; 2],
    pub actual: f64,
    pub outgoing_cfl: [f64; 2],
    pub operations: u64,
    pub converged: bool,
}

#[cfg(test)]
pub(super) trait Capture {
    fn baseline(&mut self, source_cfl: f64, initial_residual: f64);
    fn solved(
        &mut self,
        trial: CapturedTrial,
        effective: &ChannelForcing3<'_>,
        pairs: &[(Vec<f64>, Vec<f64>)],
    );
    fn defect(
        &mut self,
        iteration: usize,
        momentum: &[Vec<f64>],
        divergence: &[Vec<f64>],
        linear: [f64; 2],
        continuity: [f64; 2],
    );
    fn compatibility(
        &mut self,
        iteration: usize,
        sum: [[f64; 2]; 2],
        first: [[f64; 2]; 2],
        inverse_normalization: f64,
    );
    fn correction(&mut self, iteration: usize, pairs: &[(Vec<f64>, Vec<f64>)]);
    fn refinement(&mut self, phase: CapturedRefinement, record: &ChannelTransportRefinement3);
    fn measured(&mut self, sample: CapturedMeasurement<'_>);
}

impl ChannelStokes3 {
    /// Admission is a conservative bound, not an upfront debit. Actual work
    /// spent on successful or refused iterations is never refunded.
    pub fn transport_cost(
        &self,
        method: ChannelMethod3,
        max_iterations: usize,
    ) -> Result<ChannelTransportCost3, Error> {
        if !(1..=12).contains(&max_iterations) {
            return Err(Error::Limits);
        }
        let linear = self.cost(method)?;
        let s = method.stages() as u64;
        let m = u64::try_from(self.face_count()).map_err(|_| ChannelError3::StorageOverflow)?;
        let n = u64::try_from(self.cells()).map_err(|_| ChannelError3::StorageOverflow)?;
        let h = (self.shape()[0] as u64)
            .checked_mul(self.shape()[2] as u64)
            .ok_or(ChannelError3::StorageOverflow)?;
        let e = if self.shape()[1] == 1 {
            m.checked_mul(2)
        } else {
            m.checked_mul(3).and_then(|v| v.checked_sub(h))
        }
        .ok_or(ChannelError3::StorageOverflow)?;
        let base = m
            .checked_mul(3 + 2 * s)
            .and_then(|v| n.checked_mul(s).and_then(|n| v.checked_add(n)))
            .ok_or(ChannelError3::StorageOverflow)?;
        let iteration = linear
            .worst_case_operations
            .checked_add(s.checked_mul(e).ok_or(ChannelError3::StorageOverflow)?)
            .and_then(|v| m.checked_mul(2 + 4 * s).and_then(|m| v.checked_add(m)))
            .and_then(|v| n.checked_mul(s).and_then(|n| v.checked_add(n)))
            .ok_or(ChannelError3::StorageOverflow)?;
        let operations = iteration
            .checked_mul(max_iterations as u64)
            .and_then(|v| v.checked_add(base))
            .ok_or(ChannelError3::StorageOverflow)?;
        let operations = operations
            .checked_add(refine::operations(self, method)?)
            .ok_or(ChannelError3::StorageOverflow)?;
        let workspace = linear
            .minimum_workspace_values
            .checked_add(refine::extra_workspace(self, method)?)
            .ok_or(ChannelError3::StorageOverflow)?;
        Ok(ChannelTransportCost3 {
            worst_case_operations: operations,
            minimum_workspace_values: workspace,
        })
    }
    fn transport_measurement_workspace(
        &self,
        method: ChannelMethod3,
        limit: usize,
    ) -> Result<(), Error> {
        let requested = self
            .face_count()
            .checked_add(self.cells())
            .and_then(|v| v.checked_mul(2 * method.stages()))
            .and_then(|v| v.checked_add(4096))
            .ok_or(ChannelError3::StorageOverflow)?;
        storage(requested, limit)?;
        Ok(())
    }
    /// Fresh original-source equations for any owned candidate; this grants no
    /// install authority, root certificate or field-error enclosure.
    #[allow(clippy::too_many_arguments)]
    pub fn measure_centered_backward_euler(
        &self,
        source: &ChannelVelocity3<'_>,
        velocity: &ChannelVelocity3<'_>,
        pressure: &ChannelPressure3<'_>,
        force: &ChannelAcceleration3<'_>,
        dt: f64,
        workspace_values: usize,
        budget: &mut ChannelBudget3,
    ) -> Result<ChannelTransportDiagnostics3, Error> {
        for owner in [
            source.operator,
            velocity.operator,
            pressure.operator,
            force.operator,
        ] {
            self.owner(owner)?;
        }
        timestep(dt)?;
        self.transport_measurement_workspace(ChannelMethod3::BackwardEuler, workspace_values)?;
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
    pub fn measure_centered_radau(
        &self,
        source: &ChannelVelocity3<'_>,
        stages: [(&ChannelVelocity3<'_>, &ChannelPressure3<'_>); 2],
        forcing: [&ChannelAcceleration3<'_>; 2],
        dt: f64,
        workspace_values: usize,
        budget: &mut ChannelBudget3,
    ) -> Result<ChannelTransportDiagnostics3, Error> {
        self.owner(source.operator)?;
        for i in 0..2 {
            self.owner(stages[i].0.operator)?;
            self.owner(stages[i].1.operator)?;
            self.owner(forcing[i].operator)?;
        }
        timestep(dt)?;
        self.transport_measurement_workspace(ChannelMethod3::RadauIIA, workspace_values)?;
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

impl ChannelTransportLimits3 {
    #[cfg(test)]
    pub(super) fn gate_captured(
        self,
        d: &ChannelTransportDiagnostics3,
        converged: bool,
    ) -> Result<(), Error> {
        self.gate(d, converged)
    }

    fn gate(self, d: &ChannelTransportDiagnostics3, converged: bool) -> Result<(), Error> {
        use ChannelQuantity3 as Q;
        use ChannelTransportQuantity3 as T;
        super::super::gate(
            None,
            Q::SourceDivergence,
            d.source_divergence,
            self.flow.source_divergence,
        )?;
        for (i, stage) in d.stages.iter().enumerate() {
            let f = &stage.flow;
            for (q, x, l) in [
                (Q::Divergence, f.maximum_divergence(), self.flow.divergence),
                (
                    Q::VelocityImaginary,
                    f.velocity_imaginary,
                    self.flow.velocity_imaginary,
                ),
                (
                    Q::PressureImaginary,
                    f.pressure_imaginary,
                    self.flow.pressure_imaginary,
                ),
                (Q::Gauge, f.pressure_gauge, 0.0),
                (
                    Q::Reconstruction,
                    f.reconstruction,
                    self.flow.reconstruction,
                ),
                (
                    Q::DerivativeRounding,
                    f.derivative_rounding,
                    self.flow.derivative_rounding,
                ),
            ] {
                super::super::gate(Some(i), q, x, l)?;
            }
            if converged {
                super::super::gate(
                    Some(i),
                    Q::Momentum,
                    f.maximum_momentum(),
                    self.flow.momentum,
                )?;
            }
            for wall_momentum in &f.work.wall_momentum {
                super::super::gate(
                    Some(i),
                    Q::WallMomentum,
                    maximum(wall_momentum),
                    self.flow.wall_momentum,
                )?;
            }
            check(
                Some(i),
                T::DivergenceInheritance,
                stage.divergence_inheritance,
                self.divergence_inheritance,
            )?;
            check(
                Some(i),
                T::ConvectionPairing,
                stage.work.convection_pairing_defect,
                self.convection_pairing,
            )?;
            check(
                Some(i),
                T::CutBalance,
                maximum(&stage.work.cut_balance),
                self.cut_balance,
            )?;
            check(
                Some(i),
                T::ResidualRounding,
                stage.residual_rounding,
                self.residual_rounding,
            )?;
        }
        let w = &d.work;
        check(
            None,
            T::DivergenceWork,
            w.absolute_divergence_work.max(w.divergence_work.abs()),
            self.absolute_divergence_work,
        )?;
        check(
            None,
            T::ConvectionPairing,
            w.convection_pairing_defect,
            self.convection_pairing,
        )?;
        for (q, x, l) in [
            (
                Q::PressureWork,
                w.absolute_pressure_work.max(w.pressure_work.abs()),
                self.flow.pressure_work,
            ),
            (
                Q::ExternalWork,
                w.absolute_external_work.max(w.external_work.abs()),
                self.flow.external_work,
            ),
            (Q::TemporalLoss, w.temporal_loss, self.flow.temporal_loss),
            (
                Q::ViscousLoss,
                w.interior_loss + w.wall_loss,
                self.flow.viscous_loss,
            ),
            (
                Q::MomentumBalance,
                maximum(&w.momentum_defect),
                self.flow.momentum_balance,
            ),
            (Q::WorkBalance, w.defect, self.flow.work_balance),
        ] {
            super::super::gate(None, q, x, l)?;
        }
        if converged {
            super::super::gate(
                None,
                Q::ResidualWork,
                w.absolute_residual_work.max(w.residual_work.abs()),
                self.flow.residual_work,
            )?;
        }
        Ok(())
    }
}

impl<'a> ChannelState3<'a> {
    pub fn prepare_centered_backward_euler<'s>(
        &'s mut self,
        force: ChannelAcceleration3<'a>,
        dt: f64,
        limits: ChannelTransportLimits3,
        budget: &mut ChannelBudget3,
    ) -> Result<PreparedChannelTransport3<'s, 'a>, Error> {
        self.prepare_centered(ChannelForcing3::BackwardEuler(force), dt, limits, budget)
    }
    /// Both stages are recomputed from fully lagged previous stages and freshly
    /// assessed against original u0/f. Observed halving is not a contraction,
    /// existence or uniqueness theorem; no iterate is installed.
    pub fn prepare_centered_radau<'s>(
        &'s mut self,
        one_third: ChannelAcceleration3<'a>,
        endpoint: ChannelAcceleration3<'a>,
        dt: f64,
        limits: ChannelTransportLimits3,
        budget: &mut ChannelBudget3,
    ) -> Result<PreparedChannelTransport3<'s, 'a>, Error> {
        self.prepare_centered(
            ChannelForcing3::RadauIIA {
                one_third,
                endpoint,
            },
            dt,
            limits,
            budget,
        )
    }
    fn prepare_centered<'s>(
        &'s mut self,
        forcing: ChannelForcing3<'a>,
        dt: f64,
        limits: ChannelTransportLimits3,
        budget: &mut ChannelBudget3,
    ) -> Result<PreparedChannelTransport3<'s, 'a>, Error> {
        #[cfg(not(test))]
        {
            self.prepare_centered_inner(forcing, dt, limits, budget)
        }
        #[cfg(test)]
        {
            self.prepare_centered_inner(forcing, dt, limits, budget, None)
        }
    }
    fn prepare_centered_inner<'s>(
        &'s mut self,
        forcing: ChannelForcing3<'a>,
        dt: f64,
        limits: ChannelTransportLimits3,
        budget: &mut ChannelBudget3,
        #[cfg(test)] mut capture: Option<&mut dyn Capture>,
    ) -> Result<PreparedChannelTransport3<'s, 'a>, Error> {
        limits.validate()?;
        let method = forcing.method();
        let s = method.stages();
        let op = self.current.velocity().operator;
        for i in 0..s {
            op.owner(forcing.at(i).expect("concrete stage").operator)?;
        }
        let next_step = self
            .current
            .step
            .checked_add(1)
            .ok_or(ChannelError3::Time)?;
        let (times, errors) = super::super::step::times(self.current.time(), method, dt)?;
        for (i, e) in errors.iter().enumerate() {
            if let Some(e) = e
                && e.exceeds(limits.flow.clock_error).map_err(clock_error)?
            {
                return Err(ChannelError3::Clock {
                    stage: i,
                    reading: e.reading,
                    limit: limits.flow.clock_error,
                }
                .into());
            }
        }
        let cost = op.transport_cost(method, limits.max_iterations)?;
        storage(cost.minimum_workspace_values, limits.flow.workspace_values)?;
        if budget.remaining() < cost.worst_case_operations {
            return Err(ChannelError3::WorkAdmission {
                required: cost.worst_case_operations,
                available: budget.remaining(),
            }
            .into());
        }
        budget.charge(0)?;
        let before = budget.remaining();
        let source = &self.current.velocity().values;
        let source_pressure = &self.current.pressure().values;
        let source_cfl = flux::cfl(op, source, dt, limits.outgoing_cfl, 0, None, budget)?;
        let baseline_refs = [(source.as_slice(), source_pressure.as_slice()); 2];
        let baseline = measure::assess(op, source, &baseline_refs[..s], &forcing, dt, budget)?;
        super::super::gate(
            None,
            ChannelQuantity3::SourceDivergence,
            baseline.source_divergence,
            limits.flow.source_divergence,
        )?;
        let initial_residual = baseline.residual();
        drop(baseline);
        #[cfg(test)]
        if let Some(tap) = &mut capture {
            tap.baseline(source_cfl, initial_residual);
        }
        let mut previous_residual = initial_residual;
        let mut refinement = None;
        let mut refinement_used = false;
        let mut workspace_values = 0;
        let mut previous: Option<Vec<(Vec<f64>, Vec<f64>)>> = None;
        let mut iterations = Vec::new();
        iterations
            .try_reserve_exact(limits.max_iterations)
            .map_err(|_| ChannelError3::Allocation)?;
        let extra = refine::extra_workspace(op, method)?;
        let spectral_limit = limits
            .flow
            .workspace_values
            .checked_sub(extra)
            .ok_or(ChannelError3::StorageOverflow)?;
        for iteration in 1..=limits.max_iterations {
            let mut effective = Vec::new();
            effective
                .try_reserve_exact(s)
                .map_err(|_| ChannelError3::Allocation)?;
            for i in 0..s {
                let iterate = previous
                    .as_ref()
                    .map_or(source.as_slice(), |p| p[i].0.as_slice());
                let values = flux::effective_force(
                    op,
                    iterate,
                    &forcing.at(i).expect("concrete stage").values,
                    budget,
                )?;
                effective.push(ChannelAcceleration3 {
                    operator: op,
                    values,
                });
            }
            drop(previous.take());
            let effective = if method == ChannelMethod3::BackwardEuler {
                ChannelForcing3::BackwardEuler(effective.pop().expect("BE force"))
            } else {
                let endpoint = effective.pop().expect("Radau endpoint force");
                let one_third = effective.pop().expect("Radau first force");
                ChannelForcing3::RadauIIA {
                    one_third,
                    endpoint,
                }
            };
            let mut solved =
                match spectral::solve(op, source, &effective, dt, spectral_limit, budget) {
                    Ok(solved) => solved,
                    Err(ChannelError3::Storage { requested, .. }) => {
                        return Err(ChannelError3::Storage {
                            requested: requested
                                .checked_add(extra)
                                .ok_or(ChannelError3::StorageOverflow)?,
                            limit: limits.flow.workspace_values,
                        }
                        .into());
                    }
                    Err(error) => return Err(error.into()),
                };
            workspace_values = workspace_values.max(
                solved
                    .workspace
                    .checked_add(extra)
                    .ok_or(ChannelError3::StorageOverflow)?,
            );
            #[cfg(test)]
            if let Some(tap) = &mut capture {
                tap.solved(CapturedTrial::Raw(iteration), &effective, &solved.pairs);
            }
            let mut refs: [(&[f64], &[f64]); 2] = [(&[], &[]); 2];
            let mut outgoing_cfl = [0.0; 2];
            for (i, (u, p)) in solved.pairs.iter().enumerate() {
                outgoing_cfl[i] =
                    flux::cfl(op, u, dt, limits.outgoing_cfl, iteration, Some(i), budget)?;
                refs[i] = (u, p);
            }
            let mut diagnostics = measure::assess(op, source, &refs[..s], &forcing, dt, budget)?;
            let mut residual = [0.0; 2];
            for (i, im) in solved.imaginary.iter().enumerate() {
                diagnostics.stages[i].flow.velocity_imaginary = im[0];
                diagnostics.stages[i].flow.pressure_imaginary = im[1];
                residual[i] = diagnostics.stages[i].maximum_momentum();
            }
            let mut actual = diagnostics.residual();
            let mut converged = actual <= limits.flow.momentum;
            #[cfg(test)]
            if let Some(tap) = &mut capture {
                tap.measured(CapturedMeasurement {
                    trial: CapturedTrial::Raw(iteration),
                    diagnostics: &diagnostics,
                    previous_residual,
                    residual,
                    actual,
                    outgoing_cfl,
                    operations: before - budget.remaining(),
                    converged,
                });
            }
            limits.gate(&diagnostics, converged)?;
            if !converged && actual > 0.5 * previous_residual && !refinement_used {
                refinement_used = true;
                let original_before = residual;
                drop(diagnostics);
                refs = [(&[], &[]); 2];
                let refinement_before = budget.remaining();
                let mut record = refine::apply(
                    op,
                    source,
                    &effective,
                    &mut solved,
                    residual,
                    dt,
                    iteration,
                    limits.flow.workspace_values,
                    budget,
                    #[cfg(test)]
                    &mut capture,
                )?;
                workspace_values = workspace_values.max(record.workspace_values);
                #[cfg(test)]
                if let Some(tap) = &mut capture {
                    tap.solved(CapturedTrial::Refined(iteration), &effective, &solved.pairs);
                }
                for (i, (u, p)) in solved.pairs.iter().enumerate() {
                    outgoing_cfl[i] =
                        flux::cfl(op, u, dt, limits.outgoing_cfl, iteration, Some(i), budget)?;
                    refs[i] = (u, p);
                }
                diagnostics = measure::assess(op, source, &refs[..s], &forcing, dt, budget)?;
                for (i, im) in solved.imaginary.iter().enumerate() {
                    diagnostics.stages[i].flow.velocity_imaginary = im[0];
                    diagnostics.stages[i].flow.pressure_imaginary = im[1];
                    residual[i] = diagnostics.stages[i].maximum_momentum();
                }
                actual = diagnostics.residual();
                converged = actual <= limits.flow.momentum;
                record.original_before = original_before;
                record.original_after = residual;
                record.outgoing_cfl = outgoing_cfl;
                record.operations = refinement_before - budget.remaining();
                #[cfg(test)]
                if let Some(tap) = &mut capture {
                    tap.refinement(CapturedRefinement::Original, &record);
                    tap.measured(CapturedMeasurement {
                        trial: CapturedTrial::Refined(iteration),
                        diagnostics: &diagnostics,
                        previous_residual,
                        residual,
                        actual,
                        outgoing_cfl,
                        operations: before - budget.remaining(),
                        converged,
                    });
                }
                limits.gate(&diagnostics, converged)?;
                refinement = Some(record);
            }
            drop(effective);
            iterations.push(ChannelTransportIteration3 {
                iteration,
                residual,
                outgoing_cfl,
                operations: before - budget.remaining(),
            });
            if converged {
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
                let receipt = ChannelTransportReceipt3 {
                    forcing,
                    intermediate,
                    timestep: dt,
                    times,
                    limits,
                    cost,
                    initial_residual,
                    source_cfl,
                    iterations,
                    diagnostics,
                    refinement,
                    operations: before - budget.remaining(),
                    workspace_values,
                };
                return Ok(PreparedChannelTransport3 {
                    state: self,
                    candidate,
                    receipt,
                });
            }
            if actual > 0.5 * previous_residual {
                return Err(Error::Noncontraction {
                    iteration,
                    previous: previous_residual,
                    actual,
                });
            }
            previous_residual = actual;
            previous = Some(solved.pairs);
        }
        Err(Error::Iterations {
            iterations: limits.max_iterations,
            residual: previous_residual,
        })
    }

    #[cfg(test)]
    pub(super) fn prepare_centered_captured<'s>(
        &'s mut self,
        forcing: ChannelForcing3<'a>,
        dt: f64,
        limits: ChannelTransportLimits3,
        budget: &mut ChannelBudget3,
        capture: &mut dyn Capture,
    ) -> Result<PreparedChannelTransport3<'s, 'a>, Error> {
        self.prepare_centered_inner(forcing, dt, limits, budget, Some(capture))
    }
}
