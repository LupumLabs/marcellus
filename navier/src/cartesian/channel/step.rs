//! Ownership and installation of a checked complete backward-Euler pair.

use super::{
    Channel2, ChannelCheckBudget, ChannelCheckConclusion, ChannelCheckError, ChannelCheckLimits,
    ChannelHistory, ChannelStep, ChannelStepEvidence, ChannelVelocity,
};

/// Finite cell-ordered kinematic endpoint pressure in m²/s², bound to a channel.
///
/// The nominal reference has zero mean. Admission preserves every supplied word;
/// the checker charges the actual mean instead of silently centering it. This is
/// distinct from the cell-zero projection potential in m²/s.
#[derive(Debug)]
pub struct ChannelEndpointPressure<'a> {
    channel: &'a Channel2,
    values: Vec<f64>,
}

impl Channel2 {
    pub fn endpoint_pressure(
        &self,
        values: Vec<f64>,
    ) -> Result<ChannelEndpointPressure<'_>, ChannelCheckError> {
        if values.len() != self.grid().cells() {
            return Err(ChannelCheckError::Shape);
        }
        if values.iter().any(|value| !value.is_finite()) {
            return Err(ChannelCheckError::Nonfinite);
        }
        Ok(ChannelEndpointPressure {
            channel: self,
            values,
        })
    }
}

impl<'a> ChannelEndpointPressure<'a> {
    pub fn channel(&self) -> &'a Channel2 {
        self.channel
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
}

/// A complete retained velocity-pressure pair at one physical endpoint.
#[derive(Debug)]
pub struct ChannelEndpoint<'a> {
    velocity: ChannelVelocity<'a>,
    pressure: ChannelEndpointPressure<'a>,
    time: f64,
    step_id: u64,
}

impl<'a> ChannelEndpoint<'a> {
    pub fn velocity(&self) -> &ChannelVelocity<'a> {
        &self.velocity
    }
    pub fn pressure(&self) -> &ChannelEndpointPressure<'a> {
        &self.pressure
    }
    pub fn time(&self) -> f64 {
        self.time
    }
    pub fn step_id(&self) -> u64 {
        self.step_id
    }
}

/// Current channel endpoint and the previous complete pair retained by BE commit.
///
/// Initialization admits data without certifying its physical provenance. Each
/// preparation uses this owner's actual current velocity as the BE source;
/// callers cannot supply substitute history or replace a prepared candidate.
#[derive(Debug)]
pub struct ChannelState<'a> {
    current: ChannelEndpoint<'a>,
    previous: Option<ChannelEndpoint<'a>>,
}

/// RMS tolerances and representation limits selected before preparation.
#[derive(Debug, Clone, Copy)]
pub struct ChannelStepPolicy {
    velocity_rms: f64,
    pressure_rms: f64,
    limits: ChannelCheckLimits,
}

impl ChannelStepPolicy {
    pub fn new(
        velocity_rms: f64,
        pressure_rms: f64,
        limits: ChannelCheckLimits,
    ) -> Result<Self, ChannelCheckError> {
        if [velocity_rms, pressure_rms]
            .into_iter()
            .any(|value| !value.is_finite() || value < 0.0)
        {
            return Err(ChannelCheckError::Parameter);
        }
        Ok(Self {
            velocity_rms,
            pressure_rms,
            limits,
        })
    }
    pub fn velocity_rms(self) -> f64 {
        self.velocity_rms
    }
    pub fn pressure_rms(self) -> f64 {
        self.pressure_rms
    }
    pub fn limits(self) -> ChannelCheckLimits {
        self.limits
    }
}

/// Owned untrusted candidate pair, endpoint force and physical timestep.
///
/// Bundling these inputs does not accept them. [ChannelState::prepare] admits
/// their owners, shape, finite force and positive timestep, then checks against
/// the state's actual current velocity and immutable channel model.
#[derive(Debug)]
pub struct ChannelStepProposal<'a> {
    velocity: ChannelVelocity<'a>,
    pressure: ChannelEndpointPressure<'a>,
    force: Vec<f64>,
    timestep: f64,
}

impl<'a> ChannelStepProposal<'a> {
    pub fn new(
        velocity: ChannelVelocity<'a>,
        pressure: ChannelEndpointPressure<'a>,
        force: Vec<f64>,
        timestep: f64,
    ) -> Self {
        Self {
            velocity,
            pressure,
            force,
            timestep,
        }
    }
    pub fn velocity(&self) -> &ChannelVelocity<'a> {
        &self.velocity
    }
    pub fn pressure(&self) -> &ChannelEndpointPressure<'a> {
        &self.pressure
    }
    pub fn force(&self) -> &[f64] {
        &self.force
    }
    pub fn timestep(&self) -> f64 {
        self.timestep
    }
}

#[derive(Debug, thiserror::Error)]
pub enum ChannelStepError {
    #[error(transparent)]
    Check(#[from] ChannelCheckError),
    #[error("channel physical time must be finite and nonnegative")]
    Time,
    #[error("channel timestep does not advance physical time finitely")]
    TimeAdvance,
    #[error("channel step id is exhausted")]
    StepId,
    /// Completed numerical evidence is retained, but no commit capability exists.
    #[error("channel candidate check concluded {conclusion:?}")]
    NotAccepted {
        conclusion: ChannelCheckConclusion,
        evidence: Box<ChannelStepEvidence>,
    },
}

/// Exclusive capability to install the identical accepted complete pair.
///
/// Dropping it cancels installation; all state and history words remain unchanged
/// and checker work stays spent. All accessors are immutable. Acceptance has the
/// conditional nominal finite-model scope of [ChannelStepEvidence].
///
/// ```compile_fail,E0506
/// use navier::cartesian::{ChannelState, PreparedChannelStep};
/// fn replace<'s, 'a>(
///     state: &'s mut ChannelState<'a>,
///     replacement: ChannelState<'a>,
///     prepare: impl FnOnce(&'s mut ChannelState<'a>) -> PreparedChannelStep<'s, 'a>,
/// ) {
///     let prepared = prepare(state);
///     *state = replacement;
///     prepared.commit();
/// }
/// ```
#[derive(Debug)]
#[must_use = "drop cancels installation; commit installs the checked complete pair"]
pub struct PreparedChannelStep<'s, 'a> {
    state: &'s mut ChannelState<'a>,
    candidate: ChannelEndpoint<'a>,
    force: Vec<f64>,
    timestep: f64,
    policy: ChannelStepPolicy,
    evidence: ChannelStepEvidence,
}

/// Committed evidence bound to current and previous endpoints and retained force.
///
/// Its immutable state borrow prevents history from advancing while this receipt
/// is retained. Drop the outcome before preparing another mutable step. No
/// continuum, temporal-truncation or global-trajectory claim is introduced.
///
/// ```compile_fail,E0506
/// use navier::cartesian::{ChannelState, PreparedChannelStep};
/// fn replace<'s, 'a>(
///     state: &'s mut ChannelState<'a>,
///     replacement: ChannelState<'a>,
///     prepare: impl FnOnce(&'s mut ChannelState<'a>) -> PreparedChannelStep<'s, 'a>,
/// ) {
///     let outcome = prepare(state).commit();
///     *state = replacement;
///     let _ = outcome.receipt().target();
/// }
/// ```
#[derive(Debug)]
pub struct ChannelStepReceipt<'s, 'a> {
    state: &'s ChannelState<'a>,
    force: Vec<f64>,
    timestep: f64,
    policy: ChannelStepPolicy,
    evidence: ChannelStepEvidence,
}

#[derive(Debug)]
pub struct ChannelStepOutcome<'s, 'a> {
    receipt: ChannelStepReceipt<'s, 'a>,
}

impl<'a> ChannelState<'a> {
    pub fn new(
        velocity: ChannelVelocity<'a>,
        pressure: ChannelEndpointPressure<'a>,
        time: f64,
    ) -> Result<Self, ChannelStepError> {
        if !std::ptr::eq(velocity.channel(), pressure.channel()) {
            return Err(ChannelCheckError::Owner.into());
        }
        if !time.is_finite() || time < 0.0 {
            return Err(ChannelStepError::Time);
        }
        Ok(Self {
            current: ChannelEndpoint {
                velocity,
                pressure,
                time,
                step_id: 0,
            },
            previous: None,
        })
    }
    pub fn channel(&self) -> &'a Channel2 {
        self.current.velocity.channel()
    }
    pub fn current(&self) -> &ChannelEndpoint<'a> {
        &self.current
    }
    pub fn previous(&self) -> Option<&ChannelEndpoint<'a>> {
        self.previous.as_ref()
    }

    /// Check one owned untrusted pair against actual current BE history.
    ///
    /// Force is the retained endpoint acceleration in face order, in m/s². The
    /// positive finite timestep is used directly by the checker; it is never
    /// reconstructed by subtracting rounded endpoint times. The binary64 clock
    /// must advance strictly and finitely. Refusal preserves both history pairs.
    /// Optional witness refusal can still yield an accepted scalar decision and
    /// remains visible in the evidence; spent work is never refunded.
    pub fn prepare(
        &mut self,
        proposal: ChannelStepProposal<'a>,
        policy: ChannelStepPolicy,
        budget: &mut ChannelCheckBudget,
        momentum_witness: Option<&[f64]>,
    ) -> Result<PreparedChannelStep<'_, 'a>, ChannelStepError> {
        let ChannelStepProposal {
            velocity,
            pressure,
            force,
            timestep,
        } = proposal;
        if !std::ptr::eq(self.channel(), velocity.channel())
            || !std::ptr::eq(self.channel(), pressure.channel())
        {
            return Err(ChannelCheckError::Owner.into());
        }
        if !timestep.is_finite() || timestep <= 0.0 {
            return Err(ChannelCheckError::Parameter.into());
        }
        let time = self.current.time + timestep;
        if !time.is_finite() || time <= self.current.time {
            return Err(ChannelStepError::TimeAdvance);
        }
        let step_id = self
            .current
            .step_id
            .checked_add(1)
            .ok_or(ChannelStepError::StepId)?;
        let candidate = ChannelEndpoint {
            velocity,
            pressure,
            time,
            step_id,
        };
        let evidence = {
            let target = ChannelStep::new(
                &candidate.velocity,
                candidate.pressure.as_slice(),
                ChannelHistory::BackwardEuler {
                    previous: &self.current.velocity,
                },
                &force,
                timestep,
            )?;
            target
                .check(
                    policy.velocity_rms,
                    policy.pressure_rms,
                    policy.limits,
                    budget,
                    momentum_witness,
                )?
                .into_evidence()
        };
        let conclusion = evidence.conclusion();
        if conclusion != ChannelCheckConclusion::Accepted {
            return Err(ChannelStepError::NotAccepted {
                conclusion,
                evidence: Box::new(evidence),
            });
        }
        Ok(PreparedChannelStep {
            state: self,
            candidate,
            force,
            timestep,
            policy,
            evidence,
        })
    }
}

impl<'s, 'a> PreparedChannelStep<'s, 'a> {
    pub fn candidate(&self) -> &ChannelEndpoint<'a> {
        &self.candidate
    }
    pub fn source(&self) -> &ChannelEndpoint<'a> {
        &self.state.current
    }
    pub fn force(&self) -> &[f64] {
        &self.force
    }
    pub fn timestep(&self) -> f64 {
        self.timestep
    }
    pub fn policy(&self) -> ChannelStepPolicy {
        self.policy
    }
    pub fn evidence(&self) -> &ChannelStepEvidence {
        &self.evidence
    }
    pub fn target(&self) -> ChannelStep<'_> {
        ChannelStep::new(
            &self.candidate.velocity,
            self.candidate.pressure.as_slice(),
            ChannelHistory::BackwardEuler {
                previous: &self.state.current.velocity,
            },
            &self.force,
            self.timestep,
        )
        .expect("private prepared channel-step invariants")
    }

    /// Move the already checked pair into current state; no solve, check or
    /// candidate replacement occurs. The previous complete pair advances together.
    pub fn commit(self) -> ChannelStepOutcome<'s, 'a> {
        let previous = std::mem::replace(&mut self.state.current, self.candidate);
        self.state.previous = Some(previous);
        ChannelStepOutcome {
            receipt: ChannelStepReceipt {
                state: self.state,
                force: self.force,
                timestep: self.timestep,
                policy: self.policy,
                evidence: self.evidence,
            },
        }
    }
}

impl<'a> ChannelStepReceipt<'_, 'a> {
    pub fn current(&self) -> &ChannelEndpoint<'a> {
        &self.state.current
    }
    /// The exact old installed pair, now retained as the state's previous pair.
    pub fn source(&self) -> &ChannelEndpoint<'a> {
        self.state
            .previous
            .as_ref()
            .expect("private committed channel-step history invariant")
    }
    pub fn force(&self) -> &[f64] {
        &self.force
    }
    pub fn timestep(&self) -> f64 {
        self.timestep
    }
    pub fn policy(&self) -> ChannelStepPolicy {
        self.policy
    }
    pub fn evidence(&self) -> &ChannelStepEvidence {
        &self.evidence
    }
    pub fn target(&self) -> ChannelStep<'_> {
        ChannelStep::new(
            &self.current().velocity,
            self.current().pressure.as_slice(),
            ChannelHistory::BackwardEuler {
                previous: &self.source().velocity,
            },
            &self.force,
            self.timestep,
        )
        .expect("private committed channel-step invariants")
    }
}

impl<'a> ChannelStepOutcome<'_, 'a> {
    pub fn current(&self) -> &ChannelEndpoint<'a> {
        self.receipt.current()
    }
    /// The exact old installed pair, retained in complete BE history.
    pub fn source(&self) -> &ChannelEndpoint<'a> {
        self.receipt.source()
    }
    pub fn receipt(&self) -> &ChannelStepReceipt<'_, 'a> {
        &self.receipt
    }
}
