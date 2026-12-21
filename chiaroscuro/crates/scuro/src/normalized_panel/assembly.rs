use std::mem;

use crate::{
    EconomicTimeCoordinate, FxNormalizationProfileAt, FxNormalizedObservation,
    FxProfileObservationDisposition, InitialUsdNormalizationProfileAt, Money,
    ProfileObservationDisposition, VendorFundamentalsAt,
};

use super::{
    AppliedPanelCollision, NormalizedFxProvenance, NormalizedObservation,
    NormalizedObservationCoordinate, NormalizedObservationProvenance, NormalizedPanel,
    NormalizedPanelError, PanelCollisionKind, PanelCollisionPolicy, PanelObservationError,
};

pub(super) fn assemble(
    profile: InitialUsdNormalizationProfileAt<'_>,
    inputs: &[&VendorFundamentalsAt<'_>],
    maximum_provenance_bytes: usize,
) -> Result<(Vec<NormalizedObservation>, usize), NormalizedPanelError> {
    let (mut candidates, retained_provenance_bytes) =
        collect_candidates(profile, inputs, maximum_provenance_bytes)?;
    candidates.sort_unstable_by(|left, right| {
        left.coordinate
            .cmp(&right.coordinate)
            .then_with(|| left.provenance.source.cmp(&right.provenance.source))
    });
    let observations = resolve_candidates(|coord| profile.collision_policy(coord), &candidates)?;
    Ok((observations, retained_provenance_bytes))
}

pub(super) fn assemble_fx(
    profile: FxNormalizationProfileAt<'_>,
    inputs: &[&VendorFundamentalsAt<'_>],
    maximum_provenance_bytes: usize,
) -> Result<(Vec<NormalizedObservation>, usize), NormalizedPanelError> {
    let (mut candidates, retained_provenance_bytes) =
        collect_fx_candidates(profile, inputs, maximum_provenance_bytes)?;
    candidates.sort_unstable_by(|left, right| {
        left.coordinate
            .cmp(&right.coordinate)
            .then_with(|| left.provenance.source.cmp(&right.provenance.source))
    });
    let observations = resolve_candidates(|coord| profile.collision_policy(coord), &candidates)?;
    Ok((observations, retained_provenance_bytes))
}

struct Candidate {
    coordinate: NormalizedObservationCoordinate,
    value: Money,
    provenance: NormalizedObservationProvenance,
}

fn collect_candidates(
    profile: InitialUsdNormalizationProfileAt<'_>,
    inputs: &[&VendorFundamentalsAt<'_>],
    maximum_provenance_bytes: usize,
) -> Result<(Vec<Candidate>, usize), NormalizedPanelError> {
    collect_candidates_with(inputs, maximum_provenance_bytes, |observation, source| {
        let disposition = profile.disposition_for(observation).map_err(|error| {
            NormalizedPanelError::Observation {
                source_coordinate: Box::new(source.clone()),
                error: Box::new(PanelObservationError::Disposition(Box::new(error))),
            }
        })?;
        let ProfileObservationDisposition::Mapped(mapped) = disposition else {
            return Ok(None);
        };
        let resolved = mapped
            .resolve_usd()
            .map_err(|error| NormalizedPanelError::Observation {
                source_coordinate: Box::new(source.clone()),
                error: Box::new(PanelObservationError::Normalization(Box::new(error))),
            })?;
        Ok(Some(Candidate::from_resolved(
            observation,
            source,
            &resolved,
        )))
    })
}

fn collect_fx_candidates(
    profile: FxNormalizationProfileAt<'_>,
    inputs: &[&VendorFundamentalsAt<'_>],
    maximum_provenance_bytes: usize,
) -> Result<(Vec<Candidate>, usize), NormalizedPanelError> {
    collect_candidates_with(inputs, maximum_provenance_bytes, |observation, source| {
        let disposition = profile.disposition_for(observation).map_err(|error| {
            NormalizedPanelError::Observation {
                source_coordinate: Box::new(source.clone()),
                error: Box::new(PanelObservationError::Disposition(Box::new(error))),
            }
        })?;
        let FxProfileObservationDisposition::Mapped(mapped) = disposition else {
            return Ok(None);
        };
        let resolved =
            mapped
                .resolve_canonical()
                .map_err(|error| NormalizedPanelError::Observation {
                    source_coordinate: Box::new(source.clone()),
                    error: Box::new(PanelObservationError::FxNormalization(Box::new(error))),
                })?;
        Ok(Some(Candidate::from_fx_resolved(
            observation,
            source,
            &resolved,
        )))
    })
}

fn collect_candidates_with(
    inputs: &[&VendorFundamentalsAt<'_>],
    maximum_provenance_bytes: usize,
    mut normalize: impl FnMut(
        crate::VendorStatementObservation<'_>,
        EconomicTimeCoordinate,
    ) -> Result<Option<Candidate>, NormalizedPanelError>,
) -> Result<(Vec<Candidate>, usize), NormalizedPanelError> {
    let mut source_observations = 0usize;
    let mut candidates = Vec::new();
    let mut retained_bytes = mem::size_of::<NormalizedPanel>();
    for input in inputs {
        for statement in input.statements() {
            for observation in statement.bound_observations() {
                source_observations = source_observations.checked_add(1).ok_or(
                    NormalizedPanelError::TooManySourceObservations {
                        maximum: NormalizedPanel::MAX_SOURCE_OBSERVATIONS,
                    },
                )?;
                if source_observations > NormalizedPanel::MAX_SOURCE_OBSERVATIONS {
                    return Err(NormalizedPanelError::TooManySourceObservations {
                        maximum: NormalizedPanel::MAX_SOURCE_OBSERVATIONS,
                    });
                }
                let source = EconomicTimeCoordinate::for_observation(observation);
                let Some(candidate) = normalize(observation, source)? else {
                    continue;
                };
                if candidates.len() == NormalizedPanel::MAX_OBSERVATIONS {
                    return Err(NormalizedPanelError::TooManyObservations {
                        maximum: NormalizedPanel::MAX_OBSERVATIONS,
                    });
                }
                retained_bytes = retained_bytes
                    .checked_add(candidate.provenance.retained_bytes())
                    .filter(|bytes| *bytes <= maximum_provenance_bytes)
                    .ok_or(NormalizedPanelError::TooManyProvenanceBytes {
                        maximum: maximum_provenance_bytes,
                    })?;
                candidates.push(candidate);
            }
        }
    }
    Ok((candidates, retained_bytes))
}

impl Candidate {
    fn from_resolved(
        observation: crate::VendorStatementObservation<'_>,
        source: EconomicTimeCoordinate,
        resolved: &crate::InitialUsdObservation<'_, '_>,
    ) -> Self {
        let binding = resolved.binding();
        let amount = resolved.amount();
        let resolution = amount.source().resolution();
        let resolved_time = binding.resolved_time();
        let mapped = resolved_time.mapped_observation();
        Self {
            coordinate: NormalizedObservationCoordinate::new(
                binding.firm().clone(),
                mapped.mapping().analytical_metric().clone(),
                observation.statement().periodicity(),
                resolved_time.time(),
            ),
            value: amount.money(),
            provenance: NormalizedObservationProvenance {
                source,
                observed_at: observation.statement().source().observed_at(),
                period_kind: observation.period().kind(),
                mapping: mapped.mapping().clone(),
                economic_time_revision: resolved_time.revision().clone(),
                entity_binding_id: binding.id().clone(),
                entity_binding_revision: binding.revision().clone(),
                currency_coordinate: resolution.coordinate().clone(),
                currency_revision: resolution.revision().clone(),
                fx_conversion: None,
            },
        }
    }

    fn from_fx_resolved(
        observation: crate::VendorStatementObservation<'_>,
        source: EconomicTimeCoordinate,
        resolved: &FxNormalizedObservation<'_, '_>,
    ) -> Self {
        let binding = resolved.binding();
        let amount = resolved.amount();
        let resolution = amount.source().resolution();
        let resolved_time = binding.resolved_time();
        let mapped = resolved_time.mapped_observation();
        let fx_conversion = amount.applied_fx().map(|applied| {
            let selected_rate = applied.selected_rate();
            Box::new(NormalizedFxProvenance {
                coordinate: selected_rate.coordinate().clone(),
                revision: selected_rate.revision().clone(),
                source_amount: applied.source().money(),
            })
        });
        Self {
            coordinate: NormalizedObservationCoordinate::new(
                binding.firm().clone(),
                mapped.mapping().analytical_metric().clone(),
                observation.statement().periodicity(),
                resolved_time.time(),
            ),
            value: amount.money(),
            provenance: NormalizedObservationProvenance {
                source,
                observed_at: observation.statement().source().observed_at(),
                period_kind: observation.period().kind(),
                mapping: mapped.mapping().clone(),
                economic_time_revision: resolved_time.revision().clone(),
                entity_binding_id: binding.id().clone(),
                entity_binding_revision: binding.revision().clone(),
                currency_coordinate: resolution.coordinate().clone(),
                currency_revision: resolution.revision().clone(),
                fx_conversion,
            },
        }
    }
}

fn resolve_candidates<'policy>(
    collision_policy: impl Fn(&NormalizedObservationCoordinate) -> Option<&'policy PanelCollisionPolicy>,
    candidates: &[Candidate],
) -> Result<Vec<NormalizedObservation>, NormalizedPanelError> {
    let mut observations = Vec::with_capacity(candidates.len());
    let mut start = 0;
    while start < candidates.len() {
        let coordinate = candidates[start].coordinate.clone();
        let end = candidates[start..]
            .partition_point(|candidate| candidate.coordinate == coordinate)
            + start;
        let group = &candidates[start..end];
        if let Some(duplicate) = group
            .windows(2)
            .find(|pair| pair[0].provenance.source == pair[1].provenance.source)
        {
            return Err(NormalizedPanelError::DuplicateNormalizedSource {
                coordinate: Box::new(coordinate),
                exact_source: Box::new(duplicate[0].provenance.source.clone()),
            });
        }
        if group.len() == 1 {
            if let Some(policy) = collision_policy(&coordinate)
                && policy.kind() == PanelCollisionKind::Sum
            {
                validate_sum_sources(&coordinate, policy, &[&group[0].provenance.source])?;
            }
            observations.push(NormalizedObservation {
                coordinate,
                value: group[0].value,
                resolution: AppliedPanelCollision::Unique,
                selected_source: Some(0),
                provenance: vec![group[0].provenance.clone()].into_boxed_slice(),
            });
            start = end;
            continue;
        }
        observations.push(resolve_collision(
            collision_policy(&coordinate),
            coordinate,
            group,
        )?);
        start = end;
    }
    Ok(observations)
}

fn resolve_collision(
    policy: Option<&PanelCollisionPolicy>,
    coordinate: NormalizedObservationCoordinate,
    group: &[Candidate],
) -> Result<NormalizedObservation, NormalizedPanelError> {
    let policy = policy.ok_or_else(|| NormalizedPanelError::UnresolvedCollision {
        coordinate: Box::new(coordinate.clone()),
        sources: group.len(),
    })?;
    let actual_sources = group
        .iter()
        .map(|candidate| &candidate.provenance.source)
        .collect::<Vec<_>>();
    match policy.kind() {
        PanelCollisionKind::Precedence => {
            let selected = select_precedence(&coordinate, policy, &actual_sources)?;
            Ok(NormalizedObservation {
                coordinate,
                value: group[selected].value,
                resolution: AppliedPanelCollision::Precedence,
                selected_source: Some(selected),
                provenance: candidate_provenance(group),
            })
        }
        PanelCollisionKind::Sum => {
            validate_sum_sources(&coordinate, policy, &actual_sources)?;
            let value = Money::checked_sum(
                group[0].value,
                group[1..].iter().map(|candidate| candidate.value),
            )
            .map_err(|error| NormalizedPanelError::Aggregation {
                coordinate: Box::new(coordinate.clone()),
                error,
            })?;
            Ok(NormalizedObservation {
                coordinate,
                value,
                resolution: AppliedPanelCollision::Sum,
                selected_source: None,
                provenance: candidate_provenance(group),
            })
        }
    }
}

fn validate_sum_sources(
    coordinate: &NormalizedObservationCoordinate,
    policy: &PanelCollisionPolicy,
    actual_sources: &[&EconomicTimeCoordinate],
) -> Result<(), NormalizedPanelError> {
    if let Some(unexpected) = actual_sources
        .iter()
        .find(|source| !policy.sources().any(|candidate| candidate == **source))
    {
        return Err(NormalizedPanelError::CollisionSourceNotAuthorized {
            coordinate: Box::new(coordinate.clone()),
            exact_source: Box::new((*unexpected).clone()),
        });
    }
    if let Some(missing) = policy
        .sources()
        .find(|source| !actual_sources.contains(source))
    {
        return Err(NormalizedPanelError::CollisionSourceMissing {
            coordinate: Box::new(coordinate.clone()),
            exact_source: Box::new(missing.clone()),
        });
    }
    Ok(())
}

fn select_precedence(
    coordinate: &NormalizedObservationCoordinate,
    policy: &PanelCollisionPolicy,
    actual_sources: &[&EconomicTimeCoordinate],
) -> Result<usize, NormalizedPanelError> {
    if let Some(unauthorized) = actual_sources
        .iter()
        .find(|source| !policy.sources().any(|candidate| candidate == **source))
    {
        return Err(NormalizedPanelError::CollisionSourceNotAuthorized {
            coordinate: Box::new(coordinate.clone()),
            exact_source: Box::new((*unauthorized).clone()),
        });
    }
    policy
        .sources()
        .find_map(|source| {
            actual_sources
                .binary_search_by(|actual| actual.cmp(&source))
                .ok()
        })
        .ok_or_else(|| NormalizedPanelError::CollisionSourceNotAuthorized {
            coordinate: Box::new(coordinate.clone()),
            exact_source: Box::new(actual_sources[0].clone()),
        })
}

fn candidate_provenance(group: &[Candidate]) -> Box<[NormalizedObservationProvenance]> {
    group
        .iter()
        .map(|candidate| candidate.provenance.clone())
        .collect::<Vec<_>>()
        .into_boxed_slice()
}
