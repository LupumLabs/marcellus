use std::fmt;

use crate::{
    EconomicTime, EconomicValidity, FirmId, KnowledgeTime, ResolvedEconomicTime, VendorEntityKey,
    VendorId,
};

use super::{
    EntityBindingId, EntityBindingPayload, EntityBindingRevision, EntityBindingSelection,
    EntityBindingStream, EntityBindings,
};

pub(super) fn resolve<'bindings, 'profile, 'observation>(
    registry: &'bindings EntityBindings,
    resolved_time: ResolvedEconomicTime<'profile, 'observation>,
) -> Result<ResolvedEntityBinding<'bindings, 'profile, 'observation>, EntityBindingResolutionError>
{
    let observation = resolved_time.mapped_observation().observation();
    let vendor = observation.statement().source().vendor();
    let entity = observation.statement().source().entity();
    let as_of = resolved_time.as_of();
    let contains = |validity: EconomicValidity| match resolved_time.time() {
        EconomicTime::Instant { date } => validity.contains_date(date),
        EconomicTime::Duration { period } => {
            validity.contains_closed_period(period.start(), period.end())
        }
    };
    let mut resolved: Option<ResolvedEntityBinding<'bindings, 'profile, 'observation>> = None;
    for stream in registry.streams_for(vendor, entity) {
        let EntityBindingSelection::Available(selected) = stream.latest_known_at(as_of) else {
            continue;
        };
        let EntityBindingPayload::Bind { firm, validity } = selected.revision().payload() else {
            continue;
        };
        if !contains(*validity) {
            continue;
        }
        if let Some(previous) = resolved {
            return Err(EntityBindingResolutionError::Conflicting {
                first: previous.id().clone(),
                second: stream.id().clone(),
            });
        }
        resolved = Some(ResolvedEntityBinding {
            stream,
            revision: selected.revision(),
            firm,
            validity: *validity,
            resolved_time,
        });
    }
    resolved.ok_or(EntityBindingResolutionError::Missing)
}

/// A unique latest-known entity binding for one economic coordinate.
#[derive(Clone, Copy)]
pub struct ResolvedEntityBinding<'bindings, 'profile, 'observation> {
    stream: &'bindings EntityBindingStream,
    revision: &'bindings EntityBindingRevision,
    firm: &'bindings FirmId,
    validity: EconomicValidity,
    resolved_time: ResolvedEconomicTime<'profile, 'observation>,
}

impl fmt::Debug for ResolvedEntityBinding<'_, '_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ResolvedEntityBinding")
            .field("vendor", &self.stream.vendor())
            .field("entity", &self.stream.entity())
            .field("id", &self.stream.id())
            .field("revision", &self.revision)
            .field("resolved_time", &self.resolved_time)
            .field("as_of", &self.as_of())
            .finish()
    }
}

impl<'bindings, 'profile, 'observation> ResolvedEntityBinding<'bindings, 'profile, 'observation> {
    #[must_use]
    pub const fn vendor(self) -> &'bindings VendorId {
        self.stream.vendor()
    }

    #[must_use]
    pub const fn entity(self) -> &'bindings VendorEntityKey {
        self.stream.entity()
    }

    #[must_use]
    pub const fn id(self) -> &'bindings EntityBindingId {
        self.stream.id()
    }

    #[must_use]
    pub const fn revision(self) -> &'bindings EntityBindingRevision {
        self.revision
    }

    #[must_use]
    pub const fn firm(self) -> &'bindings FirmId {
        self.firm
    }

    #[must_use]
    pub const fn validity(self) -> EconomicValidity {
        self.validity
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.resolved_time.as_of()
    }

    #[must_use]
    pub const fn resolved_time(self) -> ResolvedEconomicTime<'profile, 'observation> {
        self.resolved_time
    }
}

/// Why one economic coordinate did not resolve to one entity binding.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum EntityBindingResolutionError {
    #[error("no entity binding applies at the requested cutoff and economic coordinate")]
    Missing,
    #[error("entity-binding streams {first:?} and {second:?} both apply")]
    Conflicting {
        first: EntityBindingId,
        second: EntityBindingId,
    },
}
