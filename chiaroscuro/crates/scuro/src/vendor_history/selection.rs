use std::fmt;

use super::VendorFundamentalsHistory;
use crate::vendor_fundamentals::vendor_view_order;
use crate::{
    KnowledgeTime, VendorEntityKey, VendorFundamentals, VendorId, VendorPeriodicity,
    VendorStatement, VendorStatementKind,
};

impl VendorFundamentalsHistory {
    /// Select the latest capture of every view available at `as_of`.
    ///
    /// Captures after the cutoff cannot enter the returned view. The selection
    /// borrows this history and retains the explicit cutoff rather than copying
    /// statements or manufacturing a shared source timestamp.
    #[must_use]
    pub fn latest_known_at(&self, as_of: KnowledgeTime) -> VendorFundamentalsSelection<'_> {
        let mut selected: Vec<usize> = Vec::with_capacity(VendorFundamentals::MAX_STATEMENTS);
        for (index, capture) in self.captures.iter().enumerate() {
            if capture.source().observed_at() > as_of {
                continue;
            }
            let key = vendor_view_order(capture.kind(), capture.periodicity());
            if let Some(previous_index) = selected.last_mut() {
                let previous = &self.captures[*previous_index];
                if vendor_view_order(previous.kind(), previous.periodicity()) == key {
                    *previous_index = index;
                    continue;
                }
            }
            selected.push(index);
        }
        if selected.is_empty() {
            VendorFundamentalsSelection::Unavailable { as_of }
        } else {
            VendorFundamentalsSelection::Available(VendorFundamentalsAt {
                history: self,
                as_of,
                selected: selected.into_boxed_slice(),
            })
        }
    }
}

/// Result of selecting vendor fundamentals at one explicit knowledge cutoff.
#[derive(Debug)]
pub enum VendorFundamentalsSelection<'history> {
    Unavailable { as_of: KnowledgeTime },
    Available(VendorFundamentalsAt<'history>),
}

impl VendorFundamentalsSelection<'_> {
    #[must_use]
    pub const fn as_of(&self) -> KnowledgeTime {
        match self {
            Self::Unavailable { as_of } => *as_of,
            Self::Available(view) => view.as_of,
        }
    }
}

/// A non-empty, latest-known vendor fundamentals view at one cutoff.
pub struct VendorFundamentalsAt<'history> {
    history: &'history VendorFundamentalsHistory,
    as_of: KnowledgeTime,
    selected: Box<[usize]>,
}

impl fmt::Debug for VendorFundamentalsAt<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("VendorFundamentalsAt")
            .field("vendor", self.vendor())
            .field("entity", self.entity())
            .field("as_of", &self.as_of)
            .field("statements", &self.selected.len())
            .finish_non_exhaustive()
    }
}

impl<'history> VendorFundamentalsAt<'history> {
    #[must_use]
    pub fn vendor(&self) -> &VendorId {
        self.history.vendor()
    }

    #[must_use]
    pub fn entity(&self) -> &VendorEntityKey {
        self.history.entity()
    }

    #[must_use]
    pub const fn as_of(&self) -> KnowledgeTime {
        self.as_of
    }

    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn statements(
        &self,
    ) -> impl ExactSizeIterator<Item = &'history VendorStatement> + DoubleEndedIterator + '_ {
        self.selected
            .iter()
            .map(|index| &self.history.captures[*index])
    }

    #[must_use]
    pub fn statement(
        &self,
        kind: VendorStatementKind,
        periodicity: VendorPeriodicity,
    ) -> Option<&'history VendorStatement> {
        self.statements()
            .find(|statement| statement.kind() == kind && statement.periodicity() == periodicity)
    }
}
