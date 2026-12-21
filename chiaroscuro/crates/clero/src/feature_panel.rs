use scuro::{
    AnalyticalMetricId, EconomicTime, FirmId, NormalizedObservation,
    NormalizedObservationCoordinate, NormalizedPanel, VendorPeriodicity,
};

#[derive(Clone, Copy)]
struct PanelIdentity<'panel>(&'panel NormalizedPanel);

impl PanelIdentity<'_> {
    fn matches(self, source: &NormalizedPanel) -> bool {
        std::ptr::eq(self.0, source)
    }
}

impl PartialEq for PanelIdentity<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for PanelIdentity<'_> {}

impl std::hash::Hash for PanelIdentity<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&std::ptr::from_ref(self.0), state);
    }
}

impl std::fmt::Debug for PanelIdentity<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("PanelIdentity")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct PanelAxisPosition<'panel> {
    panel: PanelIdentity<'panel>,
    position: usize,
}

/// Position on a [`FeaturePanel`]'s canonical firm axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FirmAxisIndex<'panel>(PanelAxisPosition<'panel>);

impl FirmAxisIndex<'_> {
    #[must_use]
    pub const fn position(self) -> usize {
        self.0.position
    }
}

/// Position on a [`FeaturePanel`]'s canonical feature axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FeatureAxisIndex<'panel>(PanelAxisPosition<'panel>);

impl FeatureAxisIndex<'_> {
    #[must_use]
    pub const fn position(self) -> usize {
        self.0.position
    }
}

/// Position on a [`FeaturePanel`]'s canonical economic-time axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EconomicTimeAxisIndex<'panel>(PanelAxisPosition<'panel>);

impl EconomicTimeAxisIndex<'_> {
    #[must_use]
    pub const fn position(self) -> usize {
        self.0.position
    }
}

/// One semantic feature axis entry.
///
/// Cadence remains part of the feature identity. Annual revenue and quarterly
/// revenue therefore cannot occupy the same model coordinate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PanelFeature<'panel> {
    metric: &'panel AnalyticalMetricId,
    cadence: VendorPeriodicity,
}

impl<'panel> PanelFeature<'panel> {
    #[must_use]
    pub const fn metric(self) -> &'panel AnalyticalMetricId {
        self.metric
    }

    #[must_use]
    pub const fn cadence(self) -> VendorPeriodicity {
        self.cadence
    }
}

/// Typed sparse coordinate into a [`FeaturePanel`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FeatureCellCoordinate<'panel> {
    panel: PanelIdentity<'panel>,
    firm: usize,
    feature: usize,
    economic_time: usize,
}

impl<'panel> FeatureCellCoordinate<'panel> {
    #[must_use]
    pub const fn firm(self) -> FirmAxisIndex<'panel> {
        FirmAxisIndex(PanelAxisPosition {
            panel: self.panel,
            position: self.firm,
        })
    }

    #[must_use]
    pub const fn feature(self) -> FeatureAxisIndex<'panel> {
        FeatureAxisIndex(PanelAxisPosition {
            panel: self.panel,
            position: self.feature,
        })
    }

    #[must_use]
    pub const fn economic_time(self) -> EconomicTimeAxisIndex<'panel> {
        EconomicTimeAxisIndex(PanelAxisPosition {
            panel: self.panel,
            position: self.economic_time,
        })
    }

    const fn positions(self) -> (usize, usize, usize) {
        (self.firm, self.feature, self.economic_time)
    }
}

impl std::fmt::Debug for FeatureCellCoordinate<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("FeatureCellCoordinate")
            .field("firm", &self.firm)
            .field("feature", &self.feature)
            .field("economic_time", &self.economic_time)
            .finish()
    }
}

/// One observed sparse feature cell.
///
/// The cell borrows its normalized observation so exact decimal value,
/// collision disposition, and full policy provenance remain inseparable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FeatureCell<'panel> {
    coordinate: FeatureCellCoordinate<'panel>,
    observation: &'panel NormalizedObservation,
}

impl<'panel> FeatureCell<'panel> {
    #[must_use]
    pub const fn coordinate(self) -> FeatureCellCoordinate<'panel> {
        self.coordinate
    }

    #[must_use]
    pub const fn observation(self) -> &'panel NormalizedObservation {
        self.observation
    }
}

/// Borrowed, deterministic sparse feature view over one normalized panel.
///
/// Axes are canonical and bounded by the source panel. Only observed cells are
/// materialized, so a missing coordinate is distinct from a monetary zero and
/// feature extraction cannot allocate the firms-by-features-by-times product.
#[derive(Debug, Clone)]
pub struct FeaturePanel<'panel> {
    source: &'panel NormalizedPanel,
    firms: Box<[&'panel FirmId]>,
    features: Box<[PanelFeature<'panel>]>,
    economic_times: Box<[EconomicTime]>,
    cells: Box<[FeatureCell<'panel>]>,
}

impl PartialEq for FeaturePanel<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.source == other.source
            && self.firms == other.firms
            && self.features == other.features
            && self.economic_times == other.economic_times
            && self.cells.len() == other.cells.len()
            && self.cells.iter().zip(&other.cells).all(|(left, right)| {
                left.coordinate.positions() == right.coordinate.positions()
                    && left.observation == right.observation
            })
    }
}

impl Eq for FeaturePanel<'_> {}

impl<'panel> FeaturePanel<'panel> {
    /// Extract canonical sparse axes without changing semantic values.
    #[must_use]
    pub fn extract(source: &'panel NormalizedPanel) -> Self {
        let panel = PanelIdentity(source);
        let mut firms = source
            .observations()
            .map(|observation| observation.coordinate().firm())
            .collect::<Vec<_>>();
        firms.sort_unstable();
        firms.dedup();

        let mut features = source
            .observations()
            .map(|observation| PanelFeature {
                metric: observation.coordinate().metric(),
                cadence: observation.coordinate().cadence(),
            })
            .collect::<Vec<_>>();
        features.sort_unstable();
        features.dedup();

        let mut economic_times = source
            .observations()
            .map(|observation| observation.coordinate().economic_time())
            .collect::<Vec<_>>();
        economic_times.sort_unstable();
        economic_times.dedup();

        let cells = source
            .observations()
            .map(|observation| {
                let coordinate = observation.coordinate();
                FeatureCell {
                    coordinate: FeatureCellCoordinate {
                        panel,
                        firm: axis_position(&firms, &coordinate.firm()),
                        feature: axis_position(
                            &features,
                            &PanelFeature {
                                metric: coordinate.metric(),
                                cadence: coordinate.cadence(),
                            },
                        ),
                        economic_time: axis_position(&economic_times, &coordinate.economic_time()),
                    },
                    observation,
                }
            })
            .collect::<Vec<_>>();
        debug_assert!(
            cells
                .windows(2)
                .all(|pair| pair[0].coordinate.positions() < pair[1].coordinate.positions())
        );

        Self {
            source,
            firms: firms.into_boxed_slice(),
            features: features.into_boxed_slice(),
            economic_times: economic_times.into_boxed_slice(),
            cells: cells.into_boxed_slice(),
        }
    }

    #[must_use]
    pub const fn source(&self) -> &'panel NormalizedPanel {
        self.source
    }

    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn firms(
        &self,
    ) -> impl ExactSizeIterator<Item = (FirmAxisIndex<'panel>, &'panel FirmId)> + Clone + '_ {
        let panel = PanelIdentity(self.source);
        self.firms
            .iter()
            .copied()
            .enumerate()
            .map(move |(position, firm)| {
                (FirmAxisIndex(PanelAxisPosition { panel, position }), firm)
            })
    }

    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn features(
        &self,
    ) -> impl ExactSizeIterator<Item = (FeatureAxisIndex<'panel>, PanelFeature<'panel>)> + Clone + '_
    {
        let panel = PanelIdentity(self.source);
        self.features
            .iter()
            .copied()
            .enumerate()
            .map(move |(position, feature)| {
                (
                    FeatureAxisIndex(PanelAxisPosition { panel, position }),
                    feature,
                )
            })
    }

    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn economic_times(
        &self,
    ) -> impl ExactSizeIterator<Item = (EconomicTimeAxisIndex<'panel>, EconomicTime)> + Clone + '_
    {
        let panel = PanelIdentity(self.source);
        self.economic_times
            .iter()
            .copied()
            .enumerate()
            .map(move |(position, time)| {
                (
                    EconomicTimeAxisIndex(PanelAxisPosition { panel, position }),
                    time,
                )
            })
    }

    pub fn cells(&self) -> std::slice::Iter<'_, FeatureCell<'panel>> {
        self.cells.iter()
    }

    /// Validate three axis positions as one panel-relative sparse coordinate.
    #[must_use]
    pub fn coordinate(
        &self,
        firm: FirmAxisIndex<'_>,
        feature: FeatureAxisIndex<'_>,
        economic_time: EconomicTimeAxisIndex<'_>,
    ) -> Option<FeatureCellCoordinate<'panel>> {
        let belongs_to_source = [firm.0, feature.0, economic_time.0]
            .into_iter()
            .all(|axis| axis.panel.matches(self.source));
        if !belongs_to_source
            || firm.position() >= self.firms.len()
            || feature.position() >= self.features.len()
            || economic_time.position() >= self.economic_times.len()
        {
            return None;
        }
        Some(FeatureCellCoordinate {
            panel: PanelIdentity(self.source),
            firm: firm.position(),
            feature: feature.position(),
            economic_time: economic_time.position(),
        })
    }

    /// Look up an observed cell. `None` means the sparse coordinate is absent
    /// or belongs to another panel.
    #[must_use]
    pub fn cell(&self, coordinate: FeatureCellCoordinate<'_>) -> Option<FeatureCell<'panel>> {
        if !coordinate.panel.matches(self.source) {
            return None;
        }
        self.cells
            .binary_search_by_key(&coordinate.positions(), |cell| cell.coordinate.positions())
            .ok()
            .map(|position| self.cells[position])
    }

    /// Look up an observation by its semantic normalized coordinate.
    #[must_use]
    pub fn observation(
        &self,
        coordinate: &NormalizedObservationCoordinate,
    ) -> Option<&'panel NormalizedObservation> {
        self.cells
            .binary_search_by(|cell| cell.observation.coordinate().cmp(coordinate))
            .ok()
            .map(|position| self.cells[position].observation)
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.cells.is_empty()
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.cells.len()
    }
}

impl<'panel> From<&'panel NormalizedPanel> for FeaturePanel<'panel> {
    fn from(source: &'panel NormalizedPanel) -> Self {
        Self::extract(source)
    }
}

fn axis_position<T: Ord>(axis: &[T], value: &T) -> usize {
    axis.binary_search(value)
        .expect("feature axes are derived from the same normalized observations")
}

#[cfg(test)]
pub(crate) mod tests;
