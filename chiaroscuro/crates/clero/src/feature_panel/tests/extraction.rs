use super::fixture::FixtureTime;
use super::*;

#[test]
fn extraction_builds_canonical_typed_axes_and_round_trips_observations() {
    let source = normalized_panel();
    let panel = FeaturePanel::extract(&source);

    assert!(std::ptr::eq(panel.source(), &raw const source));
    assert_eq!(panel.firms().len(), 2);
    assert_eq!(panel.features().len(), 4);
    assert_eq!(panel.economic_times().len(), 4);
    assert_eq!(panel.len(), 4);
    assert_eq!(panel, FeaturePanel::from(&source));

    for cell in panel.cells().copied() {
        let coordinate = cell.observation().coordinate();
        let firm = panel
            .firms()
            .nth(cell.coordinate().firm().position())
            .unwrap();
        let feature = panel
            .features()
            .nth(cell.coordinate().feature().position())
            .unwrap();
        let time = panel
            .economic_times()
            .nth(cell.coordinate().economic_time().position())
            .unwrap();
        assert_eq!(firm.1, coordinate.firm());
        assert_eq!(feature.1.metric(), coordinate.metric());
        assert_eq!(feature.1.cadence(), coordinate.cadence());
        assert_eq!(time.1, coordinate.economic_time());
        assert_eq!(panel.cell(cell.coordinate()), Some(cell));
        assert_eq!(panel.observation(coordinate), Some(cell.observation()));
    }
}

#[test]
fn sparse_absence_is_distinct_from_observed_zero() {
    let source = normalized_panel();
    let panel = FeaturePanel::extract(&source);
    let firm = |id: &str| {
        panel
            .firms()
            .find(|(_, firm)| firm.as_str() == id)
            .unwrap()
            .0
    };
    let feature = |metric: &str, cadence| {
        panel
            .features()
            .find(|(_, feature)| {
                feature.metric().as_str() == metric && feature.cadence() == cadence
            })
            .unwrap()
            .0
    };
    let time = |fixture_time: FixtureTime| {
        panel
            .economic_times()
            .find(|(_, time)| *time == fixture_time.economic_time())
            .unwrap()
            .0
    };

    let zero = panel
        .coordinate(
            firm("firm-a"),
            feature("revenue", VendorPeriodicity::Annual),
            time(FixtureTime::AnnualDuration(2024)),
        )
        .unwrap();
    assert!(panel.cell(zero).unwrap().observation().value().is_zero());

    let absent = panel
        .coordinate(
            firm("firm-b"),
            feature("expenses", VendorPeriodicity::Annual),
            time(FixtureTime::AnnualDuration(2024)),
        )
        .unwrap();
    assert_eq!(panel.cell(absent), None);
}
