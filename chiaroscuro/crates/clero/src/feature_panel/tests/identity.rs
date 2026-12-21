use super::*;

#[test]
fn axis_indices_cannot_cross_panel_boundaries() {
    let left_source = normalized_panel();
    let right_source = normalized_panel();
    assert_eq!(left_source, right_source);
    let left = FeaturePanel::extract(&left_source);
    let right = FeaturePanel::extract(&right_source);
    assert_eq!(left, right);

    let firm = left.firms().next().unwrap().0;
    let feature = right.features().next().unwrap().0;
    let time = left.economic_times().next().unwrap().0;
    assert_eq!(left.coordinate(firm, feature, time), None);
}
