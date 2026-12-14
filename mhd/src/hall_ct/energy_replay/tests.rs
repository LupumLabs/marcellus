use super::super::{HallCtGridLimits, HallCtSpec, operator::forward_curl_f64_terms};
use super::{ReplayInputs, ScaledVal, TrialEnergy};

#[test]
fn replay_tracks_endpoint_change_and_backward_curl_on_anisotropic_grid() {
    let limits = HallCtGridLimits { max_sites: 9 };
    let model = HallCtSpec::uniform([1, 3, 3], [2.0, 3.0, 5.0], 0.0, 1.0, limits)
        .unwrap()
        .build(limits)
        .unwrap();

    // The before field is the forward curl of a unit x-edge impulse at (0, 0, 0).
    let mut before = [[0.0; 3]; 9];
    before[0] = [0.0, -1.0, 1.0];
    before[2][2] = -1.0;
    before[6][1] = 1.0;
    let after = before.map(|row| row.map(|field| 2.0 * field));
    let mut external_emf = [[0.0; 3]; 9];
    external_emf[0][0] = -2.0;
    let mut external_curl = [[[0.0; 4]; 3]; 9];
    forward_curl_f64_terms(&model, &external_emf, &mut external_curl);

    let trial = TrialEnergy {
        model: &model,
        before: &before,
        after: &after,
        external_curl: Some(&external_curl),
        timestep: 2.0,
    };
    let inputs = ReplayInputs::from_trial(&trial, ScaledVal::from_f64(8.0)).unwrap();
    let base = trial.lattice_base(inputs.base).unwrap();
    assert_eq!(base, 0);

    // Independently calculate 4 V^3 (energy change - external work + Ohmic loss).
    // The after field doubles the before field. The external curl is -2 times the before field.
    let volume = 30_i128;
    let dt = 2_i128;
    let weighted_before_sq = 2 * 9 + 2 * 25;
    let energy_change = 2 * volume.pow(2) * (4 - 1) * weighted_before_sq;
    let minus_external_work = 2 * volume.pow(2) * dt * (-2 * 3) * weighted_before_sq;

    // The x-current is the only nonzero component. At the origin its doubled
    // midpoint numerator is 3 * (2 * 25 + 2 * 9). The two y-neighbors each
    // contribute -3 * 25 and the two z-neighbors each contribute -3 * 9.
    let ohmic_loss = |currents: [i128; 5]| {
        dt * 4
            * currents
                .into_iter()
                .map(|current| current.pow(2))
                .sum::<i128>()
    };
    let backward_ohmic_loss = ohmic_loss([204, -75, -75, -27, -27]);
    let expected = energy_change + minus_external_work + backward_ohmic_loss;
    let actual = trial.replay_residue(inputs, base);
    assert_eq!(actual, Some(expected as u128));

    // Dropping the endpoint change or reading the forward neighbors changes the residue.
    let forward_ohmic_loss = ohmic_loss([102, 75, -150, 27, -54]);
    assert_ne!(
        actual,
        Some((minus_external_work + backward_ohmic_loss) as u128)
    );
    assert_ne!(
        actual,
        Some((energy_change + minus_external_work + forward_ohmic_loss) as u128)
    );
}
