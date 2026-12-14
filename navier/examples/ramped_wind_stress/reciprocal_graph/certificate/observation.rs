use super::{
    Observation,
    arithmetic::{Bounds, UpperSum, sqrt_bounds},
};
use crate::moving_graph_height_update::footprint_descriptor::{
    PI_DENOMINATOR, PI_LOWER_NUMERATOR, PI_UPPER_NUMERATOR, axis_weight,
};
use num_rational::BigRational as Q;

pub(super) fn bounds(
    waves: &[[i32; 2]],
    restoring: &[Q],
    endpoint: &[Q],
    endpoint_energy_square: &Q,
) -> [Observation; 2] {
    let mut centers = [Bounds::ZERO, Bounds::ZERO];
    let mut dual_squares = [UpperSum::default(), UpperSum::default()];
    for (i, weights) in cosine_weights(waves).enumerate() {
        for ((center, dual), weight) in centers.iter_mut().zip(&mut dual_squares).zip(weights) {
            let cosine = 2 * i;
            center.add_scaled(&weight, &endpoint[cosine]);
            dual.add(weight.square_upper() / &restoring[cosine]);
        }
    }
    let [point, square] = centers;
    let [point_dual, square_dual] = dual_squares;
    [(point, point_dual), (square, square_dual)].map(|(center, dual)| {
        let squared_radius = endpoint_energy_square * dual.total();
        let [_, radius] = sqrt_bounds(&squared_radius);
        let [lower, upper] = center.0;
        Observation {
            lower: lower - &radius,
            upper: upper + &radius,
            radius,
        }
    })
}

/// Origin and centered square weights for each cosine phase. Sine weights vanish.
pub(crate) fn cosine_weights(waves: &[[i32; 2]]) -> impl Iterator<Item = [Bounds; 2]> {
    let root_two = Bounds(sqrt_bounds(&Q::from_integer(2.into())));
    let one_over_pi = Bounds([
        Q::new(PI_DENOMINATOR.into(), PI_UPPER_NUMERATOR.into()),
        Q::new(PI_DENOMINATOR.into(), PI_LOWER_NUMERATOR.into()),
    ]);
    waves.iter().map(move |wave| {
        let [x, y] = wave.map(|n| axis_bounds(n, &root_two, &one_over_pi));
        [root_two.clone(), root_two.product(&x).product(&y)]
    })
}

fn axis_bounds(index: i32, root_two: &Bounds, one_over_pi: &Bounds) -> Bounds {
    let (power, rational, radical, divisor) = axis_weight(index);
    let rational = Q::new(rational.into(), divisor.into());
    let radical = Q::new(radical.into(), divisor.into());
    let mut bounds = Bounds([rational.clone(), rational]);
    bounds.add_scaled(root_two, &radical);
    if power == 0 {
        bounds
    } else {
        bounds.product(one_over_pi)
    }
}
