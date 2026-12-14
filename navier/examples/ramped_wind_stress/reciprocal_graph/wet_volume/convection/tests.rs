use super::*;
use crate::{PRESSURE_DEPTH, PRESSURE_POINT, WORK, commit_cell, start_ramp};
use navier::free_surface::response::{Budget, Operator, Parameters, VerticalOrder, WAVES};

fn unit_slab(test: impl FnOnce(&Slab)) {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let operator = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let (mut state, mut probe) = start_ramp(&operator, PRESSURE_POINT, PRESSURE_DEPTH).unwrap();
    let cell = commit_cell(&mut state, &mut probe, None, 0, &mut Budget::new(WORK)).unwrap();
    test(&Slab::enriched(cell.receipt()));
}

fn first_row(slab: &Slab, wave: [i32; 2]) -> usize {
    slab.row_waves().position(|k| k == wave).unwrap()
}

fn ratio(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

#[test]
fn flat_transverse_triad_has_a_nonzero_load_at_zero_power() {
    unit_slab(|slab| {
        let transverse = 2 * VerticalOrder::STARTING.poloidal();
        let mut amplitudes = vec![Q::ZERO; slab.row_waves().count()];
        for wave in [[1, 0], [0, 2]] {
            amplitudes[first_row(slab, wave) + transverse] = Q::ONE;
        }
        let flat = Geometry::new(&WAVES, &[0.0; 6], slab.depth()).unwrap();
        let velocity = velocity_profiles(slab, &amplitudes).unwrap();
        assert!(nonzero(&velocity[2]).next().is_none());
        let loads = WeakRows::new(slab, &flat).unwrap().assemble(&velocity);

        // u = r sqrt(2) (-2 cos(2y), cos(x), 0). The horizontal advection is
        // r^2 (8 cos(x) sin(2y), 4 sin(x) cos(2y)). Its inner product with the
        // transverse sine test of wave (1,2) averages to -3 sqrt(2) r^3.
        let row = first_row(slab, [1, 2]) + transverse;
        assert_eq!(loads[row], ExactMean::default());
        assert_eq!(loads[row + 1].parts(), &[Q::ZERO, ratio(-3, 4)]);
        assert_eq!(power(&amplitudes, &loads), ExactMean::default());
    });
}

#[test]
fn wet_poloidal_load_includes_vertical_advection_in_an_added_wave() {
    unit_slab(|slab| {
        let mut amplitudes = vec![Q::ZERO; slab.row_waves().count()];
        amplitudes[first_row(slab, [1, 2])] = Q::ONE;
        let geometry =
            Geometry::new(&WAVES, &[0.0, 0.0, 0.0, 0.0, 0.125, 0.0], slab.depth()).unwrap();
        let velocity = velocity_profiles(slab, &amplitudes).unwrap();
        let loads = WeakRows::new(slab, &geometry).unwrap().assemble(&velocity);

        // For theta = x + 2y, the acceleration is
        // (2/5 r^2 sin(2 theta) (1,2), 4 r^3). The doubled-wave cosine
        // poloidal test weights these by -sqrt(2) r sin(2 theta) (1,2)/5
        // and sqrt(2) r^2 cos(2 theta), respectively.
        let s_squared = ratio(1, 32); // r_top = 1 + s cos(theta), s = sqrt(2)/8
        let sine_square_moment =
            ratio(1, 2) + ratio(3, 2) * &s_squared + ratio(5, 32) * s_squared.pow(2);
        let cosine_moment =
            ratio(15, 4) * (&s_squared + s_squared.pow(2)) + ratio(15, 64) * s_squared.pow(3);
        let expected = ratio(-1, 10) * sine_square_moment + ratio(2, 3) * cosine_moment;
        let row = first_row(slab, [2, 4]);
        assert_eq!(loads[row].parts(), &[Q::ZERO, expected]);
    });
}
