use super::{Shape, WorkLedger, evaluate};
use std::ops::Neg;

const EXTENTS: [usize; 3] = [2, 3, 2];
const LENGTHS: [u8; 3] = [2, 3, 5];
const GUIDE: [i16; 3] = [2, -3, 5];
const SITES: usize = 12;

fn coordinates(site: usize, [nx, ny, _]: [usize; 3]) -> [usize; 3] {
    [site % nx, (site / nx) % ny, site / (nx * ny)]
}

fn index([x, y, z]: [usize; 3], [nx, ny, _]: [usize; 3]) -> usize {
    x + nx * (y + ny * z)
}

pub(super) fn step(site: usize, extents: [usize; 3], axis: usize, shift: isize) -> usize {
    let mut point = coordinates(site, extents);
    point[axis] = (point[axis] as isize + shift).rem_euclid(extents[axis] as isize) as usize;
    index(point, extents)
}

fn topology_number(site: usize) -> usize {
    let [x, y, z] = coordinates(site, EXTENTS);
    z + EXTENTS[2] * (y + EXTENTS[1] * x)
}

fn topology_vectors(entry: impl Fn(usize) -> i16) -> [[i16; 3]; SITES] {
    // The source matrix numbers z fastest in separate component blocks.
    std::array::from_fn(|site| {
        std::array::from_fn(|axis| entry(topology_number(site) + axis * SITES))
    })
}

fn topology_velocity() -> [[i16; 3]; SITES] {
    topology_vectors(|j| ((11 * j * j + 5 * j + 2) % 19) as i16 - 9)
}

fn topology_flux() -> [[i16; 3]; SITES] {
    topology_vectors(|j| ((7 * j * j + 9 * j + 1) % 23) as i16 - 11)
}

fn topology_pressure() -> [i16; SITES] {
    std::array::from_fn(|site| 2 * topology_number(site) as i16 - (SITES as i16 - 1))
}

#[test]
fn anisotropic_topology_matches_exact_incidence_matrix_and_work() {
    let shape = Shape::new(EXTENTS, SITES as u32).unwrap();
    let tangent = evaluate(
        shape,
        LENGTHS,
        &topology_velocity(),
        &topology_flux(),
        &topology_pressure(),
        GUIDE,
    )
    .unwrap();

    // Reference numerators from the integer incidence and motional load
    // matrices for this periodic grid.
    assert_eq!(
        tangent.current_numerators,
        [
            [75, -89, 13],
            [228, -7, 31],
            [170, -509, -90],
            [-302, 465, 62],
            [-110, -262, -193],
            [-214, 270, 177],
            [-175, 414, 33],
            [122, -318, -93],
            [205, 34, -38],
            [-123, 10, 62],
            [-165, 137, 158],
            [289, -145, -122],
        ]
    );
    assert_eq!(
        tangent.ideal_rate_numerators,
        [
            [-204, 168, 146],
            [51, -90, -326],
            [38, -123, 20],
            [98, 129, 110],
            [106, -111, 194],
            [-209, 147, -144],
            [99, -408, 182],
            [-216, 330, -290],
            [-13, -57, -52],
            [47, 51, 152],
            [-26, -189, 230],
            [229, 153, -222],
        ]
    );
    assert_eq!(
        tangent.resistive_rate_numerators,
        [
            [7102, 1450, -358],
            [-3574, -26, -1382],
            [7462, 3660, -9886],
            [-6970, -4516, 9118],
            [-1559, 9470, -4048],
            [-85, -11262, 6556],
            [-2752, -4150, 8108],
            [-1076, 2726, -7568],
            [-9787, 2640, -1264],
            [8695, -1784, 1432],
            [-466, -7220, 2498],
            [3010, 9012, -3206],
        ]
    );
    assert_eq!(
        tangent.lorentz_numerators,
        [
            [3720, 1440, -894],
            [-3480, -3060, 1020],
            [-11370, -4030, -96],
            [10710, 3970, 3360],
            [-4575, 2590, 162],
            [4995, -910, -132],
            [4800, 400, -756],
            [-5340, -4100, -570],
            [-5325, -3510, -504],
            [6225, 4490, -1260],
            [990, 3110, 2088],
            [-1350, -390, -2418],
        ]
    );

    let work = tangent.work;
    assert_eq!(
        work,
        WorkLedger {
            ideal_edge_work_numerator: -106_699,
            ideal_magnetic_work_numerator: -106_699,
            lorentz_work_numerator: 106_699,
            joule_loss_numerator: 13_654_732,
            resistive_magnetic_work_numerator: -13_654_732,
            pressure_divergence_work_numerator: 3160,
            pressure_force_work_numerator: 3160,
            viscous_loss_numerator: 980_334,
            viscous_force_work_numerator: -980_334,
        }
    );
    let (volume, permeability, conductivity, density) = (30, 7, 11, 13);
    let (h, r) = (permeability * volume, conductivity * volume);
    assert_eq!(work.pressure_divergence_work_numerator, 2 * 1580);
    assert_eq!(74_250 * work.joule_loss_numerator, 69_667 * h * h * r);
    assert_eq!(
        85 * density * work.viscous_loss_numerator,
        2_124_057 * 17 * volume
    );
}

fn shift_rows<T: Copy>(field: &[T], axis: usize) -> [T; SITES] {
    std::array::from_fn(|site| field[step(site, EXTENTS, axis, 1)])
}

#[test]
fn distinct_inputs_translate_across_every_periodic_seam() {
    let shape = Shape::new(EXTENTS, SITES as u32).unwrap();
    let velocity = topology_velocity();
    let flux = topology_flux();
    let pressure = topology_pressure();
    let tangent = evaluate(shape, LENGTHS, &velocity, &flux, &pressure, GUIDE).unwrap();
    for axis in 0..3 {
        let shifted = evaluate(
            shape,
            LENGTHS,
            &shift_rows(&velocity, axis),
            &shift_rows(&flux, axis),
            &shift_rows(&pressure, axis),
            GUIDE,
        )
        .unwrap();
        for (observed, original) in [
            (shifted.current_numerators, &tangent.current_numerators),
            (
                shifted.ideal_rate_numerators,
                &tangent.ideal_rate_numerators,
            ),
            (
                shifted.resistive_rate_numerators,
                &tangent.resistive_rate_numerators,
            ),
            (shifted.lorentz_numerators, &tangent.lorentz_numerators),
        ] {
            assert_eq!(observed, shift_rows(original, axis));
        }
        assert_eq!(shifted.work, tangent.work);
    }
}

#[derive(Clone, Copy)]
enum Reflection {
    EdgePolar,
    FacePolar,
    FaceAxial,
}

fn reflected_site(site: usize, axis: usize, half_offset: bool) -> usize {
    let mut point = coordinates(site, EXTENTS);
    let extent = EXTENTS[axis];
    point[axis] = (extent - point[axis] - usize::from(half_offset)) % extent;
    index(point, EXTENTS)
}

fn reflect_rows<T: Copy + Neg<Output = T>>(
    field: &[[T; 3]],
    axis: usize,
    reflection: Reflection,
) -> [[T; 3]; SITES] {
    std::array::from_fn(|site| {
        std::array::from_fn(|component| {
            let half_offset = match reflection {
                Reflection::EdgePolar => axis == component,
                Reflection::FacePolar | Reflection::FaceAxial => axis != component,
            };
            let value = field[reflected_site(site, axis, half_offset)][component];
            if (axis == component) != matches!(reflection, Reflection::FaceAxial) {
                -value
            } else {
                value
            }
        })
    })
}

#[test]
fn each_axis_reflection_preserves_staggered_anchors_and_polar_axial_signs() {
    use Reflection::{EdgePolar, FaceAxial, FacePolar};

    let shape = Shape::new(EXTENTS, SITES as u32).unwrap();
    let velocity = topology_velocity();
    let flux = topology_flux();
    let pressure = topology_pressure();
    let tangent = evaluate(shape, LENGTHS, &velocity, &flux, &pressure, GUIDE).unwrap();
    for axis in 0..3 {
        let reflected_pressure =
            std::array::from_fn::<_, SITES, _>(|site| pressure[reflected_site(site, axis, true)]);
        let reflected_guide = std::array::from_fn(|i| if i == axis { GUIDE[i] } else { -GUIDE[i] });
        let reflected = evaluate(
            shape,
            LENGTHS,
            &reflect_rows(&velocity, axis, FacePolar),
            &reflect_rows(&flux, axis, FaceAxial),
            &reflected_pressure,
            reflected_guide,
        )
        .unwrap();
        for (observed, original, reflection) in [
            (
                reflected.current_numerators,
                &tangent.current_numerators,
                EdgePolar,
            ),
            (
                reflected.ideal_rate_numerators,
                &tangent.ideal_rate_numerators,
                FaceAxial,
            ),
            (
                reflected.resistive_rate_numerators,
                &tangent.resistive_rate_numerators,
                FaceAxial,
            ),
            (
                reflected.lorentz_numerators,
                &tangent.lorentz_numerators,
                FacePolar,
            ),
        ] {
            assert_eq!(observed, reflect_rows(original, axis, reflection));
        }
        assert_eq!(reflected.work, tangent.work);
    }
}
