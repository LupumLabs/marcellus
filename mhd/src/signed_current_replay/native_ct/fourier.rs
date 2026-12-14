use super::{Shape, evaluate};
use std::array::from_fn;

const EXTENTS: [usize; 3] = [4, 8, 4];
const SITES: usize = EXTENTS[0] * EXTENTS[1] * EXTENTS[2];
const SPACING: [u8; 3] = [2, 3, 6];
const AREA: [i64; 3] = [18, 12, 6];
const VOLUME: i64 = 36;
const GUIDE: [i16; 3] = [5, -1, 1];

const PERMEABILITY: i64 = 2;
const DENSITY: i64 = 2;
const CONDUCTIVITY: i64 = 3;
const SQRT_MU_RHO: i64 = 2;
const LOAD_SCALE: i64 = 2 * PERMEABILITY * DENSITY * VOLUME * VOLUME;

// theta = (pi/2, -pi/2, pi/2). The centered difference vector is sqrt(2) * NORMAL / 6.
// Each tuple contains an orthogonal transverse polarization p and NORMAL cross p.
const NORMAL: [i64; 3] = [3, -2, 1];
const FIRST: [i64; 3] = [2, 3, 0];
const SECOND: [i64; 3] = [-3, 2, 13];
const POLARIZATIONS: [([i64; 3], [i64; 3]); 2] = [(FIRST, SECOND), (SECOND, [-28, -42, 0])];

const COSINE: [i64; 4] = [1, 0, -1, 0];
const FACE_QUARTER_TURNS: [usize; 3] = [0, 1, 0];
const EDGE_PHASE_SIGNS: [i64; 3] = [1, -1, 1];

fn vertex_phase(site: usize) -> usize {
    let [nx, ny, _] = EXTENTS;
    let x = site % nx;
    let y = site / nx % ny;
    let z = site / (nx * ny);
    (x + 3 * y + z) % 4
}

fn face_sample(site: usize, amplitude: [i64; 3], quarter_turns: usize) -> [i64; 3] {
    let phase = vertex_phase(site) + quarter_turns;
    from_fn(|axis| amplitude[axis] * COSINE[(phase + FACE_QUARTER_TURNS[axis]) % 4])
}

fn face_input(amplitude: [i64; 3]) -> Vec<[i16; 3]> {
    (0..SITES)
        .map(|site| face_sample(site, amplitude, 0).map(|value| i16::try_from(value).unwrap()))
        .collect()
}

fn assert_face_response(
    field: &[[i64; 3]],
    field_divisor: [i64; 3],
    amplitude: [i64; 3],
    amplitude_divisor: i64,
    quarter_turns: usize,
    name: &str,
) {
    assert_eq!(field.len(), SITES);
    for (site, &actual) in field.iter().enumerate() {
        let sample = face_sample(site, amplitude, quarter_turns);
        assert_eq!(
            actual.map(|value| amplitude_divisor * value),
            from_fn(|axis| field_divisor[axis] * sample[axis]),
            "{name} at anchor {site} for amplitude {amplitude:?}"
        );
    }
}

fn dot(left: [i64; 3], right: [i64; 3]) -> i64 {
    left.into_iter().zip(right).map(|(a, b)| a * b).sum()
}

#[test]
fn velocity_only_has_signed_induction_in_both_polarizations() {
    let shape = Shape::new(EXTENTS, SITES as u32).unwrap();
    for (polarization, _) in POLARIZATIONS {
        let velocity = face_input(polarization);
        for guide_sign in [1, -1] {
            let tangent = evaluate(
                shape,
                SPACING,
                &velocity,
                &[[0; 3]; SITES],
                &[0; SITES],
                GUIDE.map(|value| guide_sign * value),
            )
            .unwrap();

            // Cm / (2 A sqrt(mu rho)) is the magnetic rate in velocity units. The
            // transverse symbol is i (guide dot(sin(theta) / h)) / sqrt(mu rho) = +/- 3i/2.
            assert_face_response(
                &tangent.ideal_rate_numerators,
                AREA.map(|area| 2 * area * SQRT_MU_RHO),
                polarization.map(|value| 3 * i64::from(guide_sign) * value),
                SQRT_MU_RHO,
                1,
                "ideal induction",
            );
            assert_eq!(tangent.current_numerators, [[0; 3]; SITES]);
            assert_eq!(tangent.lorentz_numerators, [[0; 3]; SITES]);
            assert_eq!(tangent.resistive_rate_numerators, [[0; 3]; SITES]);
        }
    }
}

#[test]
fn flux_only_has_signed_lorentz_response_and_resistive_decay_in_both_polarizations() {
    let shape = Shape::new(EXTENTS, SITES as u32).unwrap();
    for (polarization, normal_cross_polarization) in POLARIZATIONS {
        let flux = face_input(from_fn(|axis| {
            SQRT_MU_RHO * AREA[axis] * polarization[axis]
        }));
        for guide_sign in [1, -1] {
            let guide = GUIDE.map(|value| guide_sign * value);
            let exchange = 3 * i64::from(guide_sign);
            let tangent =
                evaluate(shape, SPACING, &[[0; 3]; SITES], &flux, &[0; SITES], guide).unwrap();
            assert_eq!(tangent.ideal_rate_numerators, [[0; 3]; SITES]);

            // q = mu V I_edge. For magnetic amplitude B, its centered amplitude is V A i(d cross B).
            // The edge offsets multiply it by (1 + i s) / sqrt(2), s = (1, -1, 1).
            assert_eq!(tangent.current_numerators.len(), SITES);
            for (site, &actual) in tangent.current_numerators.iter().enumerate() {
                let phase = vertex_phase(site);
                let in_phase = COSINE[phase];
                let quadrature = COSINE[(phase + 1) % 4];
                let expected = from_fn(|axis| {
                    VOLUME
                        * AREA[axis]
                        * normal_cross_polarization[axis]
                        * (quadrature - EDGE_PHASE_SIGNS[axis] * in_phase)
                        / 3
                });
                assert_eq!(actual, expected, "current at anchor {site}");
            }

            // The unprojected acceleration is i (exchange p - NORMAL (guide dot p)/6) / sqrt(mu rho).
            let guide_dot_polarization = dot(guide.map(i64::from), polarization);
            assert_face_response(
                &tangent.lorentz_numerators,
                [LOAD_SCALE; 3],
                from_fn(|axis| {
                    6 * exchange * polarization[axis] - NORMAL[axis] * guide_dot_polarization
                }),
                6 * SQRT_MU_RHO,
                1,
                "Lorentz acceleration",
            );

            // Compress the measured acceleration onto both transverse quadratures.
            // Each squared quarter-cycle sample has mean 1/2. Dotting with either
            // polarization removes the pressure-gradient contribution exactly.
            for probe in [FIRST, SECOND] {
                let quadrature: i64 = tangent
                    .lorentz_numerators
                    .iter()
                    .enumerate()
                    .map(|(site, &load)| dot(load, face_sample(site, probe, 1)))
                    .sum();
                assert_eq!(
                    SQRT_MU_RHO * quadrature,
                    (SITES as i64 / 2) * LOAD_SCALE * exchange * dot(polarization, probe),
                    "transverse Lorentz exchange from {polarization:?} to {probe:?} at guide {guide:?}"
                );
            }

            // |d|^2 = 7/9 and eta = 1/(mu sigma), so the physical rate is -7/54 p.
            assert_face_response(
                &tangent.resistive_rate_numerators,
                AREA.map(|area| PERMEABILITY * CONDUCTIVITY * VOLUME * VOLUME * area * SQRT_MU_RHO),
                polarization.map(|value| -7 * value),
                54,
                0,
                "resistive decay",
            );
        }
    }
}
