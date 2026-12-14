//! Replay of the conservative finite-volume electrical ledger fixture.

use super::{Cell, Face, Interval, Ledger, Limits, Material, Sample, Scales, Tolerances, Witness};

const SCALES: Scales = Scales {
    current_exponent: -51,
    resistance_exponent: -34,
};
const VOLTAGE_EXPONENT: i16 = SCALES.current_exponent + SCALES.resistance_exponent;
const POWER_EXPONENT: i16 = SCALES.current_exponent + VOLTAGE_EXPONENT;

// The reference maximum cell imbalance is 2.24e-14 and each row meets at most
// four edges. The 128 interface edges each contribute at most one current tick
// to the interval width. Outward rounding of the two resistances dominates
// the voltage and power residual widths, at roughly 3.75e-14 and 4.0e-15 in
// the respective unscaled units. All bounds include both interval endpoints.
const TOLERANCES: Tolerances = Tolerances {
    charge: 56,
    interface: 72,
    ohm: 1_500_000_000_000,
    work: 4 * 10_u128.pow(26),
};

fn read_field<'a>(words: &mut impl Iterator<Item = &'a str>, name: &str) -> &'a str {
    assert_eq!(words.next(), Some(name));
    words.next().expect(name)
}

fn binary64(word: &str) -> f64 {
    assert_eq!(word.len(), 16);
    f64::from_bits(u64::from_str_radix(word, 16).unwrap())
}

fn read_array(words: &mut impl Iterator<Item = &'static str>, name: &str, len: usize) -> Vec<f64> {
    assert_eq!(words.next(), Some(name));
    (0..len)
        .map(|_| binary64(words.next().expect(name)))
        .collect()
}

fn outward(value: f64, exponent: i16) -> Interval {
    assert!((-1023..=0).contains(&exponent));
    // Scaling up by a power of two is exact for finite binary64 results.
    let scaled = value * 2.0_f64.powi(-i32::from(exponent));
    let lower = scaled.floor();
    let upper = scaled.ceil();
    let cutoff = 2.0_f64.powi(127);
    assert!(
        lower >= -cutoff && upper < cutoff,
        "{value} exceeds the fixed-point range at exponent {exponent}"
    );
    Interval::new(lower as i128, upper as i128).unwrap()
}

fn assert_encloses(name: &str, actual: Interval, value: f64, exponent: i16) {
    let (lower, upper) = actual.bounds();
    let (expected_lower, expected_upper) = outward(value, exponent).bounds();
    assert!(
        lower <= expected_lower && expected_upper <= upper,
        "{name}: {actual:?} misses reference value {value} at exponent {exponent}"
    );
}

#[test]
fn conservative_fv_fixture_encloses_reference_ledger() {
    let mut words = include_str!("../../../tests/fixtures/conservative_fv.txt")
        .lines()
        .filter(|line| !line.starts_with('#'))
        .flat_map(str::split_whitespace);
    let fluid_width = read_field(&mut words, "N").parse::<usize>().unwrap();
    let wall_layers = read_field(&mut words, "M").parse::<usize>().unwrap();
    assert_eq!((fluid_width, wall_layers), (32, 4));
    let side = fluid_width + 2 * wall_layers;
    let cell_count = side * side;
    let face_count = 2 * side * (side - 1);

    let mut scalar = |name| binary64(read_field(&mut words, name));
    let hartmann = scalar("Ha");
    let wall_conductance = scalar("cw");
    let wall_thickness = scalar("t_over_a");
    let reference_charge = scalar("charge_max_abs");
    let reference_net = scalar("interface_net");
    let reference_forward = scalar("fluid_to_wall");
    let reference_reverse = scalar("wall_to_fluid");
    let reference_fluid_power = scalar("fluid_power");
    let reference_wall_power = scalar("wall_power");
    let reference_lorentz_power = scalar("signed_lorentz_power");
    let reference_absolute_work_residual = scalar("electrical_work_residual");
    assert!(hartmann > 0.0);

    let nodes = read_array(&mut words, "x", side + 1);
    let widths: Vec<_> = nodes.windows(2).map(|pair| pair[1] - pair[0]).collect();
    let mut fluid_velocity = read_array(&mut words, "u", fluid_width * fluid_width).into_iter();
    let potentials: Vec<_> = read_array(&mut words, "phi", cell_count)
        .into_iter()
        .map(|value| outward(value, VOLTAGE_EXPONENT))
        .collect();
    let currents = read_array(&mut words, "I", face_count);
    assert_eq!(words.next(), None);

    let coordinates = || (0..side).flat_map(|i| (0..side).map(move |j| [i, j]));
    let cell_index = |[i, j]: [usize; 2]| i * side + j;
    let fluid = wall_layers..wall_layers + fluid_width;
    let (cells, velocity): (Vec<_>, Vec<_>) = coordinates()
        .map(|[i, j]| {
            let (material, speed) = if fluid.contains(&i) && fluid.contains(&j) {
                (Material::Fluid, fluid_velocity.next().unwrap())
            } else {
                (Material::Wall, 0.0)
            };
            // The outer wall is insulated and the graph has no terminals.
            (
                Cell {
                    material,
                    injection: 0,
                },
                speed,
            )
        })
        .unzip();
    assert!(fluid_velocity.next().is_none());

    let conductivity = |material| match material {
        Material::Fluid => 1.0,
        Material::Wall => wall_conductance / wall_thickness,
    };
    let mut faces = Vec::with_capacity(face_count);
    let mut samples = Vec::with_capacity(face_count);
    // In the fixture all faces along the first axis precede the faces along
    // the second axis. The tail coordinates are in row-major order in each.
    for axis in 0..2 {
        for tail_coords in coordinates() {
            let mut head_coords = tail_coords;
            head_coords[axis] += 1;
            if head_coords[axis] == side {
                continue;
            }
            let tail = cell_index(tail_coords);
            let head = cell_index(head_coords);
            let tail_material = cells[tail].material;
            let head_material = cells[head].material;
            let tail_half = widths[tail_coords[axis]] / 2.0;
            let head_half = widths[head_coords[axis]] / 2.0;
            let face_width = widths[tail_coords[1 - axis]];
            let tail_resistance = tail_half / (conductivity(tail_material) * face_width);
            let head_resistance = head_half / (conductivity(head_material) * face_width);
            let face = Face::new(
                tail,
                head,
                outward(tail_resistance, SCALES.resistance_exponent),
                outward(head_resistance, SCALES.resistance_exponent),
            )
            .expect("each material half of the face has positive resistance");

            // Match the fixture's reference velocity-to-EMF multiplication order.
            // Only second-axis faces receive EMF, using their fluid halves.
            let emf = if axis == 1 {
                match (tail_material, head_material) {
                    (Material::Fluid, Material::Fluid) => {
                        let coefficient = (tail_half + head_half) / 2.0;
                        coefficient * velocity[tail] + coefficient * velocity[head]
                    }
                    (Material::Fluid, Material::Wall) => tail_half / 2.0 * velocity[tail],
                    (Material::Wall, Material::Fluid) => head_half / 2.0 * velocity[head],
                    (Material::Wall, Material::Wall) => 0.0,
                }
            } else {
                0.0
            };
            samples.push(Sample {
                current: outward(currents[faces.len()], SCALES.current_exponent),
                emf: outward(emf, VOLTAGE_EXPONENT),
            });
            faces.push(face);
        }
    }
    assert_eq!(faces.len(), face_count);

    let ledger = Ledger::new(
        &cells,
        &faces,
        SCALES,
        Limits {
            cells: cell_count,
            faces: face_count,
        },
    )
    .unwrap();
    let accounting = ledger
        .verify(
            Witness {
                potentials: &potentials,
                faces: &samples,
            },
            TOLERANCES,
        )
        .unwrap();

    let reference_charge_ticks = outward(reference_charge, SCALES.current_exponent)
        .bounds()
        .1;
    let reference_charge_ceiling = u128::try_from(reference_charge_ticks).unwrap();
    let charge = accounting.max_charge_residual();
    assert!(
        (reference_charge_ceiling..=reference_charge_ceiling + 4).contains(&charge),
        "maximum charge {charge} is outside the four-tick allowance from {reference_charge_ceiling}"
    );
    assert_eq!(accounting.component_count(), 1);
    assert_eq!(accounting.terminal_power().bounds(), (0, 0));

    let interface = accounting.interface();
    for (name, interval, reference) in [
        ("fluid to wall", interface.fluid_to_wall, reference_forward),
        ("wall to fluid", interface.wall_to_fluid, reference_reverse),
    ] {
        assert_encloses(name, interval, reference, SCALES.current_exponent);
        let (lower, upper) = interval.bounds();
        assert!(lower > 0);
        assert!(lower.abs_diff(upper) <= (4 * fluid_width) as u128);
    }
    assert_encloses(
        "net to wall",
        interface.net_to_wall,
        reference_net,
        SCALES.current_exponent,
    );

    let hartmann_squared = hartmann * hartmann;
    for (name, interval, reference) in [
        (
            "fluid power",
            accounting.fluid_power(),
            reference_fluid_power,
        ),
        ("wall power", accounting.wall_power(), reference_wall_power),
        (
            "motional power",
            accounting.motional_power(),
            -reference_lorentz_power,
        ),
    ] {
        assert_encloses(name, interval, reference / hartmann_squared, POWER_EXPONENT);
    }

    let signed_residual = accounting.work_residual();
    let (lower, upper) = signed_residual.bounds();
    let min_magnitude = if lower <= 0 && 0 <= upper {
        0
    } else {
        lower.unsigned_abs().min(upper.unsigned_abs())
    };
    let (reference_lower, reference_upper) = outward(
        reference_absolute_work_residual / hartmann_squared,
        POWER_EXPONENT,
    )
    .bounds();
    assert!(
        min_magnitude <= u128::try_from(reference_lower).unwrap()
            && u128::try_from(reference_upper).unwrap() <= signed_residual.magnitude(),
        "absolute electrical work residual misses reference value {reference_absolute_work_residual}"
    );
}
