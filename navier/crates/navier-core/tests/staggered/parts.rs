//! Fields written part by part, and sums taken layer by layer.
use navier_core::staggered::{
    CellsPart, CellsSlab, EnergyRatesSum, ExactSum, FacesPart, FacesSlab, Scalar, Side,
    add_buoyancy, add_transport, drag_power_in, drag_work_rows, energy_rates_in, kinetic_energy_in,
    velocity_squares_in, work_rows,
};

use super::*;

fn face_bits<const D: usize>(faces: &Faces<D>) -> Vec<u64> {
    let rows = faces.rows().flat_map(|(_, row)| row);
    rows.map(|u| u.to_bits()).collect()
}

/// Every kernel writes the same bits, whatever the parts it writes them in.
pub fn match_the_whole<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let velocity = rough(&layout, &mut noise);
    let pressure = cells(&layout, &mut noise);
    let drag = Drag::sample(&layout, |_, _| noise().max(0.0) + 1e-3, |_, _| 0.7).unwrap();
    let mut scalar = Scalar::zeros(&layout, |_, _| Side::Held(0.3)).unwrap();
    scalar.set(&pressure).unwrap();
    let pull = from_fn(|b| 0.5 + b as f64);

    let mut before = zeros(&layout);
    scribble(&mut before, &mut noise);
    let write_faces = |part: &mut FacesPart<'_, D>| {
        add_convection(&velocity, &mut *part).unwrap();
        add_viscosity(&velocity, NU, &mut *part).unwrap();
        add_drag(&velocity, &drag, &mut *part).unwrap();
        add_buoyancy(&scalar, pull, 0.2, &mut *part).unwrap();
        subtract_gradient(&pressure, part).unwrap();
    };
    let write_cells = |part: &mut CellsPart<'_, D>| {
        divergence(&velocity, &mut *part).unwrap();
        add_transport(&velocity, &scalar, NU, part).unwrap();
    };
    let both = [velocity.clone(), rough(&layout, &mut noise)];
    let write_sum = |part: &mut CellsPart<'_, D>| divergence_of_sum(&both, part).unwrap();
    let mut sum = cells(&layout, || f64::NAN);
    write_sum(&mut (&mut sum).into());
    let (mut faces, mut sums) = (before.clone(), cells(&layout, || 0.0));
    write_faces(&mut (&mut faces).into());
    write_cells(&mut (&mut sums).into());

    let layers = layout.cells()[0];
    for thickness in [0, 1, 2, layers - 1, layers, usize::MAX] {
        let mut parts = before.clone();
        let mut next = 0;
        for mut part in parts.parts_mut(thickness) {
            assert_eq!(part.layers().start, next);
            next = part.layers().end;
            write_faces(&mut part);
        }
        assert_eq!(next, layers);
        assert_eq!(face_bits(&parts), face_bits(&faces));

        let mut parts = cells(&layout, || f64::NAN);
        for mut part in parts.parts_mut(thickness) {
            let cells = part.values_mut().len();
            assert_eq!(cells * layers, part.layers().len() * sums.values().len());
            write_cells(&mut part);
        }
        assert_eq!(parts.values(), sums.values());
        parts
            .parts_mut(thickness)
            .for_each(|mut part| write_sum(&mut part));
        assert_eq!(parts.values(), sum.values());
    }

    // The rows of a part are those of its layers.
    for (mut part, layer) in before.clone().parts_mut(1).zip(0..) {
        let own = part.rows_mut().map(|(a, row)| (a, row.to_vec()));
        let those = before.rows_in(layer..layer + 1);
        assert!(own.eq(those.map(|(a, row)| (a, row.to_vec()))));
    }

    // Owned slabs write bit-identically to whole fields and expose the same rows.
    for thickness in [1, 2, layers - 1, layers] {
        let mut assembled_faces = zeros(&layout);
        let mut assembled_cells = cells(&layout, || f64::NAN);
        let mut scratch = CellsSlab::zeros(&layout, 0..thickness).unwrap();
        for start in (0..layers).step_by(thickness) {
            let range = start..layers.min(start + thickness);
            let mut face_slab = FacesSlab::zeros(&layout, range.clone()).unwrap();
            for ((_, dst), (_, src)) in face_slab
                .as_part_mut()
                .rows_mut()
                .zip(before.rows_in(range.clone()))
            {
                dst.copy_from_slice(src);
            }
            write_faces(&mut face_slab.as_part_mut());
            face_slab.copy_into(&mut assembled_faces).unwrap();
            let slab_rows = face_slab.rows().map(|(a, row)| (a, row.to_vec()));
            let whole_rows = faces
                .rows_in(range.clone())
                .map(|(a, row)| (a, row.to_vec()));
            assert!(slab_rows.eq(whole_rows));

            let mut cell_slab = CellsSlab::zeros(&layout, range.clone()).unwrap();
            write_cells(&mut cell_slab.as_part_mut());
            cell_slab.copy_into(&mut assembled_cells).unwrap();

            let mut part = scratch.as_part_for_mut(range.clone()).unwrap();
            part.values_mut().fill(0.0);
            write_cells(&mut part);
            assert_eq!(part.values_mut(), cell_slab.values());
        }
        assert_eq!(face_bits(&assembled_faces), face_bits(&faces));
        assert_eq!(assembled_cells.values(), sums.values());
    }
}

#[test]
fn slabs_handle_clamped_ranges_and_layout_mismatch() {
    let layout = Layout::new([4, 5], [1.0; 2], [Ends::Periodic; 2]).unwrap();
    let other = Layout::new([4, 6], [1.0; 2], [Ends::Periodic; 2]).unwrap();

    let inverted = Range { start: 3, end: 1 };
    for empty_range in [4..usize::MAX, 10..20, inverted] {
        let c = CellsSlab::zeros(&layout, empty_range.clone()).unwrap();
        let f = FacesSlab::zeros(&layout, empty_range).unwrap();
        assert!(c.layers().is_empty() && c.values().is_empty());
        assert!(f.layers().is_empty() && f.rows().count() == 0);
        let mut dest_c = cells(&layout, || 7.0);
        let mut dest_f = zeros(&layout);
        c.copy_into(&mut dest_c).unwrap();
        f.copy_into(&mut dest_f).unwrap();
        assert_eq!(dest_c.values(), [7.0; 20]);
    }

    let mut two_layer = CellsSlab::zeros(&layout, 0..2).unwrap();
    assert_eq!(two_layer.layout(), &layout);
    assert!(two_layer.as_part_for_mut(1..3).is_some());
    assert!(two_layer.as_part_for_mut(0..3).is_none());

    let mut foreign_cells = cells(&other, || 9.0);
    let mut foreign_faces = zeros(&other);
    let face_slab = FacesSlab::zeros(&layout, 1..3).unwrap();
    assert_eq!(face_slab.layout(), &layout);
    assert_eq!(two_layer.copy_into(&mut foreign_cells), Err(LayoutMismatch));
    assert_eq!(face_slab.copy_into(&mut foreign_faces), Err(LayoutMismatch));
    assert_eq!(foreign_cells.values(), [9.0; 24]);
}

#[test]
fn there_is_nothing_past_the_last_layer() {
    let layout = Layout::new([4, 5], [1.0; 2], [Ends::Periodic; 2]).unwrap();
    let velocity = rough(&layout, &mut noise(1));
    let drag = Drag::sample(&layout, |_, _| 1.0, |_, _| 0.0).unwrap();
    let faces = velocity.faces();
    assert_eq!(faces.rows_in(2..usize::MAX).count(), 4);
    for layer in [4, 5, 1000, usize::MAX] {
        let layers = layer..usize::MAX;
        assert_eq!(faces.rows_in(layers.clone()).count(), 0);
        let rows = drag_work_rows(&velocity, &drag, 1.0, layers).unwrap();
        assert_eq!(rows.count(), 0);
        let rates = energy_rates_in(&velocity, NU, layer).total();
        let sums = [
            kinetic_energy_in(&velocity, layer),
            rates.dissipation,
            rates.wall_power,
        ];
        assert_eq!(sums, [0.0; 3]);
    }
}

#[test]
fn two_half_subnormal_layers_survive_the_global_rounding() {
    let layout = Layout::new([4; 2], [4.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut faces = zeros(&layout);
    for (_, row) in faces.rows_mut().take(2) {
        row[0] = 2.0_f64.powi(-537);
    }
    let velocity = faces.close();
    for layer in 0..4 {
        assert_eq!(kinetic_energy_in(&velocity, layer), 0.0);
    }
    assert_eq!(kinetic_energy(&velocity).to_bits(), 1);
}

#[test]
fn the_least_square_breaks_a_normal_midpoint_tie() {
    let layout = Layout::new([4; 2], [4.0, 8.0], [Ends::Periodic; 2]).unwrap();
    let mut faces = zeros(&layout);
    let half = 2.0_f64.powi(-27);
    faces
        .rows_mut()
        .next()
        .unwrap()
        .1
        .copy_from_slice(&[1.0, half, half, 0.0]);
    assert_eq!(kinetic_energy(&faces.clone().close()), 1.0);
    faces.rows_mut().last().unwrap().1[3] = f64::from_bits(1);
    assert_eq!(kinetic_energy(&faces.close()), 1.0_f64.next_up());
}

/// Squared velocities merge exactly. Rates retain their layer order.
pub fn sum_to_the_whole<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let velocity = rough(&layout, &mut noise);
    let drag = Drag::sample(&layout, |_, _| noise().max(0.0) + 1e-3, |_, _| 0.7).unwrap();
    let layers = || 0..layout.cells()[0];

    let report = |sum: &ExactSum| sum.scaled_total(0.5, layout.cell_volume());
    let mut squares = ExactSum::ZERO;
    for i in layers().rev() {
        let part = velocity_squares_in(&velocity, i..i + 1);
        assert_eq!(report(&part), kinetic_energy_in(&velocity, i));
        squares.merge(&part);
    }
    assert_eq!(report(&squares), kinetic_energy(&velocity));
    squares.merge_negated(&velocity_squares_in(&velocity, layers()));
    assert!(squares.is_finite());
    assert_eq!(squares.sign(), 0);
    let mut rates = EnergyRatesSum::ZERO;
    layers().for_each(|i| rates += energy_rates_in(&velocity, NU, i));
    assert_eq!(rates.total(), energy_rates(&velocity, NU));

    // The rows of a drag are the same in any parts, and no other row counts.
    let spent = |layers| drag_work_rows(&velocity, &drag, 0.3, layers).unwrap();
    let whole: Vec<_> = spent(layers()).collect();
    let mut power = ExactSum::ZERO;
    for i in layers().rev() {
        power.merge(&drag_power_in(&velocity, &drag, i..i + 1).unwrap());
    }
    let volume = layout.cell_volume();
    let reported = power.scaled_total(0.3, volume);
    assert_eq!(
        reported.to_bits(),
        drag_work(&velocity, &drag, 0.3).unwrap().to_bits()
    );
    power.merge_negated(&drag_power_in(&velocity, &drag, layers()).unwrap());
    assert!(power.is_finite());
    assert_eq!(power.sign(), 0);
    let mut held = vec![Vec::new(); layout.cells()[0]];
    for face in drag.faces() {
        let mut row = (face.axis, face.index);
        row.1[D - 1] = 0;
        let rows: &mut Vec<_> = &mut held[face.index[0]];
        if rows.last() != Some(&row) {
            rows.push(row);
        }
    }
    for (layer, rows) in held.iter().enumerate() {
        let alone: Vec<_> = spent(layer..layer + 1).collect();
        assert_eq!(alone.len(), rows.len());
        assert!(alone.iter().eq(whole.iter().filter(|row| row.0 == layer)));
    }

    // So are those of a force, and they make up its work.
    let mut force = zeros(&layout);
    scribble(&mut force, &mut noise);
    let expected = work(&force, &velocity, 0.3).unwrap();
    let spent =
        |part: &FacesPart<'_, D>| -> Vec<_> { work_rows(part, &velocity, 0.3).unwrap().collect() };
    let whole = spent(&(&mut force).into());
    assert_eq!(whole.len(), force.rows().count());
    let total: f64 = whole.iter().map(|(_, work)| work).sum();
    let size: f64 = whole.iter().map(|(_, work)| work.abs()).sum();
    assert!(
        (volume * total - expected).abs() <= 1e-12 * volume * size,
        "{total} {expected}"
    );
    for part in force.parts_mut(2) {
        let those = whole.iter().filter(|row| part.layers().contains(&row.0));
        assert!(spent(&part).iter().eq(those));
    }
}
