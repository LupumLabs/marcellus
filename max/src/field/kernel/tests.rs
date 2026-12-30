//! Independent coordinate labels for every active sample of a small box.

use super::{AXES, Fields, Grid, Scheme, ahead, behind};
use crate::field::{Domain, Ends, Limits, Medium, Setup, TimeStep, beside, media::Cells};

const TERMS: [[[usize; 2]; 2]; 3] = [[[1, 2], [2, 1]], [[2, 0], [0, 2]], [[0, 1], [1, 0]]];

fn label(axis: usize, [i, j, k]: [usize; 3]) -> f64 {
    (1 + axis + 3 * (i + 16 * (j + 16 * k))) as f64
}

fn edge(grid: &Grid, axis: usize, mut at: [usize; 3]) -> f64 {
    for b in AXES {
        if b == axis {
            continue;
        }
        let on_end = at[b] == 0 || at[b] == grid.cells[b];
        match grid.ends[b] {
            Ends::Conducting if on_end => return 0.0,
            Ends::Periodic => at[b] %= grid.cells[b],
            _ => {}
        }
    }
    label(axis, at)
}

// Build the Cartesian products without using the solver's spans, rows or strides.
fn check_entries<const D: usize>(grid: &Grid, cells: [usize; D], ends: [Ends; D]) {
    assert_eq!(grid.inner(), D - 1);
    let z = cells.get(2).copied().unwrap_or(0);
    let check = |extent, planes: [bool; 3]| {
        let mut expected = Vec::new();
        for i in 0..=cells[0] {
            for j in 0..=cells[1] {
                for k in 0..=z {
                    let at = [i, j, k];
                    let present = (0..D).all(|b| {
                        if at[b] == cells[b] {
                            return planes[b] && ends[b] == Ends::Open;
                        }
                        at[b] != 0 || !planes[b] || ends[b] != Ends::Conducting
                    });
                    if present {
                        let index = (0..D).fold(0, |v, b| v * (cells[b] + 2) + at[b] + 1);
                        expected.push((at, index));
                    }
                }
            }
        }
        assert_eq!(grid.entries(extent).collect::<Vec<_>>(), expected);
    };
    check(grid.all(), [false; 3]);
    for a in 0..3 {
        check(grid.edges(a), [0, 1, 2].map(|b| a != b));
        check(grid.faces(a), [0, 1, 2].map(|b| a == b));
    }
}

fn check_edges(grid: &Grid, carried: [bool; 3]) -> [Vec<f64>; 3] {
    let mut electric = grid.blocks(carried).unwrap();
    for (axis, block) in electric.iter_mut().enumerate() {
        if carried[axis] {
            for (at, index) in grid.entries(grid.edges(axis)) {
                block[index] = label(axis, at);
            }
            grid.wrap_edges(axis, block);
        }
    }
    for (normal, terms) in TERMS.into_iter().enumerate() {
        for (first, len) in grid.rows(grid.faces(normal)) {
            let pairs = ahead(grid, &electric, normal, grid.entry(first), len);
            for ([along, component], pair) in terms.into_iter().zip(pairs) {
                if along > grid.inner() || !carried[component] {
                    assert!(pair.is_none());
                    continue;
                }
                let (axis, low, high) = pair.unwrap();
                assert_eq!((axis, low.len(), high.len()), (component, len, len));
                for k in 0..len {
                    let mut at = first;
                    at[grid.inner()] += k;
                    assert_eq!(low[k], edge(grid, axis, at));
                    at[along] += 1;
                    assert_eq!(high[k], edge(grid, axis, at));
                }
            }
        }
    }
    electric
}

fn check_induction<const D: usize>(setup: &Setup<D>, carried: [bool; 3]) {
    let grid = &setup.grid;
    let flux = beside::<D>(carried);
    let medium = Cells::Same(Medium::new(1.0, 1.0).unwrap());
    let scheme = Scheme::new(grid, setup, flux, &medium).unwrap();
    let mut fields = Fields {
        electric: check_edges(grid, carried),
        flux: grid.blocks(flux).unwrap(),
    };
    // Integral labels double as exact vector potential integrals.
    fields.set_flux(grid, &scheme).unwrap();
    assert_eq!(fields.max_net_flux(grid, &scheme), 0.0);
    let q = scheme.quantum.unit();
    for stepped in [false, true] {
        if stepped {
            fields.induce(grid, &scheme, None, scheme.dt);
            assert_eq!(fields.max_net_flux(grid, &scheme), 0.0);
        }
        for (normal, terms) in TERMS.into_iter().enumerate().filter(|&(a, _)| flux[a]) {
            let block = &fields.flux[normal];
            for b in 0..D {
                if b == normal || grid.ends[b] != Ends::Periodic {
                    continue;
                }
                let stride = (b + 1..D).map(|d| grid.cells[d] + 2).product::<usize>();
                let last = grid.cells[b] * stride;
                for slab in block.chunks_exact(last + 2 * stride) {
                    assert_eq!(slab[..stride], slab[last..last + stride]);
                }
            }
            for (at, index) in grid.entries(grid.faces(normal)) {
                let [first, second] = terms.map(|[along, axis]| {
                    if !carried[axis] || along > grid.inner() {
                        return 0.0;
                    }
                    let mut next = at;
                    next[along] += 1;
                    let value = |point| {
                        let v = edge(grid, axis, point);
                        if stepped {
                            let w = -scheme.dt * grid.spacing[axis];
                            v + (w * v / q).round_ties_even() * q
                        } else {
                            v
                        }
                    };
                    value(next) - value(at)
                });
                assert_eq!(block[index], first - second);
            }
        }
    }
}

/// Every mix of walls, seams and openings with one, two or three cells per axis.
fn boxes<const D: usize>(mut check: impl FnMut(&Setup<D>)) {
    for code in 0..9_usize.pow(D as u32) {
        let digit = |b: usize| code / 9_usize.pow(b as u32) % 9;
        let cells = std::array::from_fn(|b| 1 + digit(b) % 3);
        let ends =
            std::array::from_fn(|b| [Ends::Open, Ends::Periodic, Ends::Conducting][digit(b) / 3]);
        let domain = Domain::new([1.0; D], ends);
        let setup = Setup::new(
            domain,
            cells,
            TimeStep::Cfl(0.5),
            1_048_576.0,
            Limits::new(27),
        )
        .unwrap();
        check_entries(&setup.grid, cells, ends);
        check(&setup);
    }
}

#[test]
fn forward_rows_select_the_incident_edges_including_seams_and_walls() {
    boxes::<2>(|g| {
        check_induction(g, [false, false, true]);
        check_induction(g, [true, true, false]);
    });
    boxes::<3>(|g| check_induction(g, [true; 3]));
}

fn neighbors(grid: &Grid, at: [usize; 3], [along, normal]: [usize; 2]) -> [f64; 2] {
    let n = grid.cells[along];
    let i = at[along];
    let mut prev = at;
    prev[along] = if i == 0 { n - 1 } else { i - 1 };
    let low = if i != 0 || grid.ends[along] == Ends::Periodic {
        label(normal, prev)
    } else {
        0.0
    };
    let high = if i < n { label(normal, at) } else { 0.0 };
    [low, high]
}

fn check_transpose<const D: usize>(setup: &Setup<D>, carried: [bool; 3]) {
    let grid = &setup.grid;
    let flux = beside::<D>(carried);
    let medium = Cells::Same(Medium::new(1.0, 1.0).unwrap());
    let scheme = Scheme::new(grid, setup, flux, &medium).unwrap();
    let mut fields = Fields::zeros(grid, carried, flux).unwrap();
    let electric = check_edges(grid, carried);
    let mut forward = 0.0;
    for (normal, block) in fields.flux.iter_mut().enumerate().filter(|(a, _)| flux[*a]) {
        for (at, index) in grid.entries(grid.faces(normal)) {
            block[index] = label(normal, at);
            let [first, second] = ahead(grid, &electric, normal, index, 1)
                .map(|pair| pair.map_or(0.0, |(_, lo, hi)| hi[0] - lo[0]));
            forward += block[index] * (first - second);
        }
        grid.wrap_faces(normal, block);
    }
    fields.drive(grid, &scheme, None, None);
    let mut backward = 0.0;
    for (axis, terms) in TERMS.into_iter().enumerate().filter(|&(a, _)| carried[a]) {
        for (first, len) in grid.rows(grid.edges(axis)) {
            let start = grid.entry(first);
            let pairs = behind(grid, &fields.flux, axis, start, len);
            for k in 0..len {
                let mut at = first;
                at[grid.inner()] += k;
                let mut difference = [0.0; 2];
                let mut drive = [0.0; 2];
                for (i, [along, normal]) in terms.into_iter().enumerate() {
                    if along > grid.inner() || !flux[normal] {
                        assert!(pairs[i].is_none());
                        continue;
                    }
                    let (term, low, high) = pairs[i].unwrap();
                    assert_eq!((term, low.len(), high.len()), (terms[i], len, len));
                    let [lo, hi] = neighbors(grid, at, term);
                    assert_eq!([low[k], high[k]], [lo, hi]);
                    difference[i] = hi - lo;
                    drive[i] = scheme.curl[normal][along] * difference[i];
                }
                assert_eq!(fields.electric[axis][start + k], drive[0] - drive[1]);
                backward += electric[axis][start + k] * (difference[0] - difference[1]);
            }
        }
    }
    // Integer labels keep these unscaled dot products exact.
    assert_eq!(backward, forward);
}

#[test]
fn backward_rows_drive_the_transpose_including_zero_padding() {
    boxes::<2>(|g| {
        check_transpose(g, [false, false, true]);
        check_transpose(g, [true, true, false]);
    });
    boxes::<3>(|g| check_transpose(g, [true; 3]));
}

// Each cell supplies a quarter of the edge storage and half of each
// incident magnetic field. Powers of two keep the signed sums exact.
fn material([i, j, k]: [usize; 3]) -> f64 {
    f64::from(1_u32 << ((i + 2 * j + 3 * k) % 5))
}

fn loaded_edge<const D: usize>(setup: &Setup<D>, dt: f64, axis: usize, at: [usize; 3]) -> f64 {
    let grid = &setup.grid;
    let [p, q] = TERMS[axis][0];
    let h = grid.spacing;
    let scale = |b: usize| {
        if b < D {
            1.0 / (h[axis] * h[b] * h[b])
        } else {
            0.0
        }
    };
    // Both sides of a one-cell seam count, with opposite signs.
    let sides = |b: usize| {
        let n = grid.cells[b];
        let low = if at[b] == 0 && grid.ends[b] == Ends::Periodic {
            Some(n - 1)
        } else {
            at[b].checked_sub(1)
        };
        [low.map(|i| (i, -1.0)), (at[b] < n).then_some((at[b], 1.0))]
            .into_iter()
            .flatten()
    };
    let (mut epsilon, mut fraction) = (0.0, 0.0);
    let (mut first, mut second) = (0.0, 0.0);
    for (i, sign_p) in sides(p) {
        for (j, sign_q) in sides(q) {
            let mut cell = at;
            (cell[p], cell[q]) = (i, j);
            let m = material(cell);
            epsilon += m / 4.0;
            fraction += 0.25;
            let mut face = at;
            face[p] = i;
            first += sign_p * label(q, face) / (2.0 * m);
            face = at;
            face[q] = j;
            second += sign_q * label(p, face) / (2.0 * m);
        }
    }
    // Unit conductivity and unit sheet admittance. A second
    // opening halves the area of each exposed sheet.
    let mut sheet = 0.0;
    for b in [p, q] {
        if grid.ends[b] == Ends::Open && (at[b] == 0 || at[b] == grid.cells[b]) {
            sheet += 2.0 * fraction / h[b];
        }
    }
    let curl = scale(p) * first - scale(q) * second;
    let storage = epsilon / dt;
    let load = storage + 0.5 * (fraction + sheet);
    (2.0 * storage / load - 1.0) * label(axis, at) + curl / load
}

fn check_loaded<const D: usize>(setup: &Setup<D>, carried: [bool; 3]) {
    let grid = &setup.grid;
    let flux = beside::<D>(carried);
    let cells = Cells::each(
        grid.entries(grid.all())
            .map(|(at, _)| {
                let m = material(at);
                Medium::new(m, m).unwrap().with_conductivity(1.0).unwrap()
            })
            .collect(),
    );
    let scheme = Scheme::new(grid, setup, flux, &cells).unwrap();
    let media = cells
        .prepare(grid, carried, flux, scheme.dt)
        .unwrap()
        .unwrap();
    let mut fields = Fields::zeros(grid, carried, flux).unwrap();
    fields.electric = check_edges(grid, carried);
    for (normal, block) in fields.flux.iter_mut().enumerate().filter(|(a, _)| flux[*a]) {
        for (at, index) in grid.entries(grid.faces(normal)) {
            block[index] = label(normal, at);
        }
        grid.wrap_faces(normal, block);
    }
    fields.drive(grid, &scheme, Some(&media), None);

    for axis in AXES.into_iter().filter(|&a| carried[a]) {
        for (at, index) in grid.entries(grid.edges(axis)) {
            assert_eq!(
                fields.electric[axis][index],
                loaded_edge(setup, scheme.dt, axis, at),
                "axis {axis} at {at:?} in {:?} {:?}",
                grid.cells,
                grid.ends
            );
        }
    }
}

#[test]
fn prepared_drive_weights_each_incident_face_and_open_sheet() {
    boxes::<2>(|g| {
        check_loaded(g, [false, false, true]);
        check_loaded(g, [true, true, false]);
    });
    boxes::<3>(|g| check_loaded(g, [true; 3]));
}
