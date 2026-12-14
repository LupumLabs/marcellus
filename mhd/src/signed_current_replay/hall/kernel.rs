//! Extracted stencil and traversals for the exact periodic Hall tangent.

fn curl_component(
    positive_plus: i64,
    positive_minus: i64,
    negative_plus: i64,
    negative_minus: i64,
) -> i64 {
    (positive_plus - positive_minus) - (negative_plus - negative_minus)
}

fn gather_component(minus: i64, center: i64, plus: i64) -> i64 {
    minus + 2 * center + plus
}

fn cross_component(
    coefficient: i16,
    current_left: i64,
    current_right: i64,
    flux_left: i64,
    flux_right: i64,
) -> i64 {
    (coefficient as i64) * (current_left * flux_right - current_right * flux_left)
}

/// Admitted nonempty grid with x-fastest site order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Layout {
    pub(super) nx: usize,
    pub(super) ny: usize,
    pub(super) nz: usize,
    pub(super) plane: usize,
    pub(super) sites: usize,
}

/// The two wrapped neighbors in (minus, plus) order.
fn neighbors(site: usize, extent: usize, stride: usize) -> (usize, usize) {
    let last = extent - 1;
    let coordinate = (site / stride) % extent;
    // Each admitted stride times its extent is at most the site count.
    let wrap = stride * last;
    let minus = if coordinate == 0 {
        site + wrap
    } else {
        site - stride
    };
    let plus = if coordinate == last {
        site - wrap
    } else {
        site + stride
    };
    (minus, plus)
}

/// The stencil to apply to the available input tables.
#[derive(Clone, Copy)]
enum Stage {
    Magnetic,
    Current,
    Quadrature,
    Electric,
    Rate,
}

fn widen(row: [i16; 3]) -> [i64; 3] {
    let [x, y, z] = row;
    [x as i64, y as i64, z as i64]
}

fn read_row(
    from_potential: bool,
    potential: &[[i16; 3]],
    field: &[[i64; 3]],
    site: usize,
) -> [i64; 3] {
    if from_potential {
        widen(potential[site])
    } else {
        field[site]
    }
}

fn curl(
    layout: &Layout,
    from_potential: bool,
    potential: &[[i16; 3]],
    field: &[[i64; 3]],
    site: usize,
) -> [i64; 3] {
    let (xm, xp) = neighbors(site, layout.nx, 1);
    let (ym, yp) = neighbors(site, layout.ny, layout.nx);
    let (zm, zp) = neighbors(site, layout.nz, layout.plane);
    let [_, xm_y, xm_z] = read_row(from_potential, potential, field, xm);
    let [_, xp_y, xp_z] = read_row(from_potential, potential, field, xp);
    let [ym_x, _, ym_z] = read_row(from_potential, potential, field, ym);
    let [yp_x, _, yp_z] = read_row(from_potential, potential, field, yp);
    let [zm_x, zm_y, _] = read_row(from_potential, potential, field, zm);
    let [zp_x, zp_y, _] = read_row(from_potential, potential, field, zp);
    [
        curl_component(yp_z, ym_z, zp_y, zm_y),
        curl_component(zp_x, zm_x, xp_z, xm_z),
        curl_component(xp_y, xm_y, yp_x, ym_x),
    ]
}

fn gather(layout: &Layout, field: &[[i64; 3]], site: usize) -> [i64; 3] {
    let (minus, plus) = neighbors(site, layout.nx, 1);
    let [mx, my, mz] = field[minus];
    let [cx, cy, cz] = field[site];
    let [px, py, pz] = field[plus];
    [
        gather_component(mx, cx, px),
        gather_component(my, cy, py),
        gather_component(mz, cz, pz),
    ]
}

/// Evaluate one row. Magnetic reads the potential, quadrature reads B and J
/// from the first and second tables, and the other stages use the first table.
#[allow(
    clippy::too_many_arguments,
    reason = "Extraction uses separate slice borrows."
)]
fn compute_row(
    layout: &Layout,
    stage: Stage,
    potential: &[[i16; 3]],
    first: &[[i64; 3]],
    second: &[[i64; 3]],
    guide: [i16; 3],
    coefficient: i16,
    site: usize,
) -> [i64; 3] {
    // Each i16 operand has magnitude at most 2^15. Curl and gather each
    // amplify a numerator by at most four. With the guide included, the
    // B and J numerator bounds are 2^18 and 2^20. Gathered B and J are
    // bounded by 2^20 and 2^22, so the signed cross, E, and dB/dt are
    // bounded by 2^58, 2^60, and 2^62. All i64 intermediates fit.
    match stage {
        Stage::Magnetic => {
            let [bx, by, bz] = curl(layout, true, potential, first, site);
            let [gx, gy, gz] = widen(guide);
            [bx + 2 * gx, by + 2 * gy, bz + 2 * gz]
        }
        Stage::Current => curl(layout, false, potential, first, site),
        Stage::Quadrature => {
            // Gathered B and J denominators are 8 and 16, giving 128 for Q.
            let [jx, jy, jz] = gather(layout, second, site);
            let [bx, by, bz] = gather(layout, first, site);
            [
                cross_component(coefficient, jy, jz, by, bz),
                cross_component(coefficient, jz, jx, bz, bx),
                cross_component(coefficient, jx, jy, bx, by),
            ]
        }
        Stage::Electric => gather(layout, first, site),
        Stage::Rate => {
            let [x, y, z] = curl(layout, false, potential, first, site);
            [-x, -y, -z]
        }
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "Extraction uses separate slice borrows."
)]
fn fill(
    layout: &Layout,
    stage: Stage,
    potential: &[[i16; 3]],
    first: &[[i64; 3]],
    second: &[[i64; 3]],
    guide: [i16; 3],
    coefficient: i16,
    out: &mut [[i64; 3]],
) {
    let mut site = 0;
    while site < layout.sites {
        out[site] = compute_row(
            layout,
            stage,
            potential,
            first,
            second,
            guide,
            coefficient,
            site,
        );
        site += 1;
    }
}

fn dot(left: [i64; 3], right: [i64; 3]) -> i128 {
    let [lx, ly, lz] = left;
    let [rx, ry, rz] = right;
    (lx as i128) * (rx as i128) + (ly as i128) * (ry as i128) + (lz as i128) * (rz as i128)
}

fn diagnostics(
    layout: &Layout,
    potential: &[[i16; 3]],
    guide: [i16; 3],
    magnetic: &[[i64; 3]],
    electric: &[[i64; 3]],
    rate: &[[i64; 3]],
) -> (i128, Option<i128>) {
    let [gx, gy, gz] = guide;
    let has_helicity = gx == 0 && gy == 0 && gz == 0;
    // The dot sums have magnitude below 2^115 over at most u32::MAX sites,
    // even before their terms cancel.
    let mut energy = 0;
    let mut helicity = 0;
    let mut site = 0;
    while site < layout.sites {
        let b = magnetic[site];
        let db = rate[site];
        energy += dot(b, db);
        if has_helicity {
            helicity += dot(widen(potential[site]), db) - dot(b, electric[site]);
        }
        site += 1;
    }
    let helicity = if has_helicity { Some(helicity) } else { None };
    (energy, helicity)
}

/// Fill B, J, E and dB/dt using exactly four dense buffers.
#[allow(
    clippy::too_many_arguments,
    reason = "Extraction uses separate slice borrows."
)]
pub(super) fn replay(
    layout: &Layout,
    potential: &[[i16; 3]],
    guide: [i16; 3],
    coefficient: i16,
    magnetic: &mut [[i64; 3]],
    current: &mut [[i64; 3]],
    electric: &mut [[i64; 3]],
    rate: &mut [[i64; 3]],
) -> (i128, Option<i128>) {
    fill(
        layout,
        Stage::Magnetic,
        potential,
        current,
        electric,
        guide,
        coefficient,
        magnetic,
    );
    fill(
        layout,
        Stage::Current,
        potential,
        magnetic,
        electric,
        guide,
        coefficient,
        current,
    );
    fill(
        layout,
        Stage::Quadrature,
        potential,
        magnetic,
        current,
        guide,
        coefficient,
        rate,
    );
    // Once the adjoint gather produces E, the rate buffer can be overwritten.
    fill(
        layout,
        Stage::Electric,
        potential,
        rate,
        current,
        guide,
        coefficient,
        electric,
    );
    fill(
        layout,
        Stage::Rate,
        potential,
        electric,
        current,
        guide,
        coefficient,
        rate,
    );
    diagnostics(layout, potential, guide, magnetic, electric, rate)
}
