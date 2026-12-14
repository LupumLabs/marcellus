//! Extracted stencils and traversals for the native periodic CT tangent.

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Layout {
    pub(super) nx: usize,
    pub(super) ny: usize,
    pub(super) nz: usize,
    pub(super) plane: usize,
    pub(super) sites: usize,
}

struct Weights {
    hodge: [i64; 3],
    area: [i64; 3],
    viscous: [i64; 3],
    motion_left: [i64; 3],
    motion_right: [i64; 3],
}

fn weights(axis_lengths: [u8; 3], guide: [i16; 3]) -> Weights {
    let [hx, hy, hz] = axis_lengths;
    let [x, y, z] = [hx as i64, hy as i64, hz as i64];
    let [gx, gy, gz] = widen(guide);
    let [ax, ay, az] = [y * z, z * x, x * y];
    Weights {
        hodge: [x * x, y * y, z * z],
        area: [ax, ay, az],
        viscous: [ax * ax, ay * ay, az * az],
        motion_left: [x * gz, y * gx, z * gy],
        motion_right: [x * gy, y * gz, z * gx],
    }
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

pub(super) fn site_neighbors(layout: &Layout, site: usize) -> ([usize; 3], [usize; 3]) {
    let (xm, xp) = neighbors(site, layout.nx, 1);
    let (ym, yp) = neighbors(site, layout.ny, layout.nx);
    let (zm, zp) = neighbors(site, layout.nz, layout.plane);
    ([xm, ym, zm], [xp, yp, zp])
}

fn widen(row: [i16; 3]) -> [i64; 3] {
    let [x, y, z] = row;
    [x as i64, y as i64, z as i64]
}

fn scale(row: [i64; 3], weights: [i64; 3]) -> [i64; 3] {
    let [x, y, z] = row;
    let [wx, wy, wz] = weights;
    [wx * x, wy * y, wz * z]
}

fn negate(row: [i64; 3]) -> [i64; 3] {
    let [x, y, z] = row;
    [-x, -y, -z]
}

fn curl_component(
    positive_plus: i64,
    positive_minus: i64,
    negative_plus: i64,
    negative_minus: i64,
) -> i64 {
    (positive_plus - positive_minus) - (negative_plus - negative_minus)
}

pub(super) fn curl(center: [i64; 3], x: [i64; 3], y: [i64; 3], z: [i64; 3]) -> [i64; 3] {
    let [cx, cy, cz] = center;
    let [_, xy, xz] = x;
    let [yx, _, yz] = y;
    let [zx, zy, _] = z;
    [
        curl_component(yz, cz, zy, cy),
        curl_component(zx, cx, xz, cz),
        curl_component(xy, cy, yx, cx),
    ]
}

fn current_row(flux: &[[i16; 3]], hodge: [i64; 3], site: usize, minus: [usize; 3]) -> [i64; 3] {
    let [xm, ym, zm] = minus;
    negate(curl(
        scale(widen(flux[site]), hodge),
        scale(widen(flux[xm]), hodge),
        scale(widen(flux[ym]), hodge),
        scale(widen(flux[zm]), hodge),
    ))
}

fn motion_component(
    left_weight: i64,
    left_center: i64,
    left_partner: i64,
    right_weight: i64,
    right_center: i64,
    right_partner: i64,
) -> i64 {
    left_weight * (left_center + left_partner) - right_weight * (right_center + right_partner)
}

fn motional_voltage_row(
    velocity: &[[i16; 3]],
    weights: &Weights,
    site: usize,
    minus: [usize; 3],
) -> [i64; 3] {
    let [xm, ym, zm] = minus;
    let [cx, cy, cz] = widen(velocity[site]);
    let [_, xy, xz] = widen(velocity[xm]);
    let [yx, _, yz] = widen(velocity[ym]);
    let [zx, zy, _] = widen(velocity[zm]);
    let [lx, ly, lz] = weights.motion_left;
    let [rx, ry, rz] = weights.motion_right;
    [
        motion_component(lx, cy, zy, rx, cz, yz),
        motion_component(ly, cz, xz, ry, cx, zx),
        motion_component(lz, cx, yx, rz, cy, xy),
    ]
}

fn ideal_rate_row(voltage: &[[i64; 3]], site: usize, plus: [usize; 3]) -> [i64; 3] {
    let [xp, yp, zp] = plus;
    curl(voltage[site], voltage[xp], voltage[yp], voltage[zp])
}

fn resistive_rate_row(
    current: &[[i64; 3]],
    hodge: [i64; 3],
    site: usize,
    plus: [usize; 3],
) -> [i64; 3] {
    let [xp, yp, zp] = plus;
    negate(curl(
        scale(current[site], hodge),
        scale(current[xp], hodge),
        scale(current[yp], hodge),
        scale(current[zp], hodge),
    ))
}

fn lorentz_row(current: &[[i64; 3]], weights: &Weights, site: usize, plus: [usize; 3]) -> [i64; 3] {
    let [xp, yp, zp] = plus;
    let [cx, cy, cz] = current[site];
    let [_, xy, xz] = current[xp];
    let [yx, _, yz] = current[yp];
    let [zx, zy, _] = current[zp];
    let [lx, ly, lz] = weights.motion_left;
    let [rx, ry, rz] = weights.motion_right;
    // Velocity component i receives the right term from edge j and the left
    // term from edge k. Negating the transpose reverses both signs.
    [
        motion_component(ry, cy, zy, lz, cz, yz),
        motion_component(rz, cz, xz, lx, cx, zx),
        motion_component(rx, cx, yx, ly, cy, xy),
    ]
}

#[derive(Clone, Copy)]
enum NativeCtStage {
    Current,
    MotionalVoltage,
    IdealRate,
    ResistiveRate,
    Lorentz,
}

fn compute_row(
    layout: &Layout,
    stage: NativeCtStage,
    weights: &Weights,
    velocity: &[[i16; 3]],
    flux: &[[i16; 3]],
    source: &[[i64; 3]],
    site: usize,
) -> [i64; 3] {
    let (minus, plus) = site_neighbors(layout, site);
    match stage {
        NativeCtStage::Current => current_row(flux, weights.hodge, site, minus),
        NativeCtStage::MotionalVoltage => motional_voltage_row(velocity, weights, site, minus),
        NativeCtStage::IdealRate => ideal_rate_row(source, site, plus),
        NativeCtStage::ResistiveRate => resistive_rate_row(source, weights.hodge, site, plus),
        NativeCtStage::Lorentz => lorentz_row(source, weights, site, plus),
    }
}

fn fill(
    layout: &Layout,
    stage: NativeCtStage,
    weights: &Weights,
    velocity: &[[i16; 3]],
    flux: &[[i16; 3]],
    source: &[[i64; 3]],
    out: &mut [[i64; 3]],
) {
    let mut site = 0;
    while site < layout.sites {
        out[site] = compute_row(layout, stage, weights, velocity, flux, source, site);
        site += 1;
    }
}

fn pressure_divergence(
    velocity: &[[i16; 3]],
    area: [i64; 3],
    site: usize,
    plus: [usize; 3],
) -> i64 {
    let [xp, yp, zp] = plus;
    let [cx, cy, cz] = widen(velocity[site]);
    let [x, _, _] = velocity[xp];
    let [_, y, _] = velocity[yp];
    let [_, _, z] = velocity[zp];
    let [ax, ay, az] = area;
    ax * (x as i64 - cx) + ay * (y as i64 - cy) + az * (z as i64 - cz)
}

fn pressure_force(pressure: &[i16], area: [i64; 3], site: usize, minus: [usize; 3]) -> [i64; 3] {
    let [xm, ym, zm] = minus;
    let p = pressure[site] as i64;
    scale(
        [
            pressure[xm] as i64 - p,
            pressure[ym] as i64 - p,
            pressure[zm] as i64 - p,
        ],
        area,
    )
}

fn difference(left: [i64; 3], right: [i64; 3]) -> [i64; 3] {
    let [lx, ly, lz] = left;
    let [rx, ry, rz] = right;
    [lx - rx, ly - ry, lz - rz]
}

fn second_difference(minus: [i64; 3], center: [i64; 3], plus: [i64; 3]) -> [i64; 3] {
    difference(difference(plus, center), difference(center, minus))
}

fn viscous_force(
    velocity: &[[i16; 3]],
    viscous: [i64; 3],
    site: usize,
    minus: [usize; 3],
    plus: [usize; 3],
) -> [i64; 3] {
    let [xm, ym, zm] = minus;
    let [xp, yp, zp] = plus;
    let center = widen(velocity[site]);
    let [x0, x1, x2] = second_difference(widen(velocity[xm]), center, widen(velocity[xp]));
    let [y0, y1, y2] = second_difference(widen(velocity[ym]), center, widen(velocity[yp]));
    let [z0, z1, z2] = second_difference(widen(velocity[zm]), center, widen(velocity[zp]));
    let [wx, wy, wz] = viscous;
    [
        wx * x0 + wy * y0 + wz * z0,
        wx * x1 + wy * y1 + wz * z1,
        wx * x2 + wy * y2 + wz * z2,
    ]
}

fn dot(left: [i64; 3], right: [i64; 3]) -> i128 {
    let [lx, ly, lz] = left;
    let [rx, ry, rz] = right;
    (lx as i128) * (rx as i128) + (ly as i128) * (ry as i128) + (lz as i128) * (rz as i128)
}

fn viscous_loss(velocity: &[[i16; 3]], viscous: [i64; 3], site: usize, plus: [usize; 3]) -> i128 {
    let [xp, yp, zp] = plus;
    let center = widen(velocity[site]);
    let dx = difference(widen(velocity[xp]), center);
    let dy = difference(widen(velocity[yp]), center);
    let dz = difference(widen(velocity[zp]), center);
    let [wx, wy, wz] = viscous;
    (wx as i128) * dot(dx, dx) + (wy as i128) * dot(dy, dy) + (wz as i128) * dot(dz, dz)
}

/// Independently evaluated powers in their fixed numerator units.
///
/// Here H = μV and R = σV, where V is the cell volume. The pressure input
/// carries its own unit. The viscous unit is ρVν / V².
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkLedger {
    /// Current paired with the motional voltage, in units of 1/(2H).
    pub ideal_edge_work_numerator: i128,
    /// Hodge-weighted flux paired with the ideal rate, in units of 1/(2H).
    pub ideal_magnetic_work_numerator: i128,
    /// Velocity paired with the Lorentz load, in units of 1/(2H).
    pub lorentz_work_numerator: i128,
    /// Current paired with the resistive voltage, in units of 1/(H²R).
    pub joule_loss_numerator: i128,
    /// Hodge-weighted flux paired with the resistive rate, in units of 1/(H²R).
    pub resistive_magnetic_work_numerator: i128,
    /// Pressure paired with area-weighted velocity divergence.
    pub pressure_divergence_work_numerator: i128,
    /// Velocity paired with the adjoint pressure load.
    pub pressure_force_work_numerator: i128,
    /// Sum of squared forward velocity differences weighted by squared areas.
    pub viscous_loss_numerator: i128,
    /// Velocity paired with the area-squared-weighted component Laplacian.
    pub viscous_force_work_numerator: i128,
}

fn add_work(left: WorkLedger, right: WorkLedger) -> WorkLedger {
    WorkLedger {
        ideal_edge_work_numerator: left.ideal_edge_work_numerator + right.ideal_edge_work_numerator,
        ideal_magnetic_work_numerator: left.ideal_magnetic_work_numerator
            + right.ideal_magnetic_work_numerator,
        lorentz_work_numerator: left.lorentz_work_numerator + right.lorentz_work_numerator,
        joule_loss_numerator: left.joule_loss_numerator + right.joule_loss_numerator,
        resistive_magnetic_work_numerator: left.resistive_magnetic_work_numerator
            + right.resistive_magnetic_work_numerator,
        pressure_divergence_work_numerator: left.pressure_divergence_work_numerator
            + right.pressure_divergence_work_numerator,
        pressure_force_work_numerator: left.pressure_force_work_numerator
            + right.pressure_force_work_numerator,
        viscous_loss_numerator: left.viscous_loss_numerator + right.viscous_loss_numerator,
        viscous_force_work_numerator: left.viscous_force_work_numerator
            + right.viscous_force_work_numerator,
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "Extraction uses separate slice borrows."
)]
fn work_row(
    layout: &Layout,
    weights: &Weights,
    velocity: &[[i16; 3]],
    flux: &[[i16; 3]],
    pressure: &[i16],
    current: &[[i64; 3]],
    motional_voltage: &[[i64; 3]],
    ideal_rate: &[[i64; 3]],
    resistive_rate: &[[i64; 3]],
    lorentz: &[[i64; 3]],
    site: usize,
) -> WorkLedger {
    let (minus, plus) = site_neighbors(layout, site);
    let u = widen(velocity[site]);
    let hb = scale(widen(flux[site]), weights.hodge);
    let q = current[site];
    let r = scale(q, weights.hodge);
    let divergence = pressure_divergence(velocity, weights.area, site, plus);
    let pressure_load = pressure_force(pressure, weights.area, site, minus);
    let viscous_load = viscous_force(velocity, weights.viscous, site, minus, plus);
    WorkLedger {
        ideal_edge_work_numerator: dot(q, motional_voltage[site]),
        ideal_magnetic_work_numerator: dot(hb, ideal_rate[site]),
        lorentz_work_numerator: dot(u, lorentz[site]),
        joule_loss_numerator: dot(q, r),
        resistive_magnetic_work_numerator: dot(hb, resistive_rate[site]),
        pressure_divergence_work_numerator: (pressure[site] as i128) * (divergence as i128),
        pressure_force_work_numerator: dot(u, pressure_load),
        viscous_loss_numerator: viscous_loss(velocity, weights.viscous, site, plus),
        viscous_force_work_numerator: dot(u, viscous_load),
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "Extraction uses separate slice borrows."
)]
fn diagnostics(
    layout: &Layout,
    weights: &Weights,
    velocity: &[[i16; 3]],
    flux: &[[i16; 3]],
    pressure: &[i16],
    current: &[[i64; 3]],
    motional_voltage: &[[i64; 3]],
    ideal_rate: &[[i64; 3]],
    resistive_rate: &[[i64; 3]],
    lorentz: &[[i64; 3]],
) -> WorkLedger {
    let mut work = WorkLedger {
        ideal_edge_work_numerator: 0,
        ideal_magnetic_work_numerator: 0,
        lorentz_work_numerator: 0,
        joule_loss_numerator: 0,
        resistive_magnetic_work_numerator: 0,
        pressure_divergence_work_numerator: 0,
        pressure_force_work_numerator: 0,
        viscous_loss_numerator: 0,
        viscous_force_work_numerator: 0,
    };
    let mut site = 0;
    // Three component products per site and the u32 site cap give bounds
    // 2^107 for ideal/Lorentz, 2^116 for resistive/Joule and 2^81 for pressure.
    // The nine directional squares per site and the Laplacian work both
    // give totals below 2^100. These bounds apply to every partial sum.
    while site < layout.sites {
        let row = work_row(
            layout,
            weights,
            velocity,
            flux,
            pressure,
            current,
            motional_voltage,
            ideal_rate,
            resistive_rate,
            lorentz,
            site,
        );
        work = add_work(work, row);
        site += 1;
    }
    work
}

/// Fill the four tangent fields and reduce the independent work pairings.
#[allow(
    clippy::too_many_arguments,
    reason = "Extraction uses separate slice borrows."
)]
pub(super) fn replay(
    layout: &Layout,
    axis_lengths: [u8; 3],
    velocity: &[[i16; 3]],
    flux: &[[i16; 3]],
    pressure: &[i16],
    guide: [i16; 3],
    current: &mut [[i64; 3]],
    motional_voltage: &mut [[i64; 3]],
    ideal_rate: &mut [[i64; 3]],
    resistive_rate: &mut [[i64; 3]],
    lorentz: &mut [[i64; 3]],
) -> WorkLedger {
    // Inputs have magnitude at most 2^15 and each axis length is below 2^8.
    // Hodge and area weights are below 2^16, squared areas below 2^32, and
    // the signed motion weights below 2^23. The four-term incidence gives
    // |Hhat*b| < 2^31, |q| < 2^33, |r| < 2^49 and |-Cr| < 2^51. The two
    // weighted pairs give |m| < 2^40 and |L| < 2^58, so |Cm| < 2^42.
    // Pressure loads, area divergence, and viscous Laplacian rows are below
    // 2^32, 2^34, and 2^51. All intermediate row operations fit i64.
    let weights = weights(axis_lengths, guide);
    fill(
        layout,
        NativeCtStage::Current,
        &weights,
        velocity,
        flux,
        motional_voltage,
        current,
    );
    fill(
        layout,
        NativeCtStage::MotionalVoltage,
        &weights,
        velocity,
        flux,
        current,
        motional_voltage,
    );
    fill(
        layout,
        NativeCtStage::IdealRate,
        &weights,
        velocity,
        flux,
        motional_voltage,
        ideal_rate,
    );
    fill(
        layout,
        NativeCtStage::ResistiveRate,
        &weights,
        velocity,
        flux,
        current,
        resistive_rate,
    );
    fill(
        layout,
        NativeCtStage::Lorentz,
        &weights,
        velocity,
        flux,
        current,
        lorentz,
    );
    diagnostics(
        layout,
        &weights,
        velocity,
        flux,
        pressure,
        current,
        motional_voltage,
        ideal_rate,
        resistive_rate,
        lorentz,
    )
}
