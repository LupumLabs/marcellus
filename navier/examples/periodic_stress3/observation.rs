use navier::cartesian::{Axis3, StokesFrame3};

pub(crate) const STRESS_NAMES: [&str; 6] = [
    "sigma_xx", "sigma_yy", "sigma_zz", "sigma_xy", "sigma_xz", "sigma_yz",
];

pub(crate) fn mean(values: &[f64]) -> Result<f64, &'static str> {
    if values.is_empty() {
        return Err("empty pressure observation");
    }
    let mut sum = 0.0;
    let mut correction = 0.0;
    for &value in values {
        let adjusted = value / values.len() as f64 - correction;
        let next = sum + adjusted;
        correction = (next - sum) - adjusted;
        sum = next;
    }
    finite(sum)
}

fn finite(value: f64) -> Result<f64, &'static str> {
    value
        .is_finite()
        .then_some(value)
        .ok_or("nonfinite stress observation")
}

/// Cell-volume stress reconstruction per density, in m²/s², in STRESS_NAMES order.
/// The solver's cell-zero pressure is observed in a common mean-zero gauge.
/// Normal differences are exact cell-average derivatives of true face averages.
/// Cross differences interpolate in the component direction, then differentiate
/// centrally in the other direction; they approximate cell averages at order two.
pub(crate) fn tensor(
    frame: &StokesFrame3<'_>,
    cell: usize,
    pressure_mean: f64,
) -> Result<[f64; 6], &'static str> {
    let op = frame.velocity().operator();
    let grid = op.grid();
    let n = grid.cells();
    if cell >= n || !pressure_mean.is_finite() {
        return Err("invalid stress observation index or gauge");
    }
    let axes = [Axis3::X, Axis3::Y, Axis3::Z];
    let h = grid.spacing();
    let u = frame.velocity().as_slice();
    let back = |cell, axis| grid.neighbor(cell, axis, false).expect("admitted cell");
    let center = |component: usize, cell: usize| {
        0.5 * u[component * n + cell] + 0.5 * u[component * n + back(cell, axes[component])]
    };
    let mut gradient = [[0.0; 3]; 3];
    for a in 0..3 {
        for b in 0..3 {
            gradient[a][b] = finite(if a == b {
                (u[a * n + cell] - u[a * n + back(cell, axes[a])]) / h[a]
            } else {
                let next = grid.neighbor(cell, axes[b], true).expect("admitted cell");
                (center(a, next) - center(a, back(cell, axes[b]))) / (2.0 * h[b])
            })?;
        }
    }
    let p = finite(frame.pressure().as_slice()[cell] - pressure_mean)?;
    let nu = op.viscosity();
    let result = [
        2.0 * nu * gradient[0][0] - p,
        2.0 * nu * gradient[1][1] - p,
        2.0 * nu * gradient[2][2] - p,
        nu * (gradient[0][1] + gradient[1][0]),
        nu * (gradient[0][2] + gradient[2][0]),
        nu * (gradient[1][2] + gradient[2][1]),
    ];
    for value in result {
        finite(value)?;
    }
    Ok(result)
}
