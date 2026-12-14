//! Analytic continuum integrals and a separate real-mode BE response.
//! No production coordinates, observation stencils, transforms or solver calls.

use std::f64::consts::TAU;

pub(crate) const VISCOSITY: f64 = 0.2;
pub(crate) const FINAL_TIME: f64 = 1.0 / 32.0;
pub(crate) const MAX_SIDE: usize = 24;

pub(crate) struct Fields {
    pub(crate) velocity: Vec<f64>,
    pub(crate) pressure: Vec<f64>,
    pub(crate) force: Vec<f64>,
}

fn geometry(shape: [usize; 3]) -> Result<(usize, [f64; 3]), &'static str> {
    if shape.iter().any(|n| !(3..=MAX_SIDE).contains(n)) {
        return Err("reference requires 3..=24 cells on every axis");
    }
    Ok((shape.into_iter().product(), shape.map(|n| TAU / n as f64)))
}

fn zeros(n: usize) -> Result<Vec<f64>, &'static str> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(n)
        .map_err(|_| "reference allocation failed")?;
    values.resize(n, 0.0);
    Ok(values)
}

pub(crate) fn sinc(value: f64) -> f64 {
    if value == 0.0 {
        1.0
    } else {
        value.sin() / value
    }
}

fn center(shape: [usize; 3], cell: usize) -> [f64; 3] {
    let indices = [
        cell % shape[0],
        cell / shape[0] % shape[1],
        cell / (shape[0] * shape[1]),
    ];
    std::array::from_fn(|a| (indices[a] as f64 + 0.5) * TAU / shape[a] as f64)
}

/// u=exp(-t)(2 sin(2y)cos(x)sin(z), sin²(y)sin(x)sin(z),
/// -sin(2y)sin(x)cos(z)); p=exp(-t)cos(x)cos(y)cos(z).
/// Wavenumbers are 1/m and 2/m on the (2π m)^3 domain. Velocity/force
/// are transverse face averages; pressure is a cell average, cell-zero gauged.
pub(crate) fn fields(shape: [usize; 3], time: f64) -> Result<Fields, &'static str> {
    let (n, h) = geometry(shape)?;
    if !time.is_finite() || time < 0.0 {
        return Err("invalid reference time");
    }
    let s = h.map(|h| sinc(h / 2.0));
    let sy2 = sinc(h[1]);
    let decay = (-time).exp();
    let mut velocity = zeros(3 * n)?;
    let mut force = zeros(3 * n)?;
    let mut pressure = zeros(n)?;
    for cell in 0..n {
        let [x, y, z] = center(shape, cell);
        let [xf, yf, zf] = [x + h[0] / 2.0, y + h[1] / 2.0, z + h[2] / 2.0];
        let ux = 2.0 * (2.0 * y).sin() * sy2 * xf.cos() * z.sin() * s[2];
        let uy = yf.sin().powi(2) * x.sin() * s[0] * z.sin() * s[2];
        let uz = -(2.0 * y).sin() * sy2 * x.sin() * s[0] * zf.cos();
        velocity[cell] = decay * ux;
        velocity[n + cell] = decay * uy;
        velocity[2 * n + cell] = decay * uz;
        force[cell] =
            decay * ((6.0 * VISCOSITY - 1.0) * ux - xf.sin() * y.cos() * s[1] * z.cos() * s[2]);
        force[n + cell] = decay
            * (((VISCOSITY - 0.5) + (0.5 - 3.0 * VISCOSITY) * (2.0 * yf).cos())
                * x.sin()
                * s[0]
                * z.sin()
                * s[2]
                - x.cos() * s[0] * yf.sin() * z.cos() * s[2]);
        force[2 * n + cell] =
            decay * ((6.0 * VISCOSITY - 1.0) * uz - x.cos() * s[0] * y.cos() * s[1] * zf.sin());
        pressure[cell] = decay * s.into_iter().product::<f64>() * x.cos() * y.cos() * z.cos();
    }
    let gauge = pressure[0];
    for value in &mut pressure {
        *value -= gauge;
    }
    Ok(Fields {
        velocity,
        pressure,
        force,
    })
}

/// Exact cell-volume integrals of nu(grad u+grad u^T)-p I in a mean-zero
/// continuum pressure gauge. These differentiate analytically before averaging.
/// Order: xx, yy, zz, xy, xz, yz; units m²/s², never absolute boundary traction.
pub(crate) fn stress(shape: [usize; 3], cell: usize, time: f64) -> Result<[f64; 6], &'static str> {
    let (n, h) = geometry(shape)?;
    if cell >= n || !time.is_finite() || time < 0.0 {
        return Err("invalid reference stress");
    }
    let [x, y, z] = center(shape, cell);
    let s = h.map(|h| sinc(h / 2.0));
    let sy2 = sinc(h[1]);
    let decay = (-time).exp();
    let p = decay * s.into_iter().product::<f64>() * x.cos() * y.cos() * z.cos();
    let diagonal = VISCOSITY * decay * (2.0 * y).sin() * sy2 * x.sin() * s[0] * z.sin() * s[2];
    Ok([
        -4.0 * diagonal - p,
        2.0 * diagonal - p,
        2.0 * diagonal - p,
        VISCOSITY * decay * x.cos() * s[0] * z.sin() * s[2] * (0.5 + 3.5 * (2.0 * y).cos() * sy2),
        VISCOSITY * decay * (2.0 * y).sin() * sy2 * x.cos() * s[0] * z.cos() * s[2],
        VISCOSITY * decay * x.sin() * s[0] * z.cos() * s[2] * (0.5 - 2.5 * (2.0 * y).cos() * sy2),
    ])
}

/// Independent exact recurrence for the two real velocity modes on a cube.
/// This is a discrete solve oracle, not the continuum stress reference above.
pub(crate) fn discrete_endpoint(
    size: usize,
    steps: usize,
    dt: f64,
) -> Result<(Vec<f64>, Vec<f64>), &'static str> {
    if steps == 0 || steps > 128 || !dt.is_finite() || dt <= 0.0 {
        return Err("invalid reference step sequence");
    }
    let shape = [size; 3];
    let (n, h) = geometry(shape)?;
    let eigenvalue = |wave: [usize; 3]| {
        (0..3)
            .map(|a| 4.0 * ((wave[a] as f64 * h[a] / 2.0).sin() / h[a]).powi(2))
            .sum::<f64>()
    };
    let mut low = 1.0;
    let mut high = 1.0;
    for step in 1..=steps {
        let decay = (-(step as f64 * dt)).exp();
        low = (low + dt * decay * (2.0 * VISCOSITY - 1.0))
            / (1.0 + dt * VISCOSITY * eigenvalue([1, 0, 1]));
        high = (high + dt * decay * (6.0 * VISCOSITY - 1.0))
            / (1.0 + dt * VISCOSITY * eigenvalue([1, 2, 1]));
    }
    let s = h.map(|h| sinc(h / 2.0));
    let sy2 = sinc(h[1]);
    let mut u = zeros(3 * n)?;
    for cell in 0..n {
        let [x, y, z] = center(shape, cell);
        u[cell] = high * 2.0 * (2.0 * y).sin() * sy2 * (x + h[0] / 2.0).cos() * z.sin() * s[2];
        u[n + cell] = (0.5 * low - 0.5 * high * (2.0 * (y + h[1] / 2.0)).cos())
            * x.sin()
            * s[0]
            * z.sin()
            * s[2];
        u[2 * n + cell] = -high * (2.0 * y).sin() * sy2 * x.sin() * s[0] * (z + h[2] / 2.0).cos();
    }
    let mut p = fields(shape, steps as f64 * dt)?.pressure;
    for value in &mut p {
        *value /= s[0].powi(2);
    }
    Ok((u, p))
}
