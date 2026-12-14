use super::{Error, Resources, finite, ledger::Sum};
use navier::cartesian::{Axis3, FaceVelocity3, PeriodicStokes3};

#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub(crate) struct Observation {
    pub(crate) energy: f64,
    pub(crate) enstrophy: f64,
    pub(crate) divergence_square: f64,
    pub(crate) gradient_square: f64,
    pub(crate) viscous_rate: f64,
    pub(crate) hodge_gap: f64,
    pub(crate) maximum_divergence: f64,
}

/// Forward MAC curl at oriented edges, not at cell centers. Component x
/// occupies (x_center,y_face,z_face), cyclically for y,z.
pub(crate) fn edge_curl(op: &PeriodicStokes3, u: &FaceVelocity3<'_>, cell: usize) -> [f64; 3] {
    let axes = [Axis3::X, Axis3::Y, Axis3::Z];
    let n = op.grid().cells();
    let h = op.grid().spacing();
    let difference = |component: usize, direction: usize| {
        let head = op
            .grid()
            .neighbor(cell, axes[direction], true)
            .expect("admitted cell");
        (u.as_slice()[component * n + head] - u.as_slice()[component * n + cell]) / h[direction]
    };
    [
        difference(2, 1) - difference(1, 2),
        difference(0, 2) - difference(2, 0),
        difference(1, 0) - difference(0, 1),
    ]
}

pub(crate) fn measure(
    op: &PeriodicStokes3,
    u: &FaceVelocity3<'_>,
    resources: &mut Resources,
) -> Result<Observation, Error> {
    if !std::ptr::eq(op, u.operator()) {
        return Err(Error::Stokes(navier::cartesian::Stokes3Error::Owner));
    }
    let n = op.grid().cells();
    let volume = op.grid().cell_volume();
    let h = op.grid().spacing();
    let axes = [Axis3::X, Axis3::Y, Axis3::Z];
    let mut sums = [Sum::default(); 4];
    let mut maximum_divergence = 0.0_f64;
    for cell in 0..n {
        resources.observe_cell()?;
        let mut divergence = Sum::default();
        for alpha in 0..3 {
            let u0 = u.as_slice()[alpha * n + cell];
            sums[0].add(finite(volume * 0.5 * u0 * u0, "observed energy")?)?;
            let back = op
                .grid()
                .neighbor(cell, axes[alpha], false)
                .expect("admitted cell");
            divergence.add(finite(
                (u0 - u.as_slice()[alpha * n + back]) / h[alpha],
                "observed divergence",
            )?)?;
            for beta in 0..3 {
                let head = op
                    .grid()
                    .neighbor(cell, axes[beta], true)
                    .expect("admitted cell");
                let gradient = finite(
                    (u.as_slice()[alpha * n + head] - u0) / h[beta],
                    "observed gradient",
                )?;
                sums[1].add(finite(volume * gradient * gradient, "gradient norm")?)?;
            }
        }
        let d = divergence.get()?;
        maximum_divergence = maximum_divergence.max(d.abs());
        sums[2].add(finite(volume * d * d, "divergence norm")?)?;
        for curl in edge_curl(op, u, cell) {
            sums[3].add(finite(volume * curl * curl, "edge curl norm")?)?;
        }
    }
    let energy = sums[0].get()?;
    let gradient_square = sums[1].get()?;
    let divergence_square = sums[2].get()?;
    let curl_square = sums[3].get()?;
    let mut gap = Sum::default();
    for x in [gradient_square, -divergence_square, -curl_square] {
        gap.add(x)?;
    }
    let hodge_gap = gap.get()?;
    let scale = gradient_square.max(curl_square + divergence_square);
    if hodge_gap.abs() > 1e-10 * scale {
        return Err(Error::ObservationHodge {
            gap: hodge_gap,
            scale,
        });
    }
    Ok(Observation {
        energy,
        enstrophy: 0.5 * curl_square,
        divergence_square,
        gradient_square,
        viscous_rate: finite(op.viscosity() * gradient_square, "observed viscous rate")?,
        hodge_gap,
        maximum_divergence,
    })
}
