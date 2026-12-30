use std::collections::TryReserveError;

use super::{
    Axis, FieldError,
    antenna::Current,
    balance,
    grid::{AXES, Grid, curl_axes},
    media::Varied,
    step::Scheme,
    yee,
};

/// The most by which the rounding of `f64` may change an initial induction, relative to
/// the declared bound: about a millionth. Rounding to whole units of flux is not in it.
const MOST_BLUR: f64 = 1.0 / (1 << 20) as f64;

/// The components that a solver carries, one block each; the others are empty.
pub(super) struct Fields {
    /// In V/m on edges, at the current time. The ghosts of periodic axes repeat the
    /// edges they stand for and edges in walls are zero.
    electric: [Vec<f64>; 3],
    /// In Wb through faces, half a step after the current time. As above, but
    /// without ghosts along the axis of a component.
    flux: [Vec<f64>; 3],
}

/// Both endpoints and the sum computed by the scheme. In a good conductor
/// the latter can be much better resolved than the sum of the endpoints.
pub(super) struct Preview {
    pub(super) old: f64,
    /// The same update without the winding.
    pub(super) free: f64,
    pub(super) new: f64,
    pub(super) twice: f64,
    /// Before division, load (old + new) = store old + drive - push J.
    pub(super) store: f64,
    pub(super) drive: f64,
    pub(super) load: f64,
}

/// What a pass over one component saw.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub(super) struct Sweep {
    /// Of the energies of an electric field in J, or of products of old and new
    /// fluxes in Wb², which between varied media are weighted with `1 / μ`.
    pub(super) sum: f64,
    /// Of the heat in J that the old and the new electric field give to conductors.
    pub(super) heat: f64,
    /// Of the energy in J that they give to the sheets in openings.
    pub(super) outflow: f64,
    /// Of the work in J of a current against the old and the new electric field.
    pub(super) work: f64,
    /// The largest magnitude of a new value.
    pub(super) largest: f64,
}

impl Fields {
    pub(super) fn zeros(
        grid: &Grid,
        electric: [bool; 3],
        flux: [bool; 3],
    ) -> Result<Self, TryReserveError> {
        Ok(Self {
            electric: grid.blocks(electric)?,
            flux: grid.blocks(flux)?,
        })
    }

    pub(super) fn try_clone(&self) -> Result<Self, TryReserveError> {
        Ok(Self {
            electric: copy(&self.electric)?,
            flux: copy(&self.flux)?,
        })
    }

    /// The components of the electric field that the solver carries.
    pub(super) fn carried_electric(&self) -> [bool; 3] {
        self.electric.each_ref().map(|block| !block.is_empty())
    }

    /// Fills the edges that are not in walls with what `admit` makes of the samples.
    pub(super) fn sample<const D: usize>(
        &mut self,
        grid: &Grid,
        field: &mut impl FnMut(Axis, [f64; D]) -> f64,
        admit: impl Fn(usize, f64) -> Result<f64, FieldError>,
    ) -> Result<(), FieldError> {
        for (axis, block) in carried(&mut self.electric) {
            for (index, len) in grid.rows(grid.edges(axis)) {
                let start = grid.entry(index);
                for (k, value) in block[start..start + len].iter_mut().enumerate() {
                    let mut index = index;
                    index[grid.inner()] += k;
                    *value = admit(axis, field(Axis::ALL[axis], grid.edge_centre(axis, index)))?;
                }
            }
            grid.wrap_edges(axis, block);
        }
        Ok(())
    }

    /// Takes the flux from a vector potential whose integrals along the edges, in
    /// whole quanta, are in place of the electric field.
    pub(super) fn set_flux(&mut self, grid: &Grid, scheme: &Scheme) -> Result<(), FieldError> {
        for (axis, block) in carried(&mut self.flux) {
            for (index, len) in grid.rows(grid.faces(axis)) {
                let start = grid.entry(index);
                let pairs = ahead(grid, &self.electric, axis, start, len);
                for (k, flux) in block[start..start + len].iter_mut().enumerate() {
                    let [[a, b], [c, d]] = pairs.map(|pair| {
                        pair.map_or([0.0; 2], |(_, lower, upper)| [upper[k], lower[k]])
                    });
                    let (first, second) = (a - b, c - d);
                    *flux = first - second;
                    // At least what `f64` has rounded off the integrals and these, but for
                    // fractions of a unit of flux.
                    let blur = 2.0 * f64::EPSILON * (a.abs() + b.abs() + c.abs() + d.abs());
                    let above = |flux: f64| scheme.excess(axis, flux).is_some();
                    if above(flux.abs() - blur) {
                        return Err(FieldError::Potential {
                            axis: Axis::ALL[axis],
                        });
                    }
                    let quantum = scheme.quantum;
                    let exact = quantum.is_exact(first) && quantum.is_exact(second);
                    if !exact || above(blur / MOST_BLUR) {
                        return Err(FieldError::Gradient {
                            axis: Axis::ALL[axis],
                        });
                    }
                    if above(flux.abs()) {
                        return Err(FieldError::Potential {
                            axis: Axis::ALL[axis],
                        });
                    }
                }
            }
            grid.wrap_faces(axis, block);
        }
        Ok(())
    }

    /// Changes the flux by what the electric field induces in a time `span`:
    /// `flux -= span curl(E) A`, exactly for the rounded impulse of each edge.
    ///
    /// Sums products of the old and the new flux.
    pub(super) fn induce(
        &mut self,
        grid: &Grid,
        scheme: &Scheme,
        media: Option<&Varied>,
        span: f64,
    ) -> [Sweep; 3] {
        let quantum = scheme.quantum;
        // By the axis of the edge alone: both faces beside it round one product.
        let weights = grid.spacing.map(|h| -span * h);
        let mut sweeps = [Sweep::default(); 3];
        for (axis, block) in carried(&mut self.flux) {
            for (index, len) in grid.rows(grid.faces(axis)) {
                let start = grid.entry(index);
                let row = &mut block[start..start + len];
                let circulation = ahead(grid, &self.electric, axis, start, len).map(|pair| {
                    pair.map(|(edge, lower, upper)| {
                        let w = weights[edge];
                        move |k: usize| quantum.round(w * upper[k]) - quantum.round(w * lower[k])
                    })
                });
                match media {
                    None => sweeps[axis].pass(row, circulation, |_, old, change| {
                        let (new, product) = balance::stagger(old, change);
                        Update::new(new, product)
                    }),
                    Some(media) => {
                        let reluctivity = &media.reluctivity[axis][start..start + len];
                        sweeps[axis].pass(row, circulation, |k, old, change| {
                            let (new, product) = balance::stagger(old, change);
                            Update::new(new, reluctivity[k] * product)
                        });
                    }
                }
            }
            grid.wrap_faces(axis, block);
        }
        sweeps
    }

    /// Changes the electric field by what the flux drives in one time step, against
    /// the current in conductors: `ε dE/dt = curl(B / μ) - σ E`, with the current from
    /// the mean of the old and the new field. Edges in walls stay zero.
    ///
    /// The currents of an antenna, times an amplitude, add to that in conductors.
    ///
    /// Sums the energy of the new field, the heat, the outflow and the work.
    pub(super) fn drive(
        &mut self,
        grid: &Grid,
        scheme: &Scheme,
        media: Option<&Varied>,
        antenna: Option<(&[Current; 3], f64)>,
    ) -> [Sweep; 3] {
        let mut sweeps = [Sweep::default(); 3];
        for (axis, block) in carried(&mut self.electric) {
            let mut currents = antenna.map(|(currents, amplitude)| {
                let factors = [amplitude, scheme.push, scheme.half_step_volume];
                (currents[axis].rows().peekable(), factors)
            });
            let mut sheets = media.map_or(&[][..], |media| &media.sheets[axis]);
            for (index, len) in grid.rows(grid.edges(axis)) {
                let start = grid.entry(index);
                let row = &mut block[start..start + len];
                let pairs = behind(grid, &self.flux, axis, start, len);
                let current = currents.as_mut().and_then(|(rows, factors)| {
                    let (_, densities) = rows.next_if(|&(first, _)| first == start)?;
                    Some((densities, *factors))
                });
                match media {
                    None => {
                        let curl = uniform_curl(scheme, pairs);
                        sweeps[axis].pass_driven(row, curl, current, |_, old, change| {
                            let (new, twice) = balance::uniform(old, change);
                            Update {
                                twice,
                                ..Update::new(new, scheme.electric_energy(1.0, new))
                            }
                        });
                    }
                    Some(media) => {
                        let factors = behind(grid, &media.reluctivity, axis, start, len);
                        let curl = weighted_curl(scheme, pairs, factors);
                        let store = &media.store[axis][start..start + len];
                        let load = &media.load[axis][start..start + len];
                        let advance = |k: usize, old: f64, change: f64| {
                            let (new, twice) = balance::loaded(store[k], load[k], old, change);
                            let energy = scheme.electric_energy(store[k], new);
                            Update {
                                twice,
                                ..Update::new(new, energy)
                            }
                        };
                        // While the row still holds the old field.
                        let count = sheets.partition_point(|sheet| sheet.entry < start + len);
                        let (here, later) = sheets.split_at(count);
                        sheets = later;
                        for sheet in here {
                            let k = sheet.entry - start;
                            let update = advance(k, row[k], change(&curl, current, k));
                            let whole = scheme.electric_energy(2.0 * load[k], update.twice);
                            sweeps[axis].outflow += whole * sheet.share;
                        }
                        match media.loss[axis].get(start..start + len) {
                            None => sweeps[axis].pass_driven(row, curl, current, advance),
                            Some(loss) => {
                                sweeps[axis].pass_driven(row, curl, current, |k, old, change| {
                                    let update = advance(k, old, change);
                                    let whole = scheme.electric_energy(2.0 * load[k], update.twice);
                                    Update {
                                        heat: whole * loss[k],
                                        ..update
                                    }
                                })
                            }
                        }
                    }
                }
            }
            grid.wrap_edges(axis, block);
        }
        sweeps
    }

    /// Preview one driven edge without modifying either field. The divisor
    /// is one where the scheme has already folded the load into its coefficients.
    pub(super) fn driven_edge(
        &self,
        grid: &Grid,
        scheme: &Scheme,
        media: Option<&Varied>,
        axis: usize,
        entry: usize,
        current: f64,
    ) -> Preview {
        let old = self.electric[axis][entry];
        let pairs = behind(grid, &self.flux, axis, entry, 1);
        let taken = scheme.push * current;
        let ((new, twice), free, store, drive, load) = if let Some(media) = media {
            let factors = behind(grid, &media.reluctivity, axis, entry, 1);
            let curl = weighted_curl(scheme, pairs, factors);
            let load = media.load[axis][entry];
            let store = media.store[axis][entry];
            let advance = |drive| balance::loaded(store, load, old, drive);
            let drive = change(&curl, None, 0);
            (advance(drive - taken), advance(drive).0, store, drive, load)
        } else {
            let curl = uniform_curl(scheme, pairs);
            let drive = change(&curl, None, 0);
            (
                balance::uniform(old, drive - taken),
                balance::uniform(old, drive).0,
                2.0,
                drive,
                1.0,
            )
        };
        Preview {
            old,
            free,
            new,
            twice,
            store,
            drive,
            load,
        }
    }

    /// The electric field as it stands, as [`drive`](Self::drive) would sum it.
    pub(super) fn measure_electric(
        &mut self,
        grid: &Grid,
        scheme: &Scheme,
        media: Option<&Varied>,
    ) -> [Sweep; 3] {
        let mut sweeps = [Sweep::default(); 3];
        for (axis, block) in carried(&mut self.electric) {
            for (index, len) in grid.rows(grid.edges(axis)) {
                let start = grid.entry(index);
                let row = &mut block[start..start + len];
                let still = [None::<fn(usize) -> f64>; 2];
                sweeps[axis].pass(row, still, |k, old, _| {
                    let store = media.map_or(1.0, |media| media.store[axis][start + k]);
                    Update::new(old, scheme.electric_energy(store, old))
                });
            }
        }
        sweeps
    }

    /// The rows of the electric field that are not in walls, with their axes.
    #[cfg(feature = "field-io")]
    pub(super) fn edges(&self, grid: &Grid) -> impl Iterator<Item = (usize, &[f64])> {
        rows(grid, &self.electric, |axis| grid.edges(axis))
    }

    /// The rows of the flux that are not in walls, with their axes.
    #[cfg(feature = "field-io")]
    pub(super) fn faces(&self, grid: &Grid) -> impl Iterator<Item = (usize, &[f64])> {
        rows(grid, &self.flux, |axis| grid.faces(axis))
    }

    /// Fills the rows of [`edges`](Self::edges) and then of [`faces`](Self::faces).
    #[cfg(feature = "field-io")]
    pub(super) fn fill<E>(
        &mut self,
        grid: &Grid,
        mut read: impl FnMut(&mut [f64]) -> Result<(), E>,
    ) -> Result<(), E> {
        for (axis, block) in carried(&mut self.electric) {
            for (first, len) in grid.rows(grid.edges(axis)) {
                let start = grid.entry(first);
                read(&mut block[start..start + len])?;
            }
            grid.wrap_edges(axis, block);
        }
        for (axis, block) in carried(&mut self.flux) {
            for (first, len) in grid.rows(grid.faces(axis)) {
                let start = grid.entry(first);
                read(&mut block[start..start + len])?;
            }
            grid.wrap_faces(axis, block);
        }
        Ok(())
    }

    /// In V/m, zero if not carried. None for an axis above 2.
    pub(super) fn electric(&self, axis: usize, entry: usize) -> Option<f64> {
        let block = self.electric.get(axis)?;
        Some(block.get(entry).copied().unwrap_or(0.0))
    }

    /// The flux in Wb at the time of the electric field. As for that.
    pub(super) fn centred_flux(
        &self,
        grid: &Grid,
        scheme: &Scheme,
        axis: usize,
        entry: usize,
    ) -> Option<f64> {
        let block = self.flux.get(axis)?;
        let Some(flux) = block.get(entry) else {
            return Some(0.0);
        };
        // The mean of the fluxes half a step before and after, so with the rounded
        // impulses of `induce`.
        let round = |impulse| scheme.quantum.round(impulse);
        let [first, second] = ahead(grid, &self.electric, axis, entry, 1).map(|pair| {
            pair.map_or(0.0, |(edge, lower, upper)| {
                let w = scheme.dt * grid.spacing[edge];
                round(w * upper[0]) - round(w * lower[0])
            })
        });
        Some(flux + 0.5 * (first - second))
    }

    /// The fluxes across each axis added up over all sections, in quanta.
    #[cfg(feature = "field-io")]
    pub(super) fn total_flux(&self, grid: &Grid, scheme: &Scheme) -> [i128; 3] {
        let mut totals = [0; 3];
        for (axis, row) in self.faces(grid) {
            let quanta = row.iter().map(|&flux| scheme.quantum.count(flux));
            totals[axis] += quanta.map(i128::from).sum::<i128>();
        }
        totals
    }

    /// The largest magnitude of the net flux out of a cell, in Wb.
    pub(super) fn max_net_flux(&self, grid: &Grid, scheme: &Scheme) -> f64 {
        let mut most = 0;
        for (first, len) in grid.rows(grid.all()) {
            for k in 0..len {
                let mut cell = first;
                cell[grid.inner()] = k;
                let mut net = 0;
                for axis in AXES {
                    let block = &self.flux[axis];
                    if grid.stride[axis] > 0 && !block.is_empty() {
                        let flux = |cell| scheme.quantum.count(block[grid.entry(cell)]);
                        net += flux(grid.next(axis, cell)) - flux(cell);
                    }
                }
                most = most.max(net.unsigned_abs());
            }
        }
        most as f64 * scheme.quantum.unit()
    }
}

/// What becomes of one value, with what it adds to a [`Sweep`].
struct Update {
    new: f64,
    sum: f64,
    heat: f64,
    /// The sum of the old and the new value, where something depends on it.
    twice: f64,
    work: f64,
}

impl Update {
    fn new(new: f64, sum: f64) -> Self {
        Self {
            new,
            sum,
            heat: 0.0,
            twice: 0.0,
            work: 0.0,
        }
    }
}

impl Sweep {
    /// Makes of every value of a row what `update(k, old, change)` gives, where the
    /// change is the first difference of a curl less the second.
    fn pass(
        &mut self,
        row: &mut [f64],
        differences: [Option<impl Fn(usize) -> f64>; 2],
        update: impl Fn(usize, f64, f64) -> Update,
    ) {
        match differences {
            [Some(p), Some(q)] => self.run(row, |k, old| update(k, old, p(k) - q(k))),
            [Some(p), None] => self.run(row, |k, old| update(k, old, p(k))),
            [None, Some(q)] => self.run(row, |k, old| update(k, old, -q(k))),
            [None, None] => self.run(row, |k, old| update(k, old, 0.0)),
        }
    }

    /// As [`pass`](Self::pass), with a current. The factors lead from the densities to
    /// the current in A/m², and from that to what it takes from the change and to the
    /// energy that it takes from a unit field.
    fn pass_driven(
        &mut self,
        row: &mut [f64],
        differences: [Option<impl Fn(usize) -> f64>; 2],
        current: Option<(&[f64], [f64; 3])>,
        update: impl Fn(usize, f64, f64) -> Update,
    ) {
        let Some((densities, [amplitude, push, taken])) = current else {
            return self.pass(row, differences, update);
        };
        let densities = &densities[..row.len()];
        self.pass(row, differences, |k, old, change: f64| {
            // First, as the limit on it is what keeps the other products in range.
            let current = amplitude * densities[k];
            let update = update(k, old, change - push * current);
            let work = balance::work(taken, current, update.twice);
            Update { work, ..update }
        });
    }

    fn run(&mut self, row: &mut [f64], update: impl Fn(usize, f64) -> Update) {
        let mut sweep = *self;
        for (k, value) in row.iter_mut().enumerate() {
            let update = update(k, *value);
            sweep.sum += update.sum;
            sweep.heat += update.heat;
            sweep.work += update.work;
            sweep.largest = f64::max(sweep.largest, update.new.abs());
            *value = update.new;
        }
        *self = sweep;
    }
}

/// The change of one value that [`Sweep::pass_driven`] passes on.
fn change(
    differences: &[Option<impl Fn(usize) -> f64>; 2],
    current: Option<(&[f64], [f64; 3])>,
    k: usize,
) -> f64 {
    let [first, second] = differences
        .each_ref()
        .map(|d| d.as_ref().map_or(0.0, |d| d(k)));
    let taken = current.map_or(0.0, |(densities, [amplitude, push, _])| {
        push * (amplitude * densities[k])
    });
    first - second - taken
}

/// The components that are not empty, with their axes.
fn carried(blocks: &mut [Vec<f64>; 3]) -> impl Iterator<Item = (usize, &mut Vec<f64>)> {
    blocks
        .iter_mut()
        .enumerate()
        .filter(|(_, block)| !block.is_empty())
}

/// The rows of the components that are not empty, with their axes.
#[cfg(feature = "field-io")]
fn rows<'a>(
    grid: &Grid,
    blocks: &'a [Vec<f64>; 3],
    extent: impl Fn(usize) -> super::grid::Extent,
) -> impl Iterator<Item = (usize, &'a [f64])> {
    let carried = blocks.iter().enumerate().filter(|(_, b)| !b.is_empty());
    carried.flat_map(move |(axis, block)| {
        let rows = grid.rows(extent(axis));
        rows.map(move |(first, len)| {
            let start = grid.entry(first);
            (axis, &block[start..start + len])
        })
    })
}

pub(super) fn copy<T: Copy>(blocks: &[Vec<T>; 3]) -> Result<[Vec<T>; 3], TryReserveError> {
    let mut copies = [const { Vec::new() }; 3];
    for (copy, block) in copies.iter_mut().zip(blocks) {
        copy.try_reserve_exact(block.len())?;
        copy.extend_from_slice(block);
    }
    Ok(copies)
}

/// Neighbouring rows of a component, the lower one first, with what they go by.
/// None for a component that is not carried or along an axis on which nothing varies.
type Pair<'a, T> = Option<(T, &'a [f64], &'a [f64])>;

fn uniform_curl<'a>(
    scheme: &Scheme,
    pairs: [Pair<'a, [usize; 2]>; 2],
) -> [Option<impl Fn(usize) -> f64 + 'a>; 2] {
    pairs.map(|pair| {
        pair.map(|([along, across], lower, upper)| {
            let w = scheme.curl[across][along];
            move |k: usize| w * (upper[k] - lower[k])
        })
    })
}

fn weighted_curl<'a>(
    scheme: &Scheme,
    pairs: [Pair<'a, [usize; 2]>; 2],
    factors: [Pair<'a, [usize; 2]>; 2],
) -> [Option<impl Fn(usize) -> f64 + 'a>; 2] {
    [(pairs[0], factors[0]), (pairs[1], factors[1])].map(|(pair, factor)| {
        let ([along, across], lower, upper) = pair?;
        let (_, below, above) = factor?;
        let w = scheme.curl[across][along];
        Some(move |k: usize| w * (above[k] * upper[k] - below[k] * lower[k]))
    })
}

/// The edges on either side of a row of faces across `axis`, with the axis of the
/// edges. The first difference less the second is the circulation around the faces.
fn ahead<'a>(
    grid: &Grid,
    electric: &'a [Vec<f64>; 3],
    axis: usize,
    start: usize,
    len: usize,
) -> [Pair<'a, usize>; 2] {
    curl_axes(axis).map(|[along, edge]| {
        let block = &electric[edge];
        let (lower, upper) = yee::ahead(start, len, grid.stride[along], !block.is_empty())?;
        Some((edge, &block[lower], &block[upper]))
    })
}

/// The faces on either side of a row of edges along `axis`, with the axes along
/// which they lie apart and across which they lie. The first difference less the
/// second is the curl along the edges.
fn behind<'a>(
    grid: &Grid,
    flux: &'a [Vec<f64>; 3],
    axis: usize,
    start: usize,
    len: usize,
) -> [Pair<'a, [usize; 2]>; 2] {
    curl_axes(axis).map(|[along, across]| {
        let block = &flux[across];
        let (lower, upper) = yee::behind(start, len, grid.stride[along], !block.is_empty())?;
        Some(([along, across], &block[lower], &block[upper]))
    })
}

#[cfg(test)]
mod tests;
