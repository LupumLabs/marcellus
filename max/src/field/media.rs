use std::{
    array::from_fn,
    collections::TryReserveError,
    ops::{Add, Div, Mul},
    slice,
};

use super::{
    Ends, FieldError, Medium, balance,
    grid::{AXES, Grid, after},
    kernel::copy,
};

/// The means of the cells around each edge and face, one block for each component
/// that the solver carries.
///
/// The tangential electric field and the normal induction are continuous across an
/// interface between cells. So the permittivity and conductivity of an edge are the
/// means over its four cells, and so is the reluctivity of a face over its two.
///
/// Outside an opening there is nothing, which counts as zero in these means: an edge
/// in it has half of the volume of another, and one where two openings meet a quarter.
pub(super) struct Varied {
    /// `2 ε / dt` in S/m, the weight of an edge in
    /// [`Scheme::electric_energy`](super::step::Scheme::electric_energy).
    pub(super) store: [Vec<f64>; 3],
    /// Half of `store` and half of all conductivity, that of sheets included, in S/m.
    /// A step solves `load E' = (store - load) E + curl H`.
    pub(super) load: [Vec<f64>; 3],
    /// How much of twice `load` is the conductivity of cells. No block has entries if
    /// they do not conduct.
    pub(super) loss: [Vec<f64>; 3],
    /// Of the edges in openings, by ascending entry.
    pub(super) sheets: [Vec<Sheet>; 3],
    /// `1 / μ` in m/H. As the flux it stands for, with the same ghosts.
    pub(super) reluctivity: [Vec<f64>; 3],
}

/// The part of an opening that belongs to an edge.
#[derive(Clone, Copy)]
pub(super) struct Sheet {
    pub(super) entry: usize,
    /// How much of twice `load` is the conductivity of the sheet, as if it filled the
    /// volume of an edge that is not in an opening.
    pub(super) share: f64,
}

/// The least and the largest of the media, each finite and positive.
#[derive(Debug, Clone, Copy)]
pub(super) struct Extremes {
    pub(super) permittivity: [f64; 2],
    pub(super) reluctivity: [f64; 2],
    /// Zero where nothing conducts.
    pub(super) max_conductivity: f64,
}

/// The media of the cells.
pub(super) enum Cells {
    /// One for all.
    Same(Medium),
    /// One for each, in lexicographic order.
    Each(Vec<Medium>),
}

impl Cells {
    /// Samples the media at the centre of every cell.
    pub(super) fn sample<const D: usize>(
        grid: &Grid,
        mut media: impl FnMut([f64; D]) -> Medium,
    ) -> Result<Self, FieldError> {
        let mut cells = Vec::new();
        let count = grid.cells.iter().product();
        cells.try_reserve_exact(count).map_err(FieldError::Memory)?;
        for (first, len) in grid.rows(grid.all()) {
            for k in 0..len {
                let mut cell = first;
                cell[grid.inner()] = k;
                cells.push(media(from_fn(|b| grid.position(b, cell[b] as f64 + 0.5))));
            }
        }
        Ok(Self::each(cells))
    }

    /// From the medium of every cell, at least one, in lexicographic order.
    pub(super) fn each(media: Vec<Medium>) -> Self {
        let first = media[0];
        if media.iter().all(|medium| *medium == first) {
            Self::Same(first)
        } else {
            Self::Each(media)
        }
    }

    /// One medium if all cells have the same, else that of every cell.
    pub(super) fn as_slice(&self) -> &[Medium] {
        match self {
            Self::Same(medium) => slice::from_ref(medium),
            Self::Each(media) => media,
        }
    }

    pub(super) fn try_clone(&self) -> Result<Self, TryReserveError> {
        Ok(match self {
            Self::Same(medium) => Self::Same(*medium),
            Self::Each(media) => {
                let mut copy = Vec::new();
                copy.try_reserve_exact(media.len())?;
                copy.extend_from_slice(media);
                Self::Each(copy)
            }
        })
    }

    pub(super) fn conduct(&self) -> bool {
        self.as_slice().iter().any(|m| m.conductivity() > 0.0)
    }

    pub(super) fn extremes(&self) -> Extremes {
        let range = |of: fn(&Medium) -> f64| {
            let start = [f64::INFINITY, 0.0];
            let values = self.as_slice().iter().map(of);
            values.fold(start, |[least, most], v| [least.min(v), most.max(v)])
        };
        Extremes {
            permittivity: range(|m| m.permittivity()),
            reluctivity: range(|m| 1.0 / m.permeability()),
            max_conductivity: range(|m| m.conductivity())[1],
        }
    }

    /// Whether one insulator fills a box without openings.
    pub(super) fn uniform(&self, grid: &Grid) -> bool {
        matches!(self, Self::Same(medium) if medium.conductivity() == 0.0)
            && !grid.ends.contains(&Ends::Open)
    }

    /// The means that a scheme with steps of `dt` needs. None for one insulator in a
    /// box without openings, which the coefficients of the scheme account for.
    pub(super) fn prepare(
        &self,
        grid: &Grid,
        electric: [bool; 3],
        flux: [bool; 3],
        dt: f64,
    ) -> Result<Option<Varied>, TryReserveError> {
        if self.uniform(grid) {
            return Ok(None);
        }
        let conducts = self.conduct();
        let mut varied = Varied {
            store: grid.blocks(electric)?,
            load: grid.blocks(electric)?,
            loss: grid.blocks(electric.map(|carried| carried && conducts))?,
            sheets: [const { Vec::new() }; 3],
            reluctivity: grid.blocks(flux)?,
        };
        for axis in AXES {
            let [p, q] = after(axis);
            if electric[axis] {
                let edges = grid.entries(grid.edges(axis));
                let open = edges.filter(|&(index, _)| grid.openings(axis, index) > 0);
                varied.sheets[axis].try_reserve_exact(open.count())?;
                for (index, entry) in grid.entries(grid.edges(axis)) {
                    let sides = [grid.beside(p, index[p]), grid.beside(q, index[q])];
                    let (mut permittivity, mut loss, mut sheet) = (0.0, 0.0, 0.0);
                    for [m, n] in [[0, 0], [0, 1], [1, 0], [1, 1]] {
                        let (Some(i), Some(j)) = (sides[0][m], sides[1][n]) else {
                            continue;
                        };
                        let mut cell = index;
                        (cell[p], cell[q]) = (i, j);
                        let medium = self.at(grid, cell);
                        (permittivity, loss) = edge_cell(
                            (permittivity, loss),
                            medium.permittivity(),
                            medium.conductivity(),
                        );
                        // A sheet along an axis takes half of its current from each of
                        // the two cells beside the edge.
                        for (b, across) in [(p, sides[0][1 - m]), (q, sides[1][1 - n])] {
                            if across.is_none() {
                                sheet = edge_sheet(sheet, medium.admittance(), grid.spacing[b]);
                            }
                        }
                    }
                    let (store, load) = edge_weights(permittivity, loss, sheet, dt);
                    varied.store[axis][entry] = store;
                    varied.load[axis][entry] = load;
                    if conducts {
                        varied.loss[axis][entry] = balance::share(loss, load);
                    }
                    if sheet > 0.0 {
                        varied.sheets[axis].push(Sheet {
                            entry,
                            share: balance::share(sheet, load),
                        });
                    }
                }
            }
            if flux[axis] {
                let block = &mut varied.reluctivity[axis];
                for (index, entry) in grid.entries(grid.faces(axis)) {
                    for along in grid.beside(axis, index[axis]).into_iter().flatten() {
                        let mut cell = index;
                        cell[axis] = along;
                        block[entry] = face_cell(block[entry], self.at(grid, cell).permeability());
                    }
                }
                grid.wrap_faces(axis, block);
            }
        }
        Ok(Some(varied))
    }

    pub(super) fn at(&self, grid: &Grid, [i, j, k]: [usize; 3]) -> Medium {
        let [_, m, n] = grid.cells;
        match self {
            Self::Same(medium) => *medium,
            Self::Each(media) => media[(i * m + j) * n + k],
        }
    }
}

impl Varied {
    pub(super) fn try_clone(&self) -> Result<Self, TryReserveError> {
        Ok(Self {
            store: copy(&self.store)?,
            load: copy(&self.load)?,
            loss: copy(&self.loss)?,
            sheets: copy(&self.sheets)?,
            reluctivity: copy(&self.reluctivity)?,
        })
    }
}

// Keep the solver's operation order in the exact-scalar capture. Openings
// omit contributions without changing the denominators.
fn edge_cell<T>((permittivity, loss): (T, T), epsilon: T, conductivity: T) -> (T, T)
where
    T: Copy + From<u8> + Add<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let quarter = T::from(1) / T::from(4);
    (
        permittivity + quarter * epsilon,
        loss + quarter * conductivity,
    )
}

fn edge_sheet<T>(sheet: T, admittance: T, spacing: T) -> T
where
    T: From<u8> + Add<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let half = T::from(1) / T::from(2);
    sheet + half * admittance / spacing
}

fn edge_weights<T>(permittivity: T, loss: T, sheet: T, dt: T) -> (T, T)
where
    T: Copy + From<u8> + Add<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let half = T::from(1) / T::from(2);
    let store = T::from(2) * (permittivity / dt);
    (store, half * store + half * (loss + sheet))
}

fn face_cell<T>(reluctivity: T, permeability: T) -> T
where
    T: From<u8> + Add<Output = T> + Div<Output = T>,
{
    let half = T::from(1) / T::from(2);
    reluctivity + half / permeability
}
