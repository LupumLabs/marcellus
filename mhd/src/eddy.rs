//! Exact magnetoquasistatic midpoint steps on a closed Max circuit.
//!
//! Columns of W describe signed turns on physical links. The reduced model
//! constrains integrated currents to the range of W. With R = Wᵀ diag(1/G) W,
//! the midpoint increment h from loop current x solves
//! `(2 L + dt R) h = dt (Wᵀ (source + motion) - R x)`.
//! Induction enforces these current constraints. A spanning forest fixes its
//! gradient ambiguity. Currents outside this subspace are excluded even
//! when their paths conduct. Supply a cycle basis to include all paths.
//! No electrode, Hall or displacement current is modeled.
//!
//! Finite binary64 inputs denote exact rationals, including Max's stored
//! conductances. State and receipts retain rational values across steps.
//! The solver is intended for small circuits, with bounded dimensions and
//! a precision limit on reduced fractions. It never falls back to rounding.

use max::{Circuit, Node};
use num_rational::BigRational as Q;

mod kernel;
mod solve;
#[cfg(test)]
mod tests;

use solve::{Matrix, bounded, dot, matvec, solve, sum};

/// Maximum number of conducting faces or cells, including isolated cells.
pub(crate) const MAX_LINKS: usize = 128;
/// Maximum number of loop coordinates in a dense solve.
const MAX_LOOPS: usize = 8;
/// Maximum bits per numerator or denominator at arithmetic checkpoints.
const MAX_BITS: u64 = 8192;

/// A model or interval was refused before publication.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum EddyError {
    /// The circuit or the number of windings is outside the supported bounds.
    #[error("expected 1..={MAX_LINKS} links and cells, and 1..={MAX_LOOPS} loops")]
    Capacity,
    /// Electrode ports are outside the closed-loop model.
    #[error("eddy-current coupling requires a circuit without electrodes")]
    Electrode,
    /// An input was supplied in the wrong shape.
    #[error("expected {expected} entries in {field}, got {actual}")]
    Shape {
        /// Input or matrix row.
        field: &'static str,
        /// Required length.
        expected: usize,
        /// Supplied length.
        actual: usize,
    },
    /// A unit winding has nonzero signed outflow.
    #[error("winding {winding} is open at cell {cell}")]
    OpenWinding {
        /// Index of the winding column.
        winding: usize,
        /// Cell with nonzero signed turn count.
        cell: usize,
    },
    /// The inductance matrix is not reciprocal and positive semidefinite.
    #[error("inductance must be symmetric and positive semidefinite")]
    Inductance,
    /// A physical datum was not finite.
    #[error("nonfinite {field} at index {index}")]
    NonFinite {
        /// Input name.
        field: &'static str,
        /// Index in its input slice.
        index: usize,
    },
    /// Duration must be finite and strictly positive.
    #[error("invalid midpoint duration")]
    Duration,
    /// A reduced numerator or denominator exceeded the precision budget.
    #[error("exact eddy-current arithmetic exceeded {MAX_BITS} bits")]
    Precision,
    /// A consistency check on the exact solution failed.
    #[error("inconsistent midpoint {0}")]
    Inconsistent(&'static str),
}

/// Failure to project an exact sample onto a binary64 output channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum ReadoutError {
    /// A raw rational has a nonpositive denominator.
    #[error("expected a positive sample denominator")]
    Denominator,
    /// The stored sample is outside the solver's bit budget.
    #[error("sample exceeds {MAX_BITS} bits")]
    Precision,
    /// The rounded value is infinite.
    #[error("sample exceeds the binary64 range")]
    Overflow,
}

/// A borrowed rational observation in the units of its source.
/// Equality and ordering compare exact values, including values that
/// round to the same binary64 word.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Exact<'a>(&'a Q);

impl<'a> Exact<'a> {
    pub(crate) const fn ratio(self) -> &'a Q {
        self.0
    }

    /// Round once to nearest binary64, ties to even. Tiny values can
    /// round to signed zero. An infinite result is refused.
    pub fn to_f64(self) -> Result<f64, ReadoutError> {
        readout(self.0)
    }

    /// Export the reduced numerator and positive denominator, in that order.
    /// Each integer uses signed little-endian two's complement. Reconstruct
    /// the quotient before rounding to retain the exact value.
    pub fn to_signed_bytes_le(self) -> (Vec<u8>, Vec<u8>) {
        (
            self.0.numer().to_signed_bytes_le(),
            self.0.denom().to_signed_bytes_le(),
        )
    }
}

impl std::fmt::Display for Exact<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self.0, f)
    }
}

fn readout(value: &Q) -> Result<f64, ReadoutError> {
    if value.denom().sign() != num_bigint::Sign::Plus {
        return Err(ReadoutError::Denominator);
    }
    if value.numer().bits().max(value.denom().bits()) > MAX_BITS {
        return Err(ReadoutError::Precision);
    }
    let sample = crate::binary64::nearest(value.numer().clone(), value.denom().magnitude(), 0);
    if sample.is_finite() {
        Ok(sample)
    } else {
        Err(ReadoutError::Overflow)
    }
}

/// Prescribed midpoint line voltages, positive from tail to head.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Drive {
    /// Imposed source in V.
    pub source: f64,
    /// Integral of u × B along the link in V.
    pub motion: f64,
}

/// Physical current and integrated Joule heat of a conducting face.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Link {
    current: Q,
    induced: Q,
    heat: Q,
}

impl Link {
    /// Signed midpoint current from tail to head in A.
    pub fn current(&self) -> Exact<'_> {
        Exact(&self.current)
    }

    /// Induced line voltage in V in the chosen forest gauge.
    pub fn induced(&self) -> Exact<'_> {
        Exact(&self.induced)
    }

    /// Integrated Ohmic loss in J.
    pub fn heat(&self) -> Exact<'_> {
        Exact(&self.heat)
    }
}

/// Exact state and work of one accepted interval.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    time: Q,
    currents: Vec<Q>,
    flux_change: Vec<Q>,
    potential: Vec<Q>,
    links: Vec<Link>,
    cell_heat: Vec<Q>,
    source_work: Q,
    mechanical_work: Q,
    magnetic: [Q; 2],
    joule_heat: Q,
}

impl Receipt {
    /// Time at the end of this step in s.
    pub fn time(&self) -> Exact<'_> {
        Exact(&self.time)
    }

    /// Endpoint loop currents in A.
    pub fn currents(&self) -> impl ExactSizeIterator<Item = Exact<'_>> {
        self.currents.iter().map(Exact)
    }

    /// Change in flux linkage of each loop in Wb.
    pub fn flux_change(&self) -> impl ExactSizeIterator<Item = Exact<'_>> {
        self.flux_change.iter().map(Exact)
    }

    /// Midpoint cell potentials in V, grounded at each component's lowest cell.
    pub fn potential(&self) -> impl ExactSizeIterator<Item = Exact<'_>> {
        self.potential.iter().map(Exact)
    }

    /// Physical link quantities in Max face order.
    pub fn links(&self) -> &[Link] {
        &self.links
    }

    /// Half of each incident heat, summed in J per cell.
    pub fn cell_heat(&self) -> impl ExactSizeIterator<Item = Exact<'_>> {
        self.cell_heat.iter().map(Exact)
    }

    /// Energy supplied by the imposed voltage in J.
    pub fn source_work(&self) -> Exact<'_> {
        Exact(&self.source_work)
    }

    /// Mechanical energy gained by the medium in J, opposite to motional work.
    pub fn mechanical_work(&self) -> Exact<'_> {
        Exact(&self.mechanical_work)
    }

    /// Stored magnetic energy before this interval in J.
    pub fn magnetic_before(&self) -> Exact<'_> {
        Exact(&self.magnetic[0])
    }

    /// Stored magnetic energy after this interval in J.
    pub fn magnetic_after(&self) -> Exact<'_> {
        Exact(&self.magnetic[1])
    }

    /// Total Ohmic loss in J, counted once across links.
    pub fn joule_heat(&self) -> Exact<'_> {
        Exact(&self.joule_heat)
    }
}

#[derive(Debug)]
struct Face {
    tail: usize,
    head: usize,
    g: Q,
    turns: Vec<Q>,
}

/// A closed, passive winding model with a fixed link and cell ordering.
#[derive(Debug)]
pub struct EddyModel {
    cells: usize,
    faces: Vec<Face>,
    inductance: Matrix,
    resistance: Matrix,
}

/// Exact loop currents and time borrowing a fixed circuit model.
#[derive(Debug)]
pub struct EddyState<'a> {
    model: &'a EddyModel,
    current: Vec<Q>,
    time: Q,
}

fn length(field: &'static str, expected: usize, actual: usize) -> Result<(), EddyError> {
    if expected == actual {
        Ok(())
    } else {
        Err(EddyError::Shape {
            field,
            expected,
            actual,
        })
    }
}

fn exact(field: &'static str, index: usize, x: f64) -> Result<Q, EddyError> {
    Q::from_float(x).ok_or(EddyError::NonFinite { field, index })
}

impl EddyModel {
    /// Bind one column of signed turns per winding in Max face order, and
    /// one inductance row per winding in H. Each column must close by itself.
    /// Omit insulating faces. Keep parallel faces and periodic seams distinct.
    /// Construction copies the required data from the circuit. Dependent
    /// columns are permitted. A free coordinate of the eliminated system
    /// retains its initial value for the interval.
    pub fn new(
        circuit: &Circuit,
        windings: &[&[i16]],
        inductance: &[&[f64]],
    ) -> Result<Self, EddyError> {
        let cells = circuit.volumes().len();
        let links = circuit.faces().len();
        let n = windings.len();
        if circuit.electrode_count() != 0 {
            return Err(EddyError::Electrode);
        }
        if cells > MAX_LINKS || !(1..=MAX_LINKS).contains(&links) || !(1..=MAX_LOOPS).contains(&n) {
            return Err(EddyError::Capacity);
        }
        length("inductance rows", n, inductance.len())?;
        for column in windings {
            length("turns", links, column.len())?;
        }
        let mut faces = Vec::with_capacity(links);
        for (i, f) in circuit.faces().iter().enumerate() {
            let (Node::Cell(tail), Node::Cell(head)) = (f.tail, f.head) else {
                return Err(EddyError::Electrode);
            };
            faces.push(Face {
                tail,
                head,
                g: exact("conductance", i, circuit.conductances()[i])?,
                turns: windings
                    .iter()
                    .map(|w| Q::from_integer(w[i].into()))
                    .collect(),
            });
        }
        // At most MAX_LINKS signed i16 turns contribute to a cell.
        for (winding, column) in windings.iter().enumerate() {
            let mut outflow = vec![0_i64; cells];
            for (face, &turn) in faces.iter().zip(*column) {
                outflow[face.tail] += i64::from(turn);
                outflow[face.head] -= i64::from(turn);
            }
            if let Some(cell) = outflow.iter().position(|&net| net != 0) {
                return Err(EddyError::OpenWinding { winding, cell });
            }
        }
        let mut l = Vec::with_capacity(n);
        for (a, row) in inductance.iter().enumerate() {
            length("inductance row", n, row.len())?;
            l.push(
                row.iter()
                    .enumerate()
                    .map(|(b, &v)| exact("inductance", a * n + b, v))
                    .collect::<Result<Vec<_>, _>>()?,
            );
        }
        if (0..n).any(|a| (0..a).any(|b| l[a][b] != l[b][a])) {
            return Err(EddyError::Inductance);
        }
        solve(l.clone(), vec![Q::default(); n])?;
        let mut resistance = vec![vec![Q::default(); n]; n];
        for (a, row) in resistance.iter_mut().enumerate() {
            for (b, value) in row.iter_mut().enumerate() {
                *value = sum(faces.iter().map(|f| &f.turns[a] * &f.turns[b] / &f.g))?;
            }
        }
        Ok(Self {
            cells,
            faces,
            inductance: l,
            resistance,
        })
    }

    /// Entry of Wᵀ diag(1/G) W in ohms using the stored conductances.
    /// Both indices refer to winding columns, in input order.
    pub fn resistance(&self, row: usize, column: usize) -> Option<Exact<'_>> {
        self.resistance.get(row)?.get(column).map(Exact)
    }

    /// Start at zero time with one current in A per winding.
    pub fn state(&self, currents: &[f64]) -> Result<EddyState<'_>, EddyError> {
        length("initial currents", self.inductance.len(), currents.len())?;
        let current = currents
            .iter()
            .enumerate()
            .map(|(i, &x)| exact("initial current", i, x))
            .collect::<Result<_, _>>()?;
        Ok(EddyState {
            model: self,
            current,
            time: Q::default(),
        })
    }

    // Set induction to zero on a spanning forest. Reverse face order puts
    // the induced voltage on the first link of the two-cell reference loop.
    fn potentials(&self, drops: &[Q]) -> Result<Vec<Q>, EddyError> {
        let mut phi = vec![Q::default(); self.cells];
        let mut known = vec![false; self.cells];
        for root in 0..self.cells {
            if known[root] {
                continue;
            }
            known[root] = true;
            let mut stack = vec![root];
            while let Some(cell) = stack.pop() {
                for (f, drop) in self.faces.iter().zip(drops).rev() {
                    let (next, positive) = if f.tail == cell {
                        (f.head, false)
                    } else if f.head == cell {
                        (f.tail, true)
                    } else {
                        continue;
                    };
                    if !known[next] {
                        phi[next] = bounded(if positive {
                            &phi[cell] + drop
                        } else {
                            &phi[cell] - drop
                        })?;
                        known[next] = true;
                        stack.push(next);
                    }
                }
            }
        }
        Ok(phi)
    }
}

impl EddyState<'_> {
    /// Installed time in seconds.
    pub fn time(&self) -> Exact<'_> {
        Exact(&self.time)
    }

    /// Installed loop currents in A.
    pub fn currents(&self) -> impl ExactSizeIterator<Item = Exact<'_>> {
        self.current.iter().map(Exact)
    }

    /// Advance a positive duration in seconds with one voltage pair per face.
    /// A refusal leaves time and currents unchanged. Each solve is direct,
    /// bounded by the admitted dimensions and exact arithmetic limits.
    pub fn advance(&mut self, seconds: f64, drive: &[Drive]) -> Result<Receipt, EddyError> {
        let receipt = self.evaluate(seconds, drive)?;
        self.current = receipt.currents.clone();
        self.time = receipt.time.clone();
        Ok(receipt)
    }

    fn evaluate(&self, seconds: f64, drive: &[Drive]) -> Result<Receipt, EddyError> {
        let dt = Q::from_float(seconds)
            .filter(|_| seconds > 0.0)
            .ok_or(EddyError::Duration)?;
        let model = self.model;
        length("drive", model.faces.len(), drive.len())?;
        let mut source = Vec::with_capacity(drive.len());
        let mut motion = Vec::with_capacity(drive.len());
        for (i, v) in drive.iter().enumerate() {
            source.push(exact("source", i, v.source)?);
            motion.push(exact("motion", i, v.motion)?);
        }
        let voltage: Vec<_> = source.iter().zip(&motion).map(|(s, m)| s + m).collect();
        let (mid, after) = self.midpoint(&dt, &voltage)?;
        let mut currents = Vec::with_capacity(drive.len());
        let mut drops = Vec::with_capacity(drive.len());
        for (face, v) in model.faces.iter().zip(&voltage) {
            let current = dot(&face.turns, &mid)?;
            drops.push(bounded(&current / &face.g - v)?);
            currents.push(current);
        }
        let potential = model.potentials(&drops)?;
        let mut links = Vec::with_capacity(drive.len());
        let mut cell_heat = vec![Q::default(); model.cells];
        let half = Q::new(1.into(), 2.into());
        for (e, (f, current)) in model.faces.iter().zip(currents).enumerate() {
            let drop = &potential[f.tail] - &potential[f.head];
            let induced = bounded(&drops[e] - &drop)?;
            if !kernel::restored(&f.g, &drop, &source[e], &motion[e], &induced, &current) {
                return Err(EddyError::Inconsistent("link current"));
            }
            let heat = bounded(kernel::heat(&dt, &current, &f.g))?;
            for cell in [f.tail, f.head] {
                cell_heat[cell] = bounded(&cell_heat[cell] + &heat * &half)?;
            }
            links.push(Link {
                current,
                induced,
                heat,
            });
        }
        let before_flux = matvec(&model.inductance, &self.current)?;
        let after_flux = matvec(&model.inductance, &after)?;
        let mut flux_change = Vec::with_capacity(after.len());
        for (j, (old, new)) in before_flux.iter().zip(&after_flux).enumerate() {
            let induced = sum(model
                .faces
                .iter()
                .zip(&links)
                .map(|(f, e)| &f.turns[j] * &e.induced))?;
            if !kernel::faraday(old, new, &dt, &induced) {
                return Err(EddyError::Inconsistent("flux change"));
            }
            flux_change.push(bounded(new - old)?);
        }
        let magnetic = [
            bounded(dot(&self.current, &before_flux)? * &half)?,
            bounded(dot(&after, &after_flux)? * &half)?,
        ];
        let work =
            |emf: &[Q]| bounded(&dt * sum(links.iter().zip(emf).map(|(e, v)| &e.current * v))?);
        let source_work = work(&source)?;
        let mechanical_work = -work(&motion)?;
        let joule_heat = sum(links.iter().map(|e| e.heat.clone()))?;
        let allocated = sum(cell_heat.iter().cloned())?;
        if !kernel::balanced(
            &source_work,
            &mechanical_work,
            &(&magnetic[1] - &magnetic[0]),
            &joule_heat,
            &allocated,
        ) {
            return Err(EddyError::Inconsistent("energy balance"));
        }
        let time = bounded(&self.time + dt)?;
        Ok(Receipt {
            time,
            currents: after,
            flux_change,
            potential,
            links,
            cell_heat,
            source_work,
            mechanical_work,
            magnetic,
            joule_heat,
        })
    }

    fn midpoint(&self, dt: &Q, voltage: &[Q]) -> Result<(Vec<Q>, Vec<Q>), EddyError> {
        let model = self.model;
        let old_drop = matvec(&model.resistance, &self.current)?;
        let mut a = model.inductance.clone();
        let mut rhs = Vec::with_capacity(a.len());
        for (j, row) in a.iter_mut().enumerate() {
            for (l, r) in row.iter_mut().zip(&model.resistance[j]) {
                *l = bounded(kernel::coefficient(l, r, dt))?;
            }
            let emf = sum(model
                .faces
                .iter()
                .zip(voltage)
                .map(|(f, v)| &f.turns[j] * v))?;
            rhs.push(bounded(kernel::load(&emf, &old_drop[j], dt))?);
        }
        let mut mid = Vec::with_capacity(a.len());
        let mut after = Vec::with_capacity(a.len());
        for (x, h) in self.current.iter().zip(solve(a, rhs)?) {
            let (k, y) = kernel::step(x, &h);
            mid.push(bounded(k)?);
            after.push(bounded(y)?);
        }
        Ok((mid, after))
    }
}
