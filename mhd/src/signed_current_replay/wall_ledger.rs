//! Bounded electrical accounting for a cell-centered fluid and wall graph.
//!
//! The admitted graph fixes original face order, two positive series resistance
//! halves and their material owners, and exact external injections. Faces at an
//! ideal fluid–wall contact carry one signed current. Insulated boundary faces
//! have no current record. Geometry, material assignment and the assembled
//! motional drive on fluid faces are caller premises.
//!
//! Replay encloses the accounting of the supplied operands. Each check requires
//! the entire residual interval to fit its tolerance. Regional powers measure the
//! represented graph, with continuum accuracy established separately.

mod interval;

use std::{error::Error as StdError, fmt};

use super::{ReplayDimension, zeroed};

pub use interval::Interval;

const ZERO: Interval = Interval::exact(0);

/// The material that owns a cell's contribution to series resistance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Material {
    /// Conducting liquid.
    Fluid,
    /// Stationary conducting wall.
    Wall,
}

/// A cell in the authoritative graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cell {
    /// Owner of any face resistance halves on this cell's side.
    pub material: Material,
    /// Exact current injected by an external terminal. Interior cells use zero.
    pub injection: i64,
}

/// An oriented original face with its two material resistance halves in series.
///
/// Face identity is its position in the admitted table. Distinct records may
/// connect the same pair of cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Face {
    tail: usize,
    head: usize,
    tail_resistance: Interval,
    head_resistance: Interval,
}

impl Face {
    /// Admit a face between distinct cells with strictly positive half-resistances.
    pub const fn new(
        tail: usize,
        head: usize,
        tail_resistance: Interval,
        head_resistance: Interval,
    ) -> Option<Self> {
        if tail == head || tail_resistance.bounds().0 <= 0 || head_resistance.bounds().0 <= 0 {
            return None;
        }
        Some(Self {
            tail,
            head,
            tail_resistance,
            head_resistance,
        })
    }
}

/// Base powers of two for the ledger mantissas.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scales {
    /// Current exponent for face currents, external injections and charge.
    pub current_exponent: i16,
    /// Resistance exponent for both halves of every face.
    pub resistance_exponent: i16,
}

impl Scales {
    /// Voltage exponent for potentials, EMFs and Ohm law residuals.
    pub const fn voltage_exponent(self) -> i32 {
        self.current_exponent as i32 + self.resistance_exponent as i32
    }

    /// Power exponent for Joule, motional and terminal power.
    pub const fn power_exponent(self) -> i32 {
        self.current_exponent as i32 + self.voltage_exponent()
    }
}

/// Maximum graph sizes for admission, scratch storage and replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum cells, including isolated cells.
    pub cells: usize,
    /// Maximum original face records.
    pub faces: usize,
}

/// Rounded or exact operands for one face.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sample {
    /// Signed current, positive from tail to head.
    pub current: Interval,
    /// Signed motional voltage in the tail-to-head direction from the snapshot.
    /// It is exactly zero between two stationary wall cells.
    pub emf: Interval,
}

/// Operands in the authoritative cell and face orders.
#[derive(Clone, Copy)]
pub struct Witness<'a> {
    /// Cell potentials in the derived voltage units.
    pub potentials: &'a [Interval],
    /// One sample for each original face.
    pub faces: &'a [Sample],
}

/// Inclusive absolute electrical accounting tolerances in mantissa units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tolerances {
    /// Per-cell outward current minus its declared external injection.
    pub charge: u128,
    /// Per-component fluid-to-wall exchange minus fluid terminal injection.
    pub interface: u128,
    /// Per-face series voltage minus its oriented drive.
    pub ohm: u128,
    /// Joule power minus motional and terminal power.
    pub work: u128,
}

/// Location of a word capacity failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// A component identified by its lowest cell index.
    Component(usize),
    /// An original face record.
    Face(usize),
    /// A cell's charge or terminal power.
    Cell(usize),
    /// The final enclosure of the electrical identity.
    ElectricalWork,
}

/// Failed admission, insufficient arithmetic capacity or rejected accounting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The graph exceeds a size cap.
    Limit {
        /// Graph dimension.
        dimension: ReplayDimension,
        /// Declared size.
        count: usize,
        /// Configured cap.
        limit: usize,
    },
    /// A witness table does not match the admitted graph.
    Count {
        /// Graph dimension.
        dimension: ReplayDimension,
        /// Required size.
        expected: usize,
        /// Supplied size.
        actual: usize,
    },
    /// An original face names an out-of-range cell.
    Endpoint {
        /// Original face index.
        face: usize,
        /// Invalid cell index.
        cell: usize,
    },
    /// Bounded cell scratch could not be allocated.
    Allocation,
    /// Exact interval endpoints or accumulators exceeded the word capacity.
    Arithmetic(Stage),
    /// A conducting component has nonzero exact external injection.
    TerminalClosure {
        /// Lowest cell index in the component.
        representative: usize,
        /// Signed net external injection.
        injection: i128,
    },
    /// A cell's signed outflow is outside its charge tolerance.
    Charge {
        /// Cell index.
        cell: usize,
        /// Outflow minus external injection.
        residual: Interval,
    },
    /// A component's fluid-to-wall exchange is outside its tolerance.
    Interface {
        /// Lowest cell index in the component.
        representative: usize,
        /// Fluid-to-wall exchange minus fluid external injection.
        residual: Interval,
    },
    /// A face fails the oriented Ohm law check.
    Ohm {
        /// Original face index.
        face: usize,
        /// Series resistive voltage minus EMF and potential drop.
        residual: Interval,
    },
    /// A stationary wall face has a declared motional drive.
    WallEmf(usize),
    /// The total electrical power balance is outside its tolerance.
    Work(Interval),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Limit {
                dimension,
                count,
                limit,
            } => write!(
                f,
                "{count} {dimension} exceed the wall ledger limit of {limit}"
            ),
            Self::Count {
                dimension,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} wall ledger {dimension}, got {actual}"
            ),
            Self::Endpoint { face, cell } => write!(f, "face {face} names invalid cell {cell}"),
            Self::Allocation => f.write_str("could not allocate wall ledger cell scratch"),
            Self::Arithmetic(stage) => write!(f, "wall ledger arithmetic capacity at {stage:?}"),
            Self::TerminalClosure {
                representative,
                injection,
            } => write!(
                f,
                "component at cell {representative} has net terminal injection {injection}"
            ),
            Self::Charge { cell, residual } => {
                write!(
                    f,
                    "cell {cell} charge residual {:?} exceeds tolerance",
                    residual.bounds()
                )
            }
            Self::Interface {
                representative,
                residual,
            } => write!(
                f,
                "component at cell {representative} interface residual {:?} exceeds tolerance",
                residual.bounds()
            ),
            Self::Ohm { face, residual } => {
                write!(
                    f,
                    "face {face} Ohm residual {:?} exceeds tolerance",
                    residual.bounds()
                )
            }
            Self::WallEmf(face) => write!(f, "stationary wall face {face} has motional voltage"),
            Self::Work(residual) => write!(
                f,
                "wall ledger power residual {:?} exceeds tolerance",
                residual.bounds()
            ),
        }
    }
}

impl StdError for Error {}

/// Interface exchange enclosed using the single signed current on each crossing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterfaceFlow {
    /// Sum of nonnegative fluid-to-wall contributions.
    pub fluid_to_wall: Interval,
    /// Magnitude of the wall-to-fluid contributions.
    pub wall_to_fluid: Interval,
    /// Signed net flow into the wall, with the same sign on every crossing.
    pub net_to_wall: Interval,
}

impl InterfaceFlow {
    const ZERO: Self = Self {
        fluid_to_wall: ZERO,
        wall_to_fluid: ZERO,
        net_to_wall: ZERO,
    };

    fn with(self, into_wall: Interval) -> Option<Self> {
        Some(Self {
            fluid_to_wall: self.fluid_to_wall.checked_add(into_wall.positive_part())?,
            wall_to_fluid: self
                .wall_to_fluid
                .checked_add(into_wall.checked_neg()?.positive_part())?,
            net_to_wall: self.net_to_wall.checked_add(into_wall)?,
        })
    }
}

/// Accepted accounting enclosures and residual bounds for one replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Accounting {
    scales: Scales,
    component_count: usize,
    interface: InterfaceFlow,
    fluid_power: Interval,
    wall_power: Interval,
    motional_power: Interval,
    terminal_power: Interval,
    work_residual: Interval,
    max_charge_residual: u128,
    max_interface_residual: u128,
    max_ohm_residual: u128,
}

impl Accounting {
    /// Units of the enclosures and residuals.
    pub const fn scales(self) -> Scales {
        self.scales
    }

    /// Number of conducting components, including isolated cells.
    pub const fn component_count(self) -> usize {
        self.component_count
    }

    /// Gross and net signed exchange across the fluid–wall faces.
    pub const fn interface(self) -> InterfaceFlow {
        self.interface
    }

    /// Joule power assigned to fluid resistance.
    pub const fn fluid_power(self) -> Interval {
        self.fluid_power
    }

    /// Joule power assigned to wall resistance.
    pub const fn wall_power(self) -> Interval {
        self.wall_power
    }

    /// Signed electrical power supplied by the face EMFs.
    pub const fn motional_power(self) -> Interval {
        self.motional_power
    }

    /// Signed electrical power supplied by the declared terminals.
    pub const fn terminal_power(self) -> Interval {
        self.terminal_power
    }

    /// Joule power minus motional and terminal power.
    pub const fn work_residual(self) -> Interval {
        self.work_residual
    }

    /// Upper bound on the largest absolute per-cell current residual.
    pub const fn max_charge_residual(self) -> u128 {
        self.max_charge_residual
    }

    /// Upper bound on the largest absolute component interface residual.
    pub const fn max_interface_residual(self) -> u128 {
        self.max_interface_residual
    }

    /// Upper bound on the largest absolute face voltage residual.
    pub const fn max_ohm_residual(self) -> u128 {
        self.max_ohm_residual
    }
}

/// An admitted graph with exact terminal closure on each induced component.
pub struct Ledger<'a> {
    cells: &'a [Cell],
    faces: &'a [Face],
    scales: Scales,
    layout: Layout,
}

impl fmt::Debug for Ledger<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ledger")
            .field("cells", &self.cells.len())
            .field("faces", &self.faces.len())
            .field("components", &self.layout.components.len())
            .field("scales", &self.scales)
            .finish()
    }
}

impl<'a> Ledger<'a> {
    /// Check graph bounds and derive components from all admitted faces.
    ///
    /// Exact terminal closure is checked before any approximate accounting.
    pub fn new(
        cells: &'a [Cell],
        faces: &'a [Face],
        scales: Scales,
        limits: Limits,
    ) -> Result<Self, Error> {
        for (dimension, count, limit) in [
            (ReplayDimension::Cells, cells.len(), limits.cells),
            (ReplayDimension::Faces, faces.len(), limits.faces),
        ] {
            if count > limit {
                return Err(Error::Limit {
                    dimension,
                    count,
                    limit,
                });
            }
        }
        let layout = Layout::new(cells, faces)?;
        Ok(Self {
            cells,
            faces,
            scales,
            layout,
        })
    }

    /// Verify electrical accounting and enclose regional power and interface flow.
    pub fn verify(
        &self,
        witness: Witness<'_>,
        tolerances: Tolerances,
    ) -> Result<Accounting, Error> {
        for (dimension, expected, actual) in [
            (
                ReplayDimension::Cells,
                self.cells.len(),
                witness.potentials.len(),
            ),
            (
                ReplayDimension::Faces,
                self.faces.len(),
                witness.faces.len(),
            ),
        ] {
            if expected != actual {
                return Err(Error::Count {
                    dimension,
                    expected,
                    actual,
                });
            }
        }
        let mut outflow = cell_buffer(self.cells.len(), ZERO)?;
        let mut exchange = cell_buffer(self.layout.components.len(), ZERO)?;
        let mut totals = Totals::zero();
        for (index, (&face, &sample)) in self.faces.iter().zip(witness.faces).enumerate() {
            let arithmetic = Error::Arithmetic(Stage::Face(index));
            let tail = self.cells[face.tail].material;
            let head = self.cells[face.head].material;
            if tail == Material::Wall && head == Material::Wall && sample.emf != ZERO {
                return Err(Error::WallEmf(index));
            }
            let drop = witness.potentials[face.tail]
                .checked_sub(witness.potentials[face.head])
                .ok_or(arithmetic)?;
            let drive = drop.checked_add(sample.emf).ok_or(arithmetic)?;
            let resistive = face
                .tail_resistance
                .checked_add(face.head_resistance)
                .and_then(|resistance| resistance.checked_mul(sample.current))
                .ok_or(arithmetic)?;
            let residual = resistive.checked_sub(drive).ok_or(arithmetic)?;
            let ohm = residual.magnitude();
            if ohm > tolerances.ohm {
                return Err(Error::Ohm {
                    face: index,
                    residual,
                });
            }
            totals.max_ohm = totals.max_ohm.max(ohm);

            outflow[face.tail] = outflow[face.tail]
                .checked_add(sample.current)
                .ok_or(arithmetic)?;
            outflow[face.head] = outflow[face.head]
                .checked_sub(sample.current)
                .ok_or(arithmetic)?;
            totals
                .add_power(face, sample, tail, head)
                .ok_or(arithmetic)?;
            if tail != head {
                let into_wall = match tail {
                    Material::Fluid => sample.current,
                    Material::Wall => sample.current.checked_neg().ok_or(arithmetic)?,
                };
                let component = self.layout.by_cell[face.tail];
                exchange[component] = exchange[component]
                    .checked_add(into_wall)
                    .ok_or(arithmetic)?;
                totals.interface = totals.interface.with(into_wall).ok_or(arithmetic)?;
            }
        }

        let mut max_charge = 0;
        let mut terminal_power = ZERO;
        for (index, ((cell, flow), potential)) in self
            .cells
            .iter()
            .zip(outflow)
            .zip(witness.potentials)
            .enumerate()
        {
            let arithmetic = Error::Arithmetic(Stage::Cell(index));
            let injection = Interval::exact(i128::from(cell.injection));
            let residual = flow.checked_sub(injection).ok_or(arithmetic)?;
            let magnitude = residual.magnitude();
            if magnitude > tolerances.charge {
                return Err(Error::Charge {
                    cell: index,
                    residual,
                });
            }
            max_charge = max_charge.max(magnitude);
            if cell.injection != 0 {
                let component = self.layout.components[self.layout.by_cell[index]];
                // Component closure permits a common exact voltage shift.
                let anchor =
                    Interval::exact(witness.potentials[component.terminal_anchor].bounds().0);
                terminal_power = potential
                    .checked_sub(anchor)
                    .and_then(|voltage| voltage.checked_mul(injection))
                    .and_then(|power| terminal_power.checked_add(power))
                    .ok_or(arithmetic)?;
            }
        }

        let mut max_interface = 0;
        for (component, flow) in self.layout.components.iter().zip(exchange) {
            let representative = component.representative;
            let residual = flow
                .checked_sub(Interval::exact(component.fluid_injection))
                .ok_or(Error::Arithmetic(Stage::Component(representative)))?;
            let magnitude = residual.magnitude();
            if magnitude > tolerances.interface {
                return Err(Error::Interface {
                    representative,
                    residual,
                });
            }
            max_interface = max_interface.max(magnitude);
        }

        let work_residual = totals
            .fluid_power
            .checked_add(totals.wall_power)
            .and_then(|power| power.checked_sub(totals.motional_power))
            .and_then(|power| power.checked_sub(terminal_power))
            .ok_or(Error::Arithmetic(Stage::ElectricalWork))?;
        if work_residual.magnitude() > tolerances.work {
            return Err(Error::Work(work_residual));
        }
        Ok(Accounting {
            scales: self.scales,
            component_count: self.layout.components.len(),
            interface: totals.interface,
            fluid_power: totals.fluid_power,
            wall_power: totals.wall_power,
            motional_power: totals.motional_power,
            terminal_power,
            work_residual,
            max_charge_residual: max_charge,
            max_interface_residual: max_interface,
            max_ohm_residual: totals.max_ohm,
        })
    }
}

struct Totals {
    fluid_power: Interval,
    wall_power: Interval,
    motional_power: Interval,
    interface: InterfaceFlow,
    max_ohm: u128,
}

impl Totals {
    fn zero() -> Self {
        Self {
            fluid_power: ZERO,
            wall_power: ZERO,
            motional_power: ZERO,
            interface: InterfaceFlow::ZERO,
            max_ohm: 0,
        }
    }

    fn add_power(
        &mut self,
        face: Face,
        sample: Sample,
        tail: Material,
        head: Material,
    ) -> Option<()> {
        let current_square = sample.current.checked_square()?;
        for (material, resistance) in [(tail, face.tail_resistance), (head, face.head_resistance)] {
            let total = match material {
                Material::Fluid => &mut self.fluid_power,
                Material::Wall => &mut self.wall_power,
            };
            *total = total.checked_add(resistance.checked_mul(current_square)?)?;
        }
        self.motional_power = self
            .motional_power
            .checked_add(sample.emf.checked_mul(sample.current)?)?;
        Some(())
    }
}

#[derive(Clone, Copy)]
struct Component {
    representative: usize,
    fluid_injection: i128,
    terminal_anchor: usize,
}

struct Layout {
    by_cell: Vec<usize>,
    components: Vec<Component>,
}

impl Layout {
    fn new(cells: &[Cell], faces: &[Face]) -> Result<Self, Error> {
        let mut forest = cell_buffer(
            cells.len(),
            Node {
                parent: 0,
                size: 1,
                component: None,
            },
        )?;
        for (index, node) in forest.iter_mut().enumerate() {
            node.parent = index;
        }
        for (index, face) in faces.iter().enumerate() {
            for cell in [face.tail, face.head] {
                if cell >= cells.len() {
                    return Err(Error::Endpoint { face: index, cell });
                }
            }
            join(&mut forest, face.tail, face.head);
        }

        let mut by_cell = cell_buffer(cells.len(), 0)?;
        let mut components = Vec::new();
        components
            .try_reserve_exact(cells.len())
            .map_err(|_| Error::Allocation)?;
        let mut injections = cell_buffer(cells.len(), 0i128)?;
        for (index, cell) in cells.iter().enumerate() {
            let root = root(&mut forest, index);
            let component = *forest[root].component.get_or_insert_with(|| {
                let id = components.len();
                components.push(Component {
                    representative: index,
                    fluid_injection: 0,
                    terminal_anchor: index,
                });
                id
            });
            by_cell[index] = component;
            let summary = &mut components[component];
            let arithmetic = Error::Arithmetic(Stage::Component(summary.representative));
            let injection = i128::from(cell.injection);
            injections[component] = injections[component]
                .checked_add(injection)
                .ok_or(arithmetic)?;
            if cell.injection != 0 {
                summary.terminal_anchor = index;
            }
            if cell.material == Material::Fluid {
                summary.fluid_injection = summary
                    .fluid_injection
                    .checked_add(injection)
                    .ok_or(arithmetic)?;
            }
        }
        for (component, injection) in components.iter().zip(injections) {
            if injection != 0 {
                return Err(Error::TerminalClosure {
                    representative: component.representative,
                    injection,
                });
            }
        }
        Ok(Self {
            by_cell,
            components,
        })
    }
}

#[derive(Clone, Copy)]
struct Node {
    parent: usize,
    size: usize,
    component: Option<usize>,
}

fn root(forest: &mut [Node], mut cell: usize) -> usize {
    while forest[cell].parent != cell {
        let parent = forest[cell].parent;
        forest[cell].parent = forest[parent].parent;
        cell = forest[cell].parent;
    }
    cell
}

fn join(forest: &mut [Node], tail: usize, head: usize) {
    let mut tail = root(forest, tail);
    let mut head = root(forest, head);
    if tail == head {
        return;
    }
    if forest[tail].size < forest[head].size {
        std::mem::swap(&mut tail, &mut head);
    }
    forest[head].parent = tail;
    // The disjoint trees contain at most forest.len() cells in total.
    forest[tail].size += forest[head].size;
}

fn cell_buffer<T: Copy>(len: usize, fill: T) -> Result<Vec<T>, Error> {
    zeroed(len, fill, ReplayDimension::Cells).map_err(|_| Error::Allocation)
}

#[cfg(test)]
mod fv_fixture;

#[cfg(test)]
mod tests;
