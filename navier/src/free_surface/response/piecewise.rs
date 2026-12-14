//! Bounded scalar depth polynomials, independent of the fluid solver.
//!
//! Mesh and query words are exact Q32 fractions of normalized depth/local
//! coordinates. No physical slab depth `h`, time chart or receipt authority is
//! implied. Shared nodal values and local bubbles enforce C0 conformity.
//! Their borrowing integral is C1, with zero value at the bottom. These native
//! operations have no source-derived qualification or continuum error claim.

use super::{Budget, BudgetCoreFailure};

mod exact;
pub use exact::{PIECEWISE_QUERY_WORK, PIECEWISE_WORKSPACE_BYTES, PiecewiseRatio};

pub const PIECEWISE_MAX_ELEMENTS: usize = 15;
pub const PIECEWISE_MAX_DEGREE: usize = 8;
pub const PIECEWISE_BUBBLES: usize = PIECEWISE_MAX_DEGREE - 1;
pub const PIECEWISE_Q32: u64 = 1 << 32;
/// Conservative scalar inspection/copy allowance for initializing at most 121
/// packet words, copying the bounded descriptor, validating/copying coefficients
/// and polling cancellation. This is
/// source accounting, not a machine-instruction or mechanised cost bound.
pub const PIECEWISE_ADMISSION_WORK: u64 = 1 << 12;

/// Refusal without a partial returned polynomial or any physical installation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PiecewiseRefusal {
    MeshSize,
    Node {
        index: usize,
    },
    Degree,
    Size,
    Nonfinite {
        element: Option<usize>,
        index: usize,
    },
    Inactive {
        element: usize,
        index: usize,
    },
    Coordinate,
    Element,
    Derivative,
    Moment,
    MeshMismatch,
    ArithmeticCapacity,
    Budget,
    Cancelled,
}

fn charge(budget: &mut Budget, work: u64) -> Result<(), PiecewiseRefusal> {
    match budget.charge_core(work) {
        Ok(()) => Ok(()),
        Err(BudgetCoreFailure::Work) => Err(PiecewiseRefusal::Budget),
        Err(BudgetCoreFailure::Cancelled) => Err(PiecewiseRefusal::Cancelled),
    }
}

/// Exact local coordinate `q32/2^32`, including both endpoints.
/// At a join, an element's derivatives have that element's one-sided meaning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PiecewiseCoordinate(u64);

impl PiecewiseCoordinate {
    pub const fn from_q32(q32: u64) -> Result<Self, PiecewiseRefusal> {
        if q32 <= PIECEWISE_Q32 {
            Ok(Self(q32))
        } else {
            Err(PiecewiseRefusal::Coordinate)
        }
    }
    pub const fn q32(self) -> u64 {
        self.0
    }
}

/// A partition of normalized depth `[0,1]` into at most fifteen positive cells.
/// Nodes are exact Q32 words, not rounded physical coordinates. Admission uses
/// at most sixteen node iterations plus bounded comparisons/copying, with no
/// allocation or work budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PiecewiseMesh {
    nodes: [u64; PIECEWISE_MAX_ELEMENTS + 1],
    elements: usize,
}

impl PiecewiseMesh {
    pub fn new(nodes: &[u64]) -> Result<Self, PiecewiseRefusal> {
        if !(2..=PIECEWISE_MAX_ELEMENTS + 1).contains(&nodes.len()) {
            return Err(PiecewiseRefusal::MeshSize);
        }
        for (i, &node) in nodes.iter().enumerate() {
            if node > PIECEWISE_Q32
                || (i == 0 && node != 0)
                || (i != 0 && node <= nodes[i - 1])
                || (i + 1 == nodes.len() && node != PIECEWISE_Q32)
            {
                return Err(PiecewiseRefusal::Node { index: i });
            }
        }
        let mut stored = [0; PIECEWISE_MAX_ELEMENTS + 1];
        stored[..nodes.len()].copy_from_slice(nodes);
        Ok(Self {
            nodes: stored,
            elements: nodes.len() - 1,
        })
    }
    pub const fn elements(&self) -> usize {
        self.elements
    }
    pub fn nodes_q32(&self) -> &[u64] {
        &self.nodes[..=self.elements]
    }
    pub fn width_q32(&self, element: usize) -> Option<u64> {
        (element < self.elements).then(|| self.nodes[element + 1] - self.nodes[element])
    }
    pub fn unit() -> Self {
        Self::new(&[0, PIECEWISE_Q32]).expect("fixed unit mesh")
    }
    pub fn t9() -> Self {
        Self::reflected(&[1 << 20, 1 << 22, 1 << 24, 1 << 26])
    }
    pub fn t11() -> Self {
        Self::reflected(&[1 << 18, 1 << 20, 1 << 22, 1 << 24, 1 << 26])
    }
    pub fn full13() -> Self {
        Self::reflected(&[1 << 20, 1 << 22, 1 << 24, 1 << 26, 1 << 28, 1 << 30])
    }
    pub fn full15() -> Self {
        Self::reflected(&[
            1 << 18,
            1 << 20,
            1 << 22,
            1 << 24,
            1 << 26,
            1 << 28,
            1 << 30,
        ])
    }
    fn reflected(left: &[u64]) -> Self {
        let mut nodes = [0; PIECEWISE_MAX_ELEMENTS + 1];
        let count = 2 * left.len() + 2;
        for (i, &node) in left.iter().enumerate() {
            nodes[i + 1] = node;
            nodes[count - i - 2] = PIECEWISE_Q32 - node;
        }
        nodes[count - 1] = PIECEWISE_Q32;
        Self::new(&nodes[..count]).expect("fixed reflected mesh")
    }
}

/// Original finite binary64 words defining a continuous scalar field.
///
/// On element e, with r=a_e+H_e*s and s in `[0,1]`, its denotation is
/// `(1-s)*y[e]+s*y[e+1]+s*(1-s)*sum_j b[e][j]*s^j`.
/// The uniform degree p is 2..8, with p-1 active bubbles in low-to-high j order.
/// Both signs of inactive zero are accepted and preserved; nonzero inactive
/// slots refuse. Computed exact zero has a nonnegative sign. This is a general
/// scalar field; admission does not assert a bottom velocity boundary condition.
///
/// ```
/// use navier::free_surface::response::*;
/// let mut work = Budget::new(PIECEWISE_ADMISSION_WORK + PIECEWISE_QUERY_WORK);
/// let f = PiecewiseField::from_words(
///     PiecewiseMesh::unit(), 2, &[0, 1.0_f64.to_bits()], &[[0; 7]], &mut work,
/// ).unwrap();
/// let primitive = f.primitive(); // integral of f(r)=r, with no rounded coefficients
/// assert!(primitive.field().bottom_is_zero());
/// let top = PiecewiseCoordinate::from_q32(PIECEWISE_Q32).unwrap();
/// let exact = primitive.value(0, top, &mut work).unwrap();
/// assert!(!exact.is_negative());
/// assert!(!exact.denominator().register().is_zero());
/// ```
///
/// The primitive retains its actual field borrow:
/// ```compile_fail
/// use navier::free_surface::response::*;
/// let mut work = Budget::new(PIECEWISE_ADMISSION_WORK);
/// let f = PiecewiseField::from_words(
///     PiecewiseMesh::unit(), 2, &[0, 0], &[[0; 7]], &mut work,
/// ).unwrap();
/// let primitive = f.primitive();
/// drop(f);
/// let _ = primitive.field();
/// ```
#[derive(Debug)]
pub struct PiecewiseField {
    mesh: PiecewiseMesh,
    degree: usize,
    nodes: [u64; PIECEWISE_MAX_ELEMENTS + 1],
    bubbles: [[u64; PIECEWISE_BUBBLES]; PIECEWISE_MAX_ELEMENTS],
}

impl PiecewiseField {
    /// Size/degree refusals precede debit. Word refusals and cancellation occur
    /// after the fixed debit and return no partial object. All input slices are
    /// borrowed; no input-sized allocation or floating arithmetic is performed.
    pub fn from_words(
        mesh: PiecewiseMesh,
        degree: usize,
        nodes: &[u64],
        bubbles: &[[u64; PIECEWISE_BUBBLES]],
        budget: &mut Budget,
    ) -> Result<Self, PiecewiseRefusal> {
        if !(2..=PIECEWISE_MAX_DEGREE).contains(&degree) {
            return Err(PiecewiseRefusal::Degree);
        }
        if nodes.len() != mesh.elements + 1 || bubbles.len() != mesh.elements {
            return Err(PiecewiseRefusal::Size);
        }
        charge(budget, PIECEWISE_ADMISSION_WORK)?;
        let mut result = Self {
            mesh,
            degree,
            nodes: [0; PIECEWISE_MAX_ELEMENTS + 1],
            bubbles: [[0; PIECEWISE_BUBBLES]; PIECEWISE_MAX_ELEMENTS],
        };
        for (i, &word) in nodes.iter().enumerate() {
            charge(budget, 0)?;
            if (word >> 52) & 2047 == 2047 {
                return Err(PiecewiseRefusal::Nonfinite {
                    element: None,
                    index: i,
                });
            }
            result.nodes[i] = word;
        }
        for (e, row) in bubbles.iter().enumerate() {
            charge(budget, 0)?;
            for (j, &word) in row.iter().enumerate() {
                if (word >> 52) & 2047 == 2047 {
                    return Err(PiecewiseRefusal::Nonfinite {
                        element: Some(e),
                        index: j,
                    });
                }
                if j >= degree - 1 && word << 1 != 0 {
                    return Err(PiecewiseRefusal::Inactive {
                        element: e,
                        index: j,
                    });
                }
                result.bubbles[e][j] = word;
            }
        }
        charge(budget, 0)?;
        Ok(result)
    }
    pub const fn mesh(&self) -> &PiecewiseMesh {
        &self.mesh
    }
    pub const fn degree(&self) -> usize {
        self.degree
    }
    pub fn nodal_words(&self) -> &[u64] {
        &self.nodes[..=self.mesh.elements]
    }
    pub fn bubble_words(&self) -> &[[u64; PIECEWISE_BUBBLES]] {
        &self.bubbles[..self.mesh.elements]
    }
    pub const fn bottom_is_zero(&self) -> bool {
        self.nodes[0] << 1 == 0
    }
    /// The global normalized-depth integral from zero; no separate constants
    /// can be admitted. Its degree is p+1<=9 and derivative is this C0 field.
    pub const fn primitive(&self) -> PiecewisePrimitive<'_> {
        PiecewisePrimitive { field: self }
    }
}

/// Borrowing C1 primitive in normalized depth, with W(0)=0. Its derivative is
/// the actual admitted field. W'(0)=0 additionally requires bottom_is_zero().
#[derive(Clone, Copy, Debug)]
pub struct PiecewisePrimitive<'a> {
    field: &'a PiecewiseField,
}

impl<'a> PiecewisePrimitive<'a> {
    pub const fn field(self) -> &'a PiecewiseField {
        self.field
    }
    pub const fn degree(self) -> usize {
        self.field.degree + 1
    }
}
