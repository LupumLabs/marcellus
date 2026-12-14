//! The frequency lattice `Lambda = K Z^3` of a terminal problem and its
//! finite reference support.
//!
//! `K` has the three mode frequencies `k_j` as columns. The support of order
//! `n` is `S = { sum_j m_j k_j : m in Z^3, 0 < |m|_1 <= n }`, closed under
//! negation. Membership of `q` in `Lambda` is the exact divisibility
//! `det K | adj(K) q`, componentwise, where `K adj(K) = det(K) I`.

use super::CertificateRefusal;
use super::identity::{ProblemId, SupportId};
use super::problem::TerminalProblem3;

/// Largest admitted support order `n`.
pub(super) const SUPPORT_ORDER: u32 = 16;

/// The lattice of one problem's frequencies with its order-`n` support.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SupportLattice {
    problem: ProblemId,
    matrix: [[i64; 3]; 3],
    determinant: i128,
    adjugate: [[i128; 3]; 3],
    vectors: Vec<[i64; 3]>,
    id: SupportId,
}

/// `K` with `K[a][j] = k_j[a]`.
fn matrix(problem: &TerminalProblem3) -> [[i64; 3]; 3] {
    let modes = problem.modes();
    std::array::from_fn(|a| std::array::from_fn(|j| i64::from(modes[j].sine().frequency()[a])))
}

/// The cofactor transpose; entries of an `i32` matrix fit `i128` with room.
fn adjugate(k: &[[i64; 3]; 3]) -> [[i128; 3]; 3] {
    let e = |r: usize, c: usize| i128::from(k[r % 3][c % 3]);
    // Cyclic indices give the cofactor of (r, c) its sign; adj[i][j] = C(j, i).
    std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            e(j + 1, i + 1) * e(j + 2, i + 2) - e(j + 1, i + 2) * e(j + 2, i + 1)
        })
    })
}

/// `K`, `det K` and the descriptor of order `n`. Refuses an order outside
/// `1..=SUPPORT_ORDER` and a singular `K`.
pub(super) fn descriptor(
    problem: &TerminalProblem3,
    order: u32,
) -> Result<([[i64; 3]; 3], i128, SupportId), CertificateRefusal> {
    if order == 0 || order > SUPPORT_ORDER {
        return Err(CertificateRefusal::SupportOrder);
    }
    let k = matrix(problem);
    let adj = adjugate(&k);
    let determinant: i128 = (0..3).map(|j| i128::from(k[0][j]) * adj[j][0]).sum();
    if determinant == 0 {
        return Err(CertificateRefusal::SingularSupport);
    }
    let mut out = SupportId::encoder()?;
    out.prefixed(problem.id().as_bytes())?;
    for mode in problem.modes() {
        for component in mode.sine().frequency() {
            out.integer(component)?;
        }
    }
    out.wide(determinant)?;
    out.natural32(order)?;
    Ok((k, determinant, SupportId::new(&out, order)))
}

impl SupportLattice {
    /// Refuses an order outside `1..=SUPPORT_ORDER` and a singular `K`.
    pub fn new(problem: &TerminalProblem3, order: u32) -> Result<Self, CertificateRefusal> {
        let (matrix, determinant, id) = descriptor(problem, order)?;
        let adjugate = adjugate(&matrix);
        // The cofactor identity holds for every matrix; checked in debug builds.
        for (i, row) in matrix.iter().enumerate() {
            for j in 0..3 {
                let column = adjugate.iter().map(|adj| adj[j]);
                let entry: i128 = row
                    .iter()
                    .zip(column)
                    .map(|(k, a)| i128::from(*k) * a)
                    .sum();
                debug_assert_eq!(entry, if i == j { determinant } else { 0 });
            }
        }
        let n = i64::from(order);
        let mut vectors = Vec::new();
        for m0 in -n..=n {
            for m1 in -n..=n {
                for m2 in -n..=n {
                    let weight = m0.abs() + m1.abs() + m2.abs();
                    if weight == 0 || weight > n {
                        continue;
                    }
                    // |m_j| <= 16 and |k_j| < 2^31 keep each component below 2^37.
                    vectors.push(std::array::from_fn(|a| {
                        m0 * matrix[a][0] + m1 * matrix[a][1] + m2 * matrix[a][2]
                    }));
                }
            }
        }
        vectors.sort_unstable();
        vectors.dedup();
        Ok(Self {
            problem: problem.id().clone(),
            matrix,
            determinant,
            adjugate,
            vectors,
            id,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// `K`, with the mode frequencies as columns.
    pub fn matrix(&self) -> &[[i64; 3]; 3] {
        &self.matrix
    }
    pub fn determinant(&self) -> i128 {
        self.determinant
    }
    /// `adj(K)`; `K adj(K) = det(K) I` by the cofactor expansion.
    pub fn adjugate(&self) -> &[[i128; 3]; 3] {
        &self.adjugate
    }
    pub fn order(&self) -> u32 {
        self.id.order()
    }
    /// The signed support, sorted and free of duplicates.
    pub fn vectors(&self) -> &[[i64; 3]] {
        &self.vectors
    }
    /// The support vectors whose first nonzero component is positive.
    pub fn representatives(&self) -> impl Iterator<Item = &[i64; 3]> {
        self.vectors.iter().filter(|v| positive(v))
    }
    pub fn id(&self) -> &SupportId {
        &self.id
    }

    /// Whether `q` is in `Lambda`; `Capacity` if `adj(K) q` leaves `i128`.
    pub fn contains(&self, q: [i64; 3]) -> Result<bool, CertificateRefusal> {
        for row in &self.adjugate {
            let mut sum = 0_i128;
            for (entry, component) in row.iter().zip(q) {
                sum = entry
                    .checked_mul(i128::from(component))
                    .and_then(|term| sum.checked_add(term))
                    .ok_or(CertificateRefusal::Capacity)?;
            }
            if sum % self.determinant != 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Whether the first nonzero component is positive.
pub(super) fn positive(v: &[i64; 3]) -> bool {
    v.iter().find(|c| **c != 0).is_some_and(|c| *c > 0)
}
