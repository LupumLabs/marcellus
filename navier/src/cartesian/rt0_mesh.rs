//! Exact global dual gaps for RT₀ fluxes on 2:1 balanced quadtrees of the unit square,
//! strong class.
//!
//! At depth `D` a leaf of level `l` is a square of side `2^-l`. Faces, targets and exterior
//! normals are words over `RT0_WORD_SCALE`; potentials and traces are words over
//! `12 · 2^D · RT0_WORD_SCALE`; energy and gap numerators are over `144 · 4^D · RT0_WORD_SCALE²`.
//! A field is strongly tied (`Strong`) when its normals agree across every equal-level side and
//! on both halves of every hanging side. Tests check on random balanced trees of at most
//! thirteen leaves, so of level at most four, with depth equal to the finest level, that every
//! strongly tied optimum in words has a gap-zero dual in these words; at half the
//! potential scale they exhibit seven leaves at depth two where every gap-zero dual has two
//! potentials half a word apart. Tests also check, against an exact rational oracle on
//! finest-grid coordinates that does not read the claims, that on acceptance the leaves have no
//! repetition, the candidate is strongly tied, the dual is a `StrongDual`, and the decoded
//! numerators are `energy` and `gap` of `Quadtree.DualGap`. `energy_sub_gap_le_of_strong` then
//! bounds energy minus gap by the squared L² mismatch to the same target of every strongly tied
//! field on the mesh with the candidate's leaf nets and exterior normals (`SameData`). Fields
//! tied only weakly across hanging sides are not covered; tests show one below the bound.

use super::rt0_repair::{RT0_FACTOR_SCALE, RT0_WORD_SCALE, Rt0Faces};

/// Most leaves in one mesh.
pub const RT0_MESH_CAPACITY: usize = 64;

/// Largest mesh depth. On a certified mesh every intermediate of [`verify_rt0_gap`] stays below
/// `2^127` in magnitude. Tests reach `2^126.2` at depth 11 and show the same extreme leaf
/// passing `2^127` at depth 12, as do 64 root leaves, which certification refuses.
pub const RT0_MESH_MAX_DEPTH: u8 = 11;

/// `2^k` for `k ≤ 22`. The kernel multiplies by table powers instead of shifting.
const POW2: [u64; 23] = [
    1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1_024, 2_048, 4_096, 8_192, 16_384, 32_768, 65_536,
    131_072, 262_144, 524_288, 1_048_576, 2_097_152, 4_194_304,
];

const fn pow2(k: u8) -> i128 {
    POW2[k as usize] as i128
}

/// `3 · 2^35`, the residual guard on a leaf of the finest level.
const GUARD_UNIT: i128 = 103_079_215_104;

/// The square `[i, i + 1] × [j, j + 1]` scaled by `2^-level`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0MeshCell {
    pub level: u8,
    pub i: u16,
    pub j: u16,
}

/// A side of a leaf.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0Side {
    West,
    East,
    South,
    North,
}

/// What lies across one side of a leaf, by index into the leaf list. The square across is
/// the same-level square on the other side, when it lies inside the unit square.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0SideClaim {
    /// No square across: the side lies on the boundary of the unit square.
    Exterior,
    /// The leaf is the square across.
    Equal { leaf: u16 },
    /// The leaf is the parent of the square across.
    Coarser { leaf: u16 },
    /// The leaves are the two children of the square across that meet the side, the south
    /// one first across a west or east side and the west one first across a south or north
    /// side.
    Finer { first: u16, second: u16 },
}

/// One claim per side.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0SideClaims {
    pub west: Rt0SideClaim,
    pub east: Rt0SideClaim,
    pub south: Rt0SideClaim,
    pub north: Rt0SideClaim,
}

/// A leaf and its side claims.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0MeshLeaf {
    pub cell: Rt0MeshCell,
    pub sides: Rt0SideClaims,
}

/// A leaf list in any order. Entries at index `len` and above are never read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0MeshInput {
    pub depth: u8,
    pub len: u16,
    pub leaves: [Rt0MeshLeaf; RT0_MESH_CAPACITY],
}

/// A leaf list accepted by [`certify_rt0_quadtree`]. Entries at `len` and above are kept as
/// given and never read; derived equality and `Debug` include them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Quadtree {
    input: Rt0MeshInput,
}

impl Rt0Quadtree {
    /// The exact input checked for this mesh.
    pub const fn input(&self) -> &Rt0MeshInput {
        &self.input
    }

    pub const fn depth(&self) -> u8 {
        self.input.depth
    }

    /// The leaves at indices below `len`.
    pub const fn leaves(&self) -> &[Rt0MeshLeaf] {
        self.input.leaves.split_at(self.input.len as usize).0
    }
}

/// A refusal from [`certify_rt0_quadtree`]. Each check runs over the leaves in list order and
/// names the first leaf that fails it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0MeshRefusal {
    /// `len` exceeds `RT0_MESH_CAPACITY`.
    OverCapacity,
    /// The depth exceeds `RT0_MESH_MAX_DEPTH`.
    Depth,
    /// The cell has a level above the depth or lies outside the unit square.
    CellRange { leaf: u16 },
    /// The claim on this side fails: `Exterior` with a square across, or a leaf index at `len`
    /// or above, or a leaf without the claimed cell. Sides are checked west, east, south, north.
    SideClaim { leaf: u16, side: Rt0Side },
    /// The leaf areas do not sum to the unit square.
    AreaMismatch,
}

const fn opposite(side: Rt0Side) -> Rt0Side {
    match side {
        Rt0Side::West => Rt0Side::East,
        Rt0Side::East => Rt0Side::West,
        Rt0Side::South => Rt0Side::North,
        Rt0Side::North => Rt0Side::South,
    }
}

const fn claim(sides: Rt0SideClaims, side: Rt0Side) -> Rt0SideClaim {
    match side {
        Rt0Side::West => sides.west,
        Rt0Side::East => sides.east,
        Rt0Side::South => sides.south,
        Rt0Side::North => sides.north,
    }
}

const fn face(faces: Rt0Faces, side: Rt0Side) -> i32 {
    match side {
        Rt0Side::West => faces.west,
        Rt0Side::East => faces.east,
        Rt0Side::South => faces.south,
        Rt0Side::North => faces.north,
    }
}

const fn same_cell(a: Rt0MeshCell, b: Rt0MeshCell) -> bool {
    a.level == b.level && a.i == b.i && a.j == b.j
}

/// The depth is at most 11 here, so a level within it indexes the table.
const fn cell_in_range(depth: u8, cell: Rt0MeshCell) -> bool {
    cell.level <= depth
        && (cell.i as u64) < POW2[cell.level as usize]
        && (cell.j as u64) < POW2[cell.level as usize]
}

/// The same-level square across `side`, for a cell in range.
const fn across(cell: Rt0MeshCell, side: Rt0Side) -> Option<Rt0MeshCell> {
    let n = POW2[cell.level as usize];
    let (level, i, j) = (cell.level, cell.i, cell.j);
    match side {
        Rt0Side::West => {
            if i > 0 {
                Some(Rt0MeshCell { level, i: i - 1, j })
            } else {
                None
            }
        }
        Rt0Side::East => {
            if (i as u64) + 1 < n {
                Some(Rt0MeshCell { level, i: i + 1, j })
            } else {
                None
            }
        }
        Rt0Side::South => {
            if j > 0 {
                Some(Rt0MeshCell { level, i, j: j - 1 })
            } else {
                None
            }
        }
        Rt0Side::North => {
            if (j as u64) + 1 < n {
                Some(Rt0MeshCell { level, i, j: j + 1 })
            } else {
                None
            }
        }
    }
}

/// The parent of a cell of level at least one.
const fn parent(cell: Rt0MeshCell) -> Rt0MeshCell {
    Rt0MeshCell {
        level: cell.level - 1,
        i: cell.i / 2,
        j: cell.j / 2,
    }
}

/// Child `(a, b)` of `cell`, for a cell in range.
const fn child(cell: Rt0MeshCell, a: u16, b: u16) -> Rt0MeshCell {
    Rt0MeshCell {
        level: cell.level + 1,
        i: 2 * cell.i + a,
        j: 2 * cell.j + b,
    }
}

const fn leaf_has(input: &Rt0MeshInput, leaf: u16, cell: Rt0MeshCell) -> bool {
    leaf < input.len && same_cell(input.leaves[leaf as usize].cell, cell)
}

const fn claim_valid(input: &Rt0MeshInput, k: usize, side: Rt0Side) -> bool {
    let claimed = claim(input.leaves[k].sides, side);
    let b = match across(input.leaves[k].cell, side) {
        Some(b) => b,
        None => return matches!(claimed, Rt0SideClaim::Exterior),
    };
    match claimed {
        Rt0SideClaim::Exterior => false,
        Rt0SideClaim::Equal { leaf } => leaf_has(input, leaf, b),
        // A square across has level at least one.
        Rt0SideClaim::Coarser { leaf } => b.level > 0 && leaf_has(input, leaf, parent(b)),
        Rt0SideClaim::Finer { first, second } => {
            let (a0, b0, a1, b1) = match side {
                Rt0Side::West => (1, 0, 1, 1),
                Rt0Side::East => (0, 0, 0, 1),
                Rt0Side::South => (0, 1, 1, 1),
                Rt0Side::North => (0, 0, 1, 0),
            };
            leaf_has(input, first, child(b, a0, b0)) && leaf_has(input, second, child(b, a1, b1))
        }
    }
}

const fn first_bad_side(input: &Rt0MeshInput, k: usize) -> Option<Rt0Side> {
    if !claim_valid(input, k, Rt0Side::West) {
        Some(Rt0Side::West)
    } else if !claim_valid(input, k, Rt0Side::East) {
        Some(Rt0Side::East)
    } else if !claim_valid(input, k, Rt0Side::South) {
        Some(Rt0Side::South)
    } else if !claim_valid(input, k, Rt0Side::North) {
        Some(Rt0Side::North)
    } else {
        None
    }
}

/// Certify a leaf list. It is accepted exactly when `len` and the depth are within their
/// caps, every cell has level at most the depth and lies in the unit square, every side claim
/// holds as stated on [`Rt0SideClaim`] with indices below `len`, and the leaf areas sum to one.
///
/// Tests check that, with claims read off the geometry, this coincides with the leaf lists that
/// tile the unit square without repetition and are 2:1 balanced across edges, on every subset of
/// total area one of the cells of depth at most two and every quadtree of depth at most three.
/// They also check that every other single claim on eighteen certified meshes is refused.
pub const fn certify_rt0_quadtree(input: Rt0MeshInput) -> Result<Rt0Quadtree, Rt0MeshRefusal> {
    if input.len as usize > RT0_MESH_CAPACITY {
        return Err(Rt0MeshRefusal::OverCapacity);
    }
    if input.depth > RT0_MESH_MAX_DEPTH {
        return Err(Rt0MeshRefusal::Depth);
    }
    if let Some(leaf) = first_out_of_range(&input) {
        return Err(Rt0MeshRefusal::CellRange { leaf });
    }
    if let Some((leaf, side)) = first_bad_claim(&input) {
        return Err(Rt0MeshRefusal::SideClaim { leaf, side });
    }
    if area(&input) != POW2[(2 * input.depth) as usize] {
        return Err(Rt0MeshRefusal::AreaMismatch);
    }
    Ok(Rt0Quadtree { input })
}

const fn first_out_of_range(input: &Rt0MeshInput) -> Option<u16> {
    let mut k = 0;
    while k < input.len {
        if !cell_in_range(input.depth, input.leaves[k as usize].cell) {
            return Some(k);
        }
        k += 1;
    }
    None
}

const fn first_bad_claim(input: &Rt0MeshInput) -> Option<(u16, Rt0Side)> {
    let mut k = 0;
    while k < input.len {
        if let Some(side) = first_bad_side(input, k as usize) {
            return Some((k, side));
        }
        k += 1;
    }
    None
}

/// Area of one leaf in range, in units of `4^-D`.
const fn leaf_area(input: &Rt0MeshInput, k: usize) -> u64 {
    POW2[(2 * (input.depth - input.leaves[k].cell.level)) as usize]
}

/// Leaf areas in units of `4^-D`: at most 64 terms of at most `4^11`.
const fn area(input: &Rt0MeshInput) -> u64 {
    let mut area = 0u64;
    let mut k = 0;
    while k < input.len {
        area += leaf_area(input, k as usize);
        k += 1;
    }
    area
}

/// Traces of one leaf in units of `1 / (12 · 2^D · RT0_WORD_SCALE)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Traces {
    pub west: i64,
    pub east: i64,
    pub south: i64,
    pub north: i64,
}

/// Data and target of one leaf in units of `1 / RT0_WORD_SCALE`. The net is
/// `east − west + north − south` of the field's normals; exterior words are the prescribed
/// normals on `Exterior` sides and zero on every other side.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0LeafProblem {
    pub net: i32,
    pub exterior: Rt0Faces,
    pub target: Rt0Faces,
}

/// Dual words of one leaf in units of `1 / (12 · 2^D · RT0_WORD_SCALE)`. Traces agree across
/// equal-level sides. The trace on a side with finer neighbours is not read and must be
/// zero; each finer neighbour carries its own trace.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0LeafDual {
    pub potential: i64,
    pub trace: Rt0Traces,
}

/// An inclusive gap budget.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0GapBudget {
    /// The gap numerator is at most the cap.
    Excess { max_gap_numerator: u128 },
    /// The factor is expressed over `RT0_FACTOR_SCALE`. Passes when the energy is at most
    /// the squared factor times energy minus gap clipped at zero. The candidate's squared L²
    /// mismatch is then at most the squared factor times the squared L² mismatch to the same
    /// target of every strongly tied field on the mesh with the same leaf nets and exterior
    /// normals.
    Relative { factor: u16 },
}

/// Problem, candidate and dual per leaf, indexed as the mesh leaves.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0GapRequest {
    pub problem: [Rt0LeafProblem; RT0_MESH_CAPACITY],
    pub candidate: [Rt0Faces; RT0_MESH_CAPACITY],
    pub dual: [Rt0LeafDual; RT0_MESH_CAPACITY],
    pub budget: Rt0GapBudget,
}

/// An admitted candidate whose gap meets its budget.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertifiedRt0Gap {
    mesh: Rt0Quadtree,
    request: Rt0GapRequest,
    energy_numerator: u128,
    gap_numerator: u128,
}

impl CertifiedRt0Gap {
    pub const fn mesh(&self) -> &Rt0Quadtree {
        &self.mesh
    }

    /// The exact inputs checked for this certificate. Entries at the mesh's `len` and above
    /// are kept as given and never read.
    pub const fn request(&self) -> &Rt0GapRequest {
        &self.request
    }

    /// The squared physical L² mismatch of candidate and target over `denominator()`.
    pub const fn energy_numerator(&self) -> u128 {
        self.energy_numerator
    }

    /// The dual gap over `denominator()`.
    pub const fn gap_numerator(&self) -> u128 {
        self.gap_numerator
    }

    /// Energy minus gap clipped at zero, over `denominator()`: a lower bound on the squared L²
    /// mismatch to the same target of every strongly tied field on the mesh with the same leaf
    /// nets and exterior normals.
    pub const fn lower_numerator(&self) -> u128 {
        self.energy_numerator.saturating_sub(self.gap_numerator)
    }

    /// `144 · 4^D · RT0_WORD_SCALE²`.
    pub const fn denominator(&self) -> u128 {
        let scale = RT0_WORD_SCALE as u128;
        144 * (POW2[(2 * self.mesh.input.depth) as usize] as u128) * scale * scale
    }
}

/// A refusal from [`verify_rt0_gap`]. Checks run in the order listed, each over the leaves in
/// list order, and name the first leaf that fails.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0GapRefusal {
    /// An exterior word is nonzero on a side that is not `Exterior`.
    NoncanonicalExterior { leaf: u16 },
    /// The candidate misses the leaf net, an exterior word, or a strong tie: equal normals
    /// across every equal-level side and on both halves of a hanging side.
    Inadmissible { leaf: u16 },
    /// A trace differs from the trace across an equal-level side, or the trace on a side
    /// with finer neighbours is nonzero.
    NoncanonicalDual { leaf: u16 },
    /// A residual word exceeds `3 · 2^(D − l + 35)` in magnitude. The residual of side `s`
    /// is `2^(D − l + 2) (2 e_s + e_s̄) + sgn(s) (2 p − t_a − t_b)` with `e = u − q`, where
    /// `(t_a, t_b)` is the leaf's own trace twice or the traces of the two finer neighbours.
    ResidualRange { leaf: u16 },
    /// The gap numerator exceeds the cap.
    OverExcessBudget,
    /// The energy exceeds the squared factor times the lower bound.
    InsufficientRelativeEvidence,
}

const fn sign(side: Rt0Side) -> i128 {
    match side {
        Rt0Side::West => -1,
        Rt0Side::East => 1,
        Rt0Side::South => -1,
        Rt0Side::North => 1,
    }
}

const fn trace(traces: Rt0Traces, side: Rt0Side) -> i64 {
    match side {
        Rt0Side::West => traces.west,
        Rt0Side::East => traces.east,
        Rt0Side::South => traces.south,
        Rt0Side::North => traces.north,
    }
}

const fn side_exterior_canonical(
    mesh: &Rt0MeshInput,
    request: &Rt0GapRequest,
    k: usize,
    side: Rt0Side,
) -> bool {
    match claim(mesh.leaves[k].sides, side) {
        Rt0SideClaim::Exterior => true,
        _ => face(request.problem[k].exterior, side) == 0,
    }
}

const fn exterior_canonical(mesh: &Rt0MeshInput, request: &Rt0GapRequest, k: usize) -> bool {
    side_exterior_canonical(mesh, request, k, Rt0Side::West)
        && side_exterior_canonical(mesh, request, k, Rt0Side::East)
        && side_exterior_canonical(mesh, request, k, Rt0Side::South)
        && side_exterior_canonical(mesh, request, k, Rt0Side::North)
}

const fn side_admitted(
    mesh: &Rt0MeshInput,
    request: &Rt0GapRequest,
    k: usize,
    side: Rt0Side,
) -> bool {
    let u = face(request.candidate[k], side);
    let back = opposite(side);
    match claim(mesh.leaves[k].sides, side) {
        Rt0SideClaim::Exterior => u == face(request.problem[k].exterior, side),
        Rt0SideClaim::Equal { leaf } => u == face(request.candidate[leaf as usize], back),
        Rt0SideClaim::Coarser { leaf } => u == face(request.candidate[leaf as usize], back),
        Rt0SideClaim::Finer { first, second } => {
            u == face(request.candidate[first as usize], back)
                && u == face(request.candidate[second as usize], back)
        }
    }
}

const fn admitted(mesh: &Rt0MeshInput, request: &Rt0GapRequest, k: usize) -> bool {
    let u = request.candidate[k];
    let net = u.east as i128 - u.west as i128 + u.north as i128 - u.south as i128;
    net == request.problem[k].net as i128
        && side_admitted(mesh, request, k, Rt0Side::West)
        && side_admitted(mesh, request, k, Rt0Side::East)
        && side_admitted(mesh, request, k, Rt0Side::South)
        && side_admitted(mesh, request, k, Rt0Side::North)
}

const fn side_dual_canonical(
    mesh: &Rt0MeshInput,
    request: &Rt0GapRequest,
    k: usize,
    side: Rt0Side,
) -> bool {
    let t = trace(request.dual[k].trace, side);
    match claim(mesh.leaves[k].sides, side) {
        Rt0SideClaim::Equal { leaf } => {
            t == trace(request.dual[leaf as usize].trace, opposite(side))
        }
        Rt0SideClaim::Finer { .. } => t == 0,
        _ => true,
    }
}

const fn dual_canonical(mesh: &Rt0MeshInput, request: &Rt0GapRequest, k: usize) -> bool {
    side_dual_canonical(mesh, request, k, Rt0Side::West)
        && side_dual_canonical(mesh, request, k, Rt0Side::East)
        && side_dual_canonical(mesh, request, k, Rt0Side::South)
        && side_dual_canonical(mesh, request, k, Rt0Side::North)
}

/// Residual word of one side.
const fn residual(mesh: &Rt0MeshInput, request: &Rt0GapRequest, k: usize, side: Rt0Side) -> i128 {
    let back = opposite(side);
    let u = request.candidate[k];
    let q = request.problem[k].target;
    let e = face(u, side) as i128 - face(q, side) as i128;
    let e_back = face(u, back) as i128 - face(q, back) as i128;
    let dual = request.dual[k];
    let p = 2 * dual.potential as i128;
    let carried = match claim(mesh.leaves[k].sides, side) {
        Rt0SideClaim::Finer { first, second } => {
            trace(request.dual[first as usize].trace, back) as i128
                + trace(request.dual[second as usize].trace, back) as i128
        }
        _ => 2 * trace(dual.trace, side) as i128,
    };
    let height = mesh.depth - mesh.leaves[k].cell.level;
    4 * pow2(height) * (2 * e + e_back) + sign(side) * (p - carried)
}

const fn within(value: i128, bound: i128) -> bool {
    -bound <= value && value <= bound
}

const fn axis_form(first: i128, last: i128) -> i128 {
    first * first - first * last + last * last
}

const fn segment_form(first: i128, last: i128) -> i128 {
    first * first + first * last + last * last
}

/// Energy and gap of one leaf, or `None` outside the residual guard.
const fn leaf_terms(
    mesh: &Rt0MeshInput,
    request: &Rt0GapRequest,
    k: usize,
) -> Option<(i128, i128)> {
    let west = residual(mesh, request, k, Rt0Side::West);
    let east = residual(mesh, request, k, Rt0Side::East);
    let south = residual(mesh, request, k, Rt0Side::South);
    let north = residual(mesh, request, k, Rt0Side::North);
    let height = mesh.depth - mesh.leaves[k].cell.level;
    let bound = GUARD_UNIT * pow2(height);
    if !(within(west, bound) && within(east, bound) && within(south, bound) && within(north, bound))
    {
        return None;
    }
    let u = request.candidate[k];
    let q = request.problem[k].target;
    let mismatch = segment_form(
        u.west as i128 - q.west as i128,
        u.east as i128 - q.east as i128,
    ) + segment_form(
        u.south as i128 - q.south as i128,
        u.north as i128 - q.north as i128,
    );
    // Words below 2^32 in magnitude and the guard keep each term below 2^98.
    let energy = 48 * pow2(2 * height) * mismatch;
    let gap = axis_form(west, east) + axis_form(south, north);
    Some((energy, gap))
}

const fn first_noncanonical_exterior(mesh: &Rt0MeshInput, request: &Rt0GapRequest) -> Option<u16> {
    let mut k = 0;
    while k < mesh.len {
        if !exterior_canonical(mesh, request, k as usize) {
            return Some(k);
        }
        k += 1;
    }
    None
}

const fn first_inadmissible(mesh: &Rt0MeshInput, request: &Rt0GapRequest) -> Option<u16> {
    let mut k = 0;
    while k < mesh.len {
        if !admitted(mesh, request, k as usize) {
            return Some(k);
        }
        k += 1;
    }
    None
}

const fn first_noncanonical_dual(mesh: &Rt0MeshInput, request: &Rt0GapRequest) -> Option<u16> {
    let mut k = 0;
    while k < mesh.len {
        if !dual_canonical(mesh, request, k as usize) {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// Energy and gap sums, or the first leaf outside the residual guard. On a tiling the terms
/// scale with area, so both sums stay below `2^98`.
const fn sums(mesh: &Rt0MeshInput, request: &Rt0GapRequest) -> Result<(i128, i128), u16> {
    let mut energy = 0i128;
    let mut gap = 0i128;
    let mut k = 0;
    while k < mesh.len {
        match leaf_terms(mesh, request, k as usize) {
            Some((e, g)) => {
                energy += e;
                gap += g;
            }
            None => return Err(k),
        }
        k += 1;
    }
    Ok((energy, gap))
}

/// Verify a candidate and a strong dual on a certified mesh.
///
/// On acceptance the energy numerator is the sum over leaves of `48 · 4^(D − l) Φ(u − q)` with
/// `Φ(e) = e_w² + e_w e_e + e_e² + e_s² + e_s e_n + e_n²`, and the gap numerator is the sum
/// over leaves and axes of `ρ_s² − ρ_s ρ_s̄ + ρ_s̄²`, with `ρ` the residual words of
/// [`Rt0GapRefusal::ResidualRange`].
pub const fn verify_rt0_gap(
    mesh: Rt0Quadtree,
    request: Rt0GapRequest,
) -> Result<CertifiedRt0Gap, Rt0GapRefusal> {
    let input = &mesh.input;
    if let Some(leaf) = first_noncanonical_exterior(input, &request) {
        return Err(Rt0GapRefusal::NoncanonicalExterior { leaf });
    }
    if let Some(leaf) = first_inadmissible(input, &request) {
        return Err(Rt0GapRefusal::Inadmissible { leaf });
    }
    if let Some(leaf) = first_noncanonical_dual(input, &request) {
        return Err(Rt0GapRefusal::NoncanonicalDual { leaf });
    }
    let (energy, gap) = match sums(input, &request) {
        Ok(sums) => sums,
        Err(leaf) => return Err(Rt0GapRefusal::ResidualRange { leaf }),
    };
    match request.budget {
        Rt0GapBudget::Excess { max_gap_numerator } => {
            if unsigned(gap) > max_gap_numerator {
                return Err(Rt0GapRefusal::OverExcessBudget);
            }
        }
        Rt0GapBudget::Relative { factor } => {
            let lower = if energy > gap { energy - gap } else { 0 };
            let factor = factor as i128;
            let scale = RT0_FACTOR_SCALE as i128;
            // The energy is below 2^95, so both sides stay below 2^127.
            if energy * (scale * scale) > (factor * factor) * lower {
                return Err(Rt0GapRefusal::InsufficientRelativeEvidence);
            }
        }
    }
    Ok(CertifiedRt0Gap {
        mesh,
        request,
        energy_numerator: unsigned(energy),
        gap_numerator: unsigned(gap),
    })
}

/// The one sign-changing cast, applied only to the sums, which are sums of positive
/// semidefinite forms and so nonnegative.
const fn unsigned(sum: i128) -> u128 {
    sum as u128
}
