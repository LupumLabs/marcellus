//! Exact repair budgets on a unit square and its four half-size neighbors to the east.

/// Denominator for signed face, divergence, and witness amplitude words.
pub const RT0_WORD_SCALE: i32 = 65_536;

/// Denominator for the nonnegative relative norm factor.
pub const RT0_FACTOR_SCALE: u16 = 256;

/// Denominator for the squared physical L² mismatch on this patch.
pub const RT0_SQUARED_MISMATCH_DENOMINATOR: u128 =
    12 * (RT0_WORD_SCALE as u128) * (RT0_WORD_SCALE as u128);

/// Denominator for the signed score numerator `5L − E` of a submitted weak witness.
pub const RT0_WITNESS_SCORE_DENOMINATOR: u128 = 15 * RT0_SQUARED_MISMATCH_DENOMINATOR;

/// Constant face normals of one RT₀ field in units of `1 / RT0_WORD_SCALE`.
/// The west and east faces use the positive x normal. The south and north
/// faces use the positive y normal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Faces {
    pub west: i32,
    pub east: i32,
    pub south: i32,
    pub north: i32,
}

/// Broken RT₀ coefficients on `[0, 2] × [0, 1]`, with the unit cell on the west.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0Patch {
    pub coarse: Rt0Faces,
    pub lower_left: Rt0Faces,
    pub lower_right: Rt0Faces,
    pub upper_right: Rt0Faces,
    pub upper_left: Rt0Faces,
}

/// Prescribed cell divergences and exterior coordinate normals in units of
/// `1 / RT0_WORD_SCALE`. Source words specify the cellwise divergence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0PatchData {
    pub coarse_source: i32,
    pub lower_left_source: i32,
    pub lower_right_source: i32,
    pub upper_right_source: i32,
    pub upper_left_source: i32,
    pub coarse_west: i32,
    pub coarse_south: i32,
    pub coarse_north: i32,
    pub lower_right_east: i32,
    pub upper_right_east: i32,
    pub lower_left_south: i32,
    pub lower_right_south: i32,
    pub upper_left_north: i32,
    pub upper_right_north: i32,
}

/// Nodal words over `RT0_WORD_SCALE` of a continuous scalar on `[0, 2] × [0, 1]`.
///
/// The scalar is biquadratic on each rectangle with columns `[0, 1]`, `[1, 3/2]`,
/// `[3/2, 2]` and rows `[0, 1/2]`, `[1/2, 1]`. The word `nodes[i][j]` is its value at
/// `x = (0, 1/2, 1, 5/4, 3/2, 7/4, 2)[i]` and `y = j / 4`. Every grid gives a valid weak test.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0WeakWitness {
    pub nodes: [[i32; 5]; 7],
}

/// An inclusive physical mismatch budget.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0RepairBudget {
    /// The squared cap is expressed over `RT0_SQUARED_MISMATCH_DENOMINATOR`.
    Absolute { max_squared_numerator: u128 },
    /// The factor is expressed over `RT0_FACTOR_SCALE`.
    /// The signed amplitude over `RT0_WORD_SCALE` scales a fixed weak dual
    /// witness. Its horizontal component is x, 1, and 4 − 2x on the three
    /// successive columns, and its vertical component is zero.
    Relative { factor: u16, witness_amplitude: i32 },
    /// The factor is expressed over `RT0_FACTOR_SCALE`. The gradient of the
    /// submitted scalar scores `5L − E` over `RT0_WITNESS_SCORE_DENOMINATOR`
    /// against the target minus the candidate. The budget passes when the
    /// squared mismatch is at most the squared factor times the score clipped at
    /// zero, each read over its scale.
    Witnessed {
        factor: u16,
        witness: Rt0WeakWitness,
    },
}

/// The exact problem, submitted candidate, and budget to verify together.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rt0RepairRequest {
    pub data: Rt0PatchData,
    pub target: Rt0Patch,
    pub candidate: Rt0Patch,
    pub budget: Rt0RepairBudget,
}

/// The admitted candidate meets its requested budget.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertifiedRt0Repair {
    request: Rt0RepairRequest,
    squared_mismatch_numerator: u128,
}

impl CertifiedRt0Repair {
    /// The exact inputs checked for this certificate.
    pub const fn request(&self) -> &Rt0RepairRequest {
        &self.request
    }

    /// The exact squared physical mismatch over `RT0_SQUARED_MISMATCH_DENOMINATOR`.
    pub const fn squared_mismatch_numerator(&self) -> u128 {
        self.squared_mismatch_numerator
    }
}

/// A refusal from the repair verifier.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rt0RepairRefusal {
    /// The candidate violates the exact source, exterior, or interface data.
    InadmissibleCandidate,
    /// The exact squared mismatch exceeds the absolute cap.
    OverAbsoluteBudget,
    /// The submitted witness gives too small a lower bound on the weak optimum.
    InsufficientRelativeEvidence,
}

const fn net(faces: Rt0Faces) -> i128 {
    faces.east as i128 - faces.west as i128 + faces.north as i128 - faces.south as i128
}

const fn admitted(data: Rt0PatchData, candidate: Rt0Patch) -> bool {
    let coarse = net(candidate.coarse);
    let lower_left = 2 * net(candidate.lower_left);
    let lower_right = 2 * net(candidate.lower_right);
    let upper_right = 2 * net(candidate.upper_right);
    let upper_left = 2 * net(candidate.upper_left);

    coarse == data.coarse_source as i128
        && lower_left == data.lower_left_source as i128
        && lower_right == data.lower_right_source as i128
        && upper_right == data.upper_right_source as i128
        && upper_left == data.upper_left_source as i128
        && candidate.coarse.west == data.coarse_west
        && candidate.coarse.south == data.coarse_south
        && candidate.coarse.north == data.coarse_north
        && candidate.lower_right.east == data.lower_right_east
        && candidate.upper_right.east == data.upper_right_east
        && candidate.lower_left.south == data.lower_left_south
        && candidate.lower_right.south == data.lower_right_south
        && candidate.upper_left.north == data.upper_left_north
        && candidate.upper_right.north == data.upper_right_north
        && candidate.coarse.east == candidate.lower_left.west
        && candidate.coarse.east == candidate.upper_left.west
        && candidate.lower_left.east == candidate.lower_right.west
        && candidate.upper_left.east == candidate.upper_right.west
        && candidate.lower_left.north == candidate.upper_left.south
        && candidate.lower_right.north == candidate.upper_right.south
}

struct FaceDifference {
    west: i128,
    east: i128,
    south: i128,
    north: i128,
}

const fn face_difference(target: Rt0Faces, candidate: Rt0Faces) -> FaceDifference {
    FaceDifference {
        west: target.west as i128 - candidate.west as i128,
        east: target.east as i128 - candidate.east as i128,
        south: target.south as i128 - candidate.south as i128,
        north: target.north as i128 - candidate.north as i128,
    }
}

const fn segment_form(first: i128, last: i128) -> i128 {
    first * first + first * last + last * last
}

const fn cell_form(target: Rt0Faces, candidate: Rt0Faces) -> i128 {
    let difference = face_difference(target, candidate);
    segment_form(difference.west, difference.east)
        + segment_form(difference.south, difference.north)
}

const fn mismatch_numerator(target: Rt0Patch, candidate: Rt0Patch) -> i128 {
    4 * cell_form(target.coarse, candidate.coarse)
        + cell_form(target.lower_left, candidate.lower_left)
        + cell_form(target.lower_right, candidate.lower_right)
        + cell_form(target.upper_right, candidate.upper_right)
        + cell_form(target.upper_left, candidate.upper_left)
}

const fn dual_numerator(target: Rt0Patch, candidate: Rt0Patch, witness_amplitude: i32) -> i128 {
    let coarse = face_difference(target.coarse, candidate.coarse);
    let lower_left = face_difference(target.lower_left, candidate.lower_left);
    let lower_right = face_difference(target.lower_right, candidate.lower_right);
    let upper_right = face_difference(target.upper_right, candidate.upper_right);
    let upper_left = face_difference(target.upper_left, candidate.upper_left);
    let pairing = 4 * (coarse.west + 2 * coarse.east)
        + 3 * (lower_left.west + lower_left.east)
        + (2 * lower_right.west + lower_right.east)
        + (2 * upper_right.west + upper_right.east)
        + 3 * (upper_left.west + upper_left.east);

    // Both terms of the completed square use the mismatch denominator.
    let amplitude = witness_amplitude as i128;
    amplitude * pairing - 12 * amplitude * amplitude
}

/// Nodal words of one quadratic at local coordinates `0`, `1/2` and `1`.
#[derive(Clone, Copy)]
struct Quadratic {
    start: i128,
    middle: i128,
    end: i128,
}

/// The nodal words of one scalar rectangle, one quadratic in `y` per column of nodes.
#[derive(Clone, Copy)]
struct Block {
    west: Quadratic,
    center: Quadratic,
    east: Quadratic,
}

const fn row(nodes: [i32; 5], y: usize) -> Quadratic {
    Quadratic {
        start: nodes[y] as i128,
        middle: nodes[y + 1] as i128,
        end: nodes[y + 2] as i128,
    }
}

const fn block(witness: Rt0WeakWitness, x: usize, y: usize) -> Block {
    Block {
        west: row(witness.nodes[x], y),
        center: row(witness.nodes[x + 1], y),
        east: row(witness.nodes[x + 2], y),
    }
}

/// The same nodes as quadratics in `x`.
const fn transpose(b: Block) -> Block {
    Block {
        west: Quadratic {
            start: b.west.start,
            middle: b.center.start,
            end: b.east.start,
        },
        center: Quadratic {
            start: b.west.middle,
            middle: b.center.middle,
            end: b.east.middle,
        },
        east: Quadratic {
            start: b.west.end,
            middle: b.center.end,
            end: b.east.end,
        },
    }
}

const fn start_slope(q: Quadratic) -> i128 {
    4 * q.middle - 3 * q.start - q.end
}

const fn end_slope(q: Quadratic) -> i128 {
    q.start - 4 * q.middle + 3 * q.end
}

const fn weighted_mean(q: Quadratic) -> i128 {
    q.start + 4 * q.middle + q.end
}

/// Thirty times the unit-interval pairing of two quadratics.
const fn mass(p: Quadratic, q: Quadratic) -> i128 {
    p.start * (4 * q.start + 2 * q.middle - q.end)
        + p.middle * (2 * q.start + 16 * q.middle + 2 * q.end)
        + p.end * (2 * q.middle + 4 * q.end - q.start)
}

/// Ninety times the unit-square energy of one directional derivative.
const fn slope_energy(b: Block) -> i128 {
    let start = Quadratic {
        start: start_slope(b.west),
        middle: start_slope(b.center),
        end: start_slope(b.east),
    };
    let end = Quadratic {
        start: end_slope(b.west),
        middle: end_slope(b.center),
        end: end_slope(b.east),
    };
    mass(start, start) + mass(start, end) + mass(end, end)
}

const fn rectangle_energy(b: Block, x_weight: i128, y_weight: i128) -> i128 {
    x_weight * slope_energy(transpose(b)) + y_weight * slope_energy(b)
}

const fn cross(first: i128, last: i128, b: Block) -> i128 {
    let west = weighted_mean(b.west);
    let center = weighted_mean(b.center);
    let east = weighted_mean(b.east);
    first * (4 * center + east - 5 * west) + last * (5 * east - west - 4 * center)
}

const fn rectangle_load(b: Block, west: i128, east: i128, south: i128, north: i128) -> i128 {
    cross(west, east, b) + cross(south, north, transpose(b))
}

/// The score `5L − E` of the witness against the target minus the candidate.
const fn witness_score(target: Rt0Patch, candidate: Rt0Patch, witness: Rt0WeakWitness) -> i128 {
    let coarse = face_difference(target.coarse, candidate.coarse);
    let lower_left = face_difference(target.lower_left, candidate.lower_left);
    let lower_right = face_difference(target.lower_right, candidate.lower_right);
    let upper_right = face_difference(target.upper_right, candidate.upper_right);
    let upper_left = face_difference(target.upper_left, candidate.upper_left);
    let lower_coarse_nodes = block(witness, 0, 0);
    let upper_coarse_nodes = block(witness, 0, 2);
    let lower_left_nodes = block(witness, 2, 0);
    let upper_left_nodes = block(witness, 2, 2);
    let lower_right_nodes = block(witness, 4, 0);
    let upper_right_nodes = block(witness, 4, 2);

    // The coarse halves have width one and height one half. Fine cells are squares.
    let energy = rectangle_energy(lower_coarse_nodes, 1, 4)
        + rectangle_energy(upper_coarse_nodes, 1, 4)
        + rectangle_energy(lower_left_nodes, 2, 2)
        + rectangle_energy(upper_left_nodes, 2, 2)
        + rectangle_energy(lower_right_nodes, 2, 2)
        + rectangle_energy(upper_right_nodes, 2, 2);
    // The coarse normal at mid-height is the mean of its south and north normals.
    let middle = coarse.south + coarse.north;
    let load = rectangle_load(
        lower_coarse_nodes,
        coarse.west,
        coarse.east,
        2 * coarse.south,
        middle,
    ) + rectangle_load(
        upper_coarse_nodes,
        coarse.west,
        coarse.east,
        middle,
        2 * coarse.north,
    ) + rectangle_load(
        lower_left_nodes,
        lower_left.west,
        lower_left.east,
        lower_left.south,
        lower_left.north,
    ) + rectangle_load(
        upper_left_nodes,
        upper_left.west,
        upper_left.east,
        upper_left.south,
        upper_left.north,
    ) + rectangle_load(
        lower_right_nodes,
        lower_right.west,
        lower_right.east,
        lower_right.south,
        lower_right.north,
    ) + rectangle_load(
        upper_right_nodes,
        upper_right.west,
        upper_right.east,
        upper_right.south,
        upper_right.north,
    );
    5 * load - energy
}

/// Check physical admission and measure the actual candidate's squared mismatch.
/// Relative acceptance uses a lower bound on the optimum over the weak affine
/// space with precisely these source and exterior data.
pub const fn verify_rt0_repair(
    request: Rt0RepairRequest,
) -> Result<CertifiedRt0Repair, Rt0RepairRefusal> {
    if !admitted(request.data, request.candidate) {
        return Err(Rt0RepairRefusal::InadmissibleCandidate);
    }

    let mismatch = mismatch_numerator(request.target, request.candidate);
    let squared_mismatch_numerator = mismatch as u128;
    match request.budget {
        Rt0RepairBudget::Absolute {
            max_squared_numerator,
        } => {
            if squared_mismatch_numerator > max_squared_numerator {
                return Err(Rt0RepairRefusal::OverAbsoluteBudget);
            }
        }
        Rt0RepairBudget::Relative {
            factor,
            witness_amplitude,
        } => {
            let dual = dual_numerator(request.target, request.candidate, witness_amplitude);
            let lower = if dual < 0 { 0 } else { dual };
            let factor = factor as i128;
            let scale = RT0_FACTOR_SCALE as i128;
            // Mismatch is below 2^70 and the lower bound is below 2^69.
            if mismatch * (scale * scale) > (factor * factor) * lower {
                return Err(Rt0RepairRefusal::InsufficientRelativeEvidence);
            }
        }
        Rt0RepairBudget::Witnessed { factor, witness } => {
            let score = witness_score(request.target, request.candidate, witness);
            let lower = if score < 0 { 0 } else { score };
            let factor = factor as i128;
            let scale = RT0_FACTOR_SCALE as i128;
            // Nodal words of magnitude at most 2^31 give slopes at most 2^34, rectangle
            // energies at most 2^78 and loads at most 2^72, so the score is at most 2^82
            // in magnitude. With the mismatch at most 2^70 both sides stay within 2^114.
            if mismatch * (15 * scale * scale) > (factor * factor) * lower {
                return Err(Rt0RepairRefusal::InsufficientRelativeEvidence);
            }
        }
    }

    Ok(CertifiedRt0Repair {
        request,
        squared_mismatch_numerator,
    })
}
