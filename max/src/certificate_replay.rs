//! Allocation-free checks over one common positive denominator.

const MAX_WIDTH: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReplayError {
    Width,
    Shape,
    InvalidWitness,
    OutsideTolerance,
}

#[derive(Clone, Copy)]
struct Profile {
    width: usize,
    square: usize,
    scale: i128,
}

fn admit(width: usize, denominator: u32) -> Result<Profile, ReplayError> {
    if width == 0 || width > MAX_WIDTH {
        return Err(ReplayError::Width);
    }
    if denominator == 0 {
        return Err(ReplayError::InvalidWitness);
    }
    Ok(Profile {
        width,
        square: width * width,
        scale: denominator as i128,
    })
}

#[derive(Clone, Copy)]
struct Span<'a> {
    words: &'a [i32],
    start: usize,
    stride: usize,
}

fn row(words: &[i32], width: usize, i: usize) -> Span<'_> {
    Span {
        words,
        start: i * width,
        stride: 1,
    }
}

fn column(words: &[i32], width: usize, j: usize) -> Span<'_> {
    Span {
        words,
        start: j,
        stride: width,
    }
}

// Each prefix has magnitude at most 2^68, or 2^100 with weights.
fn dot(left: Span<'_>, right: Span<'_>, weights: Option<&[u32]>, width: usize) -> i128 {
    let mut total = 0;
    let mut i = 0;
    while i < width {
        let mut term = left.words[left.start + i * left.stride] as i128
            * right.words[right.start + i * right.stride] as i128;
        if let Some(weights) = weights {
            term *= weights[i] as i128;
        }
        total += term;
        i += 1;
    }
    total
}

#[derive(Clone, Copy)]
pub(crate) struct Gram<'a> {
    pub(crate) factor: &'a [i32],
    pub(crate) weights: &'a [u32],
}

#[derive(Clone, Copy)]
pub(crate) struct Norm<'a> {
    pub(crate) map: &'a [i32],
    pub(crate) mass_image: &'a [i32],
    pub(crate) slack: Gram<'a>,
    pub(crate) limit: u32,
}

pub(crate) struct InverseDefect<'a> {
    pub(crate) preconditioner: &'a [i32],
    pub(crate) mass_floor: u32,
    pub(crate) mass_slack: Gram<'a>,
    pub(crate) defect: Norm<'a>,
    pub(crate) inverse: Norm<'a>,
    pub(crate) margin: u32,
}

fn gram_shape(profile: Profile, gram: Gram<'_>) -> bool {
    gram.factor.len() == profile.square && gram.weights.len() == profile.width
}

fn norm_shape(profile: Profile, norm: Norm<'_>) -> bool {
    norm.map.len() == profile.square
        && norm.mass_image.len() == profile.square
        && gram_shape(profile, norm.slack)
}

fn diagonal_entry(i: usize, j: usize, value: i128) -> i128 {
    if i == j { value } else { 0 }
}

fn product_row_matches(
    profile: Profile,
    left: &[i32],
    right: &[i32],
    claimed: &[i32],
    defect: bool,
    i: usize,
) -> bool {
    let n = profile.width;
    let s = profile.scale;
    let left = row(left, n, i);
    let mut j = 0;
    while j < n {
        let product = dot(left, column(right, n, j), None, n);
        let entry = claimed[i * n + j] as i128 * s;
        if defect {
            let identity = diagonal_entry(i, j, s * s);
            if product + entry != identity {
                return false;
            }
        } else if product != entry {
            return false;
        }
        j += 1;
    }
    true
}

fn product_matches(
    profile: Profile,
    left: &[i32],
    right: &[i32],
    claimed: &[i32],
    defect: bool,
) -> bool {
    let mut i = 0;
    while i < profile.width {
        if !product_row_matches(profile, left, right, claimed, defect, i) {
            return false;
        }
        i += 1;
    }
    true
}

fn gram_entry(gram: Gram<'_>, width: usize, i: usize, j: usize) -> i128 {
    dot(
        column(gram.factor, width, i),
        column(gram.factor, width, j),
        Some(gram.weights),
        width,
    )
}

fn mass_row_matches(profile: Profile, mass: &[i32], floor: u32, slack: Gram<'_>, i: usize) -> bool {
    let n = profile.width;
    let s = profile.scale;
    let mut j = 0;
    while j < n {
        let m = mass[i * n + j] as i128;
        let diagonal = diagonal_entry(i, j, floor as i128);
        if gram_entry(slack, n, i, j) != (m - diagonal) * s * s {
            return false;
        }
        j += 1;
    }
    true
}

fn mass_matches(profile: Profile, mass: &[i32], floor: u32, slack: Gram<'_>) -> bool {
    let mut i = 0;
    while i < profile.width {
        if !mass_row_matches(profile, mass, floor, slack, i) {
            return false;
        }
        i += 1;
    }
    true
}

fn norm_row_matches(profile: Profile, mass: &[i32], norm: Norm<'_>, i: usize) -> bool {
    let n = profile.width;
    let s = profile.scale;
    let limit = norm.limit as i128;
    let mut j = 0;
    while j < n {
        let m = mass[i * n + j] as i128;
        let pairing = dot(
            column(norm.map, n, i),
            column(norm.mass_image, n, j),
            None,
            n,
        );
        if gram_entry(norm.slack, n, i, j) != limit * limit * m - s * pairing {
            return false;
        }
        j += 1;
    }
    true
}

fn norm_matches(profile: Profile, mass: &[i32], norm: Norm<'_>) -> bool {
    let mut i = 0;
    while i < profile.width {
        if !norm_row_matches(profile, mass, norm, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// The operator and mass are row-major. The checked maps are `I - R A` and `R M`.
#[allow(clippy::question_mark)] // Keep the branches explicit for extraction.
pub(crate) fn check_inverse_defect(
    width: usize,
    denominator: u32,
    operator: &[i32],
    mass: &[i32],
    witness: &InverseDefect<'_>,
) -> Result<(), ReplayError> {
    let profile = match admit(width, denominator) {
        Ok(profile) => profile,
        Err(error) => return Err(error),
    };
    if operator.len() != profile.square
        || mass.len() != profile.square
        || witness.preconditioner.len() != profile.square
        || !gram_shape(profile, witness.mass_slack)
        || !norm_shape(profile, witness.defect)
        || !norm_shape(profile, witness.inverse)
    {
        return Err(ReplayError::Shape);
    }
    if witness.mass_floor == 0
        || witness.defect.limit >= denominator
        || witness.inverse.limit == 0
        || witness.margin == 0
    {
        return Err(ReplayError::InvalidWitness);
    }
    let s = profile.scale;
    if witness.margin as i128 * witness.inverse.limit as i128
        > (s - witness.defect.limit as i128) * s
    {
        return Err(ReplayError::InvalidWitness);
    }
    if !mass_matches(profile, mass, witness.mass_floor, witness.mass_slack)
        || !product_matches(
            profile,
            witness.preconditioner,
            operator,
            witness.defect.map,
            true,
        )
        || !product_matches(
            profile,
            witness.preconditioner,
            mass,
            witness.inverse.map,
            false,
        )
        || !product_matches(
            profile,
            mass,
            witness.defect.map,
            witness.defect.mass_image,
            false,
        )
        || !product_matches(
            profile,
            mass,
            witness.inverse.map,
            witness.inverse.mass_image,
            false,
        )
        || !norm_matches(profile, mass, witness.defect)
        || !norm_matches(profile, mass, witness.inverse)
    {
        return Err(ReplayError::InvalidWitness);
    }
    Ok(())
}

pub(crate) struct FeedbackWitness<'a> {
    pub(crate) particular: &'a [i32],
    pub(crate) factor: &'a [i32],
    pub(crate) reported: i32,
    pub(crate) tolerance: u32,
}

fn feedback_matches(
    profile: Profile,
    feedback: &[i32],
    target: &[i32],
    load: &[i32],
    particular: &[i32],
    factor: &[i32],
) -> bool {
    let width = profile.width;
    let mut i = 0;
    while i < width {
        if dot(
            row(feedback, width, i),
            row(particular, width, 0),
            None,
            width,
        ) != profile.scale * load[i] as i128
        {
            return false;
        }
        if dot(
            row(factor, width, 0),
            column(feedback, width, i),
            None,
            width,
        ) != profile.scale * target[i] as i128
        {
            return false;
        }
        i += 1;
    }
    true
}

/// Check `D z = b` and `W D = T` before comparing the reported scalar with `direct + W b`.
#[allow(clippy::question_mark)] // Keep the branches explicit for extraction.
pub(crate) fn check_feedback_target(
    width: usize,
    denominator: u32,
    feedback: &[i32],
    target: &[i32],
    load: &[i32],
    direct: i32,
    witness: &FeedbackWitness<'_>,
) -> Result<(), ReplayError> {
    let profile = match admit(width, denominator) {
        Ok(profile) => profile,
        Err(error) => return Err(error),
    };
    if feedback.len() != profile.square
        || target.len() != width
        || load.len() != width
        || witness.particular.len() != width
        || witness.factor.len() != width
    {
        return Err(ReplayError::Shape);
    }
    if !feedback_matches(
        profile,
        feedback,
        target,
        load,
        witness.particular,
        witness.factor,
    ) {
        return Err(ReplayError::InvalidWitness);
    }
    let s = profile.scale;
    let exact = dot(
        row(witness.factor, width, 0),
        row(load, width, 0),
        None,
        width,
    );
    let error = s * (witness.reported as i128 - direct as i128) - exact;
    let limit = s * witness.tolerance as i128;
    if error < -limit || error > limit {
        return Err(ReplayError::OutsideTolerance);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const DENSE_SCALE: u32 = 4512;
    const FEEDBACK_SCALE: u32 = 96;
    const A: [i32; 4] = [4512, 1692, 0, 4512];
    const M: [i32; 4] = [9024, 4512, 4512, 9024];
    const DEFECT_MASS_IMAGE: [i32; 4] = [0, -2256, 0, 564];

    fn inverse_defect() -> InverseDefect<'static> {
        InverseDefect {
            preconditioner: &[4512, 0, 0, 3384],
            mass_floor: 4512,
            mass_slack: Gram {
                factor: &[4512, 4512, 0, 4512],
                weights: &[4512, 0],
            },
            defect: Norm {
                map: &[0, -1692, 0, 1128],
                mass_image: &DEFECT_MASS_IMAGE,
                slack: Gram {
                    factor: &[4512, 2256, 0, 4512],
                    weights: &[2256, 705],
                },
                limit: 2256,
            },
            inverse: Norm {
                map: &[9024, 4512, 3384, 6768],
                mass_image: &[21432, 15792, 15792, 18048],
                slack: Gram {
                    factor: &[4512, -768, 0, 4512],
                    weights: &[26508, 37584],
                },
                limit: 13536,
            },
            margin: 752,
        }
    }

    #[test]
    fn inverse_defect_replays_a_nonsymmetric_operator_at_margin_equality() {
        let mut witness = inverse_defect();
        let check =
            |witness: &InverseDefect<'_>| check_inverse_defect(2, DENSE_SCALE, &A, &M, witness);
        assert_eq!(check(&witness), Ok(()));

        witness.margin += 1;
        assert_eq!(check(&witness), Err(ReplayError::InvalidWitness));
        witness.margin -= 1;
        witness.defect.mass_image = &[0, -2256, 0, 0];
        assert_eq!(check(&witness), Err(ReplayError::InvalidWitness));
        witness.defect.mass_image = &DEFECT_MASS_IMAGE;
        witness.inverse.slack.weights = &[26508, 37585];
        assert_eq!(check(&witness), Err(ReplayError::InvalidWitness));
    }

    #[test]
    fn inverse_defect_checks_shape_and_positive_mass_floor() {
        let mut witness = inverse_defect();
        witness.mass_floor = 0;
        assert_eq!(
            check_inverse_defect(2, DENSE_SCALE, &A, &M, &witness),
            Err(ReplayError::InvalidWitness)
        );
        witness.mass_slack.weights = &[4512];
        assert_eq!(
            check_inverse_defect(2, DENSE_SCALE, &A, &M, &witness),
            Err(ReplayError::Shape)
        );
        assert_eq!(
            check_inverse_defect(65, DENSE_SCALE, &A, &M, &witness),
            Err(ReplayError::Width)
        );
        assert_eq!(
            check_inverse_defect(2, 0, &A, &M, &witness),
            Err(ReplayError::InvalidWitness)
        );
    }

    #[test]
    fn singular_feedback_requires_a_particular_solution_and_an_original_factor() {
        let d = [96, -96, 0, 0];
        let target = [144, -144];
        let load = [64, 0];
        let mut witness = FeedbackWitness {
            particular: &[112, 48],
            factor: &[144, -192],
            reported: 84,
            tolerance: 12,
        };
        assert_eq!(
            check_feedback_target(2, FEEDBACK_SCALE, &d, &target, &load, -24, &witness),
            Ok(())
        );
        witness.tolerance = 11;
        assert_eq!(
            check_feedback_target(2, FEEDBACK_SCALE, &d, &target, &load, -24, &witness),
            Err(ReplayError::OutsideTolerance),
        );
        assert_eq!(
            check_feedback_target(2, FEEDBACK_SCALE, &d, &target, &[64, 1], -24, &witness),
            Err(ReplayError::InvalidWitness),
        );
        assert_eq!(
            check_feedback_target(2, FEEDBACK_SCALE, &d, &[144, 144], &load, -24, &witness),
            Err(ReplayError::InvalidWitness),
        );
        witness.reported = 60;
        assert_eq!(
            check_feedback_target(2, FEEDBACK_SCALE, &d, &target, &load, -24, &witness),
            Err(ReplayError::OutsideTolerance),
        );
    }

    #[test]
    fn feedback_widens_extreme_words_before_subtracting() {
        let d = [0; MAX_WIDTH * MAX_WIDTH];
        let zero = [0; MAX_WIDTH];
        let hidden = [i32::MIN; MAX_WIDTH];
        let mut witness = FeedbackWitness {
            particular: &hidden,
            factor: &hidden,
            reported: i32::MAX,
            tolerance: u32::MAX,
        };
        assert_eq!(
            check_feedback_target(MAX_WIDTH, u32::MAX, &d, &zero, &zero, i32::MIN, &witness),
            Ok(()),
        );
        witness.tolerance -= 1;
        assert_eq!(
            check_feedback_target(MAX_WIDTH, u32::MAX, &d, &zero, &zero, i32::MIN, &witness),
            Err(ReplayError::OutsideTolerance),
        );
    }
}
