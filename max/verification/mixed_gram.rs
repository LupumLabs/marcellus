//! Fixed-width exact checks of scaled integer Gram entries.
#![forbid(unsafe_code)]

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Equal,
    Unequal,
    Shape,
    Unsupported,
}

/// Checks one entry of the Gram of a shared, sample-major factor matrix.
///
/// Both columns come from `factors`, and each sample uses its single weight.
/// Certificates for a whole matrix must use the same factors and weights for
/// every entry. A zero-weight sample contributes zero.
pub fn check_entry<const C: usize>(
    weights: &[u16],
    factors: &[[i16; C]],
    i: usize,
    j: usize,
    target: i64,
) -> Verdict {
    let length = weights.len();
    if factors.len() != length || i >= C || j >= C {
        return Verdict::Shape;
    }
    if length > 64 || C > 32 {
        return Verdict::Unsupported;
    }
    let mut total = 0_i64;
    let mut k = 0;
    while k < length {
        let sample = &factors[k];
        let a = i64::from(sample[i]);
        let b = i64::from(sample[j]);
        let weight = weights[k] as i64;
        // Each product is bounded by 2^46 and each subtotal by 2^52.
        total += weight * a * b;
        k += 1;
    }
    if total == target {
        Verdict::Equal
    } else {
        Verdict::Unequal
    }
}

#[cfg(test)]
mod tests {
    use super::{Verdict, check_entry};

    #[test]
    fn signed_terms_cancel_and_zero_weights_contribute_nothing() {
        let factors = [[-3, 2], [2, 2], [i16::MIN, i16::MAX]];
        assert_eq!(check_entry(&[2], &factors[..1], 0, 1, -12), Verdict::Equal);
        assert_eq!(check_entry(&[2], &factors[..1], 0, 1, 12), Verdict::Unequal);
        assert_eq!(check_entry(&[2, 3, 0], &factors, 0, 1, 0), Verdict::Equal);
        assert_eq!(check_entry(&[2, 3, 0], &factors, 1, 0, 1), Verdict::Unequal);
    }

    #[test]
    fn empty_and_minimal_shapes() {
        assert_eq!(check_entry::<1>(&[], &[], 0, 0, 0), Verdict::Equal);
        assert_eq!(check_entry::<1>(&[], &[], 0, 0, 1), Verdict::Unequal);
        assert_eq!(check_entry(&[7], &[[-9]], 0, 0, 567), Verdict::Equal);
        assert_eq!(check_entry::<0>(&[], &[], 0, 0, 0), Verdict::Shape);
        assert_eq!(check_entry::<1>(&[7], &[], 0, 0, 0), Verdict::Shape);
        assert_eq!(check_entry(&[7], &[[-9]], 0, 1, 0), Verdict::Shape);
    }

    #[test]
    fn supported_caps_and_extreme_words() {
        let max_term = i64::from(u16::MAX) * i64::from(i16::MIN) * i64::from(i16::MIN);
        assert_eq!(
            check_entry(
                &[u16::MAX; 64],
                &[[i16::MIN; 32]; 64],
                31,
                31,
                64 * max_term
            ),
            Verdict::Equal,
        );
        assert_eq!(
            check_entry(&[0; 65], &[[0]; 65], 0, 0, 0),
            Verdict::Unsupported
        );
        assert_eq!(check_entry(&[0], &[[0; 33]], 0, 0, 0), Verdict::Unsupported);
    }

    #[test]
    fn mixed_factor_witnesses_cannot_certify_an_indefinite_matrix() {
        let weights = [1, 1];
        let factors = [[1, 0], [0, 1]];
        let switched = [[1, 2], [0, 0]];
        assert_eq!(check_entry(&weights, &factors, 0, 0, 1), Verdict::Equal);
        assert_eq!(check_entry(&weights, &factors, 1, 1, 1), Verdict::Equal);
        assert_eq!(check_entry(&weights, &factors, 0, 1, 2), Verdict::Unequal);
        assert_eq!(check_entry(&weights, &switched, 0, 1, 2), Verdict::Equal);
        assert_eq!(check_entry(&weights, &switched, 1, 1, 1), Verdict::Unequal);
    }
}
