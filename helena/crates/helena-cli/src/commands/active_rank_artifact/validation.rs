use helena::{Error, Result};

pub(super) fn validate_rank_vector(values: &[f64], expected: usize, label: &str) -> Result<()> {
    if values.len() != expected {
        return Err(Error::validation(format!(
            "active-rank {label} has {} value(s), expected component count {expected}",
            values.len()
        )));
    }
    for (index, value) in values.iter().enumerate() {
        if !value.is_finite() {
            return Err(Error::validation(format!(
                "active-rank {label} value {index} must be finite"
            )));
        }
    }
    Ok(())
}

pub(super) fn validate_kl_rank_order(order: &[usize], latent_dim: usize) -> Result<()> {
    if order.len() != latent_dim {
        return Err(Error::validation(format!(
            "active-rank kl_rank_order has {} value(s), expected latent_dim {latent_dim}",
            order.len()
        )));
    }
    let mut seen = vec![false; latent_dim];
    for &dim in order {
        if dim >= latent_dim {
            return Err(Error::validation(format!(
                "active-rank kl_rank_order index {dim} is out of range for latent_dim {latent_dim}"
            )));
        }
        if seen[dim] {
            return Err(Error::validation(format!(
                "active-rank kl_rank_order repeats latent dimension {dim}"
            )));
        }
        seen[dim] = true;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use helena::Error;

    use super::{validate_kl_rank_order, validate_rank_vector};

    #[test]
    fn rank_vector_requires_component_count() {
        let err = validate_rank_vector(&[1.0, 2.0], 3, "explained_variance").unwrap_err();

        assert!(matches!(err, Error::Validation(_)));
        assert!(err.to_string().contains("expected component count 3"));
    }

    #[test]
    fn rank_vector_rejects_non_finite_values() {
        let err = validate_rank_vector(&[1.0, f64::NAN], 2, "explained_variance").unwrap_err();

        assert!(matches!(err, Error::Validation(_)));
        assert!(err.to_string().contains("value 1"));
    }

    #[test]
    fn kl_rank_order_must_cover_each_latent_dimension_once() {
        validate_kl_rank_order(&[2, 0, 1], 3).unwrap();

        let duplicate = validate_kl_rank_order(&[0, 1, 1], 3).unwrap_err();
        assert!(duplicate.to_string().contains("repeats latent dimension 1"));

        let out_of_range = validate_kl_rank_order(&[0, 1, 3], 3).unwrap_err();
        assert!(out_of_range.to_string().contains("out of range"));
    }

    #[test]
    fn kl_rank_order_requires_latent_dim_length() {
        let err = validate_kl_rank_order(&[0, 1], 3).unwrap_err();

        assert!(matches!(err, Error::Validation(_)));
        assert!(err.to_string().contains("expected latent_dim 3"));
    }
}
