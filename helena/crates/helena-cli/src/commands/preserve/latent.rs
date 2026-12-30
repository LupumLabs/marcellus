use helena::{Error, FrameSeq, Result};

pub(super) fn latent_mean(seq: &FrameSeq) -> f32 {
    let data = seq.values();
    (data.iter().map(|&v| f64::from(v)).sum::<f64>() / data.len() as f64) as f32
}

pub(super) fn latent_profile(seq: &FrameSeq, expected_dim: usize) -> Result<Vec<f32>> {
    let frames = seq.frames();
    let dim = seq.dim();
    if dim != expected_dim {
        return Err(Error::validation(format!(
            "generated latent dim {dim} disagrees with codec latent_dim {expected_dim}"
        )));
    }
    if frames == 0 {
        return Err(Error::validation("generated latent has no frames to pool"));
    }
    let data = seq.values();
    let profile = (0..dim)
        .map(|d| {
            let sum: f64 = (0..frames).map(|f| f64::from(data[f * dim + d])).sum();
            (sum / frames as f64) as f32
        })
        .collect();
    Ok(profile)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seq(frames: usize, dim: usize, values: Vec<f32>) -> FrameSeq {
        FrameSeq::new(frames, dim, values).unwrap()
    }

    #[test]
    fn latent_mean_averages_the_whole_canvas() {
        let seq = seq(2, 2, vec![1.0, 3.0, 5.0, 7.0]);

        assert_eq!(latent_mean(&seq), 4.0);
    }

    #[test]
    fn latent_profile_mean_pools_each_dimension() {
        let seq = seq(3, 2, vec![1.0, 10.0, 3.0, 20.0, 5.0, 30.0]);

        assert_eq!(latent_profile(&seq, 2).unwrap(), vec![3.0, 20.0]);
    }

    #[test]
    fn latent_profile_rejects_mismatched_dim() {
        let seq = seq(1, 2, vec![1.0, 2.0]);

        let err = latent_profile(&seq, 3).unwrap_err();

        assert!(err.to_string().contains("latent_dim 3"));
    }

    #[test]
    fn latent_profile_rejects_empty_sequences() {
        let seq = seq(0, 2, Vec::new());

        let err = latent_profile(&seq, 2).unwrap_err();

        assert!(err.to_string().contains("no frames"));
    }
}
