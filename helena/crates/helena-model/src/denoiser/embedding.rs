use helena::diffusion::NoiseLevel;

/// Sinusoidal embedding of a noise level into `dim` features.
///
/// Frequencies are linear and bounded, so every feature is finite in `[-1, 1]`.
pub fn noise_embedding(level: NoiseLevel, dim: usize) -> Vec<f32> {
    use std::f32::consts::PI;

    let gamma = level.signal_variance();
    (0..dim)
        .map(|i| {
            let band = (i / 2) as f32;
            let phase = gamma * PI * (band + 1.0);
            if i % 2 == 0 { phase.sin() } else { phase.cos() }
        })
        .collect()
}
