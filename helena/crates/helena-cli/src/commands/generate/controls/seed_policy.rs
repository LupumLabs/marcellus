use helena::{Error, Result, Seed, SeedPolicy, Temperature};

/// Map CLI randomness controls onto the typed runtime seed policy.
pub(in crate::commands) fn resolve_seed_policy(
    seed: Option<u64>,
    temperature_flag: Option<f32>,
    default_temperature: Option<Temperature>,
) -> Result<SeedPolicy> {
    let temperature = match temperature_flag {
        Some(0.0) => None,
        Some(value) => {
            if !value.is_finite() || value < 0.0 || !(value + value).is_finite() {
                return Err(Error::validation(format!(
                    "temperature must be finite, non-negative, and yield a finite sampling range, \
                     got {value}"
                )));
            }
            Some(Temperature::new(value)?)
        }
        None => default_temperature,
    };

    Ok(match (temperature, seed) {
        (None, _) => SeedPolicy::Deterministic,
        (Some(temperature), Some(seed)) => SeedPolicy::Seeded {
            seed: Seed(seed),
            temperature,
        },
        (Some(temperature), None) => SeedPolicy::Entropy { temperature },
    })
}
