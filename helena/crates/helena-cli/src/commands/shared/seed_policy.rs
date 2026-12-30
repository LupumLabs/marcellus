use helena::{Seed, SeedPolicy, Temperature};

pub(in crate::commands) fn seeded_or_deterministic(
    seed: Seed,
    temperature: Option<Temperature>,
) -> SeedPolicy {
    match temperature {
        Some(temperature) => SeedPolicy::Seeded { seed, temperature },
        None => SeedPolicy::Deterministic,
    }
}

#[cfg(test)]
mod tests {
    use helena::{Seed, SeedPolicy, Temperature};

    use super::seeded_or_deterministic;

    #[test]
    fn policy_is_deterministic_without_sampling_temperature() {
        assert_eq!(
            seeded_or_deterministic(Seed(7), None),
            SeedPolicy::Deterministic
        );
    }

    #[test]
    fn policy_preserves_the_explicit_seed_when_sampling_is_enabled() {
        let temperature = Temperature::new(0.7).unwrap();

        assert_eq!(
            seeded_or_deterministic(Seed(7), Some(temperature)),
            SeedPolicy::Seeded {
                seed: Seed(7),
                temperature
            }
        );
    }
}
