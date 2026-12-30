use std::num::NonZeroUsize;

use helena::{Error, Result, Seed, SeedPolicy, Temperature};

use super::seeded_or_deterministic;

#[derive(Clone, Debug)]
pub(in crate::commands) struct SeedGrid {
    seeds: Vec<Seed>,
}

impl SeedGrid {
    pub(in crate::commands) fn new(base_seed: u64, count: NonZeroUsize) -> Result<Self> {
        let count = count.get();
        if base_seed.checked_add(count as u64 - 1).is_none() {
            return Err(Error::validation(format!(
                "seed grid base_seed {base_seed} + seed_count {count} overflows u64"
            )));
        }
        let seeds = (0..count as u64)
            .map(|offset| Seed(base_seed + offset))
            .collect();
        Ok(Self { seeds })
    }

    pub(in crate::commands) fn as_slice(&self) -> &[Seed] {
        &self.seeds
    }

    pub(in crate::commands) fn first(&self) -> Seed {
        self.seeds[0]
    }

    pub(in crate::commands) fn base_policy(&self, temperature: Option<Temperature>) -> SeedPolicy {
        seeded_or_deterministic(self.first(), temperature)
    }

    pub(in crate::commands) fn values(&self) -> impl Iterator<Item = u64> + '_ {
        self.seeds.iter().map(|seed| seed.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_contiguous_seed_range() {
        let grid = SeedGrid::new(7, NonZeroUsize::new(3).unwrap()).unwrap();

        assert_eq!(grid.as_slice(), &[Seed(7), Seed(8), Seed(9)]);
        assert_eq!(grid.first(), Seed(7));
        assert_eq!(grid.values().collect::<Vec<_>>(), vec![7, 8, 9]);
    }

    #[test]
    fn base_policy_uses_first_seed_when_sampling_is_enabled() {
        let grid = SeedGrid::new(7, NonZeroUsize::new(3).unwrap()).unwrap();
        let temperature = Temperature::new(0.7).unwrap();

        assert_eq!(
            grid.base_policy(Some(temperature)),
            SeedPolicy::Seeded {
                seed: Seed(7),
                temperature
            }
        );
        assert_eq!(grid.base_policy(None), SeedPolicy::Deterministic);
    }

    #[test]
    fn rejects_wrapping_range() {
        let err = SeedGrid::new(u64::MAX, NonZeroUsize::new(2).unwrap()).unwrap_err();

        assert!(matches!(err, Error::Validation(_)));
        assert!(err.to_string().contains("overflows u64"));
    }
}
