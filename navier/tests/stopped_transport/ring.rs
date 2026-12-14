//! Exact four-cell reference model. Every draw ends with blank refill.

use num_rational::BigRational as Q;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Site {
    A,
    B,
    C,
    D,
}
use Site::{A, B, C, D};

pub const SITES: [Site; 4] = [A, B, C, D];

pub fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

pub fn requested() -> Q {
    q(5, 102)
}

pub fn error() -> Q {
    q(49, 1000)
}

pub enum Erasure {
    Pending,
    Stopped { removed: Q },
}

#[derive(Debug, PartialEq)]
pub enum Blocked {
    NotFinal,
    ImpossibleVolume,
}

#[derive(Clone, Debug)]
pub struct Ring {
    level: [Q; 4],
    extracted: Q,
}

impl Ring {
    /// Only the simulator sees the actual volume, including on erasure.
    pub fn after_erasure(hot: Site, loss: Erasure) -> Result<Self, Blocked> {
        let Erasure::Stopped { removed } = loss else {
            return Err(Blocked::NotFinal);
        };
        if !(q(0, 1)..=requested()).contains(&removed) {
            return Err(Blocked::ImpossibleVolume);
        }

        let mut level = [4, 3, 2, 1].map(|n| q(n, 1));
        level.rotate_right(hot as usize);
        let mut ring = Ring {
            level,
            extracted: q(0, 1),
        };
        ring.draw(A, &removed);
        // This is the only transport. All four fluxes use the same snapshot.
        let mut next = ring.level.clone();
        for i in 0..4 {
            let flux = &ring.level[i] * q(1, 6);
            next[i] -= &flux;
            next[(i + 3) % 4] += flux;
        }
        ring.level = next;
        ring.check_balance();
        Ok(ring)
    }

    pub fn level(&self, site: Site) -> &Q {
        &self.level[site as usize]
    }

    /// The reading center is the removed solute, not the volume fraction.
    pub fn draw(&mut self, site: Site, dose: &Q) -> Q {
        assert!((q(0, 1)..=q(1, 1)).contains(dose));
        let solute = self.level(site) * dose;
        self.level[site as usize] -= &solute;
        self.extracted += &solute;
        self.check_balance();
        solute
    }

    fn check_balance(&self) {
        assert_eq!(self.level.iter().sum::<Q>() + &self.extracted, q(10, 1));
    }

    pub fn finish(self) -> [Q; 4] {
        let total = self.level.iter().sum::<Q>();
        let mean = &total * q(1, 4);
        let mixed = self.level.map(|value| (value + &mean) * q(1, 2));
        assert_eq!(mixed.iter().sum::<Q>(), total);
        mixed
    }
}
