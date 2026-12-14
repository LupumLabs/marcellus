use std::f64::consts::PI;

use navier::{
    hybrid::{
        DelayBudget, MassTolerance,
        suspension::{
            Arrival, Fluid, Grain, GrainId, Kinetics, Model, Regime, Sherwood, Solid, Stepping,
            SubstepBudget, Suspension,
        },
    },
    periodic::PeriodicTransport,
};

const CELLS: u8 = 4;
const RADIUS_SCALE: f64 = 0.01;

// Per-cell inventory. One identical stationary grain at each center makes
// the uniform bath an invariant subspace, without assuming fast diffusion.
#[derive(Clone, Copy, Debug)]
struct Bath {
    stock: f64,
    initial_concentration: f64,
    saturation: f64,
    volume: f64,
}

impl Bath {
    fn excess(self) -> f64 {
        self.stock - self.volume * (self.saturation - self.initial_concentration)
    }

    fn concentration(self, stock: f64) -> f64 {
        self.initial_concentration + (self.stock - stock) / self.volume
    }

    // Integral of 3u/(u^3-excess), with u = stock^(1/3).
    // The reference uses neither production rates nor a time integrator.
    fn primitive(self, stock: f64) -> f64 {
        let excess = self.excess();
        let root = stock.cbrt();
        if excess == 0.0 {
            return -3.0 / root;
        }
        let scale = excess.abs().cbrt();
        let x = root / scale;
        let sqrt_three = 3.0_f64.sqrt();
        if excess > 0.0 {
            ((x - 1.0).ln() - 0.5 * (x * x + x + 1.0).ln()
                + sqrt_three * ((2.0 * x + 1.0) / sqrt_three).atan())
                / scale
        } else {
            (-x.ln_1p()
                + 0.5 * (x * x - x + 1.0).ln()
                + sqrt_three * ((2.0 * x - 1.0) / sqrt_three).atan())
                / scale
        }
    }

    // s' = -s^(1/3) (s-excess)/volume on the undersaturated branch.
    fn time_to(self, stock: f64) -> f64 {
        assert!(stock >= 0.0 && stock <= self.stock && stock > self.excess());
        let elapsed = self.volume * (self.primitive(self.stock) - self.primitive(stock));
        assert!(elapsed.is_finite() && elapsed >= 0.0);
        elapsed
    }

    fn stock_at(self, time: f64, floor: f64) -> f64 {
        assert!(time.is_finite() && time >= 0.0 && floor > 0.0 && floor < self.stock);
        if self.initial_concentration >= self.saturation {
            return self.stock;
        }
        if floor > self.excess() {
            assert!(
                time < self.time_to(floor),
                "reference crossed its stock floor"
            );
        }
        let mut lo = floor.max(self.excess());
        let mut hi = self.stock;
        for _ in 0..64 {
            let mid = lo + (hi - lo) / 2.0;
            if mid == lo || mid == hi {
                break;
            }
            if self.time_to(mid) > time {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let stock = lo + (hi - lo) / 2.0;
        assert!(stock > floor && stock > self.excess());
        stock
    }

    fn owner(self, step: f64, residual: f64) -> Suspension {
        let model = Model::new(
            PeriodicTransport::new(usize::from(CELLS), f64::from(CELLS), 0.25, 0.0).unwrap(),
            self.volume,
            Solid::new(4.0 * PI * RADIUS_SCALE.powi(3) / 3.0, 1.0).unwrap(),
            Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(),
            residual,
            Stepping {
                max_substep: step,
                max_cell_fraction: 0.5,
                event_time_tolerance: 1e-12,
                max_event_iterations: 64,
            },
        )
        .unwrap();
        // a = RADIUS_SCALE s^(1/3), 4 pi D_m RADIUS_SCALE = 1.
        let kinetics = Kinetics::MassTransfer {
            diffusivity: 1.0 / (4.0 * PI * RADIUS_SCALE),
            saturation: self.saturation,
            surface_rate: None,
            sherwood: Sherwood::Stagnant,
        };
        Suspension::new(
            model,
            Regime {
                max_particle_reynolds: 0.0,
                max_radius_ratio: 0.1,
                // Deterministic stationary comparison, not a Brownian validity claim.
                min_brownian_peclet: 0.0,
            },
            vec![self.initial_concentration * self.volume; usize::from(CELLS)],
            (0..CELLS)
                .map(|i| {
                    (
                        Grain {
                            id: GrainId::new(i).unwrap(),
                            position: f64::from(i),
                            stock: self.stock,
                        },
                        kinetics,
                    )
                })
                .collect(),
            u64::from(CELLS),
            DelayBudget {
                attempts: 1,
                accepted: 1,
            },
            MassTolerance {
                absolute: 1e-12,
                relative: 1e-12,
            },
        )
        .unwrap()
    }
}

fn endpoint(bath: Bath, horizon: f64, steps: u32, residual: f64) -> (f64, f64, Arrival) {
    let mut owner = bath.owner(horizon / f64::from(steps), residual);
    let (_, receipt) = owner
        .prepare_until(horizon, &mut SubstepBudget::new(100_000))
        .unwrap()
        .commit();
    let state = owner.state();
    let stock = state.grains()[0].stock;
    let expected_amount = bath.volume * bath.concentration(stock);
    assert!(receipt.minimum_dissolved >= 0.0);
    assert!(receipt.mass_error.abs() < 2e-12);
    assert!((receipt.deposited - f64::from(CELLS) * (bath.stock - stock)).abs() < 2e-12);
    for (j, grain) in state.grains().iter().enumerate() {
        assert_eq!(grain.position, j as f64);
        assert!((grain.stock - stock).abs() < 1e-12);
        assert!((state.dissolved()[j] - expected_amount).abs() < 1e-12);
    }
    let initial_total = f64::from(CELLS) * (bath.stock + bath.volume * bath.initial_concentration);
    assert!((state.total_salt() - initial_total).abs() < 2e-12);
    (state.time(), stock, receipt.arrival)
}

const BASE: Bath = Bath {
    stock: 0.75,
    initial_concentration: 0.25,
    saturation: 1.0,
    volume: 1.0,
};

#[test]
fn independent_clock_matches_quadrature_and_balanced_capacity_solution() {
    for bath in [
        Bath { stock: 0.5, ..BASE },
        BASE,
        Bath { stock: 1.5, ..BASE },
        Bath {
            stock: 3.0,
            volume: 2.0,
            ..BASE
        },
    ] {
        let target = (bath.stock + bath.excess().max(0.0)) / 2.0;
        let integrand = |s: f64| bath.volume / (s.cbrt() * (s - bath.excess()));
        let clock = bath.time_to(target);
        // Positive, decreasing, convex integrand: midpoint and trapezoid
        // sums bracket its exact integral. Floating evaluation is not certified.
        let panels = 4096;
        let width = (bath.stock - target) / f64::from(panels);
        let mut midpoint = 0.0;
        let mut trapezoid = 0.0;
        for i in 0..panels {
            let lo = target + f64::from(i) * width;
            let hi = target + f64::from(i + 1) * width;
            midpoint += width * integrand((lo + hi) / 2.0);
            trapezoid += width * (integrand(lo) + integrand(hi)) / 2.0;
        }
        assert!(midpoint < clock && clock < trapezoid, "{bath:?}");
        assert!(trapezoid - midpoint < 1e-7 * clock);
        assert!((bath.stock_at(clock, 1e-4) - target).abs() < 1e-14);
    }
    for time in [0.0, 0.5, 2.0, 8.0] {
        let expected =
            (BASE.stock.cbrt() / (1.0 + BASE.stock.cbrt() * time / (3.0 * BASE.volume))).powi(3);
        assert!((BASE.stock_at(time, 1e-4) - expected).abs() < 1e-14);
    }
}

#[test]
fn coupled_bath_converges_across_capacity_regimes() {
    for bath in [
        Bath { stock: 0.5, ..BASE },
        BASE,
        Bath { stock: 1.5, ..BASE },
        Bath {
            stock: 3.0,
            volume: 2.0,
            ..BASE
        },
    ] {
        let horizon = 1.0;
        let expected = bath.stock_at(horizon, 1e-4);
        let errors: Vec<_> = [16, 32, 64, 128]
            .into_iter()
            .map(|steps| {
                let (_, stock, arrival) = endpoint(bath, horizon, steps, 1e-4);
                assert!(matches!(arrival, Arrival::Horizon { at } if at == horizon));
                assert!(stock > bath.excess().max(0.0) && stock < bath.stock);
                assert!(bath.concentration(stock) < bath.saturation);
                (stock - expected).abs()
            })
            .collect();
        for pair in errors.windows(2) {
            assert!(
                (3.6..4.4).contains(&(pair[0] / pair[1])),
                "{bath:?}: {errors:?}"
            );
        }
        assert!(errors[3] < 5e-6, "{bath:?}: {errors:?}");
    }
}

#[test]
fn excess_solid_approaches_saturation_without_an_extinction_event() {
    let bath = Bath {
        stock: 2.0,
        initial_concentration: 0.0,
        ..BASE
    };
    for horizon in [1.5, 4.0, 12.0] {
        let expected = bath.stock_at(horizon, 1e-4);
        let (_, stock, arrival) = endpoint(bath, horizon, 4096, 1e-4);
        assert!(matches!(arrival, Arrival::Horizon { at } if at == horizon));
        assert!(stock > bath.excess());
        assert!(bath.concentration(stock) < bath.saturation);
        assert!((stock - expected).abs() < 1e-7);
    }
}

#[test]
fn whole_self_deletion_can_conserve_material_and_miss_saturation() {
    let bath = Bath {
        stock: 2.0,
        initial_concentration: 0.0,
        ..BASE
    };
    let time = 1.5;
    let correct = bath.stock_at(time, 1e-4);
    // Single-grain bath counterfactual: removing all its emissions from
    // the readout leaves s' = -s^(1/3). The material still enters the bath.
    let removed = (bath.stock.powf(2.0 / 3.0) - 2.0 * time / 3.0).powf(1.5);
    for stock in [correct, removed] {
        assert!(stock > 1e-4);
        assert!((stock + bath.volume * bath.concentration(stock) - bath.stock).abs() < 1e-14);
    }
    assert!(correct > 1.18 && correct < 1.19);
    assert!(removed > 0.45 && removed < 0.46);
    assert!(bath.concentration(correct) < bath.saturation);
    assert!(bath.concentration(removed) > 1.54);
    assert!(removed.cbrt() > 0.0);
}

#[test]
fn initial_saturation_and_supersaturation_leave_stock_unchanged() {
    for concentration in [1.0, 1.25] {
        let bath = Bath {
            initial_concentration: concentration,
            ..BASE
        };
        let (_, stock, arrival) = endpoint(bath, 8.0, 32, 1e-4);
        assert!(matches!(arrival, Arrival::Horizon { at } if at == 8.0));
        assert_eq!(stock, bath.stock);
        assert_eq!(stock, bath.stock_at(8.0, 1e-4));
    }
}

#[test]
fn residual_event_converges_to_the_bath_clock() {
    let bath = Bath { stock: 0.5, ..BASE };
    let residual = 0.125;
    let expected = bath.time_to(residual);
    let horizon = expected * 1.1;
    let errors: Vec<_> = [64, 128, 256]
        .into_iter()
        .map(|steps| {
            let (time, stock, arrival) = endpoint(bath, horizon, steps, residual);
            let Arrival::Event { grain, bracket, .. } = arrival else {
                panic!("bath did not reach its residual stock");
            };
            assert_eq!(grain.get(), 0);
            assert!(bracket.sole().is_none());
            assert!(bracket.hi - bracket.lo <= 1e-12);
            assert!(bracket.stock_lo > residual && bracket.stock_hi <= residual);
            assert!(stock <= residual && residual - stock < 1e-10);
            (time - expected).abs()
        })
        .collect();
    assert!(
        errors.windows(2).all(|pair| pair[1] < pair[0]),
        "{errors:?}"
    );
    assert!(errors[2] < 1e-5, "{errors:?}");
}
