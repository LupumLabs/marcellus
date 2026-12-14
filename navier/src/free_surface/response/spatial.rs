use super::*;
use crate::free_surface::phase::{TurnCoordinate, evaluate};

/// Numerical physical readout at a point of the reference slab. The graph normal
/// is a presentation of the finite height, not a moving-domain solution claim.
#[derive(Clone, Copy, Debug, Default)]
pub struct Readout {
    pub height: f64,
    pub gradient: [f64; 2],
    pub graph_normal: [f64; 3],
    pub velocity: [f64; 3],
    pub tangential_viscous_stress: [f64; 2],
    /// Pressure is not reconstructed; this is only 2 mu partial_z w.
    pub normal_viscous_stress: f64,
}

fn quadrature(mode: usize, point: [TurnCoordinate; 2]) -> Phase {
    let phase = evaluate(WAVES[mode], point);
    let center = |v: crate::free_surface::phase::Q48Interval| {
        (v.lower_q48() + 64) as f64 / 281_474_976_710_656.0
    };
    [center(phase.cosine()), center(phase.sine())]
}
fn phase_value(a: Phase, q: Phase) -> f64 {
    a[0] * q[0] + a[1] * q[1]
}
fn turn(a: Phase) -> Phase {
    [a[1], -a[0]]
}

impl Operator {
    /// Coordinates are exact fractions of the physical period 2pi/k0. Conversion
    /// from metre coordinates and floating accumulation errors are separate.
    pub fn readout(
        &self,
        values: &Coefficients,
        point: [TurnCoordinate; 2],
        depth: f64,
    ) -> Result<Readout, Error> {
        validate_values(values, self.order)?;
        if !depth.is_finite() || !(0.0..=1.0).contains(&depth) {
            return Err(Error::Depth);
        }
        let [h, _, mu, _, _, k0] = self.parameters.values();
        let mut result = Readout::default();
        for m in 0..MODES {
            let wave = [k0 * f64::from(WAVES[m][0]), k0 * f64::from(WAVES[m][1])];
            let square = k0 * k0 * f64::from(WAVES[m][0] * WAVES[m][0] + WAVES[m][1] * WAVES[m][1]);
            let q = quadrature(m, point);
            result.height += phase_value(values[m].height, q);
            let slope = phase_value(turn(values[m].height), q);
            for (j, out) in result.gradient.iter_mut().enumerate() {
                *out += wave[j] * slope;
            }
            let mut w = [0.0; 2];
            let mut dw = [0.0; 2];
            let mut ddw = [0.0; 2];
            let mut b = [0.0; 2];
            let mut db = [0.0; 2];
            for p in 0..2 {
                let f = measure::field(&values[m], self.order, p, depth);
                w[p] = f[0];
                dw[p] = f[1];
                ddw[p] = f[2];
                b[p] = f[3];
                db[p] = f[4];
            }
            let longitudinal = phase_value(turn(dw), q) / (square * h);
            let transverse = phase_value(b, q);
            result.velocity[0] += wave[0] * longitudinal - wave[1] * transverse;
            result.velocity[1] += wave[1] * longitudinal + wave[0] * transverse;
            result.velocity[2] += phase_value(w, q);
            let strain_longitudinal = phase_value(
                turn([
                    ddw[0] / (h * h) + square * w[0],
                    ddw[1] / (h * h) + square * w[1],
                ]),
                q,
            ) / square;
            let strain_transverse = phase_value(db, q) / h;
            result.tangential_viscous_stress[0] +=
                mu * (wave[0] * strain_longitudinal - wave[1] * strain_transverse);
            result.tangential_viscous_stress[1] +=
                mu * (wave[1] * strain_longitudinal + wave[0] * strain_transverse);
            result.normal_viscous_stress += 2.0 * mu * phase_value(dw, q) / h;
        }
        let normalizer = finite(
            1.0_f64.hypot(result.gradient[0]).hypot(result.gradient[1]),
            "graph normal length",
        )?;
        result.graph_normal = [
            -result.gradient[0] / normalizer,
            -result.gradient[1] / normalizer,
            1.0 / normalizer,
        ];
        for value in [result.height, result.normal_viscous_stress]
            .into_iter()
            .chain(result.gradient)
            .chain(result.velocity)
            .chain(result.tangential_viscous_stress)
            .chain(result.graph_normal)
        {
            finite(value, "spatial readout")?;
        }
        Ok(result)
    }
}

impl Receipt<'_> {
    pub fn applied_traction(
        &self,
        theta: f64,
        point: [TurnCoordinate; 2],
    ) -> Result<[f64; 3], Error> {
        if !theta.is_finite() || !(0.0..=1.0).contains(&theta) {
            return Err(Error::Time);
        }
        let mut result = [0.0; 3];
        for m in 0..MODES {
            let q = quadrature(m, point);
            for (p, quadrature) in q.iter().enumerate() {
                result[2] += quadrature
                    * interpolate(
                        self.start_load[m].normal[p],
                        self.end_load[m].normal[p],
                        theta,
                    );
                for (j, out) in result[..2].iter_mut().enumerate() {
                    *out += quadrature
                        * interpolate(
                            self.start_load[m].shear[j][p],
                            self.end_load[m].shear[j][p],
                            theta,
                        );
                }
            }
        }
        for value in result {
            finite(value, "applied traction")?;
        }
        Ok(result)
    }
}

impl<'target> DetailTransfer<'_, '_, '_, 'target> {
    /// Compares the old left observation, its mapped old-rate diagnostic and
    /// the new right observation. Matching successor lineage accepts either a
    /// prepared or committed receipt. It establishes no commit authority.
    pub fn observe(
        &self,
        successor: &Receipt<'target>,
        point: [TurnCoordinate; 2],
        depth: f64,
    ) -> Result<DetailObservation, Error> {
        self.validate_successor(successor)?;
        let load_words_changed =
            !detail::same_loads(&self.previous.end_load, &successor.start_load);
        Ok(DetailObservation {
            source_old_rate: recover_bulk(
                self.source_operator,
                &self.source_values,
                &self.old_rate,
                point,
                depth,
            )?,
            mapped_old_rate: recover_bulk(
                self.target,
                &self.retained,
                &self.retained_rate,
                point,
                depth,
            )?,
            successor_right: successor.bulk_readout(0.0, point, depth)?,
            previous_applied_traction: self.previous.applied_traction(1.0, point)?,
            successor_applied_traction: successor.applied_traction(0.0, point)?,
            load_words_changed,
        })
    }
}

/// Numerical momentum readout of one receipt's polynomial on the fixed slab.
/// The three nonzero modes contain no absolute or horizontal-mean pressure.
#[derive(Clone, Copy, Debug)]
pub struct BulkReadout {
    pub spatial: Readout,
    /// Hydrostatic-subtracted pressure recovered from longitudinal momentum, Pa.
    pub dynamic_pressure: f64,
    /// T_zz = -p + 2 mu partial_z w, on the upward reference plane, Pa.
    pub normal_traction: f64,
    /// rho u_t - mu Delta u + grad p, in N/m^3. Longitudinal momentum
    /// vanishes by the pressure definition; transverse and vertical defects remain.
    pub momentum_residual: [f64; 3],
}

/// Top-plane comparison with this receipt's original prescribed traction.
/// Restoring gravity/capillarity enters the exterior candidate exactly once.
#[derive(Clone, Copy, Debug)]
pub struct SurfaceLoadReadout {
    pub bulk: BulkReadout,
    /// (rho g - gamma Delta_x) eta, Pa.
    pub restoring_normal_traction: f64,
    /// [T_xz, T_yz, T_zz + (rho g - gamma Delta_x) eta], Pa.
    pub exterior_traction_candidate: [f64; 3],
    pub applied_traction: [f64; 3],
    /// Candidate minus original applied traction, Pa.
    pub traction_residual: [f64; 3],
    /// eta_t - w_top, m/s.
    pub kinematic_residual: f64,
}

#[derive(Default)]
struct PoloidalJet {
    value: Phase,
    dr: Phase,
    drr: Phase,
    drrr: Phase,
    drrrr: Phase,
}

#[derive(Default)]
struct TransverseJet {
    value: Phase,
    drr: Phase,
}

fn poloidal_jet(value: &ModeCoefficients, order: VerticalOrder, depth: f64) -> PoloidalJet {
    let mut jet = PoloidalJet::default();
    for (i, coefficient) in value.poloidal.iter().enumerate().take(order.poloidal) {
        for (derivative, out) in [
            &mut jet.value,
            &mut jet.dr,
            &mut jet.drr,
            &mut jet.drrr,
            &mut jet.drrrr,
        ]
        .into_iter()
        .enumerate()
        {
            let shape = basis::evaluate(i, depth, derivative, false);
            for p in 0..2 {
                out[p] += shape * coefficient[p];
            }
        }
    }
    jet
}

fn transverse_jet(value: &ModeCoefficients, order: VerticalOrder, depth: f64) -> TransverseJet {
    let mut jet = TransverseJet::default();
    for (i, coefficient) in value.transverse.iter().enumerate().take(order.transverse) {
        let shape = basis::evaluate(i, depth, 0, true);
        let curvature = basis::evaluate(i, depth, 2, true);
        for (p, &component) in coefficient.iter().enumerate() {
            jet.value[p] += shape * component;
            jet.drr[p] += curvature * component;
        }
    }
    jet
}

// Loads are deliberately absent: pressure is a bulk momentum reconstruction,
// and a prescribed top normal load must not define its own validation result.
fn recover_bulk(
    operator: &Operator,
    values: &Coefficients,
    rate: &Coefficients,
    point: [TurnCoordinate; 2],
    depth: f64,
) -> Result<BulkReadout, Error> {
    validate_values(rate, operator.order)?;
    let spatial = operator.readout(values, point, depth)?;
    let [h, rho, mu, _, _, k0] = operator.parameters.values();
    let viscous_surface = finite(mu / h, "pressure viscous scale")?;
    let viscous_volume = finite(viscous_surface / h, "momentum viscous scale")?;
    let mass_area = finite(rho * h, "pressure mass scale")?;
    let mut result = BulkReadout {
        spatial,
        dynamic_pressure: 0.0,
        normal_traction: 0.0,
        momentum_residual: [0.0; 3],
    };
    for m in 0..MODES {
        let wave = [k0 * f64::from(WAVES[m][0]), k0 * f64::from(WAVES[m][1])];
        let square = k0 * k0 * f64::from(WAVES[m][0] * WAVES[m][0] + WAVES[m][1] * WAVES[m][1]);
        let relative_depth = finite(square * h * h, "pressure relative depth")?;
        let phase = quadrature(m, point);
        let w = poloidal_jet(&values[m], operator.order, depth);
        let wt = poloidal_jet(&rate[m], operator.order, depth);
        let b = transverse_jet(&values[m], operator.order, depth);
        let bt = transverse_jet(&rate[m], operator.order, depth);
        let mut pressure = [0.0; 2];
        let mut vertical = [0.0; 2];
        let mut transverse = [0.0; 2];
        for p in 0..2 {
            pressure[p] = finite(
                viscous_surface * (w.drrr[p] / relative_depth - w.dr[p])
                    - mass_area * (wt.dr[p] / relative_depth),
                "longitudinal pressure",
            )?;
            vertical[p] = finite(
                rho * (wt.value[p] - wt.drr[p] / relative_depth)
                    + viscous_volume
                        * (w.drrrr[p] / relative_depth - 2.0 * w.drr[p]
                            + relative_depth * w.value[p]),
                "vertical momentum residual",
            )?;
            transverse[p] = finite(
                rho * bt.value[p] - viscous_volume * (b.drr[p] - relative_depth * b.value[p]),
                "transverse momentum residual",
            )?;
        }
        result.dynamic_pressure += phase_value(pressure, phase);
        let transverse = phase_value(transverse, phase);
        result.momentum_residual[0] -= wave[1] * transverse;
        result.momentum_residual[1] += wave[0] * transverse;
        result.momentum_residual[2] += phase_value(vertical, phase);
    }
    result.normal_traction = result.spatial.normal_viscous_stress - result.dynamic_pressure;
    for value in [result.dynamic_pressure, result.normal_traction]
        .into_iter()
        .chain(result.momentum_residual)
    {
        finite(value, "bulk momentum readout")?;
    }
    Ok(result)
}

impl Receipt<'_> {
    /// Reads the actual stored-time polynomial and its derivative together.
    /// Depth r=(z+h)/h and theta both include `[0,1]`. Endpoint derivatives are
    /// one-sided for this receipt; adjacent receipts can have different pressure.
    /// This numerical diagnostic supplies no continuum or certified error bound.
    pub fn bulk_readout(
        &self,
        theta: f64,
        point: [TurnCoordinate; 2],
        depth: f64,
    ) -> Result<BulkReadout, Error> {
        let values = self.sample(theta)?;
        let rate = self.derivative(theta)?;
        recover_bulk(self.operator, &values, &rate, point, depth)
    }

    /// Compares recovered stress and restoring load on r=1 with the original
    /// affine input. The graph normal is not used to rotate these linear traces.
    pub fn surface_load_readout(
        &self,
        theta: f64,
        point: [TurnCoordinate; 2],
    ) -> Result<SurfaceLoadReadout, Error> {
        let values = self.sample(theta)?;
        let rate = self.derivative(theta)?;
        let bulk = recover_bulk(self.operator, &values, &rate, point, 1.0)?;
        let [_, rho, _, g, gamma, k0] = self.operator.parameters.values();
        let mut restoring_normal_traction = 0.0;
        let mut height_rate = 0.0;
        for m in 0..MODES {
            let square = k0 * k0 * f64::from(WAVES[m][0] * WAVES[m][0] + WAVES[m][1] * WAVES[m][1]);
            let phase = quadrature(m, point);
            restoring_normal_traction +=
                (rho * g + gamma * square) * phase_value(values[m].height, phase);
            height_rate += phase_value(rate[m].height, phase);
        }
        let exterior_traction_candidate = [
            bulk.spatial.tangential_viscous_stress[0],
            bulk.spatial.tangential_viscous_stress[1],
            bulk.normal_traction + restoring_normal_traction,
        ];
        let applied_traction = self.applied_traction(theta, point)?;
        let traction_residual =
            std::array::from_fn(|j| exterior_traction_candidate[j] - applied_traction[j]);
        let kinematic_residual = height_rate - bulk.spatial.velocity[2];
        for value in [restoring_normal_traction, kinematic_residual]
            .into_iter()
            .chain(exterior_traction_candidate)
            .chain(traction_residual)
        {
            finite(value, "surface load readout")?;
        }
        Ok(SurfaceLoadReadout {
            bulk,
            restoring_normal_traction,
            exterior_traction_candidate,
            applied_traction,
            traction_residual,
            kinematic_residual,
        })
    }
}

#[cfg(test)]
mod pressure_controls {
    use super::*;

    fn operator() -> Operator {
        Operator::new(
            Parameters::new([2.0, 3.0, 0.125, 1.25, 0.5, 0.5]).unwrap(),
            VerticalOrder::new(4, 4).unwrap(),
        )
        .unwrap()
    }

    fn close(actual: f64, expected: f64) {
        assert!(
            (actual - expected).abs() <= 2e-12 * (1.0 + expected.abs()),
            "{actual:.17e} vs {expected:.17e}"
        );
    }

    fn monomial(degree: usize, amplitude: Phase, mode: usize) -> Coefficients {
        let mut values = [ModeCoefficients::ZERO; MODES];
        // beta0=r², beta0+beta1=r³, beta0+2beta1+2beta2=r⁴.
        let weights = match degree {
            2 => [1.0, 0.0, 0.0],
            3 => [1.0, 1.0, 0.0],
            4 => [1.0, 2.0, 2.0],
            _ => unreachable!(),
        };
        for (i, weight) in weights.into_iter().enumerate() {
            values[mode].poloidal[i] = amplitude.map(|a| weight * a);
        }
        values
    }

    #[test]
    fn hand_differentiated_monomials_cover_depth_scaling_modes_and_phases() {
        let op = operator();
        let root = 2.0_f64.sqrt();
        let zero = TurnCoordinate::from_word(0);
        let quarter = TurnCoordinate::from_word(1 << 62);
        let eighth = TurnCoordinate::from_word(1 << 61);
        for mode in 0..MODES {
            let square = [0.25, 1.0, 1.25][mode];
            let sine_point = if mode == 1 {
                [zero, eighth]
            } else {
                [quarter, zero]
            };
            for degree in [2, 3, 4] {
                let values = monomial(degree, [1.0, -0.375], mode);
                let rate = monomial(degree, [2.0, 0.25], mode);
                for r in [0.0_f64, 0.5, 1.0] {
                    // Hand derivatives of r², r³ and r⁴, independently of basis descriptors.
                    let (w, wr, wrr, wrrr, wrrrr) = match degree {
                        2 => (r * r, 2.0 * r, 2.0, 0.0, 0.0),
                        3 => (r * r * r, 3.0 * r * r, 6.0 * r, 6.0, 0.0),
                        4 => (r.powi(4), 4.0 * r.powi(3), 12.0 * r * r, 24.0 * r, 24.0),
                        _ => unreachable!(),
                    };
                    for (p, point) in [[zero, zero], sine_point].into_iter().enumerate() {
                        let amplitude = [1.0, -0.375][p];
                        let acceleration = [2.0, 0.25][p];
                        let pressure = amplitude * (wrrr / (64.0 * square) - wr / 16.0)
                            - acceleration * 1.5 * wr / square;
                        let normal = amplitude * wr / 8.0 - pressure;
                        let vertical = 3.0 * acceleration * (w - wrr / (4.0 * square))
                            + amplitude
                                * (wrrrr / (128.0 * square) - wrr / 16.0 + square * w / 8.0);
                        let read = recover_bulk(&op, &values, &rate, point, r).unwrap();
                        close(read.dynamic_pressure, root * pressure);
                        close(read.normal_traction, root * normal);
                        close(read.momentum_residual[0], 0.0);
                        close(read.momentum_residual[1], 0.0);
                        close(read.momentum_residual[2], root * vertical);
                        if r == 0.0 {
                            assert_eq!(read.spatial.velocity, [0.0; 3]);
                        }
                    }
                }
            }
        }
        // A fully numeric cubic anchor catches a shared algebraic sign/scale error.
        let values = monomial(3, [1.0, 0.0], 0);
        let rate = monomial(3, [2.0, 0.0], 0);
        let read = recover_bulk(&op, &values, &rate, [zero; 2], 0.5).unwrap();
        close(read.dynamic_pressure / root, -555.0 / 64.0);
        close(read.normal_traction / root, 561.0 / 64.0);
        close(read.momentum_residual[2] / root, -4463.0 / 256.0);
    }

    #[test]
    fn recovered_pressure_does_not_read_imposed_load_or_height() {
        let op = operator();
        let mut state = op.rest(0.0).unwrap();
        let loads = [Traction {
            normal: [0.02, -0.01],
            shear: [[0.01, 0.03], [-0.02, 0.01]],
        }; MODES];
        let cell = op.traction_cell(0.0, 0.125, loads, loads).unwrap();
        let mut receipt = state
            .prepare(
                &cell,
                Method::RadauIIA,
                Limits::default(),
                &mut Budget::new(10_000_000),
            )
            .unwrap()
            .commit();
        let point = [TurnCoordinate::from_word(1 << 61); 2];
        let before = receipt.surface_load_readout(0.5, point).unwrap();
        // This deliberately perturbs only retained input in a private control.
        receipt.start_load[0].normal[0] += 7.0;
        receipt.end_load[0].normal[0] += 7.0;
        let after = receipt.surface_load_readout(0.5, point).unwrap();
        assert_eq!(before.bulk.dynamic_pressure, after.bulk.dynamic_pressure);
        assert_eq!(before.bulk.normal_traction, after.bulk.normal_traction);
        assert_eq!(
            before.exterior_traction_candidate,
            after.exterior_traction_candidate
        );
        assert_ne!(before.applied_traction, after.applied_traction);
        assert_ne!(before.traction_residual, after.traction_residual);
        receipt.source[0].height = [1.0, 2.0];
        receipt.stages[0][0].height = [3.0, 4.0];
        receipt.stages[1][0].height = [5.0, 6.0];
        let changed_height = receipt.surface_load_readout(0.5, point).unwrap();
        assert_eq!(
            after.bulk.dynamic_pressure,
            changed_height.bulk.dynamic_pressure
        );
        assert_eq!(
            after.bulk.normal_traction,
            changed_height.bulk.normal_traction
        );
        assert_ne!(
            after.restoring_normal_traction,
            changed_height.restoring_normal_traction
        );
    }

    #[test]
    fn transverse_defect_is_observable_without_manufacturing_pressure() {
        let op = operator();
        let zero = TurnCoordinate::from_word(0);
        let quarter = TurnCoordinate::from_word(1 << 62);
        let eighth = TurnCoordinate::from_word(1 << 61);
        let cosine_residual = [
            [0.0, 1.0 / 64.0],
            [-1.0 / 8.0, 0.0],
            [-5.0 / 32.0, 5.0 / 64.0],
        ];
        for mode in 0..MODES {
            let mut values = [ModeCoefficients::ZERO; MODES];
            values[mode].transverse[0] = [2.0, -1.0];
            let sine_point = if mode == 1 {
                [zero, eighth]
            } else {
                [quarter, zero]
            };
            for (point, scale) in [([zero; 2], 1.0), (sine_point, -0.5)] {
                let read = recover_bulk(&op, &values, &[ModeCoefficients::ZERO; MODES], point, 0.5)
                    .unwrap();
                assert_eq!(read.dynamic_pressure, 0.0);
                assert_eq!(read.normal_traction, 0.0);
                for (j, &residual) in cosine_residual[mode].iter().enumerate() {
                    close(read.momentum_residual[j], 2.0_f64.sqrt() * scale * residual);
                }
                assert_eq!(read.momentum_residual[2], 0.0);
            }
        }
    }

    #[test]
    fn bounded_endpoint_jets_keep_existing_trace_evaluation_and_refusals() {
        let op = Operator::new(operator().parameters(), VerticalOrder::new(8, 8).unwrap()).unwrap();
        let point = [TurnCoordinate::from_word(0); 2];
        for i in 2..MAX_VERTICAL {
            let mut values = [ModeCoefficients::ZERO; MODES];
            values[0].poloidal[i][0] = 1.0;
            let jet = poloidal_jet(&values[0], op.order, 1.0);
            // Use the same Horner polynomial as the existing spatial readout,
            // while checking numerical cancellation against exact top traces.
            close(jet.value[0], basis::top(i, 0, false));
            close(jet.dr[0], basis::top(i, 1, false));
            let read =
                recover_bulk(&op, &values, &[ModeCoefficients::ZERO; MODES], point, 1.0).unwrap();
            close(
                read.normal_traction + read.dynamic_pressure,
                read.spatial.normal_viscous_stress,
            );
        }
        let values = [ModeCoefficients::ZERO; MODES];
        let mut rate = values;
        rate[0].poloidal[0][0] = f64::MAX;
        assert!(matches!(
            recover_bulk(&op, &values, &rate, point, 1.0),
            Err(Error::Range(_))
        ));
        rate[0].poloidal[0][0] = f64::NAN;
        assert!(matches!(
            recover_bulk(&op, &values, &rate, point, 1.0),
            Err(Error::Coefficient)
        ));
        rate = values;
        let mut inactive = values;
        inactive[0].poloidal[7][0] = 1.0;
        let low = operator();
        assert!(matches!(
            recover_bulk(&low, &inactive, &rate, point, 1.0),
            Err(Error::Coefficient)
        ));
    }
}
