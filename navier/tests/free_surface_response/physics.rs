use super::*;
use navier::free_surface::phase::TurnCoordinate;

#[test]
fn independent_pressure_shear_quarterturn_and_transverse_surface_null() {
    let op = operator(4);
    let mut pressure = [Traction::ZERO; MODES];
    pressure[0].normal = [0.01, 0.02];
    let mut shear = [Traction::ZERO; MODES];
    shear[0].shear[0] = [0.01, 0.02];
    let mut normal_state = op.rest(0.0).unwrap();
    let mut shear_state = op.rest(0.0).unwrap();
    let normal_cell = op.traction_cell(0.0, 0.01, pressure, pressure).unwrap();
    let shear_cell = op.traction_cell(0.0, 0.01, shear, shear).unwrap();
    let n = normal_state
        .prepare(
            &normal_cell,
            Method::RadauIIA,
            Limits::default(),
            &mut budget(),
        )
        .unwrap()
        .commit();
    let s = shear_state
        .prepare(
            &shear_cell,
            Method::RadauIIA,
            Limits::default(),
            &mut budget(),
        )
        .unwrap()
        .commit();
    assert!(n.endpoint()[0].height[0] > 0.0);
    assert!(s.endpoint()[0].height[0] < 0.0);
    assert!(s.endpoint()[0].height[1] > 0.0);
    close(
        n.endpoint()[0].height[1],
        2.0 * n.endpoint()[0].height[0],
        2e-13,
    );
    close(
        s.endpoint()[0].height[0],
        -2.0 * s.endpoint()[0].height[1],
        2e-13,
    );
    assert!(
        (n.endpoint()[0].poloidal[1][0] / n.endpoint()[0].poloidal[0][0]
            - s.endpoint()[0].poloidal[1][1] / s.endpoint()[0].poloidal[0][1])
            .abs()
            > 0.1
    );
    let mut loads = [Traction::ZERO; MODES];
    loads[2].shear = [[-0.02, 0.04], [0.01, -0.02]];
    let mut state = op.rest(0.0).unwrap();
    let cell = op.traction_cell(0.0, 0.05, loads, loads).unwrap();
    let r = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap()
        .commit();
    for v in r.endpoint() {
        assert_eq!(v.height, [0.0; 2]);
        assert_eq!(v.poloidal, [[0.0; 2]; MAX_VERTICAL]);
    }
    assert!(r.diagnostics().endpoint_energy.kinetic > 0.0);
    assert!(r.diagnostics().stage_work.transverse > 0.0);
}

#[test]
fn equilibrium_homogeneous_exchange_and_complete_arbitrary_candidate_accounts() {
    let op = operator(4);
    let mut initial = [ModeCoefficients::ZERO; MODES];
    let mut loads = [Traction::ZERO; MODES];
    initial[0].height = [0.01, -0.02];
    loads[0].normal = initial[0]
        .height
        .map(|v| v * op.matrices(0).unwrap().restoring());
    let mut state = op.state(initial, 0.0).unwrap();
    let cell = op.traction_cell(0.0, 0.125, loads, loads).unwrap();
    let eq = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap()
        .commit();
    for i in 0..MAX_VERTICAL {
        close(eq.endpoint()[0].poloidal[i][0], 0.0, 2e-12);
    }
    close(eq.endpoint()[0].height[0], 0.01, 1e-13);
    let mut free = op.state(initial, 0.0).unwrap();
    let mut energy = op.energy(&initial).unwrap().total();
    for step in 0..16 {
        let cell = op
            .traction_cell(
                step as f64 / 32.0,
                1.0 / 32.0,
                [Traction::ZERO; MODES],
                [Traction::ZERO; MODES],
            )
            .unwrap();
        let receipt = free
            .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
            .unwrap()
            .commit();
        assert!(receipt.diagnostics().endpoint_energy.total() <= energy + 1e-15);
        energy = receipt.diagnostics().endpoint_energy.total();
        assert!(receipt.diagnostics().stage_work.viscous >= 0.0);
        assert!(receipt.diagnostics().stage_work.temporal >= 0.0);
    }
    assert!(op.energy(free.values()).unwrap().kinetic > 0.0);
    let source = op.state(initial, 0.0).unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut stages = [initial; 2];
        stages[0][0].height[0] += 0.02;
        stages[0][0].poloidal[1][1] = 0.03;
        stages[1][0].height[1] -= 0.01;
        let measured = op
            .measure(
                &source,
                &cell,
                method,
                &stages[..method.stages()],
                &mut budget(),
            )
            .unwrap();
        assert!(measured.maximum_scaled_residual > 0.01);
        assert!(measured.stage_work.kinematic_residual.abs() > 1e-8);
        assert!(measured.cell_work.kinematic_squared > 0.0);
        close(measured.stage_work.balance, 0.0, 2e-12);
        close(measured.cell_work.balance, 0.0, 2e-12);
    }
}

#[test]
fn radau_interstage_defect_and_signed_spatial_readouts() {
    let op = operator(4);
    let mut state = op.rest(0.0).unwrap();
    let mut loads = [Traction::ZERO; MODES];
    loads[0].normal = [0.02, 0.01];
    loads[0].shear[0] = [0.01, -0.03];
    let cell = op.traction_cell(0.0, 0.125, loads, loads).unwrap();
    let r = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap()
        .commit();
    let d: f64 = (0..MODES)
        .flat_map(|m| (0..2).map(move |p| (m, p)))
        .map(|(m, p)| {
            let z = 3.0 * r.stages()[0][m].poloidal[0][p]
                - r.stages()[1][m].poloidal[0][p]
                - 2.0 * r.source()[m].poloidal[0][p];
            z * z
        })
        .sum();
    close(
        r.diagnostics().cell_work.kinematic_squared,
        r.duration() * d / 30.0,
        1e-13,
    );
    let quarter = TurnCoordinate::from_word(1 << 62);
    let zero = TurnCoordinate::from_word(0);
    let values = r.endpoint();
    let at0 = op.readout(values, [zero, zero], 1.0).unwrap();
    let atquarter = op.readout(values, [quarter, zero], 1.0).unwrap();
    let root = 2.0_f64.sqrt();
    close(at0.height, root * values[0].height[0], 1e-12);
    close(atquarter.height, root * values[0].height[1], 1e-12);
    close(at0.gradient[0], 0.7 * root * values[0].height[1], 1e-12);
    close(
        atquarter.gradient[0],
        -0.7 * root * values[0].height[0],
        1e-12,
    );
    let bottom = op.readout(values, [quarter, zero], 0.0).unwrap();
    assert_eq!(bottom.velocity, [0.0; 3]);
    let imposed = r.applied_traction(1.0, [quarter, zero]).unwrap();
    assert!((imposed[0] - atquarter.tangential_viscous_stress[0]).abs() > 1e-8);
    close(at0.graph_normal.iter().map(|v| v * v).sum(), 1.0, 1e-13);
}

#[test]
fn large_finite_slopes_return_a_unit_normal_or_typed_refusal() {
    let op = Operator::new(Parameters::new([1.0; 6]).unwrap(), VerticalOrder::STARTING).unwrap();
    let point = [TurnCoordinate::from_word(0); 2];
    for amplitude in [1e200, 1e308] {
        let mut values = [ModeCoefficients::ZERO; MODES];
        values[0].height = [0.0, amplitude];
        match op.readout(&values, point, 1.0) {
            Ok(out) => {
                assert!(out.graph_normal.iter().all(|v| v.is_finite()));
                close(out.graph_normal.iter().map(|v| v * v).sum(), 1.0, 1e-14);
            }
            Err(Error::Range(_)) => (),
            other => panic!("unexpected readout: {other:?}"),
        }
    }
}

#[test]
fn exact_dyadic_parameter_adapter_preserves_forms_velocity_and_transverse_potential() {
    let scale = 0.5;
    let p = Parameters::new([1.5, 2.0, 0.25, 1.25, 0.5, scale]).unwrap();
    let adapted = Parameters::new([0.75, 4.0, 0.125, 0.625, 0.125, 1.0]).unwrap();
    let order = VerticalOrder::new(4, 4).unwrap();
    let original = Operator::new(p, order).unwrap();
    let image = Operator::new(adapted, order).unwrap();
    let mut a = [ModeCoefficients::ZERO; MODES];
    let mut b = a;
    for m in 0..MODES {
        a[m].height = [0.01, -0.02];
        for i in 0..4 {
            a[m].poloidal[i] = [0.01 / (i + 1) as f64, -0.02 / (i + 1) as f64];
            a[m].transverse[i] = [-0.03 / (i + 1) as f64, 0.04 / (i + 1) as f64];
        }
        b[m] = a[m];
        for phase in &mut b[m].transverse {
            for v in phase {
                *v *= scale;
            }
        }
        let left = original.matrices(m).unwrap();
        let right = image.matrices(m).unwrap();
        for i in 0..4 {
            for j in 0..4 {
                close(left.mass()[i][j], right.mass()[i][j], 1e-13);
                close(left.strain()[i][j], right.strain()[i][j], 1e-13);
                close(
                    left.transverse_mass()[i][j],
                    scale * scale * right.transverse_mass()[i][j],
                    1e-13,
                );
                close(
                    left.transverse_strain()[i][j],
                    scale * scale * right.transverse_strain()[i][j],
                    1e-13,
                );
            }
        }
        close(left.restoring(), right.restoring(), 1e-14);
    }
    close(
        original.energy(&a).unwrap().total(),
        image.energy(&b).unwrap().total(),
        1e-13,
    );
    let point = [
        TurnCoordinate::from_word(1 << 61),
        TurnCoordinate::from_word(1 << 62),
    ];
    let x = original.readout(&a, point, 0.625).unwrap();
    let y = image.readout(&b, point, 0.625).unwrap();
    for j in 0..3 {
        close(x.velocity[j], y.velocity[j], 1e-12);
    }
    for j in 0..2 {
        close(
            x.tangential_viscous_stress[j],
            y.tangential_viscous_stress[j],
            1e-12,
        );
        close(x.gradient[j], scale * y.gradient[j], 1e-12);
    }
    let mut s = original.state(a, 0.0).unwrap();
    let mut t = image.state(b, 0.0).unwrap();
    let load = [Traction {
        normal: [0.01, -0.03],
        shear: [[0.02, 0.01], [-0.01, 0.04]],
    }; MODES];
    let c = original.traction_cell(0.0, 0.03125, load, load).unwrap();
    let d = image.traction_cell(0.0, 0.03125, load, load).unwrap();
    s.prepare(&c, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap()
        .commit();
    t.prepare(&d, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap()
        .commit();
    for m in 0..MODES {
        for i in 0..4 {
            for phase in 0..2 {
                close(
                    s.values()[m].poloidal[i][phase],
                    t.values()[m].poloidal[i][phase],
                    1e-11,
                );
                close(
                    scale * s.values()[m].transverse[i][phase],
                    t.values()[m].transverse[i][phase],
                    1e-11,
                );
            }
        }
    }
}
