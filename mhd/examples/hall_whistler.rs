//! End-to-end periodic staggered Constrained-Transport Hall-MHD example.
//!
//! Simulates a 3D circularly polarized Hall whistler wave, prints its transverse
//! Fourier phase progression together with discrete `div B` and magnetic energy
//! drift against configured solver tolerances, runs push-button conditional
//! Tier-1 branch certification on step 1 via
//! `mhd::hall_ct::certify::certify_midpoint_branch`, and demonstrates
//! mesh-uniform resistive midpoint Jacobian coercivity certification.

#![allow(clippy::disallowed_methods)]

use std::{
    f64::consts::TAU,
    num::{NonZeroU32, NonZeroU64},
    sync::Arc,
};

use mhd::hall_ct::{
    HallCtBudget, HallCtControl, HallCtGridLimits, HallCtLimits, HallCtModel, HallCtSpec,
    HallCtState, HallCtWorkspace,
    certify::{
        BranchCertification, BranchCertifyConfig, LiveBranchStep, ResistiveCoercivityCertificate,
        certify_midpoint_branch, certify_resistive_midpoint_coercivity,
    },
};

/// Compare an exact nonnegative finite binary64 value against the exact decimal
/// rational `scaled / 1_000_000` (returning `Ordering` of `val` vs `scaled / 10^6`).
fn cmp_f64_to_micros(val: f64, scaled: u64) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    assert!(val.is_finite() && val >= 0.0);
    if val == 0.0 {
        return 0_u64.cmp(&scaled);
    }
    let bits = val.to_bits();
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1_u64 << 52) - 1);
    let (sig, exp): (u64, i32) = if exp_bits == 0 {
        (frac, -1074)
    } else {
        (frac | (1_u64 << 52), exp_bits - 1075)
    };
    // Compare sig * 2^exp against scaled / (2^6 * 5^6), i.e. sig * 5^6 * 2^(exp + 6) vs scaled.
    let lhs_base = u128::from(sig) * 15_625_u128; // < 2^67
    let shift = exp + 6;
    if shift >= 0 {
        let s = shift as u32;
        if s >= 61 {
            return Ordering::Greater;
        }
        (lhs_base << s).cmp(&u128::from(scaled))
    } else {
        let rshift = (-shift) as u32;
        if rshift >= 128 {
            return if scaled == 0 {
                Ordering::Greater
            } else {
                Ordering::Less
            };
        }
        let rhs_hi = u128::from(scaled);
        if rshift >= 64 && rhs_hi > (u128::MAX >> rshift) {
            return Ordering::Less;
        }
        lhs_base.cmp(&(rhs_hi << rshift))
    }
}

/// Format a nonnegative lower bound (`< 10^12`) to 6 fixed decimal places rounded
/// downward so the exact mathematical decimal value is guaranteed `<= val`.
fn format_lower_fixed6(val: f64) -> String {
    assert!(val.is_finite() && (0.0..1e12).contains(&val));
    let mut scaled = (val * 1_000_000.0).floor() as u64;
    while cmp_f64_to_micros(val, scaled).is_lt() && scaled > 0 {
        scaled -= 1;
    }
    format!("{}.{:06}", scaled / 1_000_000, scaled % 1_000_000)
}

/// Format a nonnegative upper bound (`< 10^12`) to 6 fixed decimal places rounded
/// upward so the exact mathematical decimal value is guaranteed `>= val`.
fn format_upper_fixed6(val: f64) -> String {
    assert!(val.is_finite() && (0.0..1e12).contains(&val));
    let mut scaled = (val * 1_000_000.0).ceil() as u64;
    while cmp_f64_to_micros(val, scaled).is_gt() {
        scaled += 1;
    }
    format!("{}.{:06}", scaled / 1_000_000, scaled % 1_000_000)
}

/// Format a nonnegative upper bound in scientific notation (4 fractional digits)
/// rounded strictly upward for positive inputs so that monotonicity of correctly
/// rounded decimal parsing guarantees exact mathematical `decimal >= val`.
fn format_upper_sci4(val: f64) -> String {
    assert!(val.is_finite() && val >= 0.0);
    if val == 0.0 {
        return "0.0000e0".to_string();
    }
    let mut exp = val.log10().floor() as i32;
    let scaled = if exp < -300 {
        (val * 1e200) * 10.0_f64.powi(-(exp + 200))
    } else if exp > 300 {
        (val * 1e-200) * 10.0_f64.powi(200 - exp)
    } else {
        val / 10.0_f64.powi(exp)
    };
    let mut mant = (scaled * 10_000.0).ceil() as u64;
    loop {
        if mant >= 100_000 {
            mant = mant.div_ceil(10);
            exp += 1;
        }
        let s = format!("{}.{:04}e{exp}", mant / 10_000, mant % 10_000);
        // Because decimal->f64 parsing is monotone, parsed > val guarantees exact decimal > val.
        if s.parse::<f64>().expect("valid decimal") > val {
            return s;
        }
        mant += 1;
    }
}

/// Compute the helical mode-1 transverse phase angle (in radians) of the circularly
/// polarized whistler wave `(B_x, B_y)` along `z`.
fn whistler_mode1_phase(model: &HallCtModel, flux: &[[f64; 3]]) -> f64 {
    let ([_, _, nz], [hx, hy, hz]) = (model.extents(), model.spacing());
    let inv_area_x = 1.0 / (hy * hz);
    let inv_area_y = 1.0 / (hz * hx);
    let (mut re, mut im) = (0.0_f64, 0.0_f64);
    for (site, row) in flux.iter().enumerate() {
        let [_, _, z] = model.coordinates(site).expect("valid site");
        let theta = TAU * (z as f64) / (nz as f64);
        let bx = row[0] * inv_area_x;
        let by = row[1] * inv_area_y;
        // Project (bx + i by) * exp(-i * theta) to measure rigid helical phase shift.
        re += bx * theta.cos() + by * theta.sin();
        im += by * theta.cos() - bx * theta.sin();
    }
    im.atan2(re)
}

struct DemoOutput {
    step_phases: Vec<f64>,
    final_max_b: f64,
    spent_credits: u64,
    step1_cert: BranchCertification,
    resistive_coerc: ResistiveCoercivityCertificate,
}

fn run_whistler_demo(verbose: bool) -> Result<DemoOutput, Box<dyn std::error::Error>> {
    let extents = [2, 2, 16];
    let spacing = [1.0, 1.0, 0.5];
    let grid_limits = HallCtGridLimits { max_sites: 512 };

    let model =
        HallCtSpec::uniform(extents, spacing, 0.25, 0.0, grid_limits)?.build(grid_limits)?;

    // Divergence-free circularly polarized whistler wave along z with uniform guide B_0.
    let b0 = 1.0;
    let amplitude = 0.05;
    let area = [
        spacing[1] * spacing[2],
        spacing[2] * spacing[0],
        spacing[0] * spacing[1],
    ];
    let initial: Vec<[f64; 3]> = (0..model.site_count())
        .map(|site| {
            let [_, _, z] = model.coordinates(site).expect("valid site");
            let phase = TAU * (z as f64) / (extents[2] as f64);
            [
                amplitude * phase.cos() * area[0],
                amplitude * phase.sin() * area[1],
                b0 * area[2],
            ]
        })
        .collect();

    let limits = HallCtLimits {
        max_iterations: NonZeroU32::new(64).expect("nonzero"),
        faraday_residual: 1e-13,
        divergence: 1e-13,
        energy_balance: 1e-12,
        relaxation: 1.0,
    };

    let initial_phase = whistler_mode1_phase(&model, &initial);
    let mut state = HallCtState::new(Arc::clone(&model), initial, 0.0, limits.divergence)?;
    let mut workspace = HallCtWorkspace::for_model_with_anderson(&model, 4)?;
    let mut budget = HallCtBudget::new(4_000_000);

    // Exact dyadic timestep dt = 1 / 128 s so Tier-1 branch certification uses exact ticks.
    let step_ticks = NonZeroU64::new(1).expect("nonzero");
    let step_den = NonZeroU64::new(128).expect("nonzero");
    let dt = (step_ticks.get() as f64) / (step_den.get() as f64);

    if verbose {
        println!(
            "tolerances: faraday_residual={:.1e} Wb, divergence={:.1e} Wb, hodge_energy_balance={:.1e} (normalized Hodge energy, mu=1)",
            limits.faraday_residual, limits.divergence, limits.energy_balance
        );
        println!(
            "step,time_s,iters,phase_shift_rad,hodge_energy,hodge_energy_defect,max_div_Wb,faraday_res_Wb"
        );
    }

    let mut step_phases = Vec::with_capacity(16);
    let mut step1_cert = None;
    let mut step1_midpoint = Vec::new();
    for step in 1..=16 {
        let receipt = state.advance(
            dt,
            HallCtControl::default(),
            limits,
            &mut workspace,
            &mut budget,
        )?;
        let phase_shift = whistler_mode1_phase(&model, state.flux()) - initial_phase;
        step_phases.push(phase_shift);
        if verbose {
            println!(
                "{},{:.6},{},{:+.6e},{:.12e},{:.3e},{:.3e},{:.3e}",
                receipt.step(),
                receipt.endpoint_time(),
                receipt.iterations(),
                phase_shift,
                receipt.magnetic_energy_after(),
                receipt.energy_defect(),
                receipt.max_divergence(),
                receipt.max_faraday_residual(),
            );
        }

        // Certify step 1 immediately while `state` still holds step 1's committed transition.
        if step == 1 {
            step1_midpoint = workspace
                .midpoint_flux()?
                .expect("committed step populates cached midpoint");
            let cert_cfg = BranchCertifyConfig::strict_rational(
                step_ticks,
                step_den,
                NonZeroU32::new(4).expect("nonzero"),
                limits,
            );
            let cert = certify_midpoint_branch(
                LiveBranchStep {
                    live_state: &state,
                    solved_midpoint: &step1_midpoint,
                },
                cert_cfg,
                &mut workspace,
                &mut budget,
            )?;
            step1_cert = Some(cert);
        }
    }

    let cert = step1_cert.expect("step 1 was certified");
    let diag = state.diagnostics()?;
    let resistive_model =
        HallCtSpec::uniform(extents, spacing, 0.25, 0.5, grid_limits)?.build(grid_limits)?;
    let resistive_coerc =
        certify_resistive_midpoint_coercivity(&resistive_model, &step1_midpoint, dt)?;

    Ok(DemoOutput {
        step_phases,
        final_max_b: diag.max_magnetic_field,
        spent_credits: budget.spent(),
        step1_cert: cert,
        resistive_coerc,
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let out = run_whistler_demo(true)?;
    let cert = &out.step1_cert;
    let l2_err_str = format_upper_sci4(cert.physical_endpoint_l2_error());
    assert!(l2_err_str.parse::<f64>()? >= cert.physical_endpoint_l2_error());
    let attached = cert.attached_point().is_some();
    let attached_note = if attached {
        ", and point-attachment premises (attached=true)"
    } else {
        " (slab fallback, attached=false)"
    };
    println!(
        "conditional_branch_cert_step1 (conditional on producer-supplied anchor, within-slab center-curve continuity, chart-to-physical lift, slab residual/derivative bounds{attached_note}): slabs={}, frontier_tick={}, attached={attached}, conditional_l2_endpoint_error_ub={l2_err_str} Wb, total_phase_shift={:+.6} rad, final_max_B={:.6} T, spent_credits={}",
        cert.slab_count(),
        cert.frontier_tick(),
        out.step_phases.last().copied().unwrap_or(0.0),
        out.final_max_b,
        out.spent_credits,
    );

    let coerc = out.resistive_coerc;
    let shear_str = format_upper_sci4(coerc.shear_bound);
    let deficit_str = format_upper_sci4(coerc.coercivity_deficit);
    let sigma_lb_str = format_lower_fixed6(coerc.coercivity_margin);
    let hodge_ub_str = format_upper_fixed6(coerc.hodge_inverse_bound);
    let euclid_ub_str = format_upper_fixed6(coerc.euclidean_inverse_bound);
    assert!(shear_str.parse::<f64>()? >= coerc.shear_bound);
    assert!(deficit_str.parse::<f64>()? >= coerc.coercivity_deficit);
    assert!(sigma_lb_str.parse::<f64>()? <= coerc.coercivity_margin);
    assert!(hodge_ub_str.parse::<f64>()? >= coerc.hodge_inverse_bound);
    assert!(euclid_ub_str.parse::<f64>()? >= coerc.euclidean_inverse_bound);
    println!(
        "resistive_coercivity (Hodge-scaled Jacobian D_2 dF D_2^-1 at step-1 pure-Hall midpoint, eta=0.5): shear_L_ub={shear_str}, deficit_ub={deficit_str}, hodge_sigma_min_lb={sigma_lb_str}, hodge_inv_ub={hodge_ub_str}, euclid_inv_ub={euclid_ub_str}",
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        cmp_f64_to_micros, format_lower_fixed6, format_upper_fixed6, format_upper_sci4,
        run_whistler_demo,
    };

    #[test]
    fn printed_bounds_preserve_exact_mathematical_inequalities() {
        for lb in [0.0, 0.999_999_821, 0.999_999_999_999, 1.0, 1.000_002_f64] {
            let s = format_lower_fixed6(lb);
            let micros: u64 = s.replace('.', "").parse().expect("micros");
            assert!(
                !cmp_f64_to_micros(lb, micros).is_lt(),
                "lower bound {s} exceeded exact value of {lb}"
            );
        }
        assert_eq!(format_lower_fixed6(0.999_999_821), "0.999999");

        for ub in [0.0, 1.0, 1.000_000_179, 1.000_002_f64, 2.000_000_358] {
            let s = format_upper_fixed6(ub);
            let micros: u64 = s.replace('.', "").parse().expect("micros");
            assert!(
                !cmp_f64_to_micros(ub, micros).is_gt(),
                "upper bound {s} undercut exact value of {ub}"
            );
        }
        // Binary64 1.000002_f64 exceeds exact 1000002/10^6, so exact upper rounding gives 1.000003.
        assert_eq!(format_upper_fixed6(1.000_002_f64), "1.000003");
        assert_eq!(format_upper_fixed6(1.0), "1.000000");
        assert_eq!(format_upper_fixed6(1.000_000_179), "1.000001");
        assert_eq!(format_upper_fixed6(2.000_000_358), "2.000001");

        for ub in [
            0.0,
            f64::from_bits(1),
            2.899_999_9e-11,
            9.999_99e-5,
            1.788_1e-7,
        ] {
            let s = format_upper_sci4(ub);
            let parsed: f64 = s.parse().expect("valid decimal");
            if ub == 0.0 {
                assert_eq!(parsed, 0.0);
            } else {
                assert!(
                    parsed > ub,
                    "sci upper bound {s} was not strictly above {ub}"
                );
            }
        }
        assert!(format_upper_sci4(f64::from_bits(1)).ends_with("e-324"));
    }

    #[test]
    fn whistler_demo_advances_phase_monotonically_and_certifies_step1() {
        let out = run_whistler_demo(false).expect("demo runs");
        assert_eq!(out.step_phases.len(), 16);
        // Exact discrete staggered whistler dispersion for k = 0.25, B_0 = 1, hz = 0.5, nz = 16:
        // omega_h = k * B_0 * (2 sin(theta/2) / hz)^2 * cos^2(theta/2) = sin^2(pi / 8),
        // with implicit midpoint exact per-step phase 2 * atan(omega_h * dt / 2) > 0.
        let half_theta = std::f64::consts::PI / 16.0;
        let omega_h = (2.0 * half_theta.sin() * half_theta.cos() / 0.5).powi(2) * 0.25;
        let expected_step_phase = 2.0 * (0.5 * omega_h / 128.0).atan();
        let mut prev = 0.0;
        for (idx, &phase) in out.step_phases.iter().enumerate() {
            let step_inc = phase - prev;
            assert!(
                step_inc > 1e-3,
                "expected positive monotonic whistler phase advance at step {}: prev={prev}, cur={phase}",
                idx + 1
            );
            assert!(
                (step_inc - expected_step_phase).abs() < 1e-10,
                "step {} phase increment {step_inc} deviated from discrete dispersion {expected_step_phase}",
                idx + 1
            );
            prev = phase;
        }
        assert!(out.step1_cert.attached_point().is_some());
        assert!(out.step1_cert.physical_endpoint_l2_error() < 1e-9);
        assert!(out.resistive_coerc.coercivity_margin > 0.999);
    }
}
