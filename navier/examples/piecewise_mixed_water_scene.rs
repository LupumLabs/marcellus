//! Full T9 normal-water reference with exact word assessments and conditional
//! energy radii. Initial PDE discrepancy/weak-solution premises remain external;
//! source-derived qualification is separate from this native diagnostic run.
use navier::free_surface::phase::TurnCoordinate;
use navier::free_surface::response::piecewise_flow::charge::*;
use navier::free_surface::response::piecewise_flow::*;
use navier::free_surface::response::{Budget, Loads, MODES, Parameters, Traction};
use std::fs::{File, OpenOptions};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::Instant;

const CELLS: usize = 2048;
const DURATION: f64 = 1.0 / 256.0;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).take(6).collect();
    if args.len() == 1 && args[0] == "--help" {
        println!(
            "piecewise_mixed_water_scene --output-dir PATH --reference-dir PATH\nBoth complete bounds assess one stored trajectory. Original receipt, height, profiles and baseline dual words must match the reference directory byte-for-byte. Tenfold gain is a measured hypothesis. Initial/weak-solution premises and source qualification remain separate."
        );
        return Ok(());
    }
    if args.len() != 4 || args[0] != "--output-dir" || args[2] != "--reference-dir" {
        return Err(
            "usage: piecewise_mixed_water_scene --output-dir PATH --reference-dir PATH".into(),
        );
    }
    let path = Path::new(&args[1]);
    let reference = Path::new(&args[3]);
    for name in [
        "height-energy.csv",
        "velocity-depth.csv",
        "receipt-words.csv",
        "dual-words.csv",
    ] {
        if !reference.join(name).is_file() {
            return Err(format!("missing reference {name}").into());
        }
    }
    std::fs::create_dir_all(path)?;
    let mut series = create(path, "height-energy.csv")?;
    let mut profiles = create(path, "velocity-depth.csv")?;
    let mut words = create(path, "receipt-words.csv")?;
    let mut bounds = create(path, "conditional-bounds.csv")?;
    let mut duals = create(path, "dual-words.csv")?;
    let mut mixed_bounds = create(path, "mixed-bounds.csv")?;
    let mut mixed_duals = create(path, "mixed-dual-words.csv")?;
    run(
        &mut series,
        Some(&mut profiles),
        Some(&mut words),
        Some(&mut bounds),
        Some(&mut duals),
        Some(&mut mixed_bounds),
        Some(&mut mixed_duals),
    )?;
    for name in [
        "height-energy.csv",
        "velocity-depth.csv",
        "receipt-words.csv",
        "dual-words.csv",
    ] {
        if !identical(&path.join(name), &reference.join(name))? {
            return Err(format!("same-reference byte comparison failed for {name}").into());
        }
        eprintln!("same_reference bytes_identical={name}");
    }
    Ok(())
}

fn identical(left: &Path, right: &Path) -> std::io::Result<bool> {
    use std::io::Read;
    let mut a = File::open(left)?;
    let mut b = File::open(right)?;
    if a.metadata()?.len() != b.metadata()?.len() {
        return Ok(false);
    }
    let mut x = [0; 65536];
    let mut y = [0; 65536];
    loop {
        let n = a.read(&mut x)?;
        if n == 0 {
            return Ok(true);
        }
        b.read_exact(&mut y[..n])?;
        if x[..n] != y[..n] {
            return Ok(false);
        }
    }
}

fn create(path: &Path, name: &str) -> std::io::Result<BufWriter<File>> {
    Ok(BufWriter::new(
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path.join(name))?,
    ))
}

fn triangle(t: f64) -> Loads {
    let mut loads = [Traction::ZERO; MODES];
    loads[0].normal[0] = if t <= 0.5 {
        20.0 * t
    } else if t <= 1.0 {
        20.0 * (1.0 - t)
    } else {
        0.0
    };
    loads
}

fn run(
    series: &mut dyn Write,
    mut profiles: Option<&mut dyn Write>,
    mut archive: Option<&mut dyn Write>,
    mut bounds: Option<&mut dyn Write>,
    mut duals: Option<&mut dyn Write>,
    mut mixed_bounds: Option<&mut dyn Write>,
    mut mixed_duals: Option<&mut dyn Write>,
) -> Result<(), Box<dyn std::error::Error>> {
    let started = Instant::now();
    let limits = PiecewiseFlowLimits::default();
    let charge_limits = PiecewiseChargeLimits::default();
    let mut budget = Budget::new(1 << 60);
    let initial_budget = budget.remaining();
    let parameters = Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7])?;
    let operator = PiecewiseOperator::new(parameters, limits, &mut budget)?;
    let plan = PiecewiseRadauPlan::new(&operator, DURATION, limits, &mut budget)?;
    let dual_plan = PiecewiseDualPlan::new(&operator, charge_limits, &mut budget)?;
    let mut state = operator.rest(0.0)?;
    let initial = InitialDiscrepancyAssumption::assume_same_rest(&state)?;
    let mut history = ComparedHistory::new(&state, initial, charge_limits)?;
    let mut maximum_charge_bits = 0;
    let mut maximum_radius_bits = 0;
    let mut maximum_fractional_bits = 0;
    let mut maximum_integer_bits = 0;
    let mut maximum_charge_work = 0;
    let mut maximum_mixed_charge_bits = 0;
    let mut maximum_mixed_radius_bits = 0;
    let mut maximum_mixed_work = 0;
    let mut maximum_mixed_fractional = 0;
    let mut maximum_mixed_propose_ns = 0;
    let mut maximum_assess_ns = 0;
    let mut maximum_propose_ns = 0;
    let mut assess_times = Vec::with_capacity(CELLS);
    let mut peak_height = 0.0_f64;
    let mut peak_root = 0.0_f64;
    let mut maximum_residual = 0.0_f64;
    let mut maximum_stage_balance = 0.0_f64;
    let mut maximum_cell_balance = 0.0_f64;
    let mut first_peak_time = 0.0;
    if let Some(writer) = profiles.as_mut() {
        writeln!(
            writer,
            "time_s,normalized_depth,x_turns,y_turns,u_x_m_s,u_y_m_s,w_m_s,height_m"
        )?;
    }
    if let Some(writer) = archive.as_mut() {
        writeln!(
            writer,
            "# Diagnostic hex u64 words, not a production serialization contract."
        )?;
        writeln!(
            writer,
            "# Each row: cell,descriptor_version,degree,nodes_q32[10],integer_waves[3][2],parameters[6],start,D,stage_times[2],source,stage1,stage2,endpoint_load,stage_load."
        )?;
        writeln!(
            writer,
            "# State block: mode-major V[54][2],B[54][2],eta[2]; V/B basis: free nodes 1..9 then element-major integral_0^s P_j(2t-1)dt, j=1..5. Bottom is implicit +0. W is the exact inherited primitive."
        )?;
        writeln!(
            writer,
            "# Loads: endpoint/stage-major, mode, component(normal,x,y), phase. Affine endpoint words define forcing; stage words are the actual rounded evaluations."
        )?;
    }
    if let Some(writer) = bounds.as_mut() {
        writeln!(
            writer,
            "# Diagnostic exact hexadecimal ratios/word coordinates; conditional initial same-rest and weak-solution premises, no production serialization contract."
        )?;
        writeln!(
            writer,
            "cell,recorded_end_s,X_sig,X_exp,Xmax_sig,Xmax_exp,I_num_hex,I_den_hex,K_num_hex,K_den_hex,E_num_hex,E_den_hex,a_sig,a_exp,b_sig,b_exp,charge_bits,radius_bits,F,integer_bits,charge_ops,charge_limb_work,radius_ops,radius_limb_work,assessment_ns,proposal_ns"
        )?;
    }
    if let Some(writer) = duals.as_mut() {
        writeln!(
            writer,
            "# Diagnostic original B64 hex words: cell, then VALUES at theta=0,1/3,1; mode-major poloidal[72][2],transverse[72][2]."
        )?;
        writeln!(
            writer,
            "# Dual p8 basis: free nodes0..8 (top implicit0), then element-major integral_0^s P_j(2t-1)dt j1..7; Pa and Pa/m. No production serialization contract."
        )?;
    }
    if let Some(writer) = mixed_bounds.as_mut() {
        writeln!(
            writer,
            "# Distinct complete I_mix,J; same original state and incoming assumption, no hybrid/reset."
        )?;
        writeln!(
            writer,
            "cell,recorded_end_s,X_sig,X_exp,Xmax_sig,Xmax_exp,I_mix_num_hex,I_mix_den_hex,J_num_hex,J_den_hex,E_num_hex,E_den_hex,a_sig,a_exp,b_sig,b_exp,charge_bits,radius_bits,F,integer_bits,charge_ops,charge_limb_work,radius_ops,radius_limb_work,assessment_ns,proposal_ns"
        )?;
    }
    if let Some(writer) = mixed_duals.as_mut() {
        writeln!(
            writer,
            "# Mixed original B64 node words: same 0,1/3,1 p8 dual descriptor as baseline; no authority from solve."
        )?;
    }
    writeln!(
        series,
        "time_s,modal_height_m,surface_height_at_origin_m,kinetic_J_m2,potential_J_m2,energy_root,stage_residual,stage_work_balance,cell_work_balance"
    )?;
    writeln!(series, "0,0,0,0,0,0,0,0,0")?;
    for index in 0..CELLS {
        let start = state.time();
        let cell =
            operator.traction_cell(start, DURATION, triangle(start), triangle(start + DURATION))?;
        let pending = state.prepare(&plan, &cell, limits, &mut budget)?;
        let proposed_at = Instant::now();
        let dual = dual_plan.propose(pending.receipt(), charge_limits, &mut budget)?;
        let proposal_ns = proposed_at.elapsed().as_nanos();
        maximum_propose_ns = maximum_propose_ns.max(proposal_ns);
        let mixed_proposed_at = Instant::now();
        let mixed_dual = dual_plan.propose_mixed(pending.receipt(), charge_limits, &mut budget)?;
        let mixed_proposal_ns = mixed_proposed_at.elapsed().as_nanos();
        maximum_mixed_propose_ns = maximum_mixed_propose_ns.max(mixed_proposal_ns);
        let assessed_at = Instant::now();
        let assessed = pending.assess_compared(
            &mut history,
            &dual,
            &mixed_dual,
            TractionJoin::Continuous,
            charge_limits,
            &mut budget,
        )?;
        let assessment_ns = assessed_at.elapsed().as_nanos();
        maximum_assess_ns = maximum_assess_ns.max(assessment_ns);
        assess_times.push(assessment_ns);
        let compared = assessed.commit(&mut budget)?;
        let checked = compared.baseline();
        let receipt = checked.receipt();
        let cs = checked.charge().statistics();
        let rs = checked.radius().statistics();
        let mcs = compared.mixed_charge().statistics();
        let mrs = compared.mixed_radius().statistics();
        maximum_mixed_charge_bits = maximum_mixed_charge_bits.max(mcs.maximum_intermediate_bits);
        maximum_mixed_radius_bits = maximum_mixed_radius_bits.max(mrs.maximum_intermediate_bits);
        maximum_mixed_work = maximum_mixed_work.max(mcs.limb_work);
        maximum_mixed_fractional = maximum_mixed_fractional.max(mcs.fractional_bits);
        maximum_charge_bits = maximum_charge_bits.max(cs.maximum_intermediate_bits);
        maximum_radius_bits = maximum_radius_bits.max(rs.maximum_intermediate_bits);
        maximum_fractional_bits = maximum_fractional_bits.max(cs.fractional_bits);
        maximum_integer_bits = maximum_integer_bits.max(cs.integer_bits);
        maximum_charge_work = maximum_charge_work.max(cs.limb_work);
        let diagnostic = receipt.diagnostics();
        let energy = diagnostic.endpoint_energy;
        let root = energy.total().sqrt();
        let height = state.values()[0].height[0];
        if height.abs() > peak_height {
            peak_height = height.abs();
            first_peak_time = state.time();
        }
        peak_root = peak_root.max(root);
        maximum_residual = maximum_residual.max(diagnostic.maximum_scaled_residual);
        maximum_stage_balance = maximum_stage_balance.max(diagnostic.stage_work.relative_balance);
        maximum_cell_balance = maximum_cell_balance.max(diagnostic.cell_work.relative_balance);
        writeln!(
            series,
            "{:.9},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.9e},{:.9e},{:.9e}",
            state.time(),
            height,
            std::f64::consts::SQRT_2 * height,
            energy.kinetic,
            energy.potential,
            root,
            diagnostic.maximum_scaled_residual,
            diagnostic.stage_work.relative_balance,
            diagnostic.cell_work.relative_balance
        )?;
        if let Some(writer) = archive.as_mut() {
            write_words(*writer, index, &receipt.capture())?;
        }
        if let Some(writer) = bounds.as_mut() {
            let x = history.baseline().radius().words();
            let maximum = history.baseline().maximum_radius().words();
            write!(
                writer,
                "{index},{:.9},{},{},{},{},",
                state.time(),
                x.significand,
                x.exponent,
                maximum.significand,
                maximum.exponent
            )?;
            for ratio in [
                checked.charge().momentum(),
                checked.charge().kinematic(),
                checked.charge().endpoint_energy(),
            ] {
                write_hex(*writer, ratio.numerator())?;
                write!(writer, ",")?;
                write_hex(*writer, ratio.denominator().register())?;
                write!(writer, ",")?;
            }
            let roots = checked.radius_candidates();
            writeln!(
                writer,
                "{},{},{},{},{},{},{},{},{},{},{},{},{assessment_ns},{proposal_ns}",
                roots.combined_root.significand,
                roots.combined_root.exponent,
                roots.kinematic_root.significand,
                roots.kinematic_root.exponent,
                cs.maximum_intermediate_bits,
                rs.maximum_intermediate_bits,
                cs.fractional_bits,
                cs.integer_bits,
                cs.arithmetic_operations,
                cs.limb_work,
                rs.arithmetic_operations,
                rs.limb_work
            )?;
        }
        if let Some(writer) = duals.as_mut() {
            write!(writer, "{index}")?;
            for node in &checked.dual().values {
                for mode in node {
                    for pair in mode.poloidal.iter().chain(&mode.transverse) {
                        for word in pair {
                            write!(writer, ",{word:x}")?;
                        }
                    }
                }
            }
            writeln!(writer)?;
        }
        if let Some(writer) = mixed_bounds.as_mut() {
            let x = history.mixed_radius().words();
            let maximum = history.mixed_maximum_radius().words();
            write!(
                writer,
                "{index},{:.9},{},{},{},{},",
                state.time(),
                x.significand,
                x.exponent,
                maximum.significand,
                maximum.exponent
            )?;
            for ratio in [
                compared.mixed_charge().strain_dual(),
                compared.mixed_charge().hilbert(),
                compared.mixed_charge().endpoint_energy(),
            ] {
                write_hex(*writer, ratio.numerator())?;
                write!(writer, ",")?;
                write_hex(*writer, ratio.denominator().register())?;
                write!(writer, ",")?;
            }
            let roots = compared.mixed_radius_candidates();
            writeln!(
                writer,
                "{},{},{},{},{},{},{},{},{},{},{},{},{assessment_ns},{mixed_proposal_ns}",
                roots.combined_root.significand,
                roots.combined_root.exponent,
                roots.hilbert_root.significand,
                roots.hilbert_root.exponent,
                mcs.maximum_intermediate_bits,
                mrs.maximum_intermediate_bits,
                mcs.fractional_bits,
                mcs.integer_bits,
                mcs.arithmetic_operations,
                mcs.limb_work,
                mrs.arithmetic_operations,
                mrs.limb_work
            )?;
        }
        if let Some(writer) = mixed_duals.as_mut() {
            write!(writer, "{index}")?;
            for node in &compared.mixed_dual().values {
                for mode in node {
                    for pair in mode.poloidal.iter().chain(&mode.transverse) {
                        for word in pair {
                            write!(writer, ",{word:x}")?;
                        }
                    }
                }
            }
            writeln!(writer)?;
        }
        if [128, 256, 512, 1024, 2048].contains(&(index + 1))
            && let Some(writer) = profiles.as_mut()
        {
            write_profile(*writer, &operator, &state)?;
        }
    }
    series.flush()?;
    if let Some(writer) = profiles.as_mut() {
        writer.flush()?;
    }
    if let Some(writer) = archive.as_mut() {
        writer.flush()?;
    }
    if let Some(writer) = bounds.as_mut() {
        writer.flush()?;
    }
    if let Some(writer) = duals.as_mut() {
        writer.flush()?;
    }
    if let Some(writer) = mixed_bounds.as_mut() {
        writer.flush()?;
    }
    if let Some(writer) = mixed_duals.as_mut() {
        writer.flush()?;
    }
    let comparison = history.acceptance(&mut budget)?;
    let acceptance = comparison.baseline;
    assess_times.sort_unstable();
    eprintln!(
        "conditional_assessment initial_premise=same_actual_rest cells={} final_pass={} history_pass={} witness_cell={} witness_time_s={:?} Xfinal={:?} Xmax={:?} Xfinal_approx={:?} max_F={} max_integer_bits={} max_charge_bits={} max_radius_bits={} max_charge_limb_work={} max_assessment_ns={} p95_assessment_ns={} max_proposal_ns={} source_workspace_bytes={}",
        history.baseline().cells(),
        acceptance.final_pass,
        acceptance.history_pass,
        acceptance.witness_cell,
        history
            .baseline()
            .witness_time()
            .and_then(ExactPhysicalTime::approximate),
        history.baseline().radius().words(),
        history.baseline().maximum_radius().words(),
        history.baseline().radius().approximate(),
        maximum_fractional_bits,
        maximum_integer_bits,
        maximum_charge_bits,
        maximum_radius_bits,
        maximum_charge_work,
        maximum_assess_ns,
        assess_times[CELLS * 95 / 100],
        maximum_propose_ns,
        PIECEWISE_CHARGE_WORKSPACE_BYTES
    );
    eprint!("exact_final_reference_energy=");
    write_hex(
        &mut std::io::stderr().lock(),
        history.baseline().endpoint_energy().unwrap().numerator(),
    )?;
    eprint!("/");
    write_hex(
        &mut std::io::stderr().lock(),
        history
            .baseline()
            .endpoint_energy()
            .unwrap()
            .denominator()
            .register(),
    )?;
    eprintln!();
    eprint!("exact_witness_reference_energy=");
    write_hex(
        &mut std::io::stderr().lock(),
        history.baseline().witness_energy().unwrap().numerator(),
    )?;
    eprint!("/");
    write_hex(
        &mut std::io::stderr().lock(),
        history
            .baseline()
            .witness_energy()
            .unwrap()
            .denominator()
            .register(),
    )?;
    eprintln!();
    eprintln!(
        "numerical_proposal cells={} time_s={} peak_modal_height_m={:.12e} peak_at_s={} peak_reference_energy_root={:.12e} final_reference_energy_root={:.12e} max_stage_residual={:.6e} max_stage_balance={:.6e} max_cell_balance={:.6e} operator_heap_f64={} plan_heap_f64={} workspace_allowance_f64={} source_work_credits={} elapsed_s={:.6}",
        state.steps(),
        state.time(),
        peak_height,
        first_peak_time,
        peak_root,
        operator.energy(state.values())?.total().sqrt(),
        maximum_residual,
        maximum_stage_balance,
        maximum_cell_balance,
        operator.heap_scalar_values(),
        plan.heap_scalar_values(),
        PIECEWISE_FLOW_WORKSPACE_VALUES,
        initial_budget - budget.remaining(),
        started.elapsed().as_secs_f64()
    );
    eprintln!(
        "complete_bound_comparison same_incoming=true same_stored_reference=true Xbaseline={:?} Xmixed={:?} Xmixed_approx={:?} Xmixed_max={:?} mixed_final_pass={} mixed_history_pass={} tenfold_gain_hypothesis={} mixed_max_F={} mixed_max_charge_bits={} mixed_max_radius_bits={} mixed_max_limb_work={} mixed_max_proposal_ns={}",
        history.baseline().radius().words(),
        history.mixed_radius().words(),
        history.mixed_radius().approximate(),
        history.mixed_maximum_radius().words(),
        comparison.mixed.final_pass,
        comparison.mixed.history_pass,
        comparison.tenfold_final_gain,
        maximum_mixed_fractional,
        maximum_mixed_charge_bits,
        maximum_mixed_radius_bits,
        maximum_mixed_work,
        maximum_mixed_propose_ns
    );
    if !acceptance.final_pass || !acceptance.history_pass {
        return Err(
            "strict conditional water acceptance failed; diagnostic artifacts are retained".into(),
        );
    }
    Ok(())
}

fn write_hex<const N: usize>(
    writer: &mut dyn Write,
    value: &navier::reference::Register<N>,
) -> std::io::Result<()> {
    let mut started = false;
    for &word in value.limbs().iter().rev() {
        if started {
            write!(writer, "{word:016x}")?;
        } else if word != 0 {
            write!(writer, "{word:x}")?;
            started = true;
        }
    }
    if !started {
        write!(writer, "0")?;
    }
    Ok(())
}

fn write_profile(
    writer: &mut dyn Write,
    operator: &PiecewiseOperator,
    state: &PiecewiseState<'_>,
) -> Result<(), Box<dyn std::error::Error>> {
    let depths = [
        0.0,
        1.0 / 16384.0,
        1.0 / 4096.0,
        1.0 / 1024.0,
        1.0 / 256.0,
        1.0 / 64.0,
        0.25,
        0.5,
        0.75,
        1.0 - 1.0 / 64.0,
        1.0 - 1.0 / 256.0,
        1.0 - 1.0 / 1024.0,
        1.0 - 1.0 / 4096.0,
        1.0,
    ];
    for depth in depths {
        let value = operator.readout(
            state.values(),
            [
                TurnCoordinate::from_word(1 << 61),
                TurnCoordinate::from_word(0),
            ],
            depth,
        )?;
        writeln!(
            writer,
            "{:.9},{:.12e},0.125,0,{:.17e},{:.17e},{:.17e},{:.17e}",
            state.time(),
            depth,
            value.velocity[0],
            value.velocity[1],
            value.velocity[2],
            value.height
        )?;
    }
    Ok(())
}

fn write_words(
    writer: &mut dyn Write,
    index: usize,
    packet: &PiecewiseCellWordsV1,
) -> std::io::Result<()> {
    write!(
        writer,
        "{index},{:016x},{:016x}",
        DepthDescriptorV1::VERSION,
        DepthDescriptorV1::DEGREE
    )?;
    for word in DepthDescriptorV1::NODES_Q32 {
        write!(writer, ",{word:016x}")?;
    }
    for wave in packet.integer_waves {
        for n in wave {
            write!(writer, ",{:016x}", n as u64)?;
        }
    }
    for word in packet
        .parameters
        .into_iter()
        .chain([packet.start, packet.duration])
        .chain(packet.stage_times)
    {
        write!(writer, ",{word:016x}")?;
    }
    for state in [&packet.source, &packet.stages[0], &packet.stages[1]] {
        for mode in state {
            for phase in mode.poloidal.iter().chain(&mode.transverse) {
                for word in phase {
                    write!(writer, ",{word:016x}")?;
                }
            }
            for word in mode.height {
                write!(writer, ",{word:016x}")?;
            }
        }
    }
    for loads in [&packet.endpoint_load, &packet.stage_load] {
        for stage in loads {
            for mode in stage {
                for component in mode {
                    for word in component {
                        write!(writer, ",{word:016x}")?;
                    }
                }
            }
        }
    }
    writeln!(writer)
}
