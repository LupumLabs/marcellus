//! Test-only retained-candidate correction; no prepare-loop copy or install.
use super::*;

const TRACE6: &str =
    "/private/tmp/navier-channel3-native-capture-L1MpvYtr/physical-step1/iteration-06.bin";
const TRACE6_SHA: &str = "f83db369016cbb1408f27178a632d73cd9d38adda094b497a009a21248c24c99";
const TRACE_BYTES: usize = 708_896;
const STANDALONE_BOUND: u64 = 9_316_024;
const PROBE_APPROVAL: &str = "centered-channel3-one-retained-correction-v1";

pub(super) fn link_prepared(
    trace: &mut Trace,
    p: &PreparedChannelTransport3<'_, '_>,
) -> io::Result<()> {
    let first = p
        .receipt()
        .intermediate()
        .ok_or_else(|| refusal("Radau intermediate"))?;
    link_words(
        trace,
        &[
            (first.velocity().values(), first.pressure().values()),
            (
                p.candidate().velocity().values(),
                p.candidate().pressure().values(),
            ),
        ],
    )
}
fn link_words(trace: &mut Trace, pairs: &[(&[f64], &[f64])]) -> io::Result<()> {
    if pairs.len() != trace.last_words.len() {
        return Err(refusal("returned stage count"));
    }
    for ((u, p), saved) in pairs.iter().zip(&trace.last_words) {
        trace.counts.logical(2 * (u.len() + p.len()))?;
        if saved.len() != u.len() + p.len()
            || !u
                .iter()
                .chain(*p)
                .map(|v| v.to_bits())
                .eq(saved.iter().copied())
        {
            return Err(refusal("returned candidate word link"));
        }
    }
    writeln!(
        trace.log,
        "RETURNED_WORD_LINK complete=true trial={:?}",
        trace.trial
    )?;
    trace.log.flush()
}
struct Retained {
    pairs: Vec<(Vec<f64>, Vec<f64>)>,
    effective: [Vec<f64>; 2],
    native_r: [Vec<f64>; 2],
    native_d: [Vec<f64>; 2],
}
fn decode_trace(bytes: &[u8], m: usize, n: usize, counts: &Counts) -> io::Result<Retained> {
    let mut c = Cursor { bytes, offset: 0 };
    let mut pairs = Vec::with_capacity(2);
    let mut effective = Vec::with_capacity(2);
    for stage in 0..2 {
        let u = c.vector(&format!("stage{stage}_u"), m, counts)?;
        let p = c.vector(&format!("stage{stage}_p"), n, counts)?;
        if p[0] != 0.0 {
            return Err(refusal("retained physical gauge"));
        }
        pairs.push((u, p));
        effective.push(c.vector(&format!("stage{stage}_effective_f"), m, counts)?);
    }
    let mut r = Vec::with_capacity(2);
    let mut d = Vec::with_capacity(2);
    for stage in 0..2 {
        r.push(c.vector(&format!("stage{stage}_native_r"), m, counts)?);
        d.push(c.vector(&format!("stage{stage}_native_d"), n, counts)?);
    }
    if c.offset != bytes.len() {
        return Err(refusal("retained trailing data"));
    }
    Ok(Retained {
        pairs,
        effective: effective.try_into().unwrap(),
        native_r: r.try_into().unwrap(),
        native_d: d.try_into().unwrap(),
    })
}
fn imaginary(bytes: &[u8]) -> io::Result<Vec<[f64; 2]>> {
    let text = std::str::from_utf8(bytes).map_err(|_| refusal("scalar UTF8"))?;
    let mut result = Vec::with_capacity(2);
    for stage in 0..2 {
        let prefix = format!("STAGE iteration=6 stage={stage} ");
        let mut lines = text.lines().filter(|line| line.starts_with(&prefix));
        let line = lines
            .next()
            .ok_or_else(|| refusal("missing retained scalar stage"))?;
        if lines.next().is_some() {
            return Err(refusal("duplicate retained scalar stage"));
        }
        let value = |key: &str| -> io::Result<f64> {
            let prefix = format!("{key}=");
            let mut fields = line
                .split_whitespace()
                .filter_map(|word| word.strip_prefix(&prefix));
            let x = fields
                .next()
                .ok_or_else(|| refusal("scalar field"))?
                .parse::<f64>()
                .map_err(|_| refusal("scalar number"))?;
            if fields.next().is_some() || !x.is_finite() || x < 0.0 {
                return Err(refusal("scalar bound"));
            }
            Ok(x)
        };
        let u = value("velocity_imaginary")?;
        let p = value("pressure_imaginary")?;
        if value("gauge")? != 0.0 || u > 1e-9 || p > 1e-8 {
            return Err(refusal("retained scalar limits"));
        }
        result.push([u, p]);
    }
    Ok(result)
}
fn metadata_env(path_key: &str, sha_key: &str) -> io::Result<Vec<u8>> {
    let path = PathBuf::from(std::env::var_os(path_key).ok_or_else(|| refusal("metadata path"))?);
    let expected = std::env::var(sha_key).map_err(|_| refusal("metadata digest"))?;
    let len = usize::try_from(fs::metadata(&path)?.len()).map_err(|_| refusal("metadata size"))?;
    if len > 65536 {
        return Err(refusal("metadata admission"));
    }
    let bytes = bounded_read(File::open(path)?, len)?;
    verify_digest(&bytes, &expected)?;
    Ok(bytes)
}

#[test]
#[ignore = "authenticated retained correction requires separate physical admission"]
fn correct_retained_iterate6_without_commit() {
    assert_eq!(
        std::env::var("NAVIER_CHANNEL3_PROBE_APPROVAL").unwrap(),
        PROBE_APPROVAL
    );
    let root = PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_PROBE_OUTPUT").unwrap());
    fs::create_dir(&root).unwrap();
    let counts = Counts::new(&root, 2_000_000, 2_964_735);
    let result = catch_unwind(AssertUnwindSafe(|| {
        let op = physical_operator();
        let limits = physical_limits(&op);
        let ctor = metadata_env(
            "NAVIER_CHANNEL3_CAPTURE_CONSTRUCTOR",
            "NAVIER_CHANNEL3_CAPTURE_CONSTRUCTOR_SHA256",
        )
        .unwrap();
        assert_eq!(ctor, operator_record(&op).as_bytes());
        let scalar = metadata_env(
            "NAVIER_CHANNEL3_PROBE_SCALARS",
            "NAVIER_CHANNEL3_PROBE_SCALARS_SHA256",
        )
        .unwrap();
        let im = imaginary(&scalar).unwrap();
        counts
            .reserve_io(INPUT_BYTES as u64 + 1, "original input read/hash")
            .unwrap();
        let bytes = bounded_read(File::open(INPUT).unwrap(), INPUT_BYTES).unwrap();
        verify_digest(&bytes, INPUT_SHA).unwrap();
        let input = fixture(&bytes, M, N, &counts).unwrap();
        drop(bytes);
        counts
            .reserve_io(TRACE_BYTES as u64 + 1, "retained iterate6 read/hash")
            .unwrap();
        let bytes = bounded_read(File::open(TRACE6).unwrap(), TRACE_BYTES).unwrap();
        verify_digest(&bytes, TRACE6_SHA).unwrap();
        let retained = decode_trace(&bytes, M, N, &counts).unwrap();
        drop(bytes);
        counts.logical(128 + 3 * M + N).unwrap();
        assert_eq!(input.times[0].to_bits(), (1.0_f64 / 512.0).to_bits());
        assert_eq!(input.times[3].to_bits(), (1.0_f64 / 512.0).to_bits());
        assert!(input.forcing.iter().flatten().all(|v| *v == 0.0));
        let mut state = op
            .state(input.source, input.pressure, input.times[0])
            .unwrap();
        state.current.step = 1;
        let times = state
            .stage_times(ChannelMethod3::RadauIIA, input.times[3])
            .unwrap();
        assert_eq!(
            [
                times.source,
                times.stages[0],
                times.stages[1],
                input.times[3]
            ]
            .map(f64::to_bits),
            input.times.map(f64::to_bits)
        );
        counts.logical(M + N).unwrap();
        let before = snapshot(&state);
        let [f0, f1] = input.forcing;
        let forcing = ChannelForcing3::RadauIIA {
            one_third: op.acceleration(f0).unwrap(),
            endpoint: op.acceleration(f1).unwrap(),
        };
        let [f0, f1] = retained.effective;
        let effective = ChannelForcing3::RadauIIA {
            one_third: op.acceleration(f0).unwrap(),
            endpoint: op.acceleration(f1).unwrap(),
        };
        let mut solved = spectral::Solved {
            pairs: retained.pairs,
            imaginary: im,
            workspace: 0,
        };
        // No ordinary spectral workspace exists in this restored scratch value.
        let mut tap = Trace::new(&root, counts.clone(), 2).unwrap();
        tap.iteration = 5;
        tap.measured = 5;
        writeln!(tap.log,"RESTORED_RAW iteration=6 prior_iterations_unobserved=true input_sha={INPUT_SHA} trace_sha={TRACE6_SHA}").unwrap();
        tap.log.flush().unwrap();
        let mut work = NativeAttempt::bounded(&root, STANDALONE_BOUND).unwrap();
        let outcome = catch_unwind(AssertUnwindSafe(|| -> Result<(), Error> {
            let source = &state.current.velocity().values;
            let source_cfl = flux::cfl(
                &op,
                source,
                input.times[3],
                limits.outgoing_cfl,
                0,
                None,
                &mut work.budget,
            )?;
            let mut refs = [(&[][..], &[][..]); 2];
            let mut cfl = [0.0; 2];
            for (i, (u, p)) in solved.pairs.iter().enumerate() {
                cfl[i] = flux::cfl(
                    &op,
                    u,
                    input.times[3],
                    limits.outgoing_cfl,
                    6,
                    Some(i),
                    &mut work.budget,
                )?;
                refs[i] = (u, p);
            }
            tap.solved(CapturedTrial::Raw(6), &effective, &solved.pairs);
            let mut raw = measure::assess(
                &op,
                source,
                &refs,
                &forcing,
                input.times[3],
                &mut work.budget,
            )?;
            let residual = [
                raw.stages[0].maximum_momentum(),
                raw.stages[1].maximum_momentum(),
            ];
            for i in 0..2 {
                raw.stages[i].flow.velocity_imaginary = solved.imaginary[i][0];
                raw.stages[i].flow.pressure_imaginary = solved.imaginary[i][1];
                counts.logical(M + N).unwrap();
                assert!(
                    raw.stages[i]
                        .momentum_residual()
                        .iter()
                        .map(|v| v.to_bits())
                        .eq(retained.native_r[i].iter().map(|v| v.to_bits()))
                );
                assert!(
                    raw.stages[i]
                        .divergence()
                        .iter()
                        .map(|v| v.to_bits())
                        .eq(retained.native_d[i].iter().map(|v| v.to_bits()))
                );
            }
            tap.measured(CapturedMeasurement {
                trial: CapturedTrial::Raw(6),
                diagnostics: &raw,
                previous_residual: 1.0532552241167112e-12,
                residual,
                actual: raw.residual(),
                outgoing_cfl: cfl,
                operations: STANDALONE_BOUND - work.budget.remaining(),
                converged: false,
            });
            limits.gate_captured(&raw, false)?;
            drop(raw);
            refs = [(&[], &[]); 2];
            let start = work.budget.remaining();
            let mut record = {
                let mut capture: Option<&mut dyn step::Capture> = Some(&mut tap);
                refine::apply(
                    &op,
                    source,
                    &effective,
                    &mut solved,
                    residual,
                    input.times[3],
                    6,
                    limits.flow.workspace_values,
                    &mut work.budget,
                    &mut capture,
                )?
            };
            tap.solved(CapturedTrial::Refined(6), &effective, &solved.pairs);
            for (i, (u, p)) in solved.pairs.iter().enumerate() {
                cfl[i] = flux::cfl(
                    &op,
                    u,
                    input.times[3],
                    limits.outgoing_cfl,
                    6,
                    Some(i),
                    &mut work.budget,
                )?;
                refs[i] = (u, p);
            }
            let mut final_d = measure::assess(
                &op,
                source,
                &refs,
                &forcing,
                input.times[3],
                &mut work.budget,
            )?;
            let residual = [
                final_d.stages[0].maximum_momentum(),
                final_d.stages[1].maximum_momentum(),
            ];
            for i in 0..2 {
                final_d.stages[i].flow.velocity_imaginary = solved.imaginary[i][0];
                final_d.stages[i].flow.pressure_imaginary = solved.imaginary[i][1];
            }
            record.original_after = residual;
            record.outgoing_cfl = cfl;
            record.operations = start - work.budget.remaining();
            tap.refinement(CapturedRefinement::Original, &record);
            tap.measured(CapturedMeasurement {
                trial: CapturedTrial::Refined(6),
                diagnostics: &final_d,
                previous_residual: 1.0532552241167112e-12,
                residual,
                actual: final_d.residual(),
                outgoing_cfl: cfl,
                operations: STANDALONE_BOUND - work.budget.remaining(),
                converged: final_d.residual() <= limits.flow.momentum,
            });
            link_words(&mut tap, &refs).unwrap();
            limits.gate_captured(&final_d, true)?;
            writeln!(
                tap.log,
                "STANDALONE_COMPLETE source_cfl={source_cfl:.17e} refinement={record:?}"
            )
            .unwrap();
            tap.log.flush().unwrap();
            Ok(())
        }));
        let status = match &outcome {
            Ok(Ok(())) => "CORRECTION_NATIVE_COMPLETE_NO_COMMIT".to_owned(),
            Ok(Err(e)) => format!("refused {e:?}"),
            Err(_) => "PANIC_DURING_CORRECTION".to_owned(),
        };
        work.reconcile(&status).unwrap();
        fs::write(root.join("outcome.txt"), format!("{status}\n")).unwrap();
        let finalized = tap.finalize();
        if let Err(e) = &finalized {
            let _ = fs::write(root.join("custody-failure.txt"), format!("{e}\n"));
        }
        finalized.unwrap();
        counts.logical(2 * (M + N)).unwrap();
        assert_eq!(snapshot(&state), before);
        assert!(state.previous.is_none());
        outcome.unwrap().unwrap();
    }));
    counts.persist().unwrap();
    if let Err(e) = result {
        std::panic::resume_unwind(e);
    }
}

#[test]
#[ignore = "bounded synthetic protocol control needs its admitted output root"]
fn synthetic_record_scalar_and_returned_word_controls() {
    let root = PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_PROBE_SYNTHETIC_OUTPUT").unwrap());
    fs::create_dir(&root).unwrap();
    let counts = Counts::new(&root, 20_000, 8_192);
    let run = catch_unwind(AssertUnwindSafe(|| {
        let op = operator(1);
        let m = op.face_count();
        let n = op.cells();
        let mut encoded = Vec::new();
        let pairs = vec![(vec![0.0; m], vec![0.0; n]); 2];
        let forcing = vec![vec![0.0; m]; 2];
        for stage in 0..2 {
            vector(
                &mut encoded,
                &format!("stage{stage}_u"),
                &pairs[stage].0,
                &counts,
            )
            .unwrap();
            vector(
                &mut encoded,
                &format!("stage{stage}_p"),
                &pairs[stage].1,
                &counts,
            )
            .unwrap();
            vector(
                &mut encoded,
                &format!("stage{stage}_effective_f"),
                &forcing[stage],
                &counts,
            )
            .unwrap();
        }
        for stage in 0..2 {
            vector(
                &mut encoded,
                &format!("stage{stage}_native_r"),
                &vec![0.0; m],
                &counts,
            )
            .unwrap();
            vector(
                &mut encoded,
                &format!("stage{stage}_native_d"),
                &vec![0.0; n],
                &counts,
            )
            .unwrap();
        }
        let decoded = decode_trace(&encoded, m, n, &counts).unwrap();
        assert_eq!(decoded.pairs, pairs);
        for cut in [0, 7, encoded.len() - 1] {
            assert!(decode_trace(&encoded[..cut], m, n, &counts).is_err());
        }
        let mut invalid = encoded.clone();
        invalid.push(0);
        assert!(decode_trace(&invalid, m, n, &counts).is_err());
        invalid = encoded.clone();
        invalid[8] = b'x';
        assert!(decode_trace(&invalid, m, n, &counts).is_err());
        let scalar=b"STAGE iteration=6 stage=0 velocity_imaginary=1e-17 pressure_imaginary=2e-17 gauge=0\nSTAGE iteration=6 stage=1 velocity_imaginary=3e-17 pressure_imaginary=4e-17 gauge=0\n";
        assert_eq!(
            imaginary(scalar).unwrap(),
            vec![[1e-17, 2e-17], [3e-17, 4e-17]]
        );
        assert!(imaginary(&scalar[..scalar.len() / 2]).is_err());
        let duplicate = [scalar.as_slice(), scalar.as_slice()].concat();
        assert!(imaginary(&duplicate).is_err());
        assert!(
            imaginary(
                b"STAGE iteration=6 stage=0 velocity_imaginary=NaN pressure_imaginary=0 gauge=0\n"
            )
            .is_err()
        );
        let force = ChannelForcing3::RadauIIA {
            one_third: op.acceleration(vec![0.0; m]).unwrap(),
            endpoint: op.acceleration(vec![0.0; m]).unwrap(),
        };
        let mut tap = Trace::new(&root, counts.clone(), 2).unwrap();
        writeln!(tap.log, "SYNTHETIC_ONLY no_native_solver=true").unwrap();
        tap.solved(CapturedTrial::Raw(1), &force, &pairs);
        let refs = [
            (pairs[0].0.as_slice(), pairs[0].1.as_slice()),
            (pairs[1].0.as_slice(), pairs[1].1.as_slice()),
        ];
        link_words(&mut tap, &refs).unwrap();
        let mut wrong = pairs[1].0.clone();
        wrong[0] = f64::from_bits(1);
        assert!(link_words(&mut tap, &[refs[0], (&wrong, &pairs[1].1)]).is_err());
        tap.finalize().unwrap();
        counts
            .reserve_io(encoded.len() as u64, "synthetic expected digest")
            .unwrap();
        let expected = digest(&encoded).unwrap();
        counts
            .reserve_io(encoded.len() as u64, "synthetic stale same-buffer digest")
            .unwrap();
        assert!(verify_digest(&encoded, &"0".repeat(64)).is_err());
        counts
            .reserve_io(
                encoded.len() as u64,
                "synthetic matching same-buffer digest",
            )
            .unwrap();
        verify_digest(&encoded, &expected).unwrap();
        counts.logical(2048).unwrap();
        let physical = physical_operator();
        assert_eq!(
            physical
                .transport_cost(ChannelMethod3::RadauIIA, 12)
                .unwrap()
                .worst_case_operations,
            NATIVE_BOUND
        );
        let observed = refine::operations(&physical, ChannelMethod3::RadauIIA).unwrap()
            + 3 * M as u64
            + (6 * M + 2 * N) as u64;
        assert_eq!(observed, STANDALONE_BOUND);
        fs::write(root.join("constructor.txt"), operator_record(&physical)).unwrap();
    }));
    counts.persist().unwrap();
    eprintln!(
        "PROBE_PROTOCOL logical={} dyadic=0 numerical_io={} native=0 retained_reads=0",
        counts.0.logical.get(),
        counts.0.numerical_io.get()
    );
    if let Err(e) = run {
        std::panic::resume_unwind(e);
    }
}
