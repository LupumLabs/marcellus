use std::num::{NonZeroU64, NonZeroU128};

use num_bigint::BigUint;
use proptest::prelude::*;

use super::super::branch::{ReadoutSign, SubjectId};
use super::*;

fn nz64(v: u64) -> NonZeroU64 {
    NonZeroU64::new(v).unwrap()
}
fn nz128(v: u128) -> NonZeroU128 {
    NonZeroU128::new(v).unwrap()
}
fn mk_scale(n: u128, w: u128, e: u128) -> OdeScale {
    OdeScale {
        norm_scale: nz128(n),
        work_den: nz128(w),
        exp_scale: nz128(e),
    }
}
type St2 = (StateId, StateId);
type St3 = (StateId, StateId, StateId);

#[derive(Clone, Copy)]
struct Ctx {
    sub: SubjectId,
    sc: OdeScale,
}

impl Ctx {
    fn new(sub: u64, n: u128, w: u128, e: u128) -> Self {
        Self {
            sub: SubjectId(sub),
            sc: mk_scale(n, w, e),
        }
    }
    fn ctrl_c(sub: u64) -> Self {
        Self::new(sub, 1_000_000, 1_000_000_000, 1_000_000_000)
    }
    fn verifier(self, s0: StateId, caps: [u128; 3], initial_eta: u128) -> OdeChainVerifier {
        OdeChainVerifier::new(&OdeChainCertification {
            subject: self.sub,
            scale: self.sc,
            initial_state: s0,
            energy_cap: caps[0],
            form_cap_lq: caps[1],
            helicity_cap_ch: caps[2],
            initial_eta,
        })
    }
    fn slab(
        self,
        st: St2,
        tm: (u128, u128),
        dc: (u128, u128, u128, u128),
        int: (i128, i128),
    ) -> OdeSlabEvidence {
        OdeSlabEvidence {
            subject: self.sub,
            scale: self.sc,
            prev_state: st.0,
            end_state: st.1,
            start_time: tm.0,
            end_time: tm.0 + tm.1,
            duration: nz128(tm.1),
            seam_jump: 0,
            growth_alpha: dc.0,
            defect_delta: dc.1,
            comparator_norm_cap: dc.2,
            exp_ah_upper: dc.3,
            comparator_integral_lower: int.0,
            comparator_integral_upper: int.1,
        }
    }
    fn stage(
        self,
        st: St2,
        sg: (StageSequenceId, u64, u128),
        w: (i128, i128),
        f: (i128, i128),
    ) -> EndpointHelicitySource {
        EndpointHelicitySource::StageSumWithFaradayCorrection {
            stage_work: StageWorkEvidence {
                subject: self.sub,
                scale: self.sc,
                initial_state: st.0,
                reported_terminal_state: st.1,
                stage_sequence: sg.0,
                stage_count: sg.1,
                total_duration: sg.2,
                lower: w.0,
                upper: w.1,
            },
            faraday_correction: FaradayCorrectionEvidence {
                subject: self.sub,
                scale: self.sc,
                initial_state: st.0,
                reported_terminal_state: st.1,
                stage_sequence: sg.0,
                stage_count: sg.1,
                total_duration: sg.2,
                lower: f.0,
                upper: f.1,
            },
        }
    }
    fn ep(
        self,
        st: St3,
        mis: u128,
        t: u128,
        norm: u128,
        helicity_source: EndpointHelicitySource,
    ) -> EndpointHelicityEvidence {
        EndpointHelicityEvidence {
            subject: self.sub,
            scale: self.sc,
            initial_state: st.0,
            comparator_terminal_state: st.1,
            reported_terminal_state: st.2,
            terminal_mismatch: mis,
            terminal_time: t,
            terminal_state_norm: norm,
            helicity_source,
        }
    }
    fn direct_src(self, i: StateId, r: StateId, d: (i128, i128)) -> EndpointHelicitySource {
        EndpointHelicitySource::DirectEndpointDifference {
            subject: self.sub,
            scale: self.sc,
            initial_state: i,
            reported_terminal_state: r,
            helicity_diff_lower: d.0,
            helicity_diff_upper: d.1,
        }
    }
    fn direct(
        self,
        st: St3,
        mis: u128,
        t: u128,
        norm: u128,
        d: (i128, i128),
    ) -> EndpointHelicityEvidence {
        self.ep(st, mis, t, norm, self.direct_src(st.0, st.2, d))
    }
}

fn exp_direct(reported_terminal_state: StateId, terminal_time: u128) -> ExpectedEndpoint {
    ExpectedEndpoint::Direct {
        reported_terminal_state,
        terminal_time,
    }
}
fn exp_stage(s: StateId, t: u128, seq: StageSequenceId, n: u64) -> ExpectedEndpoint {
    ExpectedEndpoint::StageSequence {
        reported_terminal_state: s,
        terminal_time: t,
        stage_sequence: seq,
        stage_count: n,
    }
}
fn bind_tail(k_num: u64, k_den: u64, helicity_den: u64) -> SpectralTailBinding {
    SpectralTailBinding {
        subject: SubjectId(45),
        trajectory: TrajectoryId(450),
        terminal_time: 1_000,
        time_scale: nz128(1_000),
        projector: ProjectorId(1),
        k_num: nz64(k_num),
        k_den: nz64(k_den),
        helicity_den: nz64(helicity_den),
    }
}
fn t1(b: SpectralTailBinding, c0: u64, bg: u64, s: u64, cs: u64, bs: u64) -> SpectralTailRecord {
    SpectralTailRecord {
        binding: b,
        evidence: SpectralTailEvidence::FirstDifferenceFallback {
            c0,
            budget: bg,
            sigma_num: nz64(s),
            sigma_den: nz64(1),
            coeff_scale: nz64(cs),
            budget_scale: nz64(bs),
        },
    }
}
fn t2(b: SpectralTailBinding, c1: u64, bg: u64, cs: u64, bs: u64) -> SpectralTailRecord {
    SpectralTailRecord {
        binding: b,
        evidence: SpectralTailEvidence::SecondDifferenceCurrentMap {
            c1,
            budget: bg,
            coeff_scale: nz64(cs),
            budget_scale: nz64(bs),
        },
    }
}
fn t3_p(b: SpectralTailBinding, partition: FarBlockPartition, p: [u64; 5]) -> SpectralTailRecord {
    SpectralTailRecord {
        binding: b,
        evidence: SpectralTailEvidence::FarBlockCertificate {
            partition,
            c0: p[0],
            b_far: p[1],
            budget: p[2],
            coeff_scale: nz64(p[3]),
            budget_scale: nz64(p[4]),
        },
    }
}
fn t3(b: SpectralTailBinding, c0: u64, bf: u64, bg: u64, cs: u64, bs: u64) -> SpectralTailRecord {
    t3_p(
        b,
        FarBlockPartition::CurrentSpectralSubprojections,
        [c0, bf, bg, cs, bs],
    )
}
fn push_cap(
    v: &mut OdeChainVerifier,
    cap: u128,
    cert: OdeSlabEvidence,
    ev: OdeSlabEvidence,
) -> Result<OdeSlabReceipt, OdeBridgeError> {
    v.push_slab(
        &SlabCertification {
            certified_energy_cap: cap,
            slab: cert,
        },
        ev,
    )
}
fn push_cert(
    v: &mut OdeChainVerifier,
    slab: OdeSlabEvidence,
) -> Result<OdeSlabReceipt, OdeBridgeError> {
    push_cap(v, v.energy_cap(), slab, slab)
}
fn fin_cert(
    v: &OdeChainVerifier,
    exp: ExpectedEndpoint,
    endpoint: EndpointHelicityEvidence,
) -> Result<OdeExchangeReceipt, OdeBridgeError> {
    v.finalize(exp, &EndpointCertification { endpoint }, endpoint)
}
fn tail_cert_ord(
    exp: SpectralTailBinding,
    ord: SpectralDecayOrder,
    record: SpectralTailRecord,
    r: u64,
) -> Result<(), OdeBridgeError> {
    let cert = SpectralTailCertification {
        projector_band: RetainedProjectorBand::ExactCutoffInclusive,
        record,
    };
    verify_spectral_tail_radius(exp, ord, &cert, record, r)
}
fn tail_cert(
    exp: SpectralTailBinding,
    rec: SpectralTailRecord,
    r: u64,
) -> Result<(), OdeBridgeError> {
    tail_cert_ord(exp, SpectralDecayOrder::Any, rec, r)
}

#[test]
fn control_c_single_slab_certifies_positive_exchange() {
    let (c, s0, s1) = (Ctx::ctrl_c(0x5251_3437), StateId(0), StateId(1));
    let mut verifier = c.verifier(s0, [100_000, 141_300, 288_700], 0);
    let slab = c.slab(
        (s0, s1),
        (0, 400_000),
        (1_913_600, 2_585, 100_100, 2_160_000_000),
        (364_810, 364_811),
    );
    let receipt = push_cert(&mut verifier, slab).expect("Control C M=1 slab should certify");
    assert_eq!((receipt.frontier_time, receipt.slab_count), (400_000, 1));
    assert!((1_550..1_700).contains(&receipt.eta_out));

    let seq = StageSequenceId(0xC001);
    let src = c.stage((s0, s1), (seq, 1, 400_000), (355_080, 355_081), (0, 0));
    let ep = c.ep((s0, s1, s1), 0, 400_000, 100_000, src);
    let r = fin_cert(&verifier, exp_stage(s1, 400_000, seq, 1), ep).expect("intersect");
    assert_eq!(r.subject, c.sub);
    assert_eq!((r.norm_scale, r.work_den), (c.sc.norm_scale, c.sc.work_den));
    assert_eq!((r.terminal_time, r.endpoint_eta), (400_000, r.terminal_eta));
    assert_eq!(
        (r.comparator_terminal_state, r.reported_terminal_state),
        (s1, s1)
    );
    let signs = [
        r.rate_interval.sign,
        r.endpoint_interval.sign,
        r.intersected.sign,
    ];
    assert_eq!(signs, [ReadoutSign::Positive; 3]);
    assert!(r.intersected.lower >= r.rate_interval.lower);
    assert!(r.intersected.upper <= r.rate_interval.upper);
}

#[test]
fn control_b_exact_guide_terminal_mismatch_preserves_positive_rate_and_intersection() {
    let c = Ctx::new(0x4354_5242, 1_000_000, 1_000_000, 1_000_000);
    let (s0, s_ip, s_mid, s_bad) = (StateId(10), StateId(11), StateId(12), StateId(13));
    let mut v = c.verifier(s0, [1_000_000, 100_000, 5_000], 0);
    let slab = c.slab(
        (s0, s_ip),
        (0, 1_000_000),
        (0, 0, 1_000_000, 1_000_000),
        (4_564, 4_565),
    );
    push_cert(&mut v, slab).unwrap();

    let ep = c.direct(
        (s0, s_ip, s_mid),
        932_429,
        1_000_000,
        1_000_000,
        (-3_551, -3_550),
    );
    let err = OdeBridgeError::StateMismatch {
        expected: s_bad,
        actual: s_mid,
    };
    assert_eq!(fin_cert(&v, exp_direct(s_bad, 1_000_000), ep), Err(err));
    let r = fin_cert(&v, exp_direct(s_mid, 1_000_000), ep).unwrap();
    assert_eq!(
        (r.comparator_terminal_state, r.reported_terminal_state),
        (s_ip, s_mid)
    );
    assert_eq!((r.terminal_eta, r.endpoint_eta), (0, 932_429));
    let signs = [
        r.rate_interval.sign,
        r.endpoint_interval.sign,
        r.intersected.sign,
    ];
    assert_eq!(
        signs,
        [
            ReadoutSign::Positive,
            ReadoutSign::Unresolved,
            ReadoutSign::Positive
        ]
    );
    assert_eq!((r.intersected.lower, r.intersected.upper), (4_564, 4_565));
}

#[test]
fn inexact_stage_faraday_correction_shifts_overlapping_enclosure_and_refuses_disjoint() {
    use OdeBridgeError as E;
    let (c, fsub) = (Ctx::ctrl_c(9), SubjectId(999));
    let (s0, s1, fend) = (StateId(90), StateId(91), StateId(999));
    let (q1, q0) = (StageSequenceId(901), StageSequenceId(900));
    let mut v = c.verifier(s0, [100_000; 3], 0);
    let sl = c.slab(
        (s0, s1),
        (0, 100_000),
        (0, 10, 100_000, 1_000_000_000),
        (480_000, 500_000),
    );
    push_cert(&mut v, sl).unwrap();

    let (es, ds1) = (exp_stage(s1, 100_000, q1, 1), exp_direct(s1, 100_000));
    let mk = |src| c.ep((s0, s1, s1), 0, 100_000, 100_000, src);
    let st_src = c.stage(
        (s0, s1),
        (q1, 1, 100_000),
        (480_000, 480_000),
        (20_000, 20_000),
    );
    let EndpointHelicitySource::StageSumWithFaradayCorrection {
        stage_work: sw0,
        faraday_correction: fc0,
    } = st_src
    else {
        unreachable!()
    };
    type StageEdit = fn(&mut StageWorkEvidence, &mut FaradayCorrectionEvidence);
    let seq_e = E::StageSequenceMismatch {
        expected: q1,
        actual: q0,
    };
    let h0_e = E::InvalidStageHorizon {
        terminal_time: 100_000,
        stage_count: 0,
        initial_state: s0,
        reported_terminal_state: s1,
    };
    let sub_e = E::SubjectMismatch {
        expected: c.sub,
        actual: fsub,
    };
    let st_e = E::StateMismatch {
        expected: s1,
        actual: fend,
    };
    let cnt_e = E::StageCountMismatch {
        expected: 1,
        actual: 0,
    };
    let tm_e = E::TerminalTimeMismatch {
        expected: 100_000,
        actual: 50_000,
    };
    let cases: &[(ExpectedEndpoint, StageEdit, E)] = &[
        (
            exp_stage(s1, 100_000, q1, 0),
            |s, f| (s.stage_count, f.stage_count) = (0, 0),
            h0_e,
        ),
        (
            es,
            |_, f| (f.stage_sequence, f.lower, f.upper) = (StageSequenceId(900), 0, 0),
            seq_e,
        ),
        (
            es,
            |s, f| {
                (s.stage_sequence, f.stage_sequence, f.lower, f.upper) =
                    (StageSequenceId(900), StageSequenceId(900), 0, 0)
            },
            seq_e,
        ),
        (
            es,
            |s, f| (s.subject, f.subject) = (SubjectId(999), SubjectId(999)),
            sub_e,
        ),
        (es, |_, f| f.reported_terminal_state = StateId(999), st_e),
        (ds1, |_, _| {}, E::HelicitySourceMismatch),
        (
            es,
            |_, f| (f.stage_count, f.lower, f.upper) = (0, 0, 0),
            cnt_e,
        ),
        (
            es,
            |_, f| (f.lower, f.upper) = (20_001, 20_000),
            E::InvertedInterval,
        ),
        // P2 regression: stage records from a different positive horizon (50_000 != 100_000) fail closed.
        (
            es,
            |s, f| (s.total_duration, f.total_duration) = (50_000, 50_000),
            tm_e,
        ),
    ];
    for &(exp, edit, err) in cases {
        let (mut sw, mut fc) = (sw0, fc0);
        edit(&mut sw, &mut fc);
        let src = EndpointHelicitySource::StageSumWithFaradayCorrection {
            stage_work: sw,
            faraday_correction: fc,
        };
        assert_eq!(fin_cert(&v, exp, mk(src)), Err(err));
    }

    let out = fin_cert(&v, es, mk(st_src)).expect("corrected");
    // Exact radius: C_H * (E + ||z||) * eta = 0.1 * 0.2 * 1e-6 = 20 in 10^9 units.
    assert_eq!(out.intersected.sign, ReadoutSign::Positive);
    assert_eq!(
        (out.intersected.lower, out.intersected.upper),
        (499_980, 500_020)
    );
    // P2 regression: nonzero stage_count over zero horizon fails closed.
    let v0 = c.verifier(s0, [100_000; 3], 0);
    let z_src = c.stage((s0, s0), (q0, 1, 0), (0, 0), (0, 0));
    let z_ep = c.ep((s0, s0, s0), 0, 0, 100_000, z_src);
    let hz_e = E::InvalidStageHorizon {
        terminal_time: 0,
        stage_count: 1,
        initial_state: s0,
        reported_terminal_state: s0,
    };
    assert_eq!(fin_cert(&v0, exp_stage(s0, 0, q0, 1), z_ep), Err(hz_e));
    let bad_ep = c.direct((s0, s1, s1), 0, 100_000, 100_000, (-500_000, -500_000));
    assert_eq!(
        fin_cert(&v, ds1, bad_ep),
        Err(E::InconsistentReadoutIntervals)
    );
}

#[test]
fn forged_exponential_upper_bound_refuses_and_rolls_back() {
    let (c, s0, s1) = (Ctx::ctrl_c(11), StateId(110), StateId(111));
    let mut v = c.verifier(s0, [100_000; 3], 50);
    let snap = v.clone();
    let exp_e = Err(OdeBridgeError::InvalidExponentialCertificate);
    let mut bad = c.slab(
        (s0, s1),
        (0, 500_000),
        (1_000_000, 10, 100_000, 1_500_000_000),
        (100, 100),
    );
    assert_eq!(push_cert(&mut v, bad), exp_e);
    assert_eq!(v, snap);
    (bad.growth_alpha, bad.exp_ah_upper) = (0, 999_999_999);
    assert_eq!(push_cert(&mut v, bad), exp_e);
    assert_eq!(v, snap);
}

#[test]
fn subject_scale_time_mismatches_and_initial_eta_endpoint_widening() {
    use OdeBridgeError as E;
    let c = Ctx::new(77, 1_000, 1_000, 1_000);
    let (sub2, sc2) = (SubjectId(78), mk_scale(1_000, 2_000, 1_000));
    let (st0, st1, sto, st2) = (StateId(700), StateId(701), StateId(999), StateId(702));
    let mut v = c.verifier(st0, [1_000; 3], 100);
    assert_eq!(
        (
            v.subject(),
            v.scale(),
            v.initial_state(),
            v.frontier_state()
        ),
        (c.sub, c.sc, st0, st0)
    );
    assert_eq!(
        (v.current_time(), v.current_eta(), v.slab_count()),
        (0, 100, 0)
    );

    let base = c.slab((st0, st1), (0, 500), (0, 0, 1_000, 1_000), (1_000, 1_000));
    let bad_int = OdeSlabEvidence {
        comparator_integral_lower: 2_000,
        comparator_integral_upper: 2_000,
        ..base
    };
    assert_eq!(
        push_cap(&mut v, 1_000, base, bad_int),
        Err(E::UncertifiedSlab)
    );
    // P1 regression: slab certified on a smaller energy ball fails closed without mutating frontier.
    let snap = v.clone();
    let dom_e = E::InsufficientGrowthEnergyDomain {
        required_energy_cap: 1_000,
        certified_energy_cap: 999,
    };
    assert_eq!(push_cap(&mut v, 999, base, base), Err(dom_e));
    assert_eq!(v, snap);
    // Monotonicity: a larger certified energy domain still admits the slab.
    assert!(push_cap(&mut v.clone(), 1_500, base, base).is_ok());

    let st_e = |expected, actual| E::StateMismatch { expected, actual };
    let sc_e = |expected, actual| E::ScaleMismatch { expected, actual };
    let td_e = |expected_start, actual_start, actual_end| E::TimeDiscontinuity {
        expected_start,
        actual_start,
        actual_end,
    };
    let sub_e = E::SubjectMismatch {
        expected: c.sub,
        actual: sub2,
    };
    let tm_e = E::TerminalTimeMismatch {
        expected: 500,
        actual: 499,
    };
    let chk = |v: &mut OdeChainVerifier, edit: &dyn Fn(&mut OdeSlabEvidence), err| {
        let mut s = base;
        edit(&mut s);
        assert_eq!(push_cert(v, s), Err(err));
    };
    chk(&mut v, &|s| s.subject = sub2, sub_e);
    chk(&mut v, &|s| s.scale = sc2, sc_e(c.sc, sc2));
    chk(&mut v, &|s| s.prev_state = sto, st_e(st0, sto));
    chk(
        &mut v,
        &|s| (s.start_time, s.end_time) = (10, 510),
        td_e(0, 10, 510),
    );
    chk(&mut v, &|s| s.end_time = 501, td_e(0, 0, 501));

    push_cert(&mut v, base).expect("valid first slab");
    assert_eq!((v.current_time(), v.frontier_state()), (500, st1));
    chk(
        &mut v,
        &|s| (s.prev_state, s.end_state, s.start_time, s.end_time) = (sto, st2, 500, 1_000),
        st_e(st1, sto),
    );
    chk(&mut v, &|s| s.prev_state = st1, td_e(500, 0, 500));

    let ep = c.direct((st0, st1, st1), 0, 500, 1_000, (1_000, 1_000));
    let exp = exp_direct(st1, 500);
    let chk_ep = |edit: &dyn Fn(&mut EndpointHelicityEvidence), err| {
        let mut e = ep;
        edit(&mut e);
        assert_eq!(fin_cert(&v, exp, e), Err(err));
    };
    chk_ep(&|e| e.initial_state = sto, st_e(st0, sto));
    chk_ep(&|e| e.comparator_terminal_state = sto, st_e(st1, sto));
    chk_ep(&|e| e.scale = sc2, sc_e(c.sc, sc2));
    chk_ep(&|e| e.terminal_time = 499, tm_e);

    let r = fin_cert(&v, exp, ep).expect("valid finalization");
    assert_eq!(
        (r.endpoint_interval.lower, r.endpoint_interval.upper),
        (590, 1_410)
    );
}

#[test]
fn quadratic_i2_overflow_still_certifies_via_energy_rate_fallback() {
    let (s0, s1, s64) = (StateId(420), StateId(421), 1_u128 << 64);
    // P2 regression: unit scale/duration with r_in = 2^64 makes i2 = 2^128 unrepresentable,
    // so certification must rely genuinely on the energy-based fallback (L_q*(E+V)*I_1 = 2*2^64).
    let tube = kernel::advance_slab_tube(s64, 0, 0, 0, 1, 1, 0, 1_000_000, 1_000_000).unwrap();
    assert_eq!(
        (
            tube.eta_out,
            tube.i1_upper.and_then(kernel::limbs5_to_u128),
            tube.i2_upper
        ),
        (s64, Some(s64), None)
    );
    let c1 = Ctx::new(42, 1, 1, 1_000_000);
    let sl1 = c1.slab((s0, s1), (0, 1), (0, 0, 1, 1_000_000), (0, 0));
    let r1 = push_cert(&mut c1.verifier(s0, [1; 3], s64), sl1).expect("energy fallback");
    assert_eq!((r1.eta_out, r1.slab_rate_radius), (s64, 2 * s64));

    // P2 regression: widened phi2 defect integral must not fail on intermediate dh2_scaled = 2^128.
    let (s126, c_phi) = (1_u128 << 126, Ctx::new(42, 2, 1, 100));
    let sl_phi = c_phi.slab((s0, s1), (0, 4), (1, s126, 1, 274), (0, 0));
    let r_phi = push_cert(&mut c_phi.verifier(s0, [1; 3], 0), sl_phi).expect("widened phi2");
    assert_eq!(r_phi.slab_rate_radius, 3 * (1_u128 << 124));

    let c64 = Ctx::new(42, s64, 1, 1_000_000);
    for factor in [s64, s64 - 1] {
        let sl = c64.slab((s0, s1), (0, factor), (factor, 0, s64, 2_720_000), (0, 0));
        let r = push_cert(&mut c64.verifier(s0, [s64; 3], 0), sl).expect("2^64 growth slab");
        assert_eq!((r.eta_out, r.slab_rate_radius), (0, 0));
    }

    let (s127, c127) = (1_u128 << 127, Ctx::new(42, 1_u128 << 127, 1, 1_000_000));
    let mut v127 = c127.verifier(s0, [s127; 3], 0);
    let sl127 = c127.slab((s0, s0), (0, 1), (0, 0, s127, 1_000_000), (0, 0));
    push_cert(&mut v127, sl127).unwrap();
    let ep127 = c127.direct((s0, s0, s0), 0, 1, s127, (0, 0));
    let r127 = fin_cert(&v127, exp_direct(s0, 1), ep127).unwrap();
    assert_eq!((r127.intersected.lower, r127.intersected.upper), (0, 0));

    let sl0lq = c127.slab((s0, s1), (0, s127), (0, 0, s127, 1_000_000), (0, 0));
    let rz = push_cert(&mut c127.verifier(s0, [s127, 0, s127], s127), sl0lq).unwrap();
    assert_eq!((rz.slab_rate_radius, rz.eta_out), (0, s127));
    // P2 regression: wide I_1 = 9 * 2^125 (> u128::MAX) certifies both L_q == 0 (radius 0)
    // and L_q == S = 2^127 (exact energy-based radius ceil(9/2) = 5).
    let eta_big = 3 * s126;
    let sl_big = c127.slab((s0, s1), (0, eta_big), (0, 0, s127, 1_000_000), (0, 0));
    let rz_big = push_cert(&mut c127.verifier(s0, [s127, 0, s127], eta_big), sl_big).unwrap();
    assert_eq!((rz_big.slab_rate_radius, rz_big.eta_out), (0, eta_big));
    let rn_big = push_cert(&mut c127.verifier(s0, [s127; 3], eta_big), sl_big).unwrap();
    assert_eq!((rn_big.slab_rate_radius, rn_big.eta_out), (5, eta_big));

    // P2 regression: S = 2^127 with E = V = L_q = C_H = eta_0 = h = S certifies exact radius 2 and endpoint radius 5.
    let mut vs127 = c127.verifier(s0, [s127; 3], s127);
    let rs127 = push_cert(&mut vs127, sl0lq).expect("2^127 widened cap sums must not overflow");
    assert_eq!((rs127.slab_rate_radius, rs127.eta_out), (2, s127));
    let eps127 = c127.direct((s0, s1, s1), 0, s127, s127, (0, 0));
    let fs127 = fin_cert(&vs127, exp_direct(s1, s127), eps127).expect("2^127 endpoint");
    assert_eq!(
        (fs127.rate_interval.lower, fs127.rate_interval.upper),
        (-2, 2)
    );
    assert_eq!(
        (fs127.endpoint_interval.lower, fs127.endpoint_interval.upper),
        (-5, 5)
    );

    let ce64 = Ctx::new(42, 1, 1, s64);
    let mut ve64 = ce64.verifier(s0, [1; 3], 0);
    let re64 = push_cert(
        &mut ve64,
        ce64.slab((s0, s1), (0, 1), (1, 1, 1, 3 * s64), (0, 0)),
    )
    .expect("exp_scale = 2^64 slab");
    assert_eq!((re64.frontier_time, re64.eta_out), (1, 2));

    // P2 regression: cap words one tick above 2^64 with nonzero error certify via widened quotients.
    let p64 = s64 + 1;
    let mut vp = c64.verifier(s0, [p64; 3], p64);
    let slp = c64.slab((s0, s1), (0, s64), (0, 0, p64, 1_000_000), (0, 0));
    let rp = push_cert(&mut vp, slp).expect("2^64 + 1 caps");
    assert_eq!((rp.slab_rate_radius, rp.eta_out), (3, p64));
    let epp = c64.direct((s0, s1, s1), 0, s64, p64, (0, 0));
    let fp = fin_cert(&vp, exp_direct(s1, s64), epp).expect("2^64 + 1 endpoint");
    assert_eq!((fp.rate_interval.lower, fp.rate_interval.upper), (-3, 3));
}

#[test]
fn earlier_frontier_same_state_refuses_and_two_slab_chain_accumulates_radius_jump_and_readouts() {
    use OdeBridgeError as E;
    let c = Ctx::new(77, 1_000, 1_000, 1_000_000);
    let (s0, s1, s2, so) = (StateId(770), StateId(771), StateId(772), StateId(999));
    let mut v = c.verifier(s0, [1_000; 3], 0);
    let z_ep = c.direct((s0, s0, s0), 0, 0, 1_000, (0, 0));
    let tm_e = E::TerminalTimeMismatch {
        expected: 200,
        actual: 0,
    };
    assert_eq!(fin_cert(&v, exp_direct(s0, 200), z_ep), Err(tm_e));
    // P2 regression: Direct finalization at T = 0 refuses distinct initial and reported states.
    let z_bad = c.direct((s0, s0, s1), 5, 0, 1_000, (0, 0));
    assert_eq!(
        fin_cert(&v, exp_direct(s1, 0), z_bad),
        Err(E::StateMismatch {
            expected: s0,
            actual: s1
        })
    );

    let mut zv = c.verifier(s0, [1_000; 3], 0);
    let zsl = c.slab((s0, s1), (0, 100), (0, 0, 1_000, 1_000_000), (0, 2));
    push_cert(&mut zv, zsl).unwrap();
    // P2 regression: positive-duration return to initial_state collapses [0, i128::MAX] + [0, 1] -> [0, 0].
    let mut ret_zv = c.verifier(s0, [1_000; 3], 0);
    push_cert(
        &mut ret_zv,
        c.slab((s0, s0), (0, 100), (0, 0, 1_000, 1_000_000), (0, 0)),
    )
    .unwrap();
    let rseq = StageSequenceId(7702);
    let ovf_src = c.stage((s0, s0), (rseq, 1, 100), (0, i128::MAX), (0, 1));
    let ovf_ep = c.ep((s0, s0, s0), 0, 100, 1_000, ovf_src);
    let ovf_done =
        fin_cert(&ret_zv, exp_stage(s0, 100, rseq, 1), ovf_ep).expect("widened zero check");
    assert_eq!(
        (ovf_done.intersected.lower, ovf_done.intersected.upper),
        (0, 0)
    );
    let c_ep = c.direct((s0, s1, s1), 0, 100, 1_000, (0, 0));
    let f_ep = c.direct((s0, s1, s1), 0, 100, 1_000, (1, 1));
    let cert_ep = EndpointCertification { endpoint: c_ep };
    assert_eq!(
        zv.finalize(exp_direct(s1, 100), &cert_ep, f_ep),
        Err(E::UncertifiedEndpoint)
    );
    let mut bad_start = c_ep;
    bad_start.helicity_source = c.direct_src(so, s1, (1, 1));
    let st_e = E::StateMismatch {
        expected: s0,
        actual: so,
    };
    assert_eq!(fin_cert(&zv, exp_direct(s1, 100), bad_start), Err(st_e));

    let base = c.slab(
        (s0, s1),
        (0, 100),
        (0, 100, 1_000, 1_000_000),
        (1_000, 1_000),
    );
    let r1 = push_cert(&mut v, base).expect("slab 1");
    assert_eq!((r1.eta_out, r1.slab_count), (10, 1));

    let slab2 = OdeSlabEvidence {
        prev_state: s1,
        end_state: s2,
        start_time: 100,
        end_time: 200,
        seam_jump: 5,
        comparator_integral_lower: -300,
        comparator_integral_upper: -300,
        ..base
    };
    let mut loop_v = v.clone();
    let mut ret = slab2;
    ret.end_state = s0;
    push_cert(&mut loop_v, ret).expect("return slab");
    let ret_ep = c.direct((s0, s0, s0), 0, 200, 1_000, (700, 700));
    assert_eq!(
        fin_cert(&loop_v, exp_direct(s0, 200), ret_ep),
        Err(E::InconsistentReadoutIntervals)
    );

    let r2 = push_cert(&mut v, slab2).expect("slab 2");
    assert_eq!((r2.eta_out, r2.slab_count), (25, 2));
    assert!(r2.slab_rate_radius > r1.slab_rate_radius);

    let seq = StageSequenceId(7701);
    let s_src = c.stage((s0, s2), (seq, 1, 200), (700, 700), (0, 0));
    let ep2 = c.ep((s0, s2, s2), 0, 200, 1_000, s_src);
    let done = fin_cert(&v, exp_stage(s2, 200, seq, 1), ep2).unwrap();
    let rad = (r1.slab_rate_radius + r2.slab_rate_radius) as i128;
    assert_eq!((done.slab_count, done.terminal_eta), (2, 25));
    assert_eq!(
        (done.rate_interval.lower, done.rate_interval.upper),
        (700 - rad, 700 + rad)
    );
}

#[test]
fn guide_resolvent_step_exact_and_refusal() {
    assert_eq!(guide_resolvent_step(10, 3, 1, nz64(4)), Ok(21));
    assert_eq!(
        guide_resolvent_step(10, 3, 4, nz64(4)),
        Err(OdeBridgeError::NotContractive)
    );
    let (rho, d18, half) = (
        10_u128.pow(21),
        nz64(10_u64.pow(18)),
        500_000_000_000_000_000,
    );
    assert_eq!(guide_resolvent_step(rho, 0, 1, nz64(2)), Ok(3 * rho));
    assert_eq!(guide_resolvent_step(rho, 0, half, d18), Ok(3 * rho));
    assert!(guide_resolvent_step(rho, 0, half + 1, d18).is_ok());
}

#[test]
fn spectral_tail_tiers_distinguish_k_inverse_and_k_inverse_squared() {
    use OdeBridgeError as E;
    let s9 = 1_000_000_000_u64;
    let (b10, b_large, b_two, b1, b_s9, b_max) = (
        bind_tail(10, 1, 1),
        bind_tail(10_000_000, 1_000_000, 1_000_000),
        bind_tail(8, 1, 100),
        bind_tail(1, 1, 1),
        bind_tail(s9, s9, s9),
        bind_tail(u64::MAX, 1, 1),
    );
    let reduced_t2 = t2(b1, 1, 1, 1, 1);
    let fixed_t2 = t2(b_s9, s9, s9, s9, s9);
    for (b, rec, fail_r, pass_r) in [
        (b10, t1(b10, 2, 30, 1, 2, 3), 1, 2),
        (b10, t2(b10, 5, 400, 5, 4), 1, 2),
        (b10, t3(b10, 4, 8, 150, 2, 3), 4, 5),
        (
            b_large,
            t2(b_large, 1_000_000, 100_000_000, 1_000_000, 1_000_000),
            1_154_700,
            1_154_701,
        ),
        (b_two, t1(b_two, 1, 2, 1, 1, 1), 28, 29),
        (b_s9, fixed_t2, 1_154_700_538, 1_154_700_539),
        (b_s9, t3(b_s9, s9, s9, s9, s9, s9), 4 * s9 - 1, 4 * s9),
    ] {
        assert_eq!(tail_cert(b, rec, fail_r), Err(E::InsufficientTailRadius));
        assert_eq!(tail_cert(b, rec, pass_r), Ok(()));
    }
    let c_r2 = SpectralTailCertification {
        projector_band: RetainedProjectorBand::ExactCutoffInclusive,
        record: reduced_t2,
    };
    let inv2 = SpectralDecayOrder::InverseSquare;
    let err_u = verify_spectral_tail_radius(b1, inv2, &c_r2, t2(b1, 1, 0, 1, 1), 0);
    assert_eq!(err_u, Err(E::UncertifiedSpectralTail));
    // P2 regression: identity/oversized mask retaining modes above K with b_far = 0 fails closed.
    let id_mask_rec = t3(b1, 1, 0, 1, 1, 1);
    let id_mask_cert = SpectralTailCertification {
        projector_band: RetainedProjectorBand::GapOnlyOversizedMask,
        record: id_mask_rec,
    };
    assert_eq!(
        verify_spectral_tail_radius(b1, inv2, &id_mask_cert, id_mask_rec, 3),
        Err(E::NonCanonicalCutoffProjector)
    );
    // P2 regression: first-difference fallback passes Any but fails closed when InverseSquare is required.
    let fb_rec = t1(b10, 2, 30, 1, 2, 3);
    assert_eq!(
        tail_cert_ord(b10, SpectralDecayOrder::Any, fb_rec, 2),
        Ok(())
    );
    assert_eq!(
        tail_cert_ord(b10, inv2, fb_rec, 2),
        Err(E::InsufficientSpectralDecayOrder)
    );
    assert_eq!(tail_cert_ord(b1, inv2, reduced_t2, 2), Ok(()));
    let noncomm = t3_p(b1, FarBlockPartition::GapOnlyUncommuted, [1, 60, 2, 1, 1]);
    assert_eq!(
        tail_cert(b1, noncomm, 126),
        Err(E::NonCommutingFarBlockSplit)
    );
    assert_eq!(
        tail_cert(b_two, t1(b_two, 1, 2, 1, 1, 1), 20),
        Err(E::InsufficientTailRadius)
    );
    assert_eq!(tail_cert(b1, reduced_t2, 2), Ok(()));
    assert_eq!(tail_cert(bind_tail(1, 1, s9), fixed_t2, 2 * s9), Ok(()));
    let mut b_unit = b1;
    (b_unit.terminal_time, b_unit.time_scale) = (1, nz128(1));
    assert_eq!(tail_cert(b_unit, reduced_t2, 2), Ok(()));

    let mut b_clk = b1;
    b_clk.time_scale = nz128(1);
    let h_err = |et, es, at, asc| E::SpectralHorizonMismatch {
        expected_time: et,
        expected_scale: nz128(es),
        actual_time: at,
        actual_scale: nz128(asc),
    };
    let clk_err = tail_cert(b_clk, reduced_t2, 2).expect_err("clock scale mismatch");
    assert_eq!(clk_err, h_err(1_000, 1, 1_000, 1_000));
    assert!(clk_err.to_string().contains("1000/1 != 1000/1000"));
    let chk_b = |edit: fn(&mut SpectralTailBinding), err| {
        let mut b = b1;
        edit(&mut b);
        assert_eq!(tail_cert(b, reduced_t2, 2), Err(err));
    };
    let d_e = E::HelicityDenominatorMismatch {
        expected: nz64(100),
        actual: nz64(1),
    };
    let p_e = E::ProjectorMismatch {
        expected: ProjectorId(2),
        actual: ProjectorId(1),
    };
    let s_e = E::SubjectMismatch {
        expected: SubjectId(46),
        actual: SubjectId(45),
    };
    let tr_e = E::TrajectoryMismatch {
        expected: TrajectoryId(451),
        actual: TrajectoryId(450),
    };
    chk_b(|b| b.helicity_den = nz64(100), d_e);
    chk_b(|b| b.projector = ProjectorId(2), p_e);
    chk_b(|b| b.subject = SubjectId(46), s_e);
    // P1 regression: certificate from another trajectory with the same subject and horizon fails closed.
    chk_b(|b| b.trajectory = TrajectoryId(451), tr_e);
    chk_b(
        |b| b.terminal_time = 2_000,
        h_err(2_000, 1_000, 1_000, 1_000),
    );
    chk_b(|b| b.k_num = nz64(2), E::CutoffMismatch);
    for rec in [t2(b_max, 1, 1, 1, 1), t1(b_max, 1, 1, u64::MAX, 1, 1)] {
        assert_eq!(tail_cert(b_max, rec, 1), Ok(()));
        assert_eq!(tail_cert(b_max, rec, u64::MAX), Ok(()));
    }
}

#[test]
fn small_positive_growth_and_independent_energy_branch_fallback() {
    let (s0, s1) = (StateId(500), StateId(501));
    let (s9, s12, s15) = (10_u128.pow(9), 10_u128.pow(12), 10_u128.pow(15));
    let c = Ctx::new(0x5048_4932, s12, s9, s9);
    let mut small = c.slab((s0, s1), (0, s9), (1, 0, s12, s9 + 5), (100, 100));
    let run = |cx: Ctx, cap, e, sl| push_cert(&mut cx.verifier(s0, [cap; 3], e), sl).unwrap();
    let r0 = run(c, s12, 0, small);
    assert_eq!((r0.eta_out, r0.slab_rate_radius), (0, 0));
    small.defect_delta = 1_000;
    assert!((101..=105).contains(&run(c, s12, 100, small).eta_out));

    let (fc, hc) = (
        Ctx::new(0x5048_4932, s15, s9, s9),
        Ctx::new(0x5048_4932, s15, s12, s9),
    );
    let eta = 160_000_000_000_000;
    let mut fine = fc.slab((s0, s1), (0, s15), (0, 0, s15, s9), (0, 0));
    assert_eq!(run(fc, s15, eta, fine).slab_rate_radius, 320_000_000);
    fine.scale = hc.sc;
    assert_eq!(run(hc, s15, eta, fine).slab_rate_radius, 320_000_000_000);
    let ep_r = kernel::endpoint_helicity_radius(s15, s15, s15, eta, s15, s12);
    assert_eq!(ep_r, Some(320_000_000_000));
}

proptest! {
    #[test]
    fn exp_upper_certificate_is_always_sound(x_scaled in 0_u128..=1_000_000_u128, candidate in 0_u128..=3_000_000_u128) {
        let scale = 1_000_000_u128;
        if kernel::verify_exp_upper_unit(x_scaled, candidate, scale).expect("no overflow") {
            prop_assert!((candidate as f64) / (scale as f64) >= ((x_scaled as f64) / (scale as f64)).exp() - 1e-12);
        }
    }

    #[test]
    fn advance_slab_tube_encloses_exact_analytic_solution(r_in in 0_u128..500, jump_in in 0_u128..500, alpha in 0_u128..1_000, delta in 0_u128..500, h in 1_u128..1_000) {
        let (s, exp_scale) = (1_000_u128, 1_000_000_u128);
        let x_scaled = kernel::scale_unit_growth(alpha, h, s, exp_scale).expect("unit growth");
        let x = ((alpha as f64) * (h as f64)) / ((s as f64) * (s as f64));
        let exp_ah = ((x.exp() * (exp_scale as f64)).ceil() as u128).max(exp_scale) + 5;
        let out = kernel::advance_slab_tube(r_in, jump_in, alpha, delta, h, s, x_scaled, exp_ah, exp_scale).unwrap();
        let [r0, d, hf] = [r_in + jump_in, delta, h].map(|v| (v as f64) / (s as f64));
        let (true_eta, true_i1, true_i2) = if alpha == 0 {
            (r0 + d * hf, r0 * hf + 0.5 * d * hf * hf, r0 * r0 * hf + r0 * d * hf * hf + d * d * hf * hf * hf / 3.0)
        } else {
            let a = (alpha as f64) / (s as f64);
            let ex = (a * hf).exp();
            let phi1 = (ex - 1.0) / (a * hf);
            let phi2 = (phi1 - 1.0) / (a * hf);
            let (n, dt) = (32_usize, hf / 32.0);
            let mut sum = 0.0_f64;
            for k in 0..=n {
                let t = (k as f64) * dt;
                let et = r0 * (a * t).exp() + d * t * if t == 0.0 { 1.0 } else { ((a * t).exp() - 1.0) / (a * t) };
                let w = if k == 0 || k == n { 1.0 } else if k % 2 == 1 { 4.0 } else { 2.0 };
                sum += w * et * et;
            }
            (r0 * ex + d * hf * phi1, r0 * hf * phi1 + d * hf * hf * phi2, sum * dt / 3.0)
        };
        prop_assert!((out.eta_out as f64) / (s as f64) + 1e-9 >= true_eta);
        prop_assert!((out.i1_upper.and_then(kernel::limbs5_to_u128).expect("small inputs fit") as f64) / (s as f64) + 1e-9 >= true_i1);
        prop_assert!((out.i2_upper.expect("small inputs fit") as f64) / (s as f64) + 1e-9 >= true_i2);
    }

    #[test]
    fn energy_aware_rate_radius_never_exceeds_either_branch(l_q in 0_u128..1_000, e_cap in 0_u128..1_000, v_cap in 0_u128..1_000, i1 in 0_u128..1_000, i2 in 0_u128..1_000) {
        let (s, wd) = (100_u128, 1_000_u128);
        let rad = kernel::energy_aware_rate_radius(l_q, e_cap, v_cap, [i1 as u64, (i1 >> 64) as u64, 0, 0, 0], Some(i2), s, wd).unwrap();
        let [l, e, v, a, b] = [l_q, e_cap, v_cap, i1, i2].map(|x| (x as f64) / (s as f64));
        let exact_min = (l * (2.0 * v * a + b)).min(l * (e + v) * a);
        let got = (rad as f64) / (wd as f64);
        prop_assert!(got + 1e-9 >= exact_min && got <= exact_min + (1.0 / (wd as f64)) + 1e-9);
    }

    #[test]
    fn guide_resolvent_is_monotone_in_rho_and_defect(rho1 in 0_u128..10_000, rho2 in 0_u128..10_000, d1 in 0_u128..10_000, d2 in 0_u128..10_000, c_num in 0_u64..99) {
        let ((r_lo, r_hi), (d_lo, d_hi)) = ((rho1.min(rho2), rho1.max(rho2)), (d1.min(d2), d1.max(d2)));
        prop_assert!(guide_resolvent_step(r_lo, d_lo, c_num, nz64(100)).unwrap() <= guide_resolvent_step(r_hi, d_hi, c_num, nz64(100)).unwrap());
    }

    #[test]
    fn far_block_and_second_power_bounds_are_monotone_in_radius(c0 in 0_u64..50, b_far in 0_u64..50, budget in 0_u64..50, k_num in 1_u64..20, r1 in 0_u64..200, r2 in 0_u64..200) {
        let (r_lo, r_hi, binding) = (r1.min(r2), r1.max(r2), bind_tail(k_num, 1, 10));
        for rec in [t3(binding, c0, b_far, budget, 10, 5), t2(binding, c0, budget, 10, 5)] {
            if tail_cert(binding, rec, r_lo).is_ok() { prop_assert!(tail_cert(binding, rec, r_hi).is_ok()); }
        }
    }
}

/// Little-endian limbs with a random number of low bits set at random.
fn limbs<const N: usize>() -> impl Strategy<Value = [u64; N]> {
    (prop::array::uniform::<_, N>(any::<u64>()), 0..=64 * N).prop_map(|(mut a, bits)| {
        for (i, limb) in a.iter_mut().enumerate() {
            let keep = bits.saturating_sub(64 * i).min(64);
            *limb &= u64::MAX.checked_shr(64 - keep as u32).unwrap_or(0);
        }
        a
    })
}

fn check_ceil_div<const N: usize, const D: usize, const R: usize, const Q: usize>(
    lhs: [u64; N],
    den: [u64; D],
) {
    let big = |a: &[u64]| {
        BigUint::from_slice(
            &a.iter()
                .flat_map(|&x| [x as u32, (x >> 32) as u32])
                .collect::<Vec<_>>(),
        )
    };
    let quotient = kernel::ceil_div_limbs::<N, D, R, Q>(lhs, den);
    let den = big(&den);
    if den == BigUint::ZERO {
        assert_eq!(quotient, None);
        return;
    }
    let exact = (big(&lhs) + &den - 1_u8) / den;
    let expected = (exact.bits() <= 64 * Q as u64).then_some(exact);
    assert_eq!(quotient.map(|q| big(&q)), expected);
}

proptest! {
    #[test]
    fn ceil_div_limbs_matches_integer_division(
        a in limbs::<8>(), b in limbs::<6>(), c in limbs::<4>(), d in limbs::<5>(), e in limbs::<1>(),
    ) {
        check_ceil_div::<8, 6, 7, 2>(a, b);
        check_ceil_div::<8, 6, 7, 5>(a, b);
        check_ceil_div::<6, 4, 5, 2>(b, c);
        check_ceil_div::<5, 1, 2, 2>(d, e);
        check_ceil_div::<8, 6, 7, 2>([0; 8], b);
        check_ceil_div::<8, 6, 7, 2>(a, [0; 6]);
    }
}
