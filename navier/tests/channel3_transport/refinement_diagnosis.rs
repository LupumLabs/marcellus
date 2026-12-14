//! Original, held-force and exact-frozen target checks for the two probes.
use super::*;
use std::cmp::Ordering;

struct Targets {
    stages: Vec<StageResiduals>,
    frozen: Vec<exact::Maximum>,
    formation: Vec<exact::Maximum>,
    variation: Vec<exact::Maximum>,
    rhs_rounding: Option<Vec<exact::Maximum>>,
    reserved_primitives: u64,
}
fn targets(
    g: Grid,
    input: &Record,
    current: &Record,
    previous: [&[f64]; 2],
    rhs: Option<&Record>,
    h: &mut Harness,
    rows: &mut Rows,
) -> Targets {
    let start = h.exact.counts().0;
    let mut row_primitives = 0;
    let velocity = [
        current["stage0_u"].as_slice(),
        current["stage1_u"].as_slice(),
    ];
    let dt = input["times"][3];
    let alpha = h.exact.word(dt).integer(2);
    let mut out = Targets {
        stages: Vec::with_capacity(2),
        frozen: Vec::with_capacity(2),
        formation: Vec::with_capacity(2),
        variation: Vec::with_capacity(2),
        rhs_rounding: rhs.map(|_| Vec::with_capacity(2)),
        reserved_primitives: 0,
    };
    for stage in 0..2 {
        let u = velocity[stage];
        let p = &current[&format!("stage{stage}_p")];
        assert_eq!(p[0], 0.0);
        let old = &input["source_u"];
        let force = &input[&format!("force{stage}")];
        let effective = &current[&format!("stage{stage}_effective_f")];
        let w = previous[stage];
        let native = &current[&format!("stage{stage}_native_r")];
        let mut nl = exact::Maximum::new(alpha.copy());
        let mut actual = exact::Maximum::new(alpha.copy());
        let mut frozen = exact::Maximum::new(alpha.copy());
        let mut formation = exact::Maximum::new(h.exact.word(1.0));
        let mut variation = exact::Maximum::new(h.exact.word(1.0));
        let mut rounding = exact::Maximum::new(alpha.copy());
        let (mut discrepancy, mut face) = (0.0_f64, 0);
        g.each(|k, a, q| {
            h.rows(1);
            let before = h.exact.counts().0;
            let n = observer::exact_numerator(
                ChannelMethod3::RadauIIA,
                old[k],
                &velocity,
                stage,
                k,
                &h.exact,
            );
            let s = g.exact_spatial(u, p, a, q, &h.exact, false);
            // Only C(W) is used. Its value does not depend on this pressure.
            let prior = g.exact_spatial(w, p, a, q, &h.exact, false);
            let hn = observer::exact_h(&n, &s, force[k], &alpha, &h.exact);
            let linear = s
                .viscous
                .copy()
                .neg()
                .add(&s.gradient)
                .sub(&h.exact.word(effective[k]));
            let ha = n.add(&alpha.mul(&linear));
            let epsilon = h
                .exact
                .word(effective[k])
                .sub(&h.exact.word(force[k]))
                .add(&prior.convection);
            let frozen_spatial = s
                .viscous
                .copy()
                .neg()
                .add(&s.gradient)
                .sub(&h.exact.word(force[k]))
                .add(&prior.convection);
            let hf = n.add(&alpha.mul(&frozen_spatial));
            assert!(hf.sub(&ha).sub(&alpha.mul(&epsilon)).is_zero());
            let change = s.convection.sub(&prior.convection);
            let d = observer::discrepancy(native[k], hn.quotient(&alpha));
            if d > discrepancy {
                discrepancy = d;
                face = k;
            }
            let _ = ha.quotient(&alpha);
            let _ = hf.quotient(&alpha);
            if let Some(rhs) = rhs {
                rounding.update(
                    h.exact
                        .word(rhs[&format!("stage{stage}_momentum_rhs")][k])
                        .add(&ha),
                    k,
                );
            }
            nl.update(hn, k);
            actual.update(ha, k);
            frozen.update(hf, k);
            formation.update(epsilon, k);
            variation.update(change, k);
            rows.momentum += 1;
            let spent = h.exact.counts().0 - before;
            row_primitives += spent;
            assert!(spent <= 1024, "three-target row primitive bound");
        });
        let before = h.exact.counts().0;
        let d = continuity(g, u, Some(&current[&format!("stage{stage}_native_d")]), h);
        let continuity_primitives = h.exact.counts().0 - before;
        assert!(continuity_primitives <= 52 * g.n as u64);
        row_primitives += continuity_primitives;
        rows.stage_continuity += d.rows;
        h.rows(1);
        let native_d_at_exact_max = current[&format!("stage{stage}_native_d")][d.maximum.face];
        out.stages.push(StageResiduals {
            nonlinear: nl,
            linear: actual,
            continuity: d,
            native_discrepancy: discrepancy,
            native_face: face,
            native_d_at_exact_max,
        });
        out.frozen.push(frozen);
        out.formation.push(formation);
        out.variation.push(variation);
        if let Some(values) = &mut out.rhs_rounding {
            values.push(rounding);
        }
    }
    out.reserved_primitives = h.exact.counts().0 - start - row_primitives;
    out
}
fn report_targets(out: &mut impl Write, iteration: usize, values: &Targets) -> io::Result<()> {
    report(out, iteration, &values.stages)?;
    for stage in 0..2 {
        writeln!(
            out,
            "TARGET iteration={iteration} stage={stage} exact_frozen={} exact_frozen_rne={:.17e} formation_acceleration={} variation_acceleration={} rhs_rounding_equivalent_acceleration={}",
            values.frozen[stage].description(),
            values.frozen[stage].readout(),
            values.formation[stage].description(),
            values.variation[stage].description(),
            values.rhs_rounding.as_ref().map_or_else(
                || "not-assessed".to_owned(),
                |values| values[stage].description()
            )
        )?;
    }
    Ok(())
}
fn outward_magnitude(value: &exact::D, h: &mut Harness) -> f64 {
    let one = h.exact.word(1.0);
    let rounded = value.quotient(&one).abs();
    assert!(rounded.is_finite(), "update error bound representation");
    let upper = if value.abs_cmp(&h.exact.word(rounded)) == Ordering::Greater {
        rounded.next_up()
    } else {
        rounded
    };
    assert!(upper.is_finite());
    upper
}
struct StoredUpdate {
    u: [f64; 2],
    p: [f64; 2],
    changed: [usize; 2],
    momentum_bound: Vec<exact::D>,
    continuity_bound: Vec<exact::D>,
    composer_primitives: u64,
}
fn stored_update(
    g: Grid,
    raw: &Record,
    delta: &Record,
    refined: &Record,
    dt: f64,
    h: &mut Harness,
) -> StoredUpdate {
    let mut r = StoredUpdate {
        u: [0.0; 2],
        p: [0.0; 2],
        changed: [0; 2],
        momentum_bound: Vec::with_capacity(2),
        continuity_bound: Vec::with_capacity(2),
        composer_primitives: 0,
    };
    for stage in 0..2 {
        for (kind, count) in [("u", g.m), ("p", g.n)] {
            let a = &raw[&format!("stage{stage}_{kind}")];
            let d = &delta[&format!("stage{stage}_delta_{kind}")];
            let b = &refined[&format!("stage{stage}_{kind}")];
            for k in 0..count {
                h.rows(1);
                let before = h.exact.counts().0;
                let e = h
                    .exact
                    .word(b[k])
                    .sub(&h.exact.word(a[k]))
                    .sub(&h.exact.word(d[k]));
                let bound = outward_magnitude(&e, h);
                if kind == "u" {
                    r.u[stage] = r.u[stage].max(bound);
                } else {
                    r.p[stage] = r.p[stage].max(bound);
                }
                r.changed[stage] += usize::from(a[k].to_bits() != b[k].to_bits());
                assert!(
                    h.exact.counts().0 - before <= 64,
                    "stored update primitive bound"
                );
            }
        }
    }
    // Positive row-sum bounds, in separate physical momentum and D units.
    let before = h.exact.counts().0;
    let alpha = h.exact.word(dt).integer(2);
    let rate = h
        .exact
        .word(g.rates[0])
        .add(&h.exact.word(g.rates[1]))
        .add(&h.exact.word(g.rates[2]))
        .integer(4);
    let gradient = h
        .exact
        .word(g.inv.into_iter().fold(0.0_f64, f64::max))
        .integer(2);
    let divergence = h
        .exact
        .word(g.inv[0])
        .add(&h.exact.word(g.inv[1]))
        .add(&h.exact.word(g.inv[2]))
        .integer(2);
    for stage in 0..2 {
        let temporal = if stage == 0 {
            h.exact.word(r.u[0]).integer(3).add(&h.exact.word(r.u[1]))
        } else {
            h.exact
                .word(r.u[0])
                .integer(9)
                .add(&h.exact.word(r.u[1]).integer(5))
        };
        let spatial = rate
            .mul(&h.exact.word(r.u[stage]))
            .add(&gradient.mul(&h.exact.word(r.p[stage])));
        r.momentum_bound.push(temporal.add(&alpha.mul(&spatial)));
        r.continuity_bound
            .push(divergence.mul(&h.exact.word(r.u[stage])));
    }
    r.composer_primitives = h.exact.counts().0 - before;
    assert!(
        r.composer_primitives <= 256,
        "update bound composer primitives"
    );
    r
}

fn rhs_schema(g: Grid) -> Vec<(&'static str, usize)> {
    vec![
        ("stage0_momentum_rhs", g.m),
        ("stage0_divergence_rhs", g.n),
        ("stage1_momentum_rhs", g.m),
        ("stage1_divergence_rhs", g.n),
    ]
}
fn delta_schema(g: Grid) -> Vec<(&'static str, usize)> {
    vec![
        ("stage0_delta_u", g.m),
        ("stage0_delta_p", g.n),
        ("stage1_delta_u", g.m),
        ("stage1_delta_p", g.n),
    ]
}

#[derive(Clone, Copy)]
enum Field<'a> {
    Stored(&'a [f64]),
    Update {
        raw: &'a [f64],
        delta: &'a [f64],
        refined: &'a [f64],
    },
}
impl Field<'_> {
    fn at(self, k: usize, w: &exact::Work) -> exact::D {
        match self {
            Self::Stored(values) => w.word(values[k]),
            Self::Update {
                raw,
                delta,
                refined,
            } => w
                .word(refined[k])
                .sub(&w.word(raw[k]))
                .sub(&w.word(delta[k])),
        }
    }
    fn neighbor(self, g: Grid, a: usize, q: [isize; 3], w: &exact::Work) -> exact::D {
        if q[1] < 0 || q[1] >= (g.shape[1] - usize::from(a == 1)) as isize {
            return w.word(0.0);
        }
        let q = [
            q[0].rem_euclid(g.shape[0] as isize) as usize,
            q[1] as usize,
            q[2].rem_euclid(g.shape[2] as isize) as usize,
        ];
        self.at(g.face(a, q), w)
    }
}

// Linear coordinate rows also accept exact derived update errors. No exact
// field array or additional whole-grid K(update_error) pass is retained.
fn linear_spatial(
    g: Grid,
    u: Field<'_>,
    p: Field<'_>,
    a: usize,
    q: [usize; 3],
    w: &exact::Work,
) -> (exact::D, exact::D) {
    let k = g.face(a, q);
    let mut viscous = w.word(0.0);
    for b in 0..3 {
        let mut back = q.map(|v| v as isize);
        let mut ahead = back;
        back[b] -= 1;
        ahead[b] += 1;
        let low = if a != 1 && b == 1 && q[1] == 0 {
            u.at(k, w).neg()
        } else {
            u.neighbor(g, a, back, w)
        };
        let high = if a != 1 && b == 1 && q[1] + 1 == g.shape[1] {
            u.at(k, w).neg()
        } else {
            u.neighbor(g, a, ahead, w)
        };
        let second = high.add(&low).add(&u.at(k, w).integer(-2));
        viscous = viscous.add(&second.mul(&w.word(g.rates[b])));
    }
    let mut next = q;
    next[a] = (next[a] + 1) % g.shape[a];
    let gradient = p
        .at(g.cell(next), w)
        .sub(&p.at(g.cell(q), w))
        .mul(&w.word(g.inv[a]));
    (viscous, gradient)
}
#[allow(clippy::too_many_arguments)]
fn linear_k(
    g: Grid,
    u: [Field<'_>; 2],
    p: Field<'_>,
    stage: usize,
    a: usize,
    q: [usize; 3],
    alpha: &exact::D,
    w: &exact::Work,
) -> exact::D {
    let k = g.face(a, q);
    let [b0, b1] = [[3, 1], [-9, 5]][stage];
    let temporal = u[0].at(k, w).integer(b0).add(&u[1].at(k, w).integer(b1));
    let (viscous, gradient) = linear_spatial(g, u[stage], p, a, q, w);
    temporal.add(&alpha.mul(&gradient.sub(&viscous)))
}
fn field_divergence(g: Grid, u: Field<'_>, q: [usize; 3], w: &exact::Work) -> exact::D {
    let q = q.map(|v| v as isize);
    let mut result = w.word(0.0);
    for a in 0..3 {
        let mut back = q;
        back[a] -= 1;
        let jump = u.neighbor(g, a, q, w).sub(&u.neighbor(g, a, back, w));
        result = result.add(&jump.mul(&w.word(g.inv[a])));
    }
    result
}
fn position(g: Grid, face: usize) -> (usize, [usize; 3]) {
    assert!(face < g.m);
    let normals = g.shape[0] * (g.shape[1] - 1) * g.shape[2];
    let (a, k) = if face < g.n {
        (0, face)
    } else if face < g.n + normals {
        (1, face - g.n)
    } else {
        (2, face - g.n - normals)
    };
    let rows = g.shape[1] - usize::from(a == 1);
    (
        a,
        [
            k % g.shape[0],
            (k / g.shape[0]) % rows,
            k / (g.shape[0] * rows),
        ],
    )
}
fn stored_fields<'a>(record: &'a Record, kind: &str) -> [Field<'a>; 2] {
    [0, 1].map(|stage| Field::Stored(&record[&format!("stage{stage}_{kind}")]))
}
fn update_fields<'a>(
    raw: &'a Record,
    delta: &'a Record,
    refined: &'a Record,
    kind: &str,
) -> [Field<'a>; 2] {
    [0, 1].map(|stage| Field::Update {
        raw: &raw[&format!("stage{stage}_{kind}")],
        delta: &delta[&format!("stage{stage}_delta_{kind}")],
        refined: &refined[&format!("stage{stage}_{kind}")],
    })
}
struct Correction {
    momentum: Vec<exact::Maximum>,
    continuity: Vec<exact::Maximum>,
    momentum_rows: usize,
    continuity_rows: usize,
    reserved_primitives: u64,
    rhs_continuity_sum: Vec<exact::D>,
    delta_continuity_sum: Vec<exact::D>,
}
fn correction_defects(
    g: Grid,
    rhs: &Record,
    delta: &Record,
    dt: f64,
    h: &mut Harness,
) -> Correction {
    let start = h.exact.counts().0;
    let mut row_primitives = 0;
    let alpha = h.exact.word(dt).integer(2);
    let u = stored_fields(delta, "delta_u");
    let p = stored_fields(delta, "delta_p");
    let mut out = Correction {
        momentum: Vec::with_capacity(2),
        continuity: Vec::with_capacity(2),
        momentum_rows: 0,
        continuity_rows: 0,
        reserved_primitives: 0,
        rhs_continuity_sum: Vec::with_capacity(2),
        delta_continuity_sum: Vec::with_capacity(2),
    };
    for stage in 0..2 {
        assert_eq!(
            delta[&format!("stage{stage}_delta_p")][0],
            0.0,
            "physical delta gauge"
        );
        let mut momentum = exact::Maximum::new(alpha.copy());
        let mut continuity = exact::Maximum::new(h.exact.word(1.0));
        let mut rhs_sum = h.exact.word(0.0);
        let mut delta_sum = h.exact.word(0.0);
        g.each(|k, a, q| {
            h.rows(1);
            let before = h.exact.counts().0;
            let value = h
                .exact
                .word(rhs[&format!("stage{stage}_momentum_rhs")][k])
                .sub(&linear_k(g, u, p[stage], stage, a, q, &alpha, &h.exact));
            momentum.update(value, k);
            let spent = h.exact.counts().0 - before;
            row_primitives += spent;
            assert!(spent <= 304, "correction momentum row primitives");
            out.momentum_rows += 1;
        });
        for z in 0..g.shape[2] {
            for y in 0..g.shape[1] {
                for x in 0..g.shape[0] {
                    h.rows(1);
                    let before = h.exact.counts().0;
                    let q = [x, y, z];
                    let k = g.cell(q);
                    let r = h
                        .exact
                        .word(rhs[&format!("stage{stage}_divergence_rhs")][k]);
                    let d =
                        g.exact_divergence(&delta[&format!("stage{stage}_delta_u")], q, &h.exact);
                    rhs_sum = rhs_sum.add(&r);
                    delta_sum = delta_sum.add(&d);
                    let value = r.sub(&d);
                    continuity.update(value, k);
                    let spent = h.exact.counts().0 - before;
                    row_primitives += spent;
                    assert!(spent <= 52, "correction continuity row primitives");
                    out.continuity_rows += 1;
                }
            }
        }
        out.momentum.push(momentum);
        out.continuity.push(continuity);
        assert!(delta_sum.is_zero(), "exact channel D(deltaU) has zero sum");
        out.rhs_continuity_sum.push(rhs_sum);
        out.delta_continuity_sum.push(delta_sum);
    }
    out.reserved_primitives = h.exact.counts().0 - start - row_primitives;
    out
}
#[allow(clippy::too_many_arguments)]
fn actual_h(
    g: Grid,
    input: &Record,
    current: &Record,
    stage: usize,
    a: usize,
    q: [usize; 3],
    alpha: &exact::D,
    w: &exact::Work,
) -> exact::D {
    let k = g.face(a, q);
    let u = velocities(current);
    let numerator = observer::exact_numerator(
        ChannelMethod3::RadauIIA,
        input["source_u"][k],
        &u,
        stage,
        k,
        w,
    );
    // Match the reported held-force H path, independently of the local K row
    // used for delta and exact stored-update-error attribution.
    let spatial = g.exact_spatial(
        u[stage],
        &current[&format!("stage{stage}_p")],
        a,
        q,
        w,
        false,
    );
    let held = spatial
        .viscous
        .copy()
        .neg()
        .add(&spatial.gradient)
        .sub(&w.word(current[&format!("stage{stage}_effective_f")][k]));
    numerator.add(&alpha.mul(&held))
}
#[allow(clippy::too_many_arguments)]
fn correction_witnesses(
    g: Grid,
    input: &Record,
    raw: &Record,
    rhs: &Record,
    delta: &Record,
    refined: &Record,
    raw_targets: &Targets,
    final_targets: &Targets,
    correction: &Correction,
    update: &StoredUpdate,
    h: &mut Harness,
) -> u64 {
    let before = h.exact.counts().0;
    let alpha = h.exact.word(input["times"][3]).integer(2);
    let du = stored_fields(delta, "delta_u");
    let dp = stored_fields(delta, "delta_p");
    let eu = update_fields(raw, delta, refined, "u");
    let ep = update_fields(raw, delta, refined, "p");
    for stage in 0..2 {
        let mut faces = [
            raw_targets.stages[stage].linear.face,
            final_targets.stages[stage].linear.face,
            correction.momentum[stage].face,
        ];
        faces.sort_unstable();
        for (i, k) in faces.into_iter().enumerate() {
            if i > 0 && k == faces[i - 1] {
                continue;
            }
            h.rows(1);
            let (a, q) = position(g, k);
            let hr = actual_h(g, input, raw, stage, a, q, &alpha, &h.exact);
            let hf = actual_h(g, input, refined, stage, a, q, &alpha, &h.exact);
            let r = h.exact.word(rhs[&format!("stage{stage}_momentum_rhs")][k]);
            let ell = r.sub(&linear_k(g, du, dp[stage], stage, a, q, &alpha, &h.exact));
            let update_k = linear_k(g, eu, ep[stage], stage, a, q, &alpha, &h.exact);
            assert!(
                hf.sub(&r.add(&hr).sub(&ell).add(&update_k)).is_zero(),
                "original held-force correction identity"
            );
            assert!(update_k.abs_cmp(&update.momentum_bound[stage]) != Ordering::Greater);
        }
        h.rows(1);
        let k = correction.continuity[stage].face;
        let q = [
            k % g.shape[0],
            (k / g.shape[0]) % g.shape[1],
            k / (g.shape[0] * g.shape[1]),
        ];
        let dr = g.exact_divergence(&raw[&format!("stage{stage}_u")], q, &h.exact);
        let df = g.exact_divergence(&refined[&format!("stage{stage}_u")], q, &h.exact);
        let dd = g.exact_divergence(&delta[&format!("stage{stage}_delta_u")], q, &h.exact);
        let r = h
            .exact
            .word(rhs[&format!("stage{stage}_divergence_rhs")][k]);
        let ell = r.sub(&dd);
        let update_d = field_divergence(g, eu[stage], q, &h.exact);
        assert!(
            df.sub(&r.add(&dr).sub(&ell).add(&update_d)).is_zero(),
            "continuity correction identity includes compatibility defect"
        );
        assert!(update_d.abs_cmp(&update.continuity_bound[stage]) != Ordering::Greater);
    }
    let spent = h.exact.counts().0 - before;
    assert!(spent <= 32_768, "reserved finite-identity witness pool");
    spent
}
fn report_correction(
    out: &mut impl Write,
    iteration: usize,
    c: &Correction,
    u: &StoredUpdate,
    witnesses: u64,
) -> io::Result<()> {
    for stage in 0..2 {
        writeln!(
            out,
            "CORRECTION iteration={iteration} stage={stage} ell_momentum_acceleration={} ell_continuity={} unprojected_rhs_continuity_sum={} delta_continuity_sum={} update_u_upper={:.17e} update_p_upper={:.17e} changed_words={} K_update_velocity_bound={} D_update_bound={} identity_scope=selected-rows all_momentum_rows={} all_continuity_rows={} witness_primitives={witnesses} composer_primitives={}",
            c.momentum[stage].description(),
            c.continuity[stage].description(),
            c.rhs_continuity_sum[stage].description(),
            c.delta_continuity_sum[stage].description(),
            u.u[stage],
            u.p[stage],
            u.changed[stage],
            u.momentum_bound[stage].description(),
            u.continuity_bound[stage].description(),
            c.momentum_rows,
            c.continuity_rows,
            u.composer_primitives
        )?;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Raw,
    Rhs,
    Correction,
    Refined,
}
impl Kind {
    fn label(self) -> &'static str {
        match self {
            Self::Raw => "raw",
            Self::Rhs => "rhs",
            Self::Correction => "correction",
            Self::Refined => "refined",
        }
    }
    fn schema(self, g: Grid) -> Vec<(&'static str, usize)> {
        match self {
            Self::Raw | Self::Refined => trace_schema(g),
            Self::Rhs => rhs_schema(g),
            Self::Correction => delta_schema(g),
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    iteration: usize,
    kind: Kind,
}
impl Key {
    fn filename(self) -> String {
        format!("iteration-{:02}-{}.bin", self.iteration, self.kind.label())
    }
    fn parse(name: &str) -> io::Result<Self> {
        for iteration in 1..=12 {
            for kind in [Kind::Raw, Kind::Rhs, Kind::Correction, Kind::Refined] {
                let key = Self { iteration, kind };
                if key.filename() == name {
                    return Ok(key);
                }
            }
        }
        Err(refusal("noncanonical typed member"))
    }
}
fn digest_shape(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
struct Member {
    key: Key,
    sha: String,
}
fn members(bytes: &[u8], root: &Path) -> io::Result<Vec<Member>> {
    let text = std::str::from_utf8(bytes).map_err(io::Error::other)?;
    if bytes.len() > 8192 || (!text.is_empty() && !text.ends_with('\n')) {
        return Err(refusal("manifest bounds"));
    }
    let mut out = Vec::with_capacity(15);
    for line in text.lines() {
        if out.len() >= 15 {
            return Err(refusal("manifest member count"));
        }
        let (sha, path) = line
            .split_once("  ")
            .ok_or_else(|| refusal("manifest syntax"))?;
        if !digest_shape(sha) {
            return Err(refusal("manifest digest syntax"));
        }
        let path = Path::new(path);
        let name = path
            .file_name()
            .and_then(|v| v.to_str())
            .ok_or_else(|| refusal("manifest filename"))?;
        let key = Key::parse(name)?;
        if path != root.join(key.filename()) || out.iter().any(|m: &Member| m.key == key) {
            return Err(refusal("duplicate or noncanonical manifest path"));
        }
        out.push(Member {
            key,
            sha: sha.to_owned(),
        });
    }
    Ok(out)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Standalone,
    Full,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Success,
    Refused,
    Panic,
}
fn outcome(bytes: &[u8], mode: Mode) -> io::Result<Outcome> {
    let text = std::str::from_utf8(bytes).map_err(io::Error::other)?;
    let success = match mode {
        Mode::Standalone => "CORRECTION_NATIVE_COMPLETE_NO_COMMIT\n",
        Mode::Full => "PREPARED_DROPPED_WITHOUT_COMMIT\n",
    };
    if text == success {
        return Ok(Outcome::Success);
    }
    if text.starts_with("refused ") && text.ends_with('\n') && text.lines().count() == 1 {
        return Ok(Outcome::Refused);
    }
    if text
        == match mode {
            Mode::Standalone => "PANIC_DURING_CORRECTION\n",
            Mode::Full => "PANIC_DURING_PREPARE\n",
        }
    {
        return Ok(Outcome::Panic);
    }
    Err(refusal("unknown or incomplete producer outcome"))
}
fn scalar<'a>(line: &'a str, key: &str) -> io::Result<&'a str> {
    let prefix = format!("{key}=");
    let mut values = line
        .split_whitespace()
        .filter_map(|v| v.strip_prefix(&prefix));
    let value = values.next().ok_or_else(|| refusal("journal scalar"))?;
    if values.next().is_some() {
        return Err(refusal("duplicate journal scalar"));
    }
    Ok(value)
}
fn trial(value: &str) -> io::Result<Key> {
    for iteration in 1..=12 {
        for (kind, label) in [(Kind::Raw, "Raw"), (Kind::Refined, "Refined")] {
            if value == format!("{label}({iteration})") {
                return Ok(Key { iteration, kind });
            }
        }
    }
    Err(refusal("journal trial"))
}
struct Journal {
    complete: Vec<Key>,
    trials: Vec<Key>,
    partial: Option<Key>,
    linked: Option<Key>,
    trigger: Option<usize>,
}
fn journal(bytes: &[u8], manifest: &[Member], mode: Mode, result: Outcome) -> io::Result<Journal> {
    let text = std::str::from_utf8(bytes).map_err(io::Error::other)?;
    if bytes.len() > 256 * 1024
        || (!text.is_empty() && !text.ends_with('\n'))
        || text.lines().count() > 128
    {
        return Err(refusal("journal bounds"));
    }
    let mut out = Journal {
        complete: Vec::with_capacity(15),
        trials: Vec::with_capacity(13),
        partial: None,
        linked: None,
        trigger: None,
    };
    let (mut active, mut stages, mut last) = (None, 0, None);
    let (mut rhs, mut compatibility, mut correction, mut phase) = (false, false, false, 0);
    let (mut banner, mut standalone_complete) = (false, false);
    for line in text.lines() {
        if line.len() > 16_384 || standalone_complete {
            return Err(refusal("journal line/order"));
        }
        if line.starts_with("BASELINE ") || line.starts_with("RESTORED_RAW ") {
            if banner || !out.complete.is_empty() || active.is_some() {
                return Err(refusal("journal baseline order"));
            }
            if (mode == Mode::Full) != line.starts_with("BASELINE ") {
                return Err(refusal("journal mode"));
            }
            if mode == Mode::Standalone && scalar(line, "iteration")? != "6" {
                return Err(refusal("restored iteration"));
            }
            banner = true;
        } else if line.starts_with("ITERATION ") {
            if !banner || active.is_some() || out.linked.is_some() {
                return Err(refusal("journal trial order"));
            }
            let key = trial(scalar(line, "trial")?)?;
            match key.kind {
                Kind::Raw => {
                    let expected = last
                        .map_or(if mode == Mode::Standalone { 6 } else { 1 }, |k: Key| {
                            k.iteration + 1
                        });
                    if key.iteration != expected
                        || (out.trigger.is_some()
                            && !out.trials.iter().any(|k| k.kind == Kind::Refined))
                    {
                        return Err(refusal("raw iteration order"));
                    }
                }
                Kind::Refined => {
                    if phase != 3
                        || last
                            != Some(Key {
                                iteration: key.iteration,
                                kind: Kind::Raw,
                            })
                    {
                        return Err(refusal("refined iteration order"));
                    }
                }
                _ => unreachable!(),
            }
            active = Some(key);
            stages = 0;
        } else if line.starts_with("STAGE ") {
            let key = trial(scalar(line, "trial")?)?;
            if active != Some(key)
                || scalar(line, "stage")?.parse::<usize>().ok() != Some(stages)
                || stages >= 2
            {
                return Err(refusal("journal stage order"));
            }
            stages += 1;
            if stages == 2 {
                out.complete.push(key);
                out.trials.push(key);
                last = active.take();
            }
        } else if line.starts_with("RHS_COMPLETE ") {
            let iteration = scalar(line, "iteration")?
                .parse::<usize>()
                .map_err(io::Error::other)?;
            if active.is_some()
                || rhs
                || last
                    != Some(Key {
                        iteration,
                        kind: Kind::Raw,
                    })
            {
                return Err(refusal("RHS event order"));
            }
            rhs = true;
            out.trigger = Some(iteration);
            out.complete.push(Key {
                iteration,
                kind: Kind::Rhs,
            });
        } else if line.starts_with("COMPATIBILITY_COMPLETE ") {
            if active.is_some()
                || !rhs
                || compatibility
                || scalar(line, "iteration")?.parse::<usize>().ok() != out.trigger
            {
                return Err(refusal("compatibility event order"));
            }
            compatibility = true;
        } else if line.starts_with("CORRECTION_COMPLETE ") {
            if active.is_some()
                || !compatibility
                || correction
                || scalar(line, "iteration")?.parse::<usize>().ok() != out.trigger
            {
                return Err(refusal("correction event order"));
            }
            correction = true;
            out.complete.push(Key {
                iteration: out.trigger.unwrap(),
                kind: Kind::Correction,
            });
        } else if line.starts_with("REFINEMENT ") {
            let next = match scalar(line, "phase")? {
                "Correction" => 1,
                "Linear" => 2,
                "Original" => 3,
                _ => return Err(refusal("refinement phase")),
            };
            if active.is_some() || !correction || next != phase + 1 || out.linked.is_some() {
                return Err(refusal("refinement phase order"));
            }
            phase = next;
        } else if line.starts_with("RETURNED_WORD_LINK ") {
            if active.is_some() || out.linked.is_some() || scalar(line, "complete")? != "true" {
                return Err(refusal("returned word-link order"));
            }
            let value = scalar(line, "trial")?;
            let key = value
                .strip_prefix("Some(")
                .and_then(|v| v.strip_suffix(')'))
                .ok_or_else(|| refusal("word-link trial"))?;
            let key = trial(key)?;
            if last != Some(key) || key.kind != Kind::Refined && out.trigger.is_some() && phase < 3
            {
                return Err(refusal("word-link final trial"));
            }
            out.linked = Some(key);
        } else if line.starts_with("STANDALONE_COMPLETE ") {
            if mode != Mode::Standalone || out.linked.is_none() {
                return Err(refusal("standalone completion order"));
            }
            standalone_complete = true;
        } else {
            return Err(refusal("unknown journal event"));
        }
    }
    if out.trials.iter().filter(|k| k.kind == Kind::Raw).count()
        > if mode == Mode::Standalone { 1 } else { 12 }
        || out
            .trials
            .iter()
            .filter(|k| k.kind == Kind::Refined)
            .count()
            > 1
    {
        return Err(refusal("trial count"));
    }
    if result == Outcome::Success
        && (active.is_some()
            || out.linked != last
            || out.linked.is_none()
            || phase != 3
            || !out.trials.iter().any(|k| k.kind == Kind::Refined)
            || (mode == Mode::Standalone && !standalone_complete))
    {
        return Err(refusal("successful producer lacks complete final link"));
    }
    if manifest.len() < out.complete.len()
        || manifest.len() > out.complete.len() + 1
        || out
            .complete
            .iter()
            .zip(manifest)
            .any(|(key, member)| *key != member.key)
    {
        return Err(refusal("journal/manifest membership order"));
    }
    if let Some(member) = manifest.get(out.complete.len()) {
        if result == Outcome::Success {
            return Err(refusal("successful producer has partial member"));
        }
        let key = member.key;
        let valid = active == Some(key)
            || last.is_some_and(|last| {
                (key.kind == Kind::Raw
                    && key.iteration == last.iteration + 1
                    && mode == Mode::Full
                    && (out.trigger.is_none() || phase == 3))
                    || (key.kind == Kind::Rhs
                        && key.iteration == last.iteration
                        && last.kind == Kind::Raw
                        && !rhs)
                    || (key.kind == Kind::Correction
                        && Some(key.iteration) == out.trigger
                        && compatibility
                        && !correction)
                    || (key.kind == Kind::Refined
                        && Some(key.iteration) == out.trigger
                        && phase >= 2
                        && !out.trials.iter().any(|k| k.kind == Kind::Refined))
            })
            || (last.is_none()
                && key
                    == Key {
                        iteration: if mode == Mode::Standalone { 6 } else { 1 },
                        kind: Kind::Raw,
                    });
        if !valid || out.linked.is_some() {
            return Err(refusal("invalid partial member"));
        }
        out.partial = Some(key);
    } else if active.is_some() {
        return Err(refusal("journal trial lacks its member"));
    }
    Ok(out)
}

const INPUT_SHA: &str = "ee4d070dc42596d1866d95b41b2f26162905f95e28d783dfb0ef3ee5775e72b2";
const PREVIOUS_SHA: &str = "2e16f30f1b2bc5b87496dfbf9bfa0d3171a972355e195c824c0ad135a6304324";
const RESTORED_SHA: &str = "f83db369016cbb1408f27178a632d73cd9d38adda094b497a009a21248c24c99";
const CONSTRUCTOR_SHA: &str = "87b73647ecd61309a6a9ae9a6c8d497a41ec07b1268e88b4a3813e5fb1ae8bec";
const INPUT_BYTES: usize = 321_681;
const TRACE_BYTES: usize = 708_896;
const RESERVED_PER_PROBE: u64 = 500_000;

fn authenticated_metadata(path: &Path, expected: &str, cap: usize) -> io::Result<Vec<u8>> {
    if !digest_shape(expected) {
        return Err(refusal("metadata digest syntax"));
    }
    let file = File::open(path)?;
    let size = usize::try_from(file.metadata()?.len()).map_err(io::Error::other)?;
    let bytes = bounded(file, size, cap)?;
    verified(&bytes, expected)?;
    Ok(bytes)
}
fn probe_configuration(bytes: &[u8]) -> io::Result<BTreeMap<String, String>> {
    let text = std::str::from_utf8(bytes).map_err(io::Error::other)?;
    if bytes.len() > 16_384 || !text.ends_with('\n') {
        return Err(refusal("probe configuration bounds"));
    }
    let mut out = BTreeMap::new();
    for line in text.lines() {
        let (key, value) = line
            .split_once('=')
            .ok_or_else(|| refusal("probe configuration syntax"))?;
        if value.is_empty() || out.insert(key.to_owned(), value.to_owned()).is_some() {
            return Err(refusal("duplicate or empty probe configuration"));
        }
    }
    let names = [
        "mode",
        "probe_root",
        "input_path",
        "input_sha256",
        "input_bytes",
        "trace5_path",
        "trace5_sha256",
        "trace5_bytes",
        "constructor_path",
        "constructor_sha256",
        "manifest_sha256",
        "journal_sha256",
        "outcome_sha256",
        "producer_sha256",
        "producer_exit_code",
        "execution_settled",
        "source_snapshot_unchanged",
        "development_logical",
        "development_dyadic",
        "development_numerical_io",
    ];
    if out.len() != names.len() || names.iter().any(|key| !out.contains_key(*key)) {
        return Err(refusal("probe configuration fields"));
    }
    if !matches!(out["mode"].as_str(), "standalone" | "full")
        || out["execution_settled"] != "true"
        || out["source_snapshot_unchanged"] != "true"
        || !digest_shape(&out["producer_sha256"])
    {
        return Err(refusal("unsettled or unbound producer"));
    }
    let number = |key: &str| out[key].parse::<u64>().map_err(io::Error::other);
    if number("development_logical")? > 200_000
        || number("development_dyadic")? > 1_000_000
        || number("development_numerical_io")? > 16_384
        || number("input_bytes")? != INPUT_BYTES as u64
        || out["input_sha256"] != INPUT_SHA
        || out["constructor_sha256"] != CONSTRUCTOR_SHA
    {
        return Err(refusal("fixed input/development admission"));
    }
    if out["mode"] == "standalone" {
        if number("trace5_bytes")? != TRACE_BYTES as u64 || out["trace5_sha256"] != PREVIOUS_SHA {
            return Err(refusal("preceding W admission"));
        }
    } else if number("trace5_bytes")? != 0
        || out["trace5_path"] != "none"
        || out["trace5_sha256"] != "none"
    {
        return Err(refusal("full source W must come from original input"));
    }
    Ok(out)
}
fn schema_bytes(schema: &[(&str, usize)]) -> io::Result<usize> {
    schema.iter().try_fold(0_usize, |sum, &(name, len)| {
        sum.checked_add(16 + name.len())
            .and_then(|v| len.checked_mul(8).and_then(|n| v.checked_add(n)))
            .ok_or_else(|| refusal("typed field size overflow"))
    })
}
fn member_payload(
    root: &Path,
    member: &Member,
    g: Grid,
    io: &NumericalIo,
    h: &mut Harness,
) -> io::Result<Record> {
    let path = root.join(member.key.filename());
    if !fs::symlink_metadata(&path)?.is_file() {
        return Err(refusal("member must be a regular owned file"));
    }
    let schema = member.key.kind.schema(g);
    let expected = schema_bytes(&schema)?;
    payload(&path, expected, &member.sha, &schema, io, h)
}
fn partial_payload(
    root: &Path,
    member: &Member,
    g: Grid,
    io: &NumericalIo,
    h: &mut Harness,
) -> io::Result<bool> {
    let path = root.join(member.key.filename());
    if !fs::symlink_metadata(&path)?.is_file() {
        return Err(refusal("partial member file"));
    }
    let file = File::open(path)?;
    let size = usize::try_from(file.metadata()?.len()).map_err(io::Error::other)?;
    let schema = member.key.kind.schema(g);
    let cap = schema_bytes(&schema)?;
    // Reserve the complete typed allowance even when a failure retained less.
    io.payload(
        cap as u64 + 1,
        "partial field complete allowance plus sentinel",
    )?;
    let bytes = bounded(file, size, cap)?;
    verified(&bytes, &member.sha)?;
    Ok(decode(&bytes, &schema, h).is_ok())
}
fn member(manifest: &[Member], key: Key) -> io::Result<&Member> {
    manifest
        .iter()
        .find(|m| m.key == key)
        .ok_or_else(|| refusal("missing typed member"))
}
fn velocities(record: &Record) -> [&[f64]; 2] {
    [&record["stage0_u"], &record["stage1_u"]]
}
fn held_force_words(raw: &Record, refined: &Record, g: Grid, h: &mut Harness) {
    for stage in 0..2 {
        h.rows(g.m);
        assert!(
            raw[&format!("stage{stage}_effective_f")]
                .iter()
                .zip(&refined[&format!("stage{stage}_effective_f")])
                .all(|(a, b)| a.to_bits() == b.to_bits()),
            "held effective-force words changed during correction"
        );
    }
}
fn original_gates(values: &Targets) -> bool {
    values
        .stages
        .iter()
        .all(|v| v.nonlinear.within(MOMENTUM) && v.continuity.maximum.within(CONTINUITY))
}
fn actual_gates(values: &Targets) -> bool {
    values
        .stages
        .iter()
        .all(|v| v.linear.within(MOMENTUM) && v.continuity.maximum.within(CONTINUITY))
}
fn row_bound(mode: Mode) -> u64 {
    let pairs = if mode == Mode::Standalone { 2 } else { 13 };
    pairs * 2 * 12_032 * 1024
        + (4096 + pairs * 2 * 4096) * 52
        + 2 * 12_032 * 304
        + 2 * 4096 * 52
        + 2 * (12_032 + 4096) * 64
}
fn report_allowance(before: u64, h: &Harness, spent: &mut u64) {
    *spent += h.exact.counts().0 - before;
    assert!(
        *spent <= RESERVED_PER_PROBE,
        "reserved composer/witness/report pool"
    );
}

#[test]
#[ignore = "authenticated two-probe exact diagnosis requires separate physical admission"]
fn classify_refinement_probe_without_native_call() {
    let config_bytes = authenticated_metadata(
        Path::new(&std::env::var_os("NAVIER_CHANNEL3_REFINEMENT_CONFIG").unwrap()),
        &std::env::var("NAVIER_CHANNEL3_REFINEMENT_CONFIG_SHA256").unwrap(),
        16_384,
    )
    .unwrap();
    let config = probe_configuration(&config_bytes).unwrap();
    let mode = if config["mode"] == "standalone" {
        Mode::Standalone
    } else {
        Mode::Full
    };
    assert_eq!(
        std::env::var("NAVIER_CHANNEL3_REFINEMENT_APPROVAL").unwrap(),
        match mode {
            Mode::Standalone => "centered-channel3-refinement-standalone-exact-v1",
            Mode::Full => "centered-channel3-refinement-full-exact-v1",
        }
    );
    let root = PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_REFINEMENT_OUTPUT").unwrap());
    fs::create_dir(&root).unwrap();
    let producer = PathBuf::from(&config["probe_root"]);
    assert!(producer.is_absolute());
    assert_eq!(
        fs::canonicalize(&producer).unwrap(),
        producer,
        "canonical producer root"
    );
    let manifest_bytes = authenticated_metadata(
        &producer.join("fields.sha256"),
        &config["manifest_sha256"],
        8192,
    )
    .unwrap();
    let manifest = members(&manifest_bytes, &producer).unwrap();
    let journal_bytes = authenticated_metadata(
        &producer.join("iterations.txt"),
        &config["journal_sha256"],
        256 * 1024,
    )
    .unwrap();
    let outcome_bytes = authenticated_metadata(
        &producer.join("outcome.txt"),
        &config["outcome_sha256"],
        4096,
    )
    .unwrap();
    let status = outcome(&outcome_bytes, mode).unwrap();
    let events = journal(&journal_bytes, &manifest, mode, status).unwrap();
    if status == Outcome::Success {
        assert_eq!(config["producer_exit_code"], "0");
    } else {
        assert!(matches!(config["producer_exit_code"].as_str(), "0" | "101"));
    }
    if mode == Mode::Standalone {
        assert_eq!(
            member(
                &manifest,
                Key {
                    iteration: 6,
                    kind: Kind::Raw
                }
            )
            .unwrap()
            .sha,
            RESTORED_SHA,
            "restored raw words must equal authenticated old iterate6"
        );
    }
    let logical = if mode == Mode::Standalone {
        2_000_000
    } else {
        4_000_000
    };
    let mut h = Harness::new(logical, 8_000_000);
    h.exact = exact::Work::new(row_bound(mode) + RESERVED_PER_PROBE);
    h.rows(2048);
    h.admit(2_000_000);
    h.debit_path = Some(root.join("harness-debit.txt"));
    let io = NumericalIo::new(
        root.join("numerical-io-ledger.txt"),
        if mode == Mode::Standalone {
            2_964_735
        } else {
            10_053_705
        },
    )
    .unwrap();
    let constructor = authenticated_metadata(
        Path::new(&config["constructor_path"]),
        &config["constructor_sha256"],
        65_536,
    )
    .unwrap();
    let g = grid(&constructor).unwrap();
    let input = payload(
        Path::new(&config["input_path"]),
        INPUT_BYTES,
        INPUT_SHA,
        &input_schema(g),
        &io,
        &mut h,
    )
    .unwrap();
    assert_eq!(input["times"][0].to_bits(), (1.0_f64 / 512.0).to_bits());
    assert_eq!(input["times"][3].to_bits(), (1.0_f64 / 512.0).to_bits());
    assert_eq!(input["source_p"][0], 0.0);
    let source = continuity(g, &input["source_u"], None, &mut h);
    let mut rows = Rows {
        source_continuity: source.rows,
        ..Rows::default()
    };
    let mut previous = if mode == Mode::Standalone {
        Some(
            payload(
                Path::new(&config["trace5_path"]),
                TRACE_BYTES,
                PREVIOUS_SHA,
                &trace_schema(g),
                &io,
                &mut h,
            )
            .unwrap(),
        )
    } else {
        None
    };
    let mut out = Summary::new();
    let mut reserved = 0;
    let before = h.exact.counts().0;
    writeln!(out, "SOURCE {} continuity_within={} native_producer_exit={} outcome={status:?} input_sha={INPUT_SHA} time_bits={:?} original_source_unchanged_attested=true", source.maximum.description(), source.maximum.within(CONTINUITY), config["producer_exit_code"], input["times"].iter().map(|v| v.to_bits()).collect::<Vec<_>>()).unwrap();
    report_allowance(before, &h, &mut reserved);
    let (mut index, mut correction_count) = (0, 0);
    let (mut final_original, mut final_actual) = (false, false);
    while index < events.trials.len() {
        let key = events.trials[index];
        assert_eq!(key.kind, Kind::Raw);
        let raw =
            member_payload(&producer, member(&manifest, key).unwrap(), g, &io, &mut h).unwrap();
        let w = previous
            .as_ref()
            .map_or([input["source_u"].as_slice(); 2], velocities);
        let has_rhs = events.complete.contains(&Key {
            iteration: key.iteration,
            kind: Kind::Rhs,
        });
        let rhs = has_rhs.then(|| {
            member_payload(
                &producer,
                member(
                    &manifest,
                    Key {
                        iteration: key.iteration,
                        kind: Kind::Rhs,
                    },
                )
                .unwrap(),
                g,
                &io,
                &mut h,
            )
            .unwrap()
        });
        let raw_result = targets(g, &input, &raw, w, rhs.as_ref(), &mut h, &mut rows);
        reserved += raw_result.reserved_primitives;
        let before = h.exact.counts().0;
        writeln!(
            out,
            "TRIAL iteration={} kind=raw preceding_W={} row_maximum_scope=complete-current-pair",
            key.iteration,
            previous
                .as_ref()
                .map_or("original-source", |_| "preceding-final-raw-or-refined-pair")
        )
        .unwrap();
        report_targets(&mut out, key.iteration, &raw_result).unwrap();
        final_original = original_gates(&raw_result);
        final_actual = actual_gates(&raw_result);
        report_allowance(before, &h, &mut reserved);
        let refined_key = Key {
            iteration: key.iteration,
            kind: Kind::Refined,
        };
        if events.trials.get(index + 1) == Some(&refined_key) {
            let rhs = rhs.as_ref().expect("refined trial has completed RHS");
            let delta = member_payload(
                &producer,
                member(
                    &manifest,
                    Key {
                        iteration: key.iteration,
                        kind: Kind::Correction,
                    },
                )
                .unwrap(),
                g,
                &io,
                &mut h,
            )
            .unwrap();
            let refined = member_payload(
                &producer,
                member(&manifest, refined_key).unwrap(),
                g,
                &io,
                &mut h,
            )
            .unwrap();
            held_force_words(&raw, &refined, g, &mut h);
            // RHS was formed at raw. It is not a construction-error target at
            // refined, even though the held force and W remain unchanged.
            let final_result = targets(g, &input, &refined, w, None, &mut h, &mut rows);
            reserved += final_result.reserved_primitives;
            let correction = correction_defects(g, rhs, &delta, input["times"][3], &mut h);
            reserved += correction.reserved_primitives;
            let update = stored_update(g, &raw, &delta, &refined, input["times"][3], &mut h);
            reserved += update.composer_primitives;
            let before = h.exact.counts().0;
            let witnesses = correction_witnesses(
                g,
                &input,
                &raw,
                rhs,
                &delta,
                &refined,
                &raw_result,
                &final_result,
                &correction,
                &update,
                &mut h,
            );
            writeln!(out, "TRIAL iteration={} kind=refined preceding_W=unchanged-from-same-raw-trial effective_force_words=bit-identical row_maximum_scope=complete-current-pair", key.iteration).unwrap();
            report_targets(&mut out, key.iteration, &final_result).unwrap();
            report_correction(&mut out, key.iteration, &correction, &update, witnesses).unwrap();
            final_original = original_gates(&final_result);
            final_actual = actual_gates(&final_result);
            report_allowance(before, &h, &mut reserved);
            previous = Some(refined);
            correction_count += 1;
            index += 2;
        } else {
            // Authenticate a completed delta even if a later failure prevented
            // a complete refined candidate. No stored-update claim is made.
            if events.complete.contains(&Key {
                iteration: key.iteration,
                kind: Kind::Correction,
            }) {
                let delta = member_payload(
                    &producer,
                    member(
                        &manifest,
                        Key {
                            iteration: key.iteration,
                            kind: Kind::Correction,
                        },
                    )
                    .unwrap(),
                    g,
                    &io,
                    &mut h,
                )
                .unwrap();
                let c =
                    correction_defects(g, rhs.as_ref().unwrap(), &delta, input["times"][3], &mut h);
                reserved += c.reserved_primitives;
                let before = h.exact.counts().0;
                for stage in 0..2 {
                    writeln!(out, "CORRECTION_ONLY iteration={} stage={stage} momentum={} continuity={} stored_update=not-assessed", key.iteration, c.momentum[stage].description(), c.continuity[stage].description()).unwrap();
                }
                report_allowance(before, &h, &mut reserved);
                correction_count += 1;
            }
            previous = Some(raw);
            index += 1;
        }
    }
    if let Some(key) = events.partial {
        let complete_schema =
            partial_payload(&producer, member(&manifest, key).unwrap(), g, &io, &mut h).unwrap();
        writeln!(out, "PARTIAL key={key:?} authenticated=true complete_schema={complete_schema} exact_rows_assessed=false maximum=not-assessed").unwrap();
    }
    assert_eq!(rows.momentum, events.trials.len() * 2 * g.m);
    assert_eq!(rows.stage_continuity, events.trials.len() * 2 * g.n);
    assert!(events.trials.len() <= if mode == Mode::Standalone { 2 } else { 13 });
    assert!(correction_count <= 1 && reserved <= RESERVED_PER_PROBE);
    writeln!(out, "COMPLETE mode={mode:?} producer_outcome={status:?} native_half_policy=unchanged-not-replaced-by-exact-half rows={rows:?} final_original_exact_gates={final_original} final_held_force_exact_gates={final_actual} final_word_link={:?} partial={:?} reserved_dyadic={reserved} numerical_io={:?} logical={} exact={:?} native_calls=0 accepted_step=false root_claim=false global_partial_maximum=false", events.linked, events.partial, io.counts(), h.units, h.exact.counts()).unwrap();
    record_summary(&root.join("refinement-diagnosis.txt"), &out.bytes).unwrap();
    fresh(&root.join("diagnostic-complete.txt")).unwrap().write_all(b"complete authenticated diagnostic invocation; all current-pair maxima cover complete rows only; partial members and native/exact gate results remain separate; no commit or root claim\n").unwrap();
}

fn synthetic_root(name: &str) -> PathBuf {
    let root =
        PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_REFINEMENT_SYNTHETIC_OUTPUT").unwrap())
            .join(name);
    fs::create_dir(&root).unwrap();
    root
}
fn synthetic_harness(root: &Path, logical: u64, dyadic: u64) -> Harness {
    let mut h = Harness::new(logical, 8_000_000);
    h.exact = exact::Work::new(dyadic);
    h.debit_path = Some(root.join("harness-debit.txt"));
    h.admit(100_000);
    h
}
fn synthetic_done(root: &Path, h: &Harness, label: &str) {
    writeln!(
        fresh(&root.join("synthetic-result.txt")).unwrap(),
        "PASS label={label} logical={} exact={:?} native=0 retained_reads=0",
        h.units,
        h.exact.counts()
    )
    .unwrap();
    eprintln!(
        "REFINEMENT_SYNTHETIC label={label} logical={} exact={:?} native=0 retained_reads=0",
        h.units,
        h.exact.counts()
    );
}

#[test]
#[ignore = "tiny three-target control requires admitted development output"]
fn synthetic_three_distinct_targets_once() {
    let root = synthetic_root("targets");
    let mut h = synthetic_harness(&root, 20_000, 220_000);
    let g = synthetic_grid(1);
    let (mut input, mut current) = synthetic_records(g, 0.25, false, &mut h);
    for stage in 0..2 {
        input
            .get_mut(&format!("force{stage}"))
            .unwrap()
            .fill([1.0, -2.0][stage]);
        current
            .get_mut(&format!("stage{stage}_effective_f"))
            .unwrap()
            .fill([3.0, -3.0][stage]);
    }
    let mut previous = h.zeros(g.m);
    g.each(|k, a, q| {
        h.rows(1);
        if a == 0 {
            previous[k] = 2.0 * q[0] as f64;
        }
    });
    let mut rhs = Record::new();
    for (name, len) in rhs_schema(g) {
        rhs.insert(name.to_owned(), h.zeros(len));
    }
    let mut rows = Rows::default();
    let values = targets(
        g,
        &input,
        &current,
        [&previous; 2],
        Some(&rhs),
        &mut h,
        &mut rows,
    );
    for stage in 0..2 {
        // On U rows the independently expanded C(W) is (-15/4,10,-25/4).
        assert_eq!(
            values.stages[stage].nonlinear.readout().abs(),
            [1.0, 2.0][stage]
        );
        assert_eq!(values.stages[stage].linear.readout().abs(), 3.0);
        assert_eq!(values.frozen[stage].readout().abs(), [9.0, 12.0][stage]);
        assert_eq!(values.formation[stage].readout().abs(), [12.0, 9.0][stage]);
        assert_eq!(values.variation[stage].readout().abs(), 10.0);
        assert!(values.stages[stage].linear.within(3.0));
        assert!(!values.stages[stage].linear.within(3.0_f64.next_down()));
    }
    assert!(values.rhs_rounding.is_some());
    let missing = targets(g, &input, &current, [&previous; 2], None, &mut h, &mut rows);
    assert!(missing.rhs_rounding.is_none());
    let mut out = Summary::new();
    report_targets(&mut out, 1, &values).unwrap();
    report_targets(&mut out, 1, &missing).unwrap();
    assert!(
        std::str::from_utf8(&out.bytes)
            .unwrap()
            .contains("rhs_rounding_equivalent_acceleration=not-assessed")
    );
    record_summary(&root.join("targets.txt"), &out.bytes).unwrap();
    assert_eq!(rows.momentum, 4 * g.m);
    assert_eq!(rows.stage_continuity, 4 * g.n);
    synthetic_done(&root, &h, "three-distinct-targets");
}

#[test]
#[ignore = "tiny correction/update control requires admitted development output"]
fn synthetic_correction_update_and_raw_rhs_binding_once() {
    let root = synthetic_root("update");
    let mut h = synthetic_harness(&root, 40_000, 500_000);
    let g = synthetic_grid(2);
    let (input, mut raw) = synthetic_records(g, 0.25, false, &mut h);
    let mut delta = Record::new();
    let mut rhs = Record::new();
    for (name, len) in delta_schema(g) {
        delta.insert(name.to_owned(), h.zeros(len));
    }
    for (name, len) in rhs_schema(g) {
        rhs.insert(name.to_owned(), h.zeros(len));
    }
    for stage in 0..2 {
        let du = [0.25, 0.5][stage];
        let dp = [0.125, 0.25][stage];
        g.each(|k, a, q| {
            h.rows(1);
            let value = if a == 1 { 0.0 } else { du };
            delta.get_mut(&format!("stage{stage}_delta_u")).unwrap()[k] = value;
            raw.get_mut(&format!("stage{stage}_u")).unwrap()[k] =
                if a == 1 { 0.0 } else { 9_007_199_254_740_992.0 };
            // Constant tangential delta has A delta=-2*rY*delta at each
            // of these two rows. Its temporal values are 5/4 and 1/4.
            let temporal = if a == 1 { 0.0 } else { [1.25, 0.25][stage] };
            let mut next = q;
            next[a] = (next[a] + 1) % g.shape[a];
            let difference =
                f64::from(u8::from(g.cell(next) != 0)) - f64::from(u8::from(g.cell(q) != 0));
            let gradient = difference * dp * g.inv[a];
            rhs.get_mut(&format!("stage{stage}_momentum_rhs")).unwrap()[k] =
                temporal + 0.5 * (2.0 * g.rates[1] * value + gradient) + 0.0625;
        });
        for k in 1..g.n {
            h.rows(1);
            delta.get_mut(&format!("stage{stage}_delta_p")).unwrap()[k] = dp;
            raw.get_mut(&format!("stage{stage}_p")).unwrap()[k] = 9_007_199_254_740_992.0;
        }
        // One small stored value changes, while the large ones absorb delta.
        raw.get_mut(&format!("stage{stage}_u")).unwrap()[0] = 0.0;
        raw.get_mut(&format!("stage{stage}_p")).unwrap()[g.n - 1] = 0.0;
        rhs.get_mut(&format!("stage{stage}_divergence_rhs"))
            .unwrap()[0] = 0.03125;
    }
    let mut refined = Record::new();
    for (name, len) in trace_schema(g) {
        refined.insert(name.to_owned(), h.copy(&raw[name][..len]));
    }
    for stage in 0..2 {
        for kind in ["u", "p"] {
            for (value, &d) in refined
                .get_mut(&format!("stage{stage}_{kind}"))
                .unwrap()
                .iter_mut()
                .zip(&delta[&format!("stage{stage}_delta_{kind}")])
            {
                h.rows(1);
                *value += d;
            }
        }
    }
    let c = correction_defects(g, &rhs, &delta, 0.25, &mut h);
    assert_eq!(c.momentum_rows, 2 * g.m);
    assert_eq!(c.continuity_rows, 2 * g.n);
    for stage in 0..2 {
        assert_eq!(c.momentum[stage].readout().abs(), 0.125);
        assert!(c.momentum[stage].within(0.125));
        assert!(!c.momentum[stage].within(0.125_f64.next_down()));
        assert_eq!(c.continuity[stage].readout().abs(), 0.03125);
        assert!(
            !c.continuity[stage].within(0.0),
            "compatibility defect is retained"
        );
        assert!(
            c.rhs_continuity_sum[stage]
                .sub(&h.exact.word(0.03125))
                .is_zero()
        );
        assert!(c.delta_continuity_sum[stage].is_zero());
    }
    let u = stored_update(g, &raw, &delta, &refined, 0.25, &mut h);
    assert_eq!(u.u, [0.25, 0.5]);
    assert_eq!(u.p, [0.125, 0.25]);
    assert_eq!(u.changed, [2, 2]);
    let mut rows = Rows::default();
    let a = targets(
        g,
        &input,
        &raw,
        [input["source_u"].as_slice(); 2],
        Some(&rhs),
        &mut h,
        &mut rows,
    );
    let b = targets(
        g,
        &input,
        &refined,
        [input["source_u"].as_slice(); 2],
        None,
        &mut h,
        &mut rows,
    );
    assert!(
        a.rhs_rounding.is_some(),
        "raw RHS construction binding is assessed"
    );
    assert!(
        b.rhs_rounding.is_none(),
        "refined candidate must not relabel rhat+Hactual(refined) as construction error"
    );
    let alpha = h.exact.word(0.25).integer(2);
    for stage in 0..2 {
        let rhat = h.exact.word(rhs[&format!("stage{stage}_momentum_rhs")][0]);
        let raw_construction = rhat.add(&actual_h(
            g, &input, &raw, stage, 0, [0; 3], &alpha, &h.exact,
        ));
        let different_quantity = rhat.add(&actual_h(
            g, &input, &refined, stage, 0, [0; 3], &alpha, &h.exact,
        ));
        assert!(
            !raw_construction.sub(&different_quantity).is_zero(),
            "raw construction error and refined held residual differ at this row"
        );
    }
    held_force_words(&raw, &refined, g, &mut h);
    let witnesses = correction_witnesses(
        g, &input, &raw, &rhs, &delta, &refined, &a, &b, &c, &u, &mut h,
    );
    let mut out = Summary::new();
    report_correction(&mut out, 1, &c, &u, witnesses).unwrap();
    record_summary(&root.join("update.txt"), &out.bytes).unwrap();
    synthetic_done(
        &root,
        &h,
        "correction-update-gauge-compatibility-raw-RHS-binding",
    );
}

fn synthetic_journal(mode: Mode, complete: bool) -> String {
    let (i, banner) = if mode == Mode::Standalone {
        (
            6,
            "RESTORED_RAW iteration=6 prior_iterations_unobserved=true\n",
        )
    } else {
        (1, "BASELINE source_cfl=0 initial_residual=1\n")
    };
    let mut s = format!(
        "{banner}ITERATION trial=Raw({i})\nSTAGE trial=Raw({i}) stage=0\nSTAGE trial=Raw({i}) stage=1\nRHS_COMPLETE iteration={i}\nCOMPATIBILITY_COMPLETE iteration={i}\n"
    );
    if complete {
        s.push_str(&format!("CORRECTION_COMPLETE iteration={i}\nREFINEMENT phase=Correction\nREFINEMENT phase=Linear\nREFINEMENT phase=Original\nITERATION trial=Refined({i})\nSTAGE trial=Refined({i}) stage=0\nSTAGE trial=Refined({i}) stage=1\nRETURNED_WORD_LINK complete=true trial=Some(Refined({i}))\n"));
        if mode == Mode::Standalone {
            s.push_str("STANDALONE_COMPLETE source_cfl=0\n");
        }
    }
    s
}
fn synthetic_manifest(root: &Path, keys: &[Key]) -> Vec<u8> {
    keys.iter()
        .map(|key| {
            format!(
                "{}  {}\n",
                "1".repeat(64),
                root.join(key.filename()).display()
            )
        })
        .collect::<String>()
        .into_bytes()
}

#[test]
#[ignore = "tiny authenticated parser control requires admitted development output"]
fn synthetic_manifest_event_order_and_partial_once() {
    let root = synthetic_root("parser");
    let mut h = synthetic_harness(&root, 10_000, 80_000);
    // Separate read/hash debits from numerical output artifact bytes. Their
    // sum fits this checker's 8192-byte share of development I/O.
    const WRITTEN: usize = 1824 + 8;
    let io = NumericalIo::new(root.join("numerical-io-ledger.txt"), 8192 - WRITTEN as u64).unwrap();
    for mode in [Mode::Standalone, Mode::Full] {
        let iteration = if mode == Mode::Standalone { 6 } else { 1 };
        let keys = [Kind::Raw, Kind::Rhs, Kind::Correction, Kind::Refined]
            .map(|kind| Key { iteration, kind });
        let bytes = synthetic_manifest(&root, &keys);
        let parsed = members(&bytes, &root).unwrap();
        let log = synthetic_journal(mode, true);
        let good = journal(log.as_bytes(), &parsed, mode, Outcome::Success).unwrap();
        assert_eq!(good.linked, Some(keys[3]));
        assert_eq!(good.trials, [keys[0], keys[3]]);
        for bad in [
            log.replace("stage=1", "stage=0"),
            log.replace("COMPATIBILITY_COMPLETE", "UNKNOWN"),
            log.replace("phase=Linear", "phase=Correction"),
            log.replace("complete=true", "complete=false"),
            log.replace("RETURNED_WORD_LINK", "UNKNOWN"),
            log.replace("stage=0", "stage=0 stage=1"),
        ] {
            assert!(journal(bad.as_bytes(), &parsed, mode, Outcome::Success).is_err());
        }
        let partial_members = members(&synthetic_manifest(&root, &keys[..3]), &root).unwrap();
        let partial = journal(
            synthetic_journal(mode, false).as_bytes(),
            &partial_members,
            mode,
            Outcome::Refused,
        )
        .unwrap();
        assert_eq!(partial.partial, Some(keys[2]));
        assert_eq!(partial.trials, [keys[0]]);
        assert!(
            journal(
                synthetic_journal(mode, false).as_bytes(),
                &partial_members,
                mode,
                Outcome::Success
            )
            .is_err()
        );
        let duplicate = synthetic_manifest(&root, &[keys[0], keys[0]]);
        assert!(members(&duplicate, &root).is_err());
        let invalid = String::from_utf8(bytes.clone())
            .unwrap()
            .replace("iteration-0", "iteration-00");
        assert!(members(invalid.as_bytes(), &root).is_err());
        assert!(members(&bytes, &root.join("other")).is_err());
    }
    assert!(outcome(b"refused Error\n", Mode::Full).is_ok());
    assert!(outcome(b"PREPARED_DROPPED_WITHOUT_COMMIT\n", Mode::Full).is_ok());
    assert!(outcome(b"PREPARED_DROPPED_WITHOUT_COMMIT\n", Mode::Standalone).is_err());
    let config = format!(
        "mode=full\nprobe_root=/synthetic\ninput_path=/synthetic/input.bin\ninput_sha256={INPUT_SHA}\ninput_bytes={INPUT_BYTES}\ntrace5_path=none\ntrace5_sha256=none\ntrace5_bytes=0\nconstructor_path=/synthetic/constructor.txt\nconstructor_sha256={CONSTRUCTOR_SHA}\nmanifest_sha256={}\njournal_sha256={}\noutcome_sha256={}\nproducer_sha256={}\nproducer_exit_code=0\nexecution_settled=true\nsource_snapshot_unchanged=true\ndevelopment_logical=0\ndevelopment_dyadic=0\ndevelopment_numerical_io=0\n",
        "1".repeat(64),
        "2".repeat(64),
        "3".repeat(64),
        "4".repeat(64)
    );
    assert!(probe_configuration(config.as_bytes()).is_ok());
    assert!(probe_configuration(format!("{config}mode=full\n").as_bytes()).is_err());
    assert!(
        probe_configuration(
            config
                .replace("input_bytes=321681", "input_bytes=1")
                .as_bytes()
        )
        .is_err()
    );
    assert!(
        probe_configuration(
            config
                .replace("execution_settled=true", "execution_settled=false")
                .as_bytes()
        )
        .is_err()
    );
    let g = synthetic_grid(1);
    let (_, record) = synthetic_records(g, 0.25, false, &mut h);
    let bytes = encode(&record, &trace_schema(g), &mut h);
    assert_eq!(bytes.len(), 1824);
    assert_eq!(schema_bytes(&trace_schema(g)).unwrap(), 1824);
    io.payload(bytes.len() as u64, "synthetic expected-buffer digest")
        .unwrap();
    let digest = sha(&bytes).unwrap();
    let key = Key {
        iteration: 1,
        kind: Kind::Raw,
    };
    fresh(&root.join(key.filename()))
        .unwrap()
        .write_all(&bytes)
        .unwrap();
    let decoded = member_payload(&root, &Member { key, sha: digest }, g, &io, &mut h).unwrap();
    assert_eq!(decoded.len(), trace_schema(g).len());
    assert!(decode(&bytes[..bytes.len() - 1], &trace_schema(g), &mut h).is_err());
    let mut extra = bytes.clone();
    extra.push(0);
    assert!(decode(&extra, &trace_schema(g), &mut h).is_err());
    let repeated_schema = [("stage0_u", g.m), ("stage0_u", g.m)];
    let duplicate = encode(&record, &repeated_schema, &mut h);
    assert!(decode(&duplicate, &repeated_schema, &mut h).is_err());
    let partial_key = Key {
        iteration: 2,
        kind: Kind::Raw,
    };
    let partial = &bytes[..8];
    io.payload(partial.len() as u64, "synthetic partial expected digest")
        .unwrap();
    let digest = sha(partial).unwrap();
    fresh(&root.join(partial_key.filename()))
        .unwrap()
        .write_all(partial)
        .unwrap();
    assert!(
        !partial_payload(
            &root,
            &Member {
                key: partial_key,
                sha: digest
            },
            g,
            &io,
            &mut h
        )
        .unwrap()
    );
    io.payload(9, "synthetic stale digest").unwrap();
    assert!(verified(b"synthetic", &"0".repeat(64)).is_err());
    io.payload(2, "synthetic bounded overrun").unwrap();
    assert!(bounded(&b"ab"[..], 1, 1).is_err());
    assert!(bounded(&b""[..], 1, 1).is_err());
    assert_eq!(
        row_bound(Mode::Standalone) + row_bound(Mode::Full) + 1_000_000 + 1_000_000,
        398_050_432
    );
    assert_eq!(bytes.len() + partial.len(), WRITTEN);
    assert_eq!(io.counts(), (5493, 5493));
    assert!(io.counts().0 + WRITTEN as u64 <= 8192);
    writeln!(fresh(&root.join("parser-io.txt")).unwrap(), "numerical_read_hash_debits={:?} numerical_output_artifact_bytes={WRITTEN} stricter_inclusive_synthetic_envelope=7325 checker_reservation=8192 native_reservation=8192 inclusive_development_reservation=16384 native=0 retained_reads=0", io.counts()).unwrap();
    synthetic_done(&root, &h, "manifest-events-partial-digest");
}
