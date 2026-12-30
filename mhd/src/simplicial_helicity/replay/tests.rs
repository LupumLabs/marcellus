use std::collections::{BTreeMap, BTreeSet};

use super::super::kernel::*;
use super::*;

fn site_idx(extents: [usize; 3], x: usize, y: usize, z: usize) -> usize {
    x + extents[0] * (y + extents[1] * z)
}

fn periodic_curl(extents: [usize; 3], alpha: &[[i64; 3]]) -> Vec<[i64; 3]> {
    let [nx, ny, nz] = extents;
    let mut out = vec![[0_i64; 3]; nx * ny * nz];
    for z in 0..nz {
        let zp = (z + 1) % nz;
        for y in 0..ny {
            let yp = (y + 1) % ny;
            for x in 0..nx {
                let xp = (x + 1) % nx;
                let s0 = site_idx(extents, x, y, z);
                let sx = site_idx(extents, xp, y, z);
                let sy = site_idx(extents, x, yp, z);
                let sz = site_idx(extents, x, y, zp);
                out[s0] = [
                    (alpha[sy][2] - alpha[s0][2]) - (alpha[sz][1] - alpha[s0][1]),
                    (alpha[sz][0] - alpha[s0][0]) - (alpha[sx][2] - alpha[s0][2]),
                    (alpha[sx][1] - alpha[s0][1]) - (alpha[sy][0] - alpha[s0][0]),
                ];
            }
        }
    }
    out
}

/// Evaluate exact `6 * P_1 alpha` on all 7 periodic Kuhn edge channels at every site
/// for cross-checking `sum (6 P_1 alpha) * (72 Q_tet P_2 b) == 432 P_tet`.
fn periodic_p1_channels_6(extents: [usize; 3], alpha: &[[i64; 3]]) -> Vec<[i128; 7]> {
    let [nx, ny, nz] = extents;
    let mut out = vec![[0_i128; 7]; nx * ny * nz];
    for z in 0..nz {
        let zp = (z + 1) % nz;
        for y in 0..ny {
            let yp = (y + 1) % ny;
            for x in 0..nx {
                let xp = (x + 1) % nx;
                let s000 = site_idx(extents, x, y, z);
                let s100 = site_idx(extents, xp, y, z);
                let s010 = site_idx(extents, x, yp, z);
                let s110 = site_idx(extents, xp, yp, z);
                let s001 = site_idx(extents, x, y, zp);
                let s101 = site_idx(extents, xp, y, zp);
                let s011 = site_idx(extents, x, yp, zp);

                let a = |s: usize, d: usize| alpha[s][d] as i128;
                let c0 = 6 * a(s000, 0);
                let c1 = 6 * a(s000, 1);
                let c2 = 6 * a(s000, 2);
                let c3 = 3 * (a(s000, 0) + a(s100, 1) + a(s000, 1) + a(s010, 0));
                let c4 = 3 * (a(s000, 0) + a(s100, 2) + a(s000, 2) + a(s001, 0));
                let c5 = 3 * (a(s000, 1) + a(s010, 2) + a(s000, 2) + a(s001, 1));
                let c6 = (2 * (a(s000, 0) + a(s011, 0)) + a(s010, 0) + a(s001, 0))
                    + (2 * (a(s000, 1) + a(s101, 1)) + a(s100, 1) + a(s001, 1))
                    + (2 * (a(s000, 2) + a(s110, 2)) + a(s100, 2) + a(s010, 2));
                out[s000] = [c0, c1, c2, c3, c4, c5, c6];
            }
        }
    }
    out
}

#[test]
fn kuhn_bridge_matches_3x3_two_edge_fixture() {
    let extents = [3, 3, 3];
    let mut alpha = vec![[0_i64; 3]; 27];
    alpha[site_idx(extents, 0, 0, 0)][0] = 1;
    alpha[site_idx(extents, 1, 0, 0)][1] = 1;
    let flux = periodic_curl(extents, &alpha);

    let summary = audit_kuhn_bridge(
        extents,
        [0, 0, 0],
        &alpha,
        &flux,
        KuhnAuditMode::ExactPotential,
    )
    .expect("exact potential bridge");
    assert_eq!(summary.native_eighths, 0);
    assert_eq!(summary.kuhn_whitney_108, 24);
    assert_eq!(summary.kuhn_pairing_432, 96);
}

#[test]
fn kuhn_bridge_matches_4x4_two_edge_fixture() {
    let extents = [4, 4, 4];
    let mut alpha = vec![[0_i64; 3]; 64];
    alpha[site_idx(extents, 0, 0, 0)][0] = 1;
    alpha[site_idx(extents, 0, 0, 1)][1] = 1;
    let flux = periodic_curl(extents, &alpha);

    let summary = audit_kuhn_bridge(
        extents,
        [0, 0, 0],
        &alpha,
        &flux,
        KuhnAuditMode::ExactPotential,
    )
    .expect("exact potential bridge");
    assert_eq!(summary.native_eighths, -2);
    assert_eq!(summary.kuhn_whitney_108, -21);
    assert_eq!(summary.kuhn_pairing_432, -84);
    assert_eq!(
        2 * summary.kuhn_whitney_108 - 27 * summary.native_eighths,
        12
    );
}

#[test]
fn kuhn_bridge_detects_single_plane_nyquist_and_is_blind_to_full_nyquist() {
    let extents = [4, 4, 4];
    let mut ws = KuhnPairingWorkspace::new(extents).expect("workspace");

    // 1. Single-plane Nyquist: A_z(x,y,z) = (-1)^x => B_y = 2*(-1)^x.
    let mut alpha_sp = vec![[0_i64; 3]; 64];
    for z in 0..4 {
        for y in 0..4 {
            for x in 0..4 {
                let s = if x % 2 == 0 { 1 } else { -1 };
                alpha_sp[site_idx(extents, x, y, z)][2] = s;
            }
        }
    }
    let flux_sp = periodic_curl(extents, &alpha_sp);
    for z in 0..4 {
        for y in 0..4 {
            for x in 0..4 {
                let s = if x % 2 == 0 { 1 } else { -1 };
                assert_eq!(flux_sp[site_idx(extents, x, y, z)], [0, 2 * s, 0]);
            }
        }
    }
    let sp_summary = audit_kuhn_bridge(
        extents,
        [0, 0, 0],
        &alpha_sp,
        &flux_sp,
        KuhnAuditMode::ExactPotential,
    )
    .expect("single-plane Nyquist");
    assert_eq!(sp_summary.native_eighths, 0);
    assert_eq!(sp_summary.kuhn_whitney_108, 0);
    assert_eq!(sp_summary.body_diag_linf_72, 24);
    assert_eq!(sp_summary.body_diag_l1_72, 24 * 64);
    assert_eq!(sp_summary.body_diag_nonzero_cells, 64);

    let sp_channels = ws.accumulate([0, 0, 0], &flux_sp).expect("accumulate sp");
    assert!(sp_channels.iter().all(|row| row[6].abs() == 24));

    // 2. Triple-pi full Nyquist: A_z = (-1)^(x+y+z) => B_x = -2s, B_y = 2s, B_z = 0.
    let mut alpha_fn = vec![[0_i64; 3]; 64];
    for z in 0..4 {
        for y in 0..4 {
            for x in 0..4 {
                let s = if (x + y + z) % 2 == 0 { 1 } else { -1 };
                alpha_fn[site_idx(extents, x, y, z)][2] = s;
            }
        }
    }
    let flux_fn = periodic_curl(extents, &alpha_fn);
    let fn_summary = audit_kuhn_bridge(
        extents,
        [0, 0, 0],
        &alpha_fn,
        &flux_fn,
        KuhnAuditMode::ExactPotential,
    )
    .expect("full Nyquist");
    assert_eq!(fn_summary.native_eighths, 0);
    assert_eq!(fn_summary.kuhn_whitney_108, 0);
    assert_eq!(fn_summary.body_diag_nonzero_cells, 0);

    let fn_channels = ws.accumulate([0, 0, 0], &flux_fn).expect("accumulate fn");
    assert!(fn_channels.iter().all(|row| *row == [0; 7]));
}

#[test]
fn kuhn_bridge_guide_gauge_invariance_and_bilinear_channel_identity() {
    let extents = [3, 4, 3];
    let sites = 36;
    let mut alpha = vec![[0_i64; 3]; sites];
    let mut phi = vec![0_i64; sites];
    for s in 0..sites {
        alpha[s] = [
            ((s as i64 * 7 + 3) % 11) - 5,
            ((s as i64 * 5 + 1) % 9) - 4,
            ((s as i64 * 13 + 2) % 7) - 3,
        ];
        phi[s] = ((s as i64 * 17 + 4) % 13) - 6;
    }

    let guide = [19_i64, -7, 11];
    let mut flux = periodic_curl(extents, &alpha);
    for row in &mut flux {
        row[0] += guide[0];
        row[1] += guide[1];
        row[2] += guide[2];
    }

    let base = audit_kuhn_bridge(extents, guide, &alpha, &flux, KuhnAuditMode::ExactPotential)
        .expect("base audit");

    let [nx, ny, nz] = extents;
    let mut alpha_gauged = alpha.clone();
    for z in 0..nz {
        let zp = (z + 1) % nz;
        for y in 0..ny {
            let yp = (y + 1) % ny;
            for x in 0..nx {
                let xp = (x + 1) % nx;
                let s0 = site_idx(extents, x, y, z);
                alpha_gauged[s0][0] += phi[site_idx(extents, xp, y, z)] - phi[s0];
                alpha_gauged[s0][1] += phi[site_idx(extents, x, yp, z)] - phi[s0];
                alpha_gauged[s0][2] += phi[site_idx(extents, x, y, zp)] - phi[s0];
            }
        }
    }
    let gauged = audit_kuhn_bridge(
        extents,
        guide,
        &alpha_gauged,
        &flux,
        KuhnAuditMode::ExactPotential,
    )
    .expect("gauged audit");
    assert_eq!(base, gauged);

    let mut beta = vec![[0_i64; 3]; sites];
    for (s, row) in beta.iter_mut().enumerate() {
        *row = [
            ((s as i64 * 3 + 5) % 9) - 4,
            ((s as i64 * 11 + 2) % 7) - 3,
            ((s as i64 * 2 + 1) % 5) - 2,
        ];
    }
    let mixed = audit_kuhn_bridge(
        extents,
        guide,
        &beta,
        &flux,
        KuhnAuditMode::DivergenceFreePairing,
    )
    .expect("mixed div-free pairing");
    let mut ws = KuhnPairingWorkspace::new(extents).expect("ws");
    let q72 = ws.accumulate(guide, &flux).expect("accumulate");
    let p1_6 = periodic_p1_channels_6(extents, &beta);
    let mut inner = 0_i128;
    for s in 0..sites {
        for ch in 0..7 {
            inner += p1_6[s][ch] * q72[s][ch];
        }
    }
    assert_eq!(inner, mixed.kuhn_pairing_432);
}

struct BuiltMesh {
    n_vertices: usize,
    edges: Vec<[u32; 2]>,
    edge_id: BTreeMap<(usize, usize), u32>,
    face_id: BTreeMap<(usize, usize, usize), u32>,
    faces: Vec<SimplicialFace>,
    tets: Vec<SimplicialTet>,
    boundary: Vec<BoundaryTriangle>,
}

fn sort_tet_with_sign(mut v: [usize; 4], mut orient: i8) -> ([usize; 4], i8) {
    for i in 0..4 {
        for j in (i + 1)..4 {
            if v[i] > v[j] {
                v.swap(i, j);
                orient = -orient;
            }
        }
    }
    (v, orient)
}

fn build_mesh(n_vertices: usize, raw_tets: &[([usize; 4], i8)]) -> BuiltMesh {
    build_mesh_with_loose_faces(n_vertices, raw_tets, &[])
}

/// Also adds sorted vertex triples as faces, whether or not a tetrahedron has them.
fn build_mesh_with_loose_faces(
    n_vertices: usize,
    raw_tets: &[([usize; 4], i8)],
    loose: &[(usize, usize, usize)],
) -> BuiltMesh {
    let mut edge_set = BTreeSet::new();
    let mut face_set = BTreeSet::new();
    for &(a, b, c) in loose {
        edge_set.extend([(a, b), (a, c), (b, c)]);
        face_set.insert((a, b, c));
    }
    let mut tet_map: BTreeMap<[usize; 4], i8> = BTreeMap::new();

    for &(raw_v, raw_sign) in raw_tets {
        let (v, orient) = sort_tet_with_sign(raw_v, raw_sign);
        assert!(
            tet_map.insert(v, orient).is_none(),
            "duplicate tet vertex tuple {v:?} in build_mesh"
        );
        for &(a, b) in &[
            (v[0], v[1]),
            (v[0], v[2]),
            (v[0], v[3]),
            (v[1], v[2]),
            (v[1], v[3]),
            (v[2], v[3]),
        ] {
            edge_set.insert((a, b));
        }
        for &(a, b, c) in &[
            (v[0], v[1], v[2]),
            (v[0], v[1], v[3]),
            (v[0], v[2], v[3]),
            (v[1], v[2], v[3]),
        ] {
            face_set.insert((a, b, c));
        }
    }

    let mut edges = Vec::new();
    let mut edge_id = BTreeMap::new();
    for (u, v) in edge_set {
        let id = edges.len() as u32;
        edges.push([u as u32, v as u32]);
        edge_id.insert((u, v), id);
    }

    let mut faces = Vec::new();
    let mut face_id = BTreeMap::new();
    for (a, b, c) in face_set {
        let id = faces.len() as u32;
        faces.push(SimplicialFace {
            edges: [edge_id[&(a, b)], edge_id[&(a, c)], edge_id[&(b, c)]],
        });
        face_id.insert((a, b, c), id);
    }

    let mut tets = Vec::new();
    let mut face_bdry_count: BTreeMap<u32, i32> = BTreeMap::new();
    for (v, orient) in tet_map {
        let e = [
            edge_id[&(v[0], v[1])],
            edge_id[&(v[0], v[2])],
            edge_id[&(v[0], v[3])],
            edge_id[&(v[1], v[2])],
            edge_id[&(v[1], v[3])],
            edge_id[&(v[2], v[3])],
        ];
        let f_ids = [
            face_id[&(v[0], v[1], v[2])],
            face_id[&(v[0], v[1], v[3])],
            face_id[&(v[0], v[2], v[3])],
            face_id[&(v[1], v[2], v[3])],
        ];
        for (slot, &fs) in [-1_i32, 1, -1, 1].iter().enumerate() {
            *face_bdry_count.entry(f_ids[slot]).or_insert(0) += (orient as i32) * fs;
        }
        tets.push(SimplicialTet {
            edges: e,
            faces: f_ids,
            orient,
        });
    }

    let mut boundary = Vec::new();
    for (&fid, &mult) in &face_bdry_count {
        if mult != 0 {
            assert!(mult == 1 || mult == -1, "non-manifold boundary face {fid}");
            boundary.push(BoundaryTriangle {
                face: fid,
                edges: faces[fid as usize].edges,
                orient: mult as i8,
            });
        }
    }

    BuiltMesh {
        n_vertices,
        edges,
        edge_id,
        face_id,
        faces,
        tets,
        boundary,
    }
}

impl BuiltMesh {
    fn as_mesh(&self) -> SimplicialMesh<'_> {
        SimplicialMesh {
            n_vertices: self.n_vertices,
            edges: &self.edges,
            faces: &self.faces,
            tets: &self.tets,
        }
    }

    fn workspace(&self) -> SimplicialReplayWorkspace {
        SimplicialReplayWorkspace::new(self.n_vertices, self.edges.len(), self.faces.len())
            .expect("workspace")
    }

    fn curl(&self, a: &[i64]) -> Vec<i64> {
        self.faces
            .iter()
            .map(|f| a[f.edges[0] as usize] - a[f.edges[1] as usize] + a[f.edges[2] as usize])
            .collect()
    }

    fn grad(&self, phi: &[i64]) -> Vec<i64> {
        self.edges
            .iter()
            .map(|&[u, v]| phi[v as usize] - phi[u as usize])
            .collect()
    }
}

#[test]
fn closed_s3_5tet_gauge_invariance_closed_step_and_cup_asymmetry() {
    let s3 = build_mesh(
        5,
        &[
            ([1, 2, 3, 4], 1),
            ([0, 2, 3, 4], -1),
            ([0, 1, 3, 4], 1),
            ([0, 1, 2, 4], -1),
            ([0, 1, 2, 3], 1),
        ],
    );
    assert!(s3.boundary.is_empty(), "S^3 must have empty boundary");
    let mesh = s3.as_mesh();
    let mut ws = s3.workspace();

    let a0 = vec![2, -1, 3, 0, -2, 4, 1, -3, 2, 5];
    let b0 = s3.curl(&a0);
    let emf = vec![1, 0, -2, 1, 3, -1, 2, 0, -1, 1];
    let gauge = s3.grad(&[3, -2, 5, 1, -4]);
    let a1: Vec<i64> = (0..10).map(|i| a0[i] - emf[i] - gauge[i]).collect();
    let b1 = s3.curl(&a1);

    let a0_gauged: Vec<i64> = (0..10).map(|i| a0[i] + gauge[i]).collect();
    let h0 = eval_helicities(&mesh, SimplicialState { a: &a0, b: &b0 }).expect("h0");
    let h0g = eval_helicities(
        &mesh,
        SimplicialState {
            a: &a0_gauged,
            b: &b0,
        },
    )
    .expect("h0g");
    assert_eq!(h0.whitney3, h0g.whitney3);

    let ledger = ws
        .verify_closed_step(
            &mesh,
            SimplicialState { a: &a0, b: &b0 },
            SimplicialState { a: &a1, b: &b1 },
            &emf,
            &gauge,
            ClosedStepPolicy::BalanceOnly,
        )
        .expect("closed step balance");
    assert_ne!(ledger.work12, 0);
    assert_eq!(
        4 * (ledger.whitney3_after - ledger.whitney3_before) + ledger.work12,
        0
    );
    assert_eq!(
        ws.verify_closed_step(
            &mesh,
            SimplicialState { a: &a0, b: &b0 },
            SimplicialState { a: &a1, b: &b1 },
            &emf,
            &gauge,
            ClosedStepPolicy::RequireNeutral,
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::LedgerMismatch
        ))
    );

    let mut wrong_emf = emf.clone();
    wrong_emf[0] += 1;
    assert_eq!(
        ws.verify_closed_step(
            &mesh,
            SimplicialState { a: &a0, b: &b0 },
            SimplicialState { a: &a1, b: &b1 },
            &wrong_emf,
            &gauge,
            ClosedStepPolicy::RequireNeutral,
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::UpdateMismatch
        ))
    );

    let neg_gauge: Vec<i64> = gauge.iter().map(|&g| -g).collect();
    let neutral = ws
        .verify_closed_step(
            &mesh,
            SimplicialState { a: &a0, b: &b0 },
            SimplicialState {
                a: &a0_gauged,
                b: &b0,
            },
            &[0; 10],
            &neg_gauge,
            ClosedStepPolicy::RequireNeutral,
        )
        .expect("pure gauge neutral");
    assert_eq!(neutral.work12, 0);
    assert_eq!(neutral.whitney3_before, neutral.whitney3_after);

    let cup_ledger = verify_cup_step(
        &mesh,
        SimplicialState { a: &a0, b: &b0 },
        SimplicialState { a: &a1, b: &b1 },
    )
    .expect("polarized cup step");
    assert_eq!(
        2 * (cup_ledger.cup_after - cup_ledger.cup_before),
        cup_ledger.left_term2 + cup_ledger.right_term2
    );
    assert_ne!(cup_ledger.left_term2, cup_ledger.right_term2);
}

#[test]
fn single_tet_bounded_and_relative_step_fixture() {
    let single = build_mesh(4, &[([0, 1, 2, 3], 1)]);
    let mesh = single.as_mesh();
    let mut ws = single.workspace();
    assert_eq!(single.boundary.len(), 4);

    let a0 = vec![1, 0, 0, 0, 0, 1];
    let b0 = single.curl(&a0);
    let h = eval_helicities(&mesh, SimplicialState { a: &a0, b: &b0 }).expect("single tet h");
    assert_eq!(
        h,
        SimplicialHelicities {
            whitney3: 1,
            cup: 1
        }
    );

    let grad = single.grad(&[0, 1, 0, 0]);
    let ar1: Vec<i64> = (0..6).map(|i| a0[i] - grad[i]).collect();
    let br1 = single.curl(&ar1);
    assert_eq!(br1, b0);

    let bstep = ws
        .verify_bounded_step(
            &mesh,
            &single.boundary,
            SimplicialState { a: &a0, b: &b0 },
            SimplicialState { a: &ar1, b: &br1 },
        )
        .expect("bounded step");
    assert_ne!(bstep.boundary6, 0);

    let empty_csr = ChainCsr {
        offsets: &[0],
        terms: &[],
    };
    let owned_witness =
        synthesize_handle_witness(&mesh, &single.boundary, empty_csr, empty_csr, &[])
            .expect("single tet witness");
    let wall = BoundedWall {
        boundary: &single.boundary,
        longitudes: empty_csr,
        cuts: empty_csr,
        rims: empty_csr,
        witness: owned_witness.as_witness(),
    };
    let rel = ws
        .verify_relative_step(
            &mesh,
            &wall,
            SimplicialState { a: &a0, b: &b0 },
            SimplicialState { a: &a0, b: &b0 },
            SimplicialState { a: &a0, b: &b0 },
            SimplicialState { a: &ar1, b: &br1 },
            &[0; 6],
            &grad,
        )
        .expect("relative step");
    assert_eq!(rel.relative12_before, 0);
    assert_eq!(rel.relative12_after, 0);
    assert_eq!(rel.terms24.iter().sum::<i128>(), 0);
    assert_eq!(rel.terms24[1], -rel.terms24[2]);
    assert_ne!(rel.terms24[1], 0);

    // With zero states every ledger term vanishes, so only the Faraday check sees the circulation.
    let zero = SimplicialState {
        a: &[0; 6],
        b: &[0; 4],
    };
    let circulation = [0, 0, 0, 0, 0, 1];
    for (target, reference) in [(&circulation, &[0; 6]), (&[0; 6], &circulation)] {
        assert_eq!(
            ws.verify_relative_step(&mesh, &wall, zero, zero, zero, zero, target, reference),
            Err(SimplicialHelicityError::Rejected(
                SimplicialReject::UpdateMismatch
            ))
        );
    }
}

/// The triangles `{3s, 3s + 1, 3s + 2}` joined in a cycle by three prisms.
fn solid_torus_tets() -> Vec<([usize; 4], i8)> {
    let prism = |a: [usize; 3], b: [usize; 3]| {
        [
            ([a[0], a[1], a[2], b[2]], 1),
            ([a[0], a[1], b[1], b[2]], -1),
            ([a[0], b[0], b[1], b[2]], 1),
        ]
    };
    [
        prism([0, 1, 2], [3, 4, 5]),
        prism([3, 4, 5], [6, 7, 8]),
        prism([6, 7, 8], [0, 1, 2]),
    ]
    .concat()
}

/// Spanning tree and face deductions that reach every edge from vertex 0, if there are any.
fn handle_free_deduction(mesh: &SimplicialMesh<'_>) -> Option<(Vec<u32>, Vec<u32>)> {
    let mut reached = vec![false; mesh.n_vertices];
    let mut known = vec![false; mesh.edges.len()];
    reached[0] = true;
    let mut tree = Vec::new();
    while let Some(e) = (0..known.len()).find(|&e| {
        mesh.edges[e]
            .iter()
            .filter(|&&v| reached[v as usize])
            .count()
            == 1
    }) {
        mesh.edges[e]
            .iter()
            .for_each(|&v| reached[v as usize] = true);
        known[e] = true;
        tree.push(e as u32);
    }
    let mut faces = Vec::new();
    while let Some(f) = (0..mesh.faces.len()).find(|&f| {
        mesh.faces[f]
            .edges
            .iter()
            .filter(|&&e| known[e as usize])
            .count()
            == 2
    }) {
        mesh.faces[f]
            .edges
            .iter()
            .for_each(|&e| known[e as usize] = true);
        faces.push(f as u32);
    }
    known.iter().all(|&k| k).then_some((tree, faces))
}

// The triangle (0, 3, 6) spans the hole. Deducing an edge from it hid the handle, and the
// accepted helicity then depended on the gauge.
#[test]
fn a_loose_face_cannot_replace_a_handle() {
    let tets = solid_torus_tets();
    assert!(handle_free_deduction(&build_mesh(9, &tets).as_mesh()).is_none());

    let torus = build_mesh_with_loose_faces(9, &tets, &[(0, 3, 6)]);
    assert_eq!((torus.boundary.len(), torus.faces.len()), (18, 28));
    let mesh = torus.as_mesh();
    let empty = ChainCsr {
        offsets: &[0],
        terms: &[],
    };
    let rejected = SimplicialHelicityError::Rejected(SimplicialReject::NonManifoldFace);
    assert_eq!(
        synthesize_handle_witness(&mesh, &torus.boundary, empty, empty, &[]).unwrap_err(),
        rejected
    );

    // A loose face away from the body is rejected too.
    let apart = build_mesh_with_loose_faces(7, &[([0, 1, 2, 3], 1)], &[(4, 5, 6)]);
    assert_eq!(
        synthesize_handle_witness(&apart.as_mesh(), &apart.boundary, empty, empty, &[])
            .unwrap_err(),
        rejected
    );

    let (tree_edges, deduction_faces) = handle_free_deduction(&mesh).unwrap();
    let wall = BoundedWall {
        boundary: &torus.boundary,
        longitudes: empty,
        cuts: empty,
        rims: empty,
        witness: HandleBasisWitness {
            roots: &[0],
            tree_edges: &tree_edges,
            free_edges: &[],
            deduction_faces: &deduction_faces,
            cohomology_generators: &[],
            cut_dual_potentials: &[],
        },
    };
    let zero_a = vec![0; mesh.edges.len()];
    let zero_b = vec![0; mesh.faces.len()];
    let zero = SimplicialState {
        a: &zero_a,
        b: &zero_b,
    };
    let mut ws = torus.workspace();
    assert_eq!(
        ws.verify_relative_snapshot(&mesh, &wall, zero, zero)
            .unwrap_err(),
        rejected
    );
    assert_eq!(
        ws.verify_relative_step(&mesh, &wall, zero, zero, zero, zero, &zero_a, &zero_a)
            .unwrap_err(),
        rejected
    );
    assert_eq!(
        ws.verify_bounded_step(&mesh, &torus.boundary, zero, zero)
            .unwrap_err(),
        rejected
    );
}

#[test]
fn loose_faces_at_every_position_and_multiplicity_are_rejected() {
    let rejected = SimplicialHelicityError::Rejected(SimplicialReject::NonManifoldFace);
    let empty = ChainCsr {
        offsets: &[0],
        terms: &[],
    };
    // Build a valid single-tet mesh on vertices 3..=6 so loose faces can be placed before
    // all tet faces (index 0), in the middle, at the last index, or in pairs.
    let tet = [([3, 4, 5, 6], 1)];
    for (n_vertices, loose, expected_positions) in [
        (7, vec![(0, 1, 2)], vec![0usize]),
        (8, vec![(3, 4, 7)], vec![2usize]),
        (10, vec![(7, 8, 9)], vec![4usize]),
        (10, vec![(0, 1, 2), (7, 8, 9)], vec![0usize, 5usize]),
    ] {
        let built = build_mesh_with_loose_faces(n_vertices, &tet, &loose);
        for (&triple, &pos) in loose.iter().zip(&expected_positions) {
            assert_eq!(built.face_id[&triple] as usize, pos);
        }
        let mesh = built.as_mesh();
        assert_eq!(
            synthesize_handle_witness(&mesh, &built.boundary, empty, empty, &[]).unwrap_err(),
            rejected
        );
        let wall = BoundedWall {
            boundary: &built.boundary,
            longitudes: empty,
            cuts: empty,
            rims: empty,
            witness: HandleBasisWitness {
                roots: &[0],
                tree_edges: &[],
                free_edges: &[],
                deduction_faces: &[],
                cohomology_generators: &[],
                cut_dual_potentials: &[],
            },
        };
        let zero_a = vec![0; mesh.edges.len()];
        let zero_b = vec![0; mesh.faces.len()];
        let zero = SimplicialState {
            a: &zero_a,
            b: &zero_b,
        };
        let mut ws = built.workspace();
        assert_eq!(
            ws.verify_relative_snapshot(&mesh, &wall, zero, zero)
                .unwrap_err(),
            rejected
        );
        assert_eq!(
            ws.verify_relative_step(&mesh, &wall, zero, zero, zero, zero, &zero_a, &zero_a)
                .unwrap_err(),
            rejected
        );
        assert_eq!(
            ws.verify_bounded_step(&mesh, &built.boundary, zero, zero)
                .unwrap_err(),
            rejected
        );
    }
}

#[test]
fn solid_torus_b1_handle_gauge_invariance_five_term_ledger_and_omitted_handle_rejection() {
    let torus = build_mesh(9, &solid_torus_tets());
    assert_eq!(torus.tets.len(), 9);
    assert_eq!(torus.boundary.len(), 18);
    let mesh = torus.as_mesh();
    let mut ws = torus.workspace();

    let f_cut = *torus.face_id.get(&(0, 1, 2)).expect("cut face");
    let e01 = *torus.edge_id.get(&(0, 1)).expect("e01");
    let e02 = *torus.edge_id.get(&(0, 2)).expect("e02");
    let e12 = *torus.edge_id.get(&(1, 2)).expect("e12");
    let e03 = *torus.edge_id.get(&(0, 3)).expect("e03");
    let e36 = *torus.edge_id.get(&(3, 6)).expect("e36");
    let e06 = *torus.edge_id.get(&(0, 6)).expect("e06");

    // Closed non-exact cohomology generator z_harm (G_0(z_harm) = +1).
    let mut z_harm = vec![0_i64; mesh.edges.len()];
    for (idx, &[u, v]) in torus.edges.iter().enumerate() {
        if u < 3 && v >= 6 {
            z_harm[idx] = -1;
        }
    }
    assert!(torus.curl(&z_harm).iter().all(|&x| x == 0));

    let long_terms = [
        ChainTerm {
            index: e03,
            coeff: 1,
        },
        ChainTerm {
            index: e36,
            coeff: 1,
        },
        ChainTerm {
            index: e06,
            coeff: -1,
        },
    ];

    let mut a_t0 = vec![0_i64; mesh.edges.len()];
    for (i, v) in a_t0.iter_mut().enumerate() {
        *v = ((i as i64 * 5 + 1) % 7) - 3;
    }
    let b_t0 = torus.curl(&a_t0);

    // Poloidal generator with zero boundary normal flux and +1 flux across cut disk (0,1,2).
    let mut w_poloidal = vec![0_i64; mesh.edges.len()];
    for (idx, &[u, v]) in torus.edges.iter().enumerate() {
        let pu = u % 3;
        let pv = v % 3;
        if pu == 0 && pv == 1 {
            w_poloidal[idx] = 1;
        } else if pu == 1 && pv == 0 {
            w_poloidal[idx] = -1;
        }
    }
    let b_poloidal = torus.curl(&w_poloidal);
    for tri in &torus.boundary {
        assert_eq!(b_poloidal[tri.face as usize], 0);
    }
    assert_eq!(b_poloidal[f_cut as usize], 1);

    let p_check = eval_pairing12(&mesh, &z_harm, &b_poloidal).expect("pairing check");
    assert!(p_check == 12 || p_check == -12);
    let cut_sign = (p_check / 12) as i32;

    let cut_terms = [ChainTerm {
        index: f_cut,
        coeff: cut_sign,
    }];
    let rim_terms = [
        ChainTerm {
            index: e01,
            coeff: cut_sign,
        },
        ChainTerm {
            index: e02,
            coeff: -cut_sign,
        },
        ChainTerm {
            index: e12,
            coeff: cut_sign,
        },
    ];
    let long_csr = ChainCsr {
        offsets: &[0, 3],
        terms: &long_terms,
    };
    let cuts_csr = ChainCsr {
        offsets: &[0, 1],
        terms: &cut_terms,
    };
    let owned_witness =
        synthesize_handle_witness(&mesh, &torus.boundary, long_csr, cuts_csr, &z_harm)
            .expect("witness");
    let wall = BoundedWall {
        boundary: &torus.boundary,
        longitudes: long_csr,
        cuts: cuts_csr,
        rims: ChainCsr {
            offsets: &[0, 3],
            terms: &rim_terms,
        },
        witness: owned_witness.as_witness(),
    };

    let a_r0: Vec<i64> = (0..mesh.edges.len())
        .map(|i| a_t0[i] - 2 * w_poloidal[i])
        .collect();
    let b_r0 = torus.curl(&a_r0);

    // Regression (P1): Omitting the handle (zero-row CSR) on the b_1 = 1 solid torus must be rejected.
    let empty_csr = ChainCsr {
        offsets: &[0],
        terms: &[],
    };
    assert_eq!(
        synthesize_handle_witness(&mesh, &torus.boundary, empty_csr, empty_csr, &[]),
        Err(SimplicialHelicityError::GreedySynthesisExhausted)
    );
    // Regression (P2): Valid generator paired with an empty cut row must fail synthesis
    // with CutDualityMismatch on the non-tree interior face residual.
    let empty_cut_row = ChainCsr {
        offsets: &[0, 0],
        terms: &[],
    };
    assert_eq!(
        synthesize_handle_witness(&mesh, &torus.boundary, long_csr, empty_cut_row, &z_harm),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CutDualityMismatch
        ))
    );
    // Regression (P2): Reversed longitude orientation gives G(h) = -1 != +1 and must fail
    // synthesis immediately with InvalidHandleBasis.
    let rev_long_terms = [
        ChainTerm {
            index: e03,
            coeff: -1,
        },
        ChainTerm {
            index: e36,
            coeff: -1,
        },
        ChainTerm {
            index: e06,
            coeff: 1,
        },
    ];
    let rev_long_csr = ChainCsr {
        offsets: &[0, 3],
        terms: &rev_long_terms,
    };
    assert_eq!(
        synthesize_handle_witness(&mesh, &torus.boundary, rev_long_csr, cuts_csr, &z_harm),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::InvalidHandleBasis
        ))
    );
    let omitted_wall = BoundedWall {
        boundary: &torus.boundary,
        longitudes: empty_csr,
        cuts: empty_csr,
        rims: empty_csr,
        witness: HandleBasisWitness {
            roots: &owned_witness.roots,
            tree_edges: &owned_witness.tree_edges,
            free_edges: &[],
            deduction_faces: &[],
            cohomology_generators: &[],
            cut_dual_potentials: &[],
        },
    };
    assert_eq!(
        ws.verify_relative_snapshot(
            &mesh,
            &omitted_wall,
            SimplicialState { a: &a_t0, b: &b_t0 },
            SimplicialState { a: &a_r0, b: &b_r0 },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::IncompleteHandleBasis
        ))
    );

    // Regression: Corrupted cut sign fails interior cut duality check.
    let flipped_cut_terms = [ChainTerm {
        index: f_cut,
        coeff: -cut_sign,
    }];
    let flipped_rim_terms = [
        ChainTerm {
            index: e01,
            coeff: -cut_sign,
        },
        ChainTerm {
            index: e02,
            coeff: cut_sign,
        },
        ChainTerm {
            index: e12,
            coeff: -cut_sign,
        },
    ];
    let bad_cut_wall = BoundedWall {
        boundary: &torus.boundary,
        longitudes: wall.longitudes,
        cuts: ChainCsr {
            offsets: &[0, 1],
            terms: &flipped_cut_terms,
        },
        rims: ChainCsr {
            offsets: &[0, 3],
            terms: &flipped_rim_terms,
        },
        witness: owned_witness.as_witness(),
    };
    assert_eq!(
        ws.verify_relative_snapshot(
            &mesh,
            &bad_cut_wall,
            SimplicialState { a: &a_t0, b: &b_t0 },
            SimplicialState { a: &a_r0, b: &b_r0 },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CutDualityMismatch
        ))
    );

    // Regression: Corrupted rim fails rim incidence check.
    let bad_rim_wall = BoundedWall {
        boundary: &torus.boundary,
        longitudes: wall.longitudes,
        cuts: wall.cuts,
        rims: ChainCsr {
            offsets: &[0, 2],
            terms: &rim_terms[..2],
        },
        witness: owned_witness.as_witness(),
    };
    assert_eq!(
        ws.verify_relative_snapshot(
            &mesh,
            &bad_rim_wall,
            SimplicialState { a: &a_t0, b: &b_t0 },
            SimplicialState { a: &a_r0, b: &b_r0 },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::RimIncidenceMismatch
        ))
    );

    // Regression (P2): Cancelling +1/-1 interior terms in rim CSR preserve net boundary
    // support and must be accepted, while a nonzero net interior rim term must be rejected.
    // Find an interior edge (or add a cancelling pair on a dummy edge if all edges lie on boundary;
    // on the 9-tet solid torus, all edges lie on boundary, so test a disconnected torus+interior-edge
    // complex below alongside the boundary-only tet i128::MIN potential regression).

    // Valid snapshot and harmonic gauge invariance under 3 * z_harm.
    let snap_base = ws
        .verify_relative_snapshot(
            &mesh,
            &wall,
            SimplicialState { a: &a_t0, b: &b_t0 },
            SimplicialState { a: &a_r0, b: &b_r0 },
        )
        .expect("solid torus snapshot");
    let a_t0_harm: Vec<i64> = (0..mesh.edges.len())
        .map(|i| a_t0[i] + 3 * z_harm[i])
        .collect();
    let snap_harm = ws
        .verify_relative_snapshot(
            &mesh,
            &wall,
            SimplicialState {
                a: &a_t0_harm,
                b: &b_t0,
            },
            SimplicialState { a: &a_r0, b: &b_r0 },
        )
        .expect("solid torus harmonic-gauged snapshot");
    assert_eq!(snap_base, snap_harm);

    // Valid 5-term relative midpoint ledger with all 5 terms nonzero.
    let mut emf_r = vec![0_i64; mesh.edges.len()];
    for (i, v) in emf_r.iter_mut().enumerate() {
        *v = ((i as i64 * 3 + 2) % 5) - 2 + z_harm[i];
    }
    let emf_t: Vec<i64> = (0..mesh.edges.len())
        .map(|i| emf_r[i] + w_poloidal[i] + 2 * z_harm[i])
        .collect();

    let a_t1: Vec<i64> = (0..mesh.edges.len()).map(|i| a_t0[i] - emf_t[i]).collect();
    let b_t1 = torus.curl(&a_t1);
    let a_r1: Vec<i64> = (0..mesh.edges.len()).map(|i| a_r0[i] - emf_r[i]).collect();
    let b_r1 = torus.curl(&a_r1);

    let rel_step = ws
        .verify_relative_step(
            &mesh,
            &wall,
            SimplicialState { a: &a_t0, b: &b_t0 },
            SimplicialState { a: &a_r0, b: &b_r0 },
            SimplicialState { a: &a_t1, b: &b_t1 },
            SimplicialState { a: &a_r1, b: &b_r1 },
            &emf_t,
            &emf_r,
        )
        .expect("solid torus 5-term relative step");

    assert_eq!(
        rel_step.terms24.iter().sum::<i128>(),
        2 * (rel_step.relative12_after - rel_step.relative12_before)
    );
    assert_eq!(rel_step.terms24[3], 288 * i128::from(cut_sign));
    assert_eq!(rel_step.terms24[4], -192 * i128::from(cut_sign));
    for (idx, &term) in rel_step.terms24.iter().enumerate() {
        assert_ne!(
            term, 0,
            "expected term {idx} to be nonzero in solid torus test"
        );
    }
}

#[test]
fn regressions_for_boundary_completeness_tet_incidence_closedness_and_unreferenced_caps() {
    let single = build_mesh(4, &[([0, 1, 2, 3], 1)]);
    let mut ws = single.workspace();

    // Regression 1a (P1/P2): Omitting boundary faces on an open single tet must fail both
    // witness synthesis and relative snapshot with BoundaryIncidenceMismatch.
    let a_one = [1, 0, 0, 0, 0, 1];
    let b_one = [1, 1, 1, 1];
    let a_zero = [0_i64; 6];
    let b_zero = [0_i64; 4];
    let empty_csr = ChainCsr {
        offsets: &[0],
        terms: &[],
    };
    assert_eq!(
        synthesize_handle_witness(&single.as_mesh(), &[], empty_csr, empty_csr, &[]),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::BoundaryIncidenceMismatch
        ))
    );
    let single_witness = synthesize_handle_witness(
        &single.as_mesh(),
        &single.boundary,
        empty_csr,
        empty_csr,
        &[],
    )
    .expect("witness");
    let empty_boundary_wall = BoundedWall {
        boundary: &[],
        longitudes: empty_csr,
        cuts: empty_csr,
        rims: empty_csr,
        witness: single_witness.as_witness(),
    };
    assert_eq!(
        ws.verify_relative_snapshot(
            &single.as_mesh(),
            &empty_boundary_wall,
            SimplicialState {
                a: &a_one,
                b: &b_one
            },
            SimplicialState {
                a: &a_zero,
                b: &b_zero
            },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::BoundaryIncidenceMismatch
        ))
    );

    // Regression 1b (P1): No-op zero-EMF closed step on an open single tet must fail with MeshNotClosed.
    assert_eq!(
        ws.verify_closed_step(
            &single.as_mesh(),
            SimplicialState {
                a: &a_one,
                b: &b_one
            },
            SimplicialState {
                a: &a_one,
                b: &b_one
            },
            &[0; 6],
            &[0; 6],
            ClosedStepPolicy::BalanceOnly,
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::MeshNotClosed
        ))
    );

    // Regression 2 (P1): Permuted tet edges that accidentally yield identical numerical curls
    // must be rejected by tet-to-face incidence validation.
    let a_perm = [1, 2, 3, 4, 5, 6];
    let b_perm = [3, 3, 5, 5];
    let good = eval_helicities(
        &single.as_mesh(),
        SimplicialState {
            a: &a_perm,
            b: &b_perm,
        },
    )
    .expect("valid single tet");
    assert_eq!(good.whitney3, 8);

    let mut bad_tets = single.tets.clone();
    bad_tets[0].edges = [4, 2, 3, 0, 1, 5];
    let bad_tet_mesh = SimplicialMesh {
        n_vertices: single.n_vertices,
        edges: &single.edges,
        faces: &single.faces,
        tets: &bad_tets,
    };
    assert_eq!(
        eval_helicities(
            &bad_tet_mesh,
            SimplicialState {
                a: &a_perm,
                b: &b_perm,
            },
        ),
        Err(SimplicialReject::TetIncidenceMismatch)
    );

    // Regression 3 (P2): Extra declared unreferenced edge with COCHAIN_LIMIT + 1 must be rejected.
    let mut extra_edges = single.edges.clone();
    extra_edges.push([3, 4]);
    let extra_mesh = SimplicialMesh {
        n_vertices: single.n_vertices + 1,
        edges: &extra_edges,
        faces: &single.faces,
        tets: &single.tets,
    };
    let a_over = [1, 0, 0, 0, 0, 1, COCHAIN_LIMIT + 1];
    assert_eq!(
        eval_helicities(
            &extra_mesh,
            SimplicialState {
                a: &a_over,
                b: &b_one
            },
        ),
        Err(SimplicialReject::MagnitudeExceeded)
    );
    assert_eq!(
        eval_pairing12(&extra_mesh, &a_over, &b_one),
        Err(SimplicialReject::MagnitudeExceeded)
    );
    assert_eq!(
        verify_curl(&extra_mesh, &a_over, &b_one),
        Err(SimplicialReject::MagnitudeExceeded)
    );

    // Regression 3b (P1): Duplicating a single tetrahedron with opposite orientation makes
    // every face have one +1 and one -1 incidence, yet must be rejected by canonical simplex uniqueness.
    let mut dup_tets = single.tets.clone();
    let mut flipped = dup_tets[0];
    flipped.orient = -flipped.orient;
    dup_tets.push(flipped);
    let dup_mesh = SimplicialMesh {
        n_vertices: single.n_vertices,
        edges: &single.edges,
        faces: &single.faces,
        tets: &dup_tets,
    };
    assert_eq!(
        ws.verify_closed_step(
            &dup_mesh,
            SimplicialState {
                a: &a_one,
                b: &b_one,
            },
            SimplicialState {
                a: &a_zero,
                b: &b_zero,
            },
            &a_one,
            &a_zero,
            ClosedStepPolicy::RequireNeutral,
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::UnsortedOrDuplicateSimplex
        ))
    );

    // Regression 4 (P1): Two 5-tet S^3 spheres glued along one shared triangle (0,1,2)
    // have 4 distinct tets meeting at that triangle (two +1, two -1), so signed face sums
    // cancel to zero yet the complex is non-manifold and must be rejected.
    let mut glued_raw = vec![
        ([1, 2, 3, 4], 1_i8),
        ([0, 2, 3, 4], -1),
        ([0, 1, 3, 4], 1),
        ([0, 1, 2, 4], -1),
        ([0, 1, 2, 3], 1),
        // Second 5-tet S^3 sharing triangle (0, 1, 2) with vertices {0, 1, 2, 5, 6}:
        ([1, 2, 5, 6], 1),
        ([0, 2, 5, 6], -1),
        ([0, 1, 5, 6], 1),
        ([0, 1, 2, 6], -1),
        ([0, 1, 2, 5], 1),
    ];
    let glued = build_mesh(7, &glued_raw);
    glued_raw.clear();
    let mut glued_ws = glued.workspace();
    let glued_a = vec![0_i64; glued.edges.len()];
    let glued_b = vec![0_i64; glued.faces.len()];
    assert_eq!(
        glued_ws.verify_closed_step(
            &glued.as_mesh(),
            SimplicialState {
                a: &glued_a,
                b: &glued_b,
            },
            SimplicialState {
                a: &glued_a,
                b: &glued_b,
            },
            &glued_a,
            &glued_a,
            ClosedStepPolicy::BalanceOnly,
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::NonManifoldFace
        ))
    );

    // Regression 5 (P2): Appending a repeated/already-known face to deduction_faces
    // must be rejected so verification work stays strictly bounded by mesh caps.
    let mut padded_faces = single_witness.deduction_faces.clone();
    padded_faces.push(single_witness.deduction_faces[0]);
    let padded_wall = BoundedWall {
        boundary: &single.boundary,
        longitudes: empty_csr,
        cuts: empty_csr,
        rims: empty_csr,
        witness: HandleBasisWitness {
            roots: &single_witness.roots,
            tree_edges: &single_witness.tree_edges,
            free_edges: &single_witness.free_edges,
            deduction_faces: &padded_faces,
            cohomology_generators: &single_witness.cohomology_generators,
            cut_dual_potentials: &single_witness.cut_dual_potentials,
        },
    };
    assert_eq!(
        ws.verify_relative_snapshot(
            &single.as_mesh(),
            &padded_wall,
            SimplicialState {
                a: &a_one,
                b: &b_one,
            },
            SimplicialState {
                a: &a_one,
                b: &b_one,
            },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::IncompleteHandleBasis
        ))
    );

    // Regression 6 (P2): Supplying more handles than b_1 on a contractible single tet
    // must fail synthesis with InvalidHandleBasis (not GreedySynthesisExhausted), and
    // colliding/repeated free edges in a raw witness must be rejected immediately.
    let one_empty_row = ChainCsr {
        offsets: &[0, 0],
        terms: &[],
    };
    assert_eq!(
        synthesize_handle_witness(
            &single.as_mesh(),
            &single.boundary,
            one_empty_row,
            one_empty_row,
            &[0; 6]
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::InvalidHandleBasis
        ))
    );
    let tree_collision_wall = BoundedWall {
        boundary: &single.boundary,
        longitudes: one_empty_row,
        cuts: one_empty_row,
        rims: one_empty_row,
        witness: HandleBasisWitness {
            roots: &single_witness.roots,
            tree_edges: &single_witness.tree_edges,
            free_edges: &[single_witness.tree_edges[0]],
            deduction_faces: &single_witness.deduction_faces,
            cohomology_generators: &[0; 6],
            cut_dual_potentials: &[0],
        },
    };
    assert_eq!(
        ws.verify_relative_snapshot(
            &single.as_mesh(),
            &tree_collision_wall,
            SimplicialState {
                a: &a_one,
                b: &b_one,
            },
            SimplicialState {
                a: &a_one,
                b: &b_one,
            },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::IncompleteHandleBasis
        ))
    );

    // Independent analytical expected-value fixture for unconstrained single-face impulse
    // flux[(0,0,0)] = [1, 0, 0] on a 2x2x2 periodic grid.
    let mut impulse_flux = vec![[0_i64; 3]; 8];
    impulse_flux[site_idx([2, 2, 2], 0, 0, 0)][0] = 1;
    let mut kws = KuhnPairingWorkspace::new([2, 2, 2]).expect("2x2x2 ws");
    let ch = kws.accumulate([0, 0, 0], &impulse_flux).expect("impulse");
    assert_eq!(ch[site_idx([2, 2, 2], 0, 0, 0)][0], 2);
    assert_eq!(ch[site_idx([2, 2, 2], 1, 0, 0)][0], 10);
    assert_eq!(ch[site_idx([2, 2, 2], 0, 0, 0)][6], 6);
    assert_eq!(ch[site_idx([2, 2, 2], 1, 0, 0)][6], 6);
    let sum_ch = |c: usize| ch.iter().map(|r| r[c]).sum::<i128>();
    // Analytical sums across all 8 sites: x=36, y=-12, z=-12, xy=12, xz=12, yz=-12, xyz=12.
    // Pairing with constant unit potentials: e_x -> 36+12+12+12 = 72 (= 1), e_y -> -12+12-12+12 = 0, e_z -> 0.
    assert_eq!(sum_ch(0), 36);
    assert_eq!(sum_ch(1), -12);
    assert_eq!(sum_ch(2), -12);
    assert_eq!(sum_ch(3), 12);
    assert_eq!(sum_ch(4), 12);
    assert_eq!(sum_ch(5), -12);
    assert_eq!(sum_ch(6), 12);
    let unit_x_potential = vec![[1_i64, 0, 0]; 8];
    let impulse_unconstrained = audit_kuhn_bridge(
        [2, 2, 2],
        [0, 0, 0],
        &unit_x_potential,
        &impulse_flux,
        KuhnAuditMode::UnconstrainedPairing,
    )
    .expect("unconstrained impulse pairing");
    assert_eq!(impulse_unconstrained.native_eighths, 8);
    assert_eq!(impulse_unconstrained.kuhn_pairing_432, 432);
    assert_eq!(
        audit_kuhn_bridge(
            [2, 2, 2],
            [0, 0, 0],
            &unit_x_potential,
            &impulse_flux,
            KuhnAuditMode::DivergenceFreePairing,
        ),
        Err(SimplicialReject::DivergenceMismatch)
    );

    // Regression 7 (P2): Disconnected solid torus + boundary-only single tetrahedron + interior
    // bipyramid edge: verifies (a) unconstrained i128::MIN dual potential on boundary-only tet
    // does not overflow, and (b) cancelling +1/-1 rim terms on an interior edge are accepted
    // while a nonzero net interior rim term is rejected with RimIncidenceMismatch.
    let prism = |a: [usize; 3], b: [usize; 3]| -> [([usize; 4], i8); 3] {
        [
            ([a[0], a[1], a[2], b[2]], 1),
            ([a[0], a[1], b[1], b[2]], -1),
            ([a[0], b[0], b[1], b[2]], 1),
        ]
    };
    let mut combo_raw = Vec::new();
    combo_raw.extend_from_slice(&prism([0, 1, 2], [3, 4, 5]));
    combo_raw.extend_from_slice(&prism([3, 4, 5], [6, 7, 8]));
    combo_raw.extend_from_slice(&prism([6, 7, 8], [0, 1, 2]));
    // Disconnected boundary-only single tetrahedron on vertices 9..13.
    combo_raw.push(([9, 10, 11, 12], 1));
    // Disconnected 2-tet ball on vertices 13..18 sharing interior face (13, 14, 15) with opposite
    // orientations so setting both dual potentials to i128::MIN exercises exact `u_pos - u_neg == 0`.
    combo_raw.push(([13, 14, 15, 16], 1));
    combo_raw.push(([13, 14, 15, 17], -1));
    // Disconnected 3-tet bipyramid on vertices 18..23 with purely interior axis edge (18, 19).
    combo_raw.push(([18, 19, 20, 21], 1));
    combo_raw.push(([18, 19, 21, 22], 1));
    combo_raw.push(([18, 19, 22, 20], 1));
    let combo = build_mesh(23, &combo_raw);
    let combo_mesh = combo.as_mesh();
    let mut combo_ws = combo.workspace();

    let f_cut = *combo.face_id.get(&(0, 1, 2)).expect("cut face");
    let e01 = *combo.edge_id.get(&(0, 1)).expect("e01");
    let e02 = *combo.edge_id.get(&(0, 2)).expect("e02");
    let e12 = *combo.edge_id.get(&(1, 2)).expect("e12");
    let e03 = *combo.edge_id.get(&(0, 3)).expect("e03");
    let e36 = *combo.edge_id.get(&(3, 6)).expect("e36");
    let e06 = *combo.edge_id.get(&(0, 6)).expect("e06");
    let e_interior = *combo
        .edge_id
        .get(&(18, 19))
        .expect("interior bipyramid edge");

    let mut z_combo = vec![0_i64; combo_mesh.edges.len()];
    for (idx, &[u, v]) in combo.edges.iter().enumerate() {
        if u < 3 && (6..9).contains(&v) {
            z_combo[idx] = -1;
        }
    }
    let mut w_pol = vec![0_i64; combo_mesh.edges.len()];
    for (idx, &[u, v]) in combo.edges.iter().enumerate() {
        if u < 9 && v < 9 {
            let (pu, pv) = (u % 3, v % 3);
            if pu == 0 && pv == 1 {
                w_pol[idx] = 1;
            } else if pu == 1 && pv == 0 {
                w_pol[idx] = -1;
            }
        }
    }
    let b_pol = combo.curl(&w_pol);
    let cut_sign = (eval_pairing12(&combo_mesh, &z_combo, &b_pol).expect("pair") / 12) as i32;
    let long_terms = [
        ChainTerm {
            index: e03,
            coeff: 1,
        },
        ChainTerm {
            index: e36,
            coeff: 1,
        },
        ChainTerm {
            index: e06,
            coeff: -1,
        },
    ];
    let cut_terms = [ChainTerm {
        index: f_cut,
        coeff: cut_sign,
    }];
    let long_csr = ChainCsr {
        offsets: &[0, 3],
        terms: &long_terms,
    };
    let cuts_csr = ChainCsr {
        offsets: &[0, 1],
        terms: &cut_terms,
    };
    let mut combo_wit =
        synthesize_handle_witness(&combo_mesh, &combo.boundary, long_csr, cuts_csr, &z_combo)
            .expect("combo witness");

    // Set both the boundary-only tet (9..13) AND both tets of the disconnected 2-tet ball (13..18)
    // to constant extreme potential i128::MIN; shared interior face (13,14,15) has u_pos - u_neg == 0.
    for (ti, t) in combo.tets.iter().enumerate() {
        let v0 = combo.edges[t.edges[0] as usize][0];
        if v0 == 9 || v0 == 13 {
            combo_wit.cut_dual_potentials[ti] = i128::MIN;
        }
    }

    // Cancelling +1 / -1 terms on interior edge e_interior must be accepted.
    let cancel_rim_terms = [
        ChainTerm {
            index: e01,
            coeff: cut_sign,
        },
        ChainTerm {
            index: e02,
            coeff: -cut_sign,
        },
        ChainTerm {
            index: e12,
            coeff: cut_sign,
        },
        ChainTerm {
            index: e_interior,
            coeff: 1,
        },
        ChainTerm {
            index: e_interior,
            coeff: -1,
        },
    ];
    let cancel_wall = BoundedWall {
        boundary: &combo.boundary,
        longitudes: ChainCsr {
            offsets: &[0, 3],
            terms: &long_terms,
        },
        cuts: cuts_csr,
        rims: ChainCsr {
            offsets: &[0, 5],
            terms: &cancel_rim_terms,
        },
        witness: combo_wit.as_witness(),
    };
    let z_a = vec![0_i64; combo_mesh.edges.len()];
    let z_b = vec![0_i64; combo_mesh.faces.len()];
    assert_eq!(
        combo_ws.verify_relative_snapshot(
            &combo_mesh,
            &cancel_wall,
            SimplicialState { a: &z_a, b: &z_b },
            SimplicialState { a: &z_a, b: &z_b },
        ),
        Ok(0)
    );

    // Nonzero net coefficient on interior edge e_interior must fail with RimIncidenceMismatch.
    let bad_net_rim_terms = [
        ChainTerm {
            index: e01,
            coeff: cut_sign,
        },
        ChainTerm {
            index: e02,
            coeff: -cut_sign,
        },
        ChainTerm {
            index: e12,
            coeff: cut_sign,
        },
        ChainTerm {
            index: e_interior,
            coeff: 1,
        },
    ];
    let bad_net_wall = BoundedWall {
        boundary: &combo.boundary,
        longitudes: ChainCsr {
            offsets: &[0, 3],
            terms: &long_terms,
        },
        cuts: cuts_csr,
        rims: ChainCsr {
            offsets: &[0, 4],
            terms: &bad_net_rim_terms,
        },
        witness: combo_wit.as_witness(),
    };
    assert_eq!(
        combo_ws.verify_relative_snapshot(
            &combo_mesh,
            &bad_net_wall,
            SimplicialState { a: &z_a, b: &z_b },
            SimplicialState { a: &z_a, b: &z_b },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::RimIncidenceMismatch
        ))
    );

    // Opposite extreme potentials (i128::MAX vs i128::MIN) across the shared interior face of the
    // disconnected 2-tet ball must fail with Overflow, and reusing the same scratch with valid
    // potentials must succeed cleanly afterward.
    let mut overflow_wit = combo_wit.clone();
    let ball_tets: Vec<usize> = combo
        .tets
        .iter()
        .enumerate()
        .filter_map(|(ti, t)| (combo.edges[t.edges[0] as usize][0] == 13).then_some(ti))
        .collect();
    assert_eq!(ball_tets.len(), 2);
    overflow_wit.cut_dual_potentials[ball_tets[0]] = i128::MAX;
    overflow_wit.cut_dual_potentials[ball_tets[1]] = i128::MIN;
    let overflow_wall = BoundedWall {
        witness: overflow_wit.as_witness(),
        ..cancel_wall
    };
    assert_eq!(
        combo_ws.verify_relative_snapshot(
            &combo_mesh,
            &overflow_wall,
            SimplicialState { a: &z_a, b: &z_b },
            SimplicialState { a: &z_a, b: &z_b },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::Overflow
        ))
    );
    assert_eq!(
        combo_ws.verify_relative_snapshot(
            &combo_mesh,
            &cancel_wall,
            SimplicialState { a: &z_a, b: &z_b },
            SimplicialState { a: &z_a, b: &z_b },
        ),
        Ok(0)
    );
}

#[test]
fn rejection_paths_are_total_and_specific() {
    assert_eq!(
        audit_kuhn_bridge([0, 2, 2], [0; 3], &[], &[], KuhnAuditMode::ExactPotential),
        Err(SimplicialReject::InvalidGridExtents)
    );
    assert_eq!(
        audit_kuhn_bridge(
            [MAX_GRID_EXTENT + 1, 1, 1],
            [0; 3],
            &[],
            &[],
            KuhnAuditMode::ExactPotential,
        ),
        Err(SimplicialReject::InvalidGridExtents)
    );
    assert!(matches!(
        KuhnPairingWorkspace::new([1024, 1024, 2]),
        Err(SimplicialHelicityError::InvalidGridExtents(_))
    ));

    let big = vec![[GRID_COCHAIN_LIMIT + 1, 0, 0]; 8];
    let zeros = vec![[0_i64; 3]; 8];
    assert_eq!(
        audit_kuhn_bridge(
            [2, 2, 2],
            [0; 3],
            &big,
            &zeros,
            KuhnAuditMode::UnconstrainedPairing,
        ),
        Err(SimplicialReject::MagnitudeExceeded)
    );
    let mut bad_flux = vec![[0_i64; 3]; 8];
    bad_flux[0][0] = 1;
    assert_eq!(
        audit_kuhn_bridge(
            [2, 2, 2],
            [0; 3],
            &zeros,
            &bad_flux,
            KuhnAuditMode::ExactPotential,
        ),
        Err(SimplicialReject::CurlMismatch)
    );
    assert_eq!(
        audit_kuhn_bridge(
            [2, 2, 2],
            [0; 3],
            &zeros,
            &bad_flux,
            KuhnAuditMode::DivergenceFreePairing,
        ),
        Err(SimplicialReject::DivergenceMismatch)
    );

    let single = build_mesh(4, &[([0, 1, 2, 3], 1)]);
    let mut ws = single.workspace();
    let a = [1, 0, 0, 0, 0, 1];
    let b = [1, 1, 1, 1];
    assert_eq!(
        verify_divergence_free(&single.as_mesh(), &[1, 1, 1, 0]),
        Err(SimplicialReject::DivergenceMismatch)
    );
    assert_eq!(
        eval_helicities(
            &single.as_mesh(),
            SimplicialState {
                a: &a,
                b: &[1, 1, 1, 0]
            },
        ),
        Err(SimplicialReject::CurlMismatch)
    );

    let mut bad_orient_tets = single.tets.clone();
    bad_orient_tets[0].orient = 0;
    let bad_orient_mesh = SimplicialMesh {
        n_vertices: single.n_vertices,
        edges: &single.edges,
        faces: &single.faces,
        tets: &bad_orient_tets,
    };
    assert_eq!(
        eval_pairing12(&bad_orient_mesh, &a, &b),
        Err(SimplicialReject::InvalidOrientation)
    );
    assert_eq!(
        verify_divergence_free(&bad_orient_mesh, &b),
        Err(SimplicialReject::InvalidOrientation)
    );

    let mut bad_bdry = single.boundary.clone();
    bad_bdry[0].edges.swap(0, 1);
    assert_eq!(
        ws.verify_bounded_step(
            &single.as_mesh(),
            &bad_bdry,
            SimplicialState { a: &a, b: &b },
            SimplicialState { a: &a, b: &b },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::BoundaryIncidenceMismatch
        ))
    );

    let empty_csr = ChainCsr {
        offsets: &[0],
        terms: &[],
    };
    let single_witness = synthesize_handle_witness(
        &single.as_mesh(),
        &single.boundary,
        empty_csr,
        empty_csr,
        &[],
    )
    .expect("witness");
    let wall_ok = BoundedWall {
        boundary: &single.boundary,
        longitudes: empty_csr,
        cuts: empty_csr,
        rims: empty_csr,
        witness: single_witness.as_witness(),
    };
    let a_zero = [0_i64; 6];
    let b_zero = [0_i64; 4];
    assert_eq!(
        ws.verify_relative_snapshot(
            &single.as_mesh(),
            &wall_ok,
            SimplicialState { a: &a, b: &b },
            SimplicialState {
                a: &a_zero,
                b: &b_zero
            },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::BoundaryTraceMismatch
        ))
    );

    let a_big = [COCHAIN_LIMIT + 1, 0, 0, 0, 0, 0];
    assert_eq!(
        eval_pairing12(&single.as_mesh(), &a_big, &b),
        Err(SimplicialReject::MagnitudeExceeded)
    );
}

#[test]
fn two_handle_domain_exercises_off_diagonal_duality_and_scratch_reuse() {
    let prism = |a: [usize; 3], b: [usize; 3]| -> [([usize; 4], i8); 3] {
        [
            ([a[0], a[1], a[2], b[2]], 1),
            ([a[0], a[1], b[1], b[2]], -1),
            ([a[0], b[0], b[1], b[2]], 1),
        ]
    };
    let mut raw = Vec::new();
    // Component 0: solid torus on vertices 0..9.
    raw.extend_from_slice(&prism([0, 1, 2], [3, 4, 5]));
    raw.extend_from_slice(&prism([3, 4, 5], [6, 7, 8]));
    raw.extend_from_slice(&prism([6, 7, 8], [0, 1, 2]));
    // Component 1: solid torus on vertices 9..18.
    raw.extend_from_slice(&prism([9, 10, 11], [12, 13, 14]));
    raw.extend_from_slice(&prism([12, 13, 14], [15, 16, 17]));
    raw.extend_from_slice(&prism([15, 16, 17], [9, 10, 11]));

    let two = build_mesh(18, &raw);
    let mesh = two.as_mesh();
    let mut ws = two.workspace();

    let mut gens = vec![0_i64; 2 * mesh.edges.len()];
    let mut w_pol = vec![0_i64; mesh.edges.len()];
    for (idx, &[u, v]) in two.edges.iter().enumerate() {
        if u < 3 && (6..9).contains(&v) {
            gens[idx] = -1;
        }
        if (9..12).contains(&u) && (15..18).contains(&v) {
            gens[mesh.edges.len() + idx] = -1;
        }
        let comp = u / 9;
        if v / 9 == comp {
            let (pu, pv) = ((u % 9) % 3, (v % 9) % 3);
            if pu == 0 && pv == 1 {
                w_pol[idx] = if comp == 0 { 1 } else { 2 };
            } else if pu == 1 && pv == 0 {
                w_pol[idx] = if comp == 0 { -1 } else { -2 };
            }
        }
    }
    let b_pol = two.curl(&w_pol);
    let s0 = (eval_pairing12(&mesh, &gens[..mesh.edges.len()], &b_pol).expect("p0") / 12) as i32;
    let s1 =
        (eval_pairing12(&mesh, &gens[mesh.edges.len()..], &b_pol).expect("p1") / (12 * 2)) as i32;

    let long_terms = [
        ChainTerm {
            index: two.edge_id[&(0, 3)],
            coeff: 1,
        },
        ChainTerm {
            index: two.edge_id[&(3, 6)],
            coeff: 1,
        },
        ChainTerm {
            index: two.edge_id[&(0, 6)],
            coeff: -1,
        },
        ChainTerm {
            index: two.edge_id[&(9, 12)],
            coeff: 1,
        },
        ChainTerm {
            index: two.edge_id[&(12, 15)],
            coeff: 1,
        },
        ChainTerm {
            index: two.edge_id[&(9, 15)],
            coeff: -1,
        },
    ];
    let cut_terms = [
        ChainTerm {
            index: two.face_id[&(0, 1, 2)],
            coeff: s0,
        },
        ChainTerm {
            index: two.face_id[&(9, 10, 11)],
            coeff: s1,
        },
    ];
    let rim_terms = [
        ChainTerm {
            index: two.edge_id[&(0, 1)],
            coeff: s0,
        },
        ChainTerm {
            index: two.edge_id[&(0, 2)],
            coeff: -s0,
        },
        ChainTerm {
            index: two.edge_id[&(1, 2)],
            coeff: s0,
        },
        ChainTerm {
            index: two.edge_id[&(9, 10)],
            coeff: s1,
        },
        ChainTerm {
            index: two.edge_id[&(9, 11)],
            coeff: -s1,
        },
        ChainTerm {
            index: two.edge_id[&(10, 11)],
            coeff: s1,
        },
    ];
    let long_csr = ChainCsr {
        offsets: &[0, 3, 6],
        terms: &long_terms,
    };
    let cuts_csr = ChainCsr {
        offsets: &[0, 1, 2],
        terms: &cut_terms,
    };
    let wit = synthesize_handle_witness(&mesh, &two.boundary, long_csr, cuts_csr, &gens)
        .expect("2-handle");
    let wall = BoundedWall {
        boundary: &two.boundary,
        longitudes: long_csr,
        cuts: cuts_csr,
        rims: ChainCsr {
            offsets: &[0, 3, 6],
            terms: &rim_terms,
        },
        witness: wit.as_witness(),
    };

    let a_t0: Vec<i64> = (0..mesh.edges.len())
        .map(|i| ((i as i64 * 7 + 3) % 9) - 4)
        .collect();
    let a_r0: Vec<i64> = (0..mesh.edges.len()).map(|i| a_t0[i] - w_pol[i]).collect();
    let b_t0 = two.curl(&a_t0);
    let b_r0 = two.curl(&a_r0);

    let snap = ws
        .verify_relative_snapshot(
            &mesh,
            &wall,
            SimplicialState { a: &a_t0, b: &b_t0 },
            SimplicialState { a: &a_r0, b: &b_r0 },
        )
        .expect("2-handle snap");
    // Simultaneous harmonic gauge shift 3*h_0 - 2*h_1 must leave 12 H_R^# strictly invariant.
    let a_t0_shift: Vec<i64> = (0..mesh.edges.len())
        .map(|i| a_t0[i] + 3 * gens[i] - 2 * gens[mesh.edges.len() + i])
        .collect();
    let snap_shift = ws
        .verify_relative_snapshot(
            &mesh,
            &wall,
            SimplicialState {
                a: &a_t0_shift,
                b: &b_t0,
            },
            SimplicialState { a: &a_r0, b: &b_r0 },
        )
        .expect("2-handle shifted snap");
    assert_eq!(snap, snap_shift);

    // Regression 8 (P2): Aggregate per-handle work exceeding MAX_HANDLE_WORK must be rejected
    // immediately with CapacityExceeded even when individual counts sit below their per-field caps.
    let big_n_edges = 4097_usize;
    let big_edges: Vec<[u32; 2]> = (0..big_n_edges)
        .map(|i| [i as u32, (i + 1) as u32])
        .collect();
    let big_mesh = SimplicialMesh {
        n_vertices: big_n_edges + 1,
        edges: &big_edges,
        faces: &[],
        tets: &[],
    };
    let big_handles = MAX_HANDLES;
    let big_offsets = vec![0_u32; big_handles + 1];
    let big_csr = ChainCsr {
        offsets: &big_offsets,
        terms: &[],
    };
    let big_wall = BoundedWall {
        boundary: &[],
        longitudes: big_csr,
        cuts: big_csr,
        rims: big_csr,
        witness: HandleBasisWitness {
            roots: &[],
            tree_edges: &[],
            free_edges: &[],
            deduction_faces: &[],
            cohomology_generators: &[],
            cut_dual_potentials: &[],
        },
    };
    let mut big_ws = SimplicialReplayWorkspace::new(big_n_edges + 1, big_n_edges, 0).expect("ws");
    let big_a = vec![0_i64; big_n_edges];
    assert_eq!(
        big_ws.verify_relative_snapshot(
            &big_mesh,
            &big_wall,
            SimplicialState { a: &big_a, b: &[] },
            SimplicialState { a: &big_a, b: &[] },
        ),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded
        ))
    );

    // Synthesis regression (P2): A mesh whose witness fits well under MAX_SYNTHESIS_WITNESS_BYTES
    // (14 MiB < 128 MiB) yet exceeds MAX_HANDLE_WORK (3500 * (496 + 4960) = 19,096,000 > 2^24)
    // must be rejected before allocating synthesis buffers.
    let mut k32_edges = Vec::new();
    let mut k32_edge_id = BTreeMap::new();
    for u in 0_u32..32 {
        for v in (u + 1)..32 {
            let id = k32_edges.len() as u32;
            k32_edges.push([u, v]);
            k32_edge_id.insert((u, v), id);
        }
    }
    let mut k32_faces = Vec::new();
    for a in 0_u32..32 {
        for b in (a + 1)..32 {
            for c in (b + 1)..32 {
                k32_faces.push(SimplicialFace {
                    edges: [
                        k32_edge_id[&(a, b)],
                        k32_edge_id[&(a, c)],
                        k32_edge_id[&(b, c)],
                    ],
                });
            }
        }
    }
    let k32_mesh = SimplicialMesh {
        n_vertices: 32,
        edges: &k32_edges,
        faces: &k32_faces,
        tets: &[],
    };
    let synth_handles = 3500_usize;
    assert!(synth_handles * k32_edges.len() * size_of::<i64>() < MAX_SYNTHESIS_WITNESS_BYTES);
    assert!(synth_handles * (k32_edges.len() + k32_faces.len()) > MAX_HANDLE_WORK);
    let synth_offsets = vec![0_u32; synth_handles + 1];
    let synth_cuts = ChainCsr {
        offsets: &synth_offsets,
        terms: &[],
    };
    assert_eq!(
        synthesize_handle_witness(&k32_mesh, &[], synth_cuts, synth_cuts, &[]),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded
        ))
    );

    // Exact boundary regression: mesh work alone fits MAX_HANDLE_WORK, while counting
    // longitude terms pushes handles * (longitudes_terms + edges + faces + tets) past
    // MAX_HANDLE_WORK (4096 * (4085 + 11) == 16_777_216 vs 4096 * (4086 + 11) == 16_781_312).
    let unit_tet = build_mesh(4, &[([0, 1, 2, 3], 1)]);
    let unit_mesh = unit_tet.as_mesh();
    let b_handles = MAX_HANDLES;
    let mesh_per_handle = unit_mesh.edges.len() + unit_mesh.faces.len() + unit_mesh.tets.len();
    assert_eq!(mesh_per_handle, 11);
    assert!(b_handles * mesh_per_handle < MAX_HANDLE_WORK);
    let fit_terms = (MAX_HANDLE_WORK / b_handles) - mesh_per_handle;
    assert_eq!(b_handles * (fit_terms + mesh_per_handle), MAX_HANDLE_WORK);
    let over_terms = fit_terms + 1;
    assert!(b_handles * (over_terms + mesh_per_handle) > MAX_HANDLE_WORK);
    let mut b_cut_offsets = vec![0_u32; b_handles + 1];
    let b_cuts = ChainCsr {
        offsets: &b_cut_offsets,
        terms: &[],
    };
    let over_long_terms = vec![ChainTerm { index: 0, coeff: 1 }; over_terms];
    let mut over_long_offsets = vec![over_terms as u32; b_handles + 1];
    over_long_offsets[0] = 0;
    let over_long = ChainCsr {
        offsets: &over_long_offsets,
        terms: &over_long_terms,
    };
    assert_eq!(
        synthesize_handle_witness(&unit_mesh, &unit_tet.boundary, over_long, b_cuts, &[]),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::CapacityExceeded
        ))
    );
    let mut fit_long_offsets = vec![fit_terms as u32; b_handles + 1];
    fit_long_offsets[0] = 0;
    let fit_long = ChainCsr {
        offsets: &fit_long_offsets,
        terms: &over_long_terms[..fit_terms],
    };
    // Exactly at MAX_HANDLE_WORK passes the work preflight and reaches generator length check.
    assert_eq!(
        synthesize_handle_witness(&unit_mesh, &unit_tet.boundary, fit_long, b_cuts, &[]),
        Err(SimplicialHelicityError::Rejected(
            SimplicialReject::DimensionMismatch
        ))
    );
    b_cut_offsets.clear();
}
