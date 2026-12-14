//! H1/H5. Finite arithmetic for ‖B‖ ≤ 0.311547 outside cube two.
//!
//! Charge each crossing edge to its endpoints, then check the entire core
//! quadratic form in integer coordinates. Parity (-1)^Σk anticommutes with B
//! and preserves the charges, so checking qI-B suffices for both signs.
//! The estimates on finite supports extend by density. The infinite-lattice
//! argument and symmetry reduction below are paper arguments, not Lean proofs.

use std::collections::BTreeMap;

const SCALE: i128 = 1_000_000_000;
const Q: i128 = 311_547_000;
const CROSS: i128 = 80_000_000;
const _: () = assert!(CROSS > 0 && Q > 3 * CROSS && SCALE % 2 == 0);

// Write the two waves in cyclic order as (x,z,r), (y,z,r), |x-y|=1.
// Let S=z²+r², a=x²+S, b=y²+S, t=(x+y)z. In the transverse bases
// (S,-xz,-xr)/√(Sa), (0,-r,z)/√S and analogously for y, the matrix of
// (2ab/3) B_kl is [[-t/√(ab), -br/√a], [-ar/√b, t]]. For S=0 it vanishes.
// Since ab-S(x+y)²=(xy-S)² and r²≤min(a,b), the squared Frobenius norm
// is at most ab+1+a²+b². The resulting bound for B decreases in both a,b.
#[test]
fn exterior_and_crossing_charges_fit() {
    const GRID: i128 = 10_000;
    let inward = 630;
    let lateral = 531;
    let outer = 470;
    for (a, b, cap) in [
        (49_i128, 36_i128, inward),
        (49, 49, lateral),
        (49, 64, outer),
        (98, 49, outer),
        (64, 49, outer),
    ] {
        assert!(9 * GRID.pow(2) * (a * a + b * b + a * b + 1) < (2 * a * b * cap).pow(2));
    }
    // At radius seven with a unique maximum there is one core neighbor,
    // four lateral neighbors and one outward neighbor. Weighted Young
    // charges CROSS/SCALE on the core and (inward/GRID)² / (CROSS/SCALE)
    // outside. At tied maxima a≥98. At radius ≥8, a≥64 and b≥49.
    assert!(
        (4 * lateral + outer) * GRID * SCALE * CROSS + (inward * SCALE).pow(2)
            < Q * GRID.pow(2) * CROSS
    );
    assert!(6 * outer * SCALE < Q * GRID);
}

type Triple = [i128; 3];
type Row = BTreeMap<usize, i128>;

fn dot(u: Triple, v: Triple) -> i128 {
    u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
}

// For a coordinate reflection D=diag(d), transport x_k to Dk by
// D times ∏_j (d_j d_{j+1})^k_j. Across a j-edge the phase ratio is
// d_j d_{j+1}, exactly the extra factor in B_{Dk,Dl}=d_j d_{j+1} D B_kl D.
// The three commuting orthogonal involutions preserve the charged form.
// Split by their eigenvalues (-1)^chi_j. In each sector a nonnegative
// wave determines all its images, with one consistency condition per zero
// coordinate: a component i can survive only if [i=j] ≡ chi_j+k_{j-1} mod 2.
fn basis(k: Triple, chi: Triple) -> Vec<Triple> {
    let active: Vec<usize> = (0..3)
        .filter(|&i| {
            (0..3).all(|j| k[j] != 0 || i128::from(i == j) == (chi[j] + k[(j + 2) % 3]) % 2)
        })
        .collect();
    let Some(&pivot) = active.iter().max_by_key(|&&i| k[i]) else {
        return Vec::new();
    };
    // If k vanishes on these components they are already transverse.
    // Otherwise solve for one nonzero pivot and clear the denominator.
    let mut columns = Vec::new();
    for i in active {
        let mut u = [0; 3];
        if k[pivot] == 0 {
            u[i] = 1;
        } else if i != pivot {
            u[i] = k[pivot];
            u[pivot] = -k[i];
        } else {
            continue;
        }
        assert_eq!(dot(k, u), 0);
        columns.push(u);
    }
    columns
}

fn multiplicity(k: Triple) -> i128 {
    1 << k.iter().filter(|&&x| x != 0).count()
}

// Write x_k = a U_k v_k in this sector. This is a congruence of the
// quadratic form, so the identity contributes a² U_kᵀ U_k. Both projections
// disappear and ab cancels the denominator of B. The longitudinal complement
// has B=0 and loses at most three crossing charges. At l=k+e_j in the
// nonnegative orthant, the number of signed copies of that edge is m(l).
fn core(chi: Triple, q: i128) -> Vec<Row> {
    let mut modes = BTreeMap::new();
    let mut n = 0;
    for x in 0..=6 {
        for y in 0..=6 {
            for z in 0..=6 {
                let k = [x, y, z];
                if x.max(y).max(z) > 2 {
                    let u = basis(k, chi);
                    let start = n;
                    n += u.len();
                    modes.insert(k, (start, u));
                }
            }
        }
    }
    assert_eq!((modes.len(), n), (316, 518));
    let mut rows = vec![Row::new(); n];
    // Coordinates and basis entries ≤6 in magnitude, a,b≤108, m≤8.
    // With SCALE=10^9 every initial matrix entry has magnitude below 2^54.
    for (&k, (start, columns)) in &modes {
        let a = dot(k, k);
        let exits = k.iter().filter(|&&x| x == 6).count() as i128;
        let diagonal = multiplicity(k) * a * a * (q - exits * CROSS);
        assert!(diagonal > 0);
        for (i, &u) in columns.iter().enumerate() {
            for (r, &v) in columns.iter().enumerate() {
                let entry = diagonal * dot(u, v);
                if entry != 0 {
                    rows[start + i].insert(start + r, entry);
                }
            }
        }
        for j in 0..3 {
            let mut l = k;
            l[j] += 1;
            let Some((next, neighbors)) = modes.get(&l) else {
                continue;
            };
            let b = dot(l, l);
            let h = (j + 1) % 3;
            for (i, &u) in columns.iter().enumerate() {
                for (r, &v) in neighbors.iter().enumerate() {
                    let center = k[h] * (b - a) * dot(u, v) + a * u[h] * v[j] + b * u[j] * v[h];
                    let entry = -(3 * SCALE / 2) * multiplicity(l) * center;
                    if entry != 0 {
                        rows[start + i].insert(next + r, entry);
                        rows[next + r].insert(start + i, entry);
                    }
                }
            }
        }
    }
    rows
}

// If p>0, replace the exact Schur update -w_i w_j/p by its floor.
// On the d affected rows subtract d-1 more from each diagonal. The exact
// complement minus this integer matrix is symmetric with diagonal ≥d-1
// and off-diagonals of magnitude <1, hence positive semidefinite by Young.
// Positive pivots down to the empty matrix therefore prove positivity
// by induction. A failed pivot would only reject this comparison.
fn eliminate(mut rows: Vec<Row>) -> Option<usize> {
    let mut live: Vec<_> = (0..rows.len()).collect();
    let mut updates = 0;
    while let Some(&k) = live.iter().min_by_key(|&&i| (rows[i].len(), i)) {
        live.retain(|&i| i != k);
        let mut neighbors = std::mem::take(&mut rows[k]);
        let p = neighbors.remove(&k)?;
        if p <= 0 {
            return None;
        }
        let d = neighbors.len() as i128;
        for (&i, &w) in &neighbors {
            assert_eq!(rows[i].remove(&k), Some(w));
            for (&j, &z) in neighbors.range(i..) {
                let product = w.checked_mul(z).unwrap().checked_neg().unwrap();
                assert!(product.unsigned_abs() < 1 << 97);
                let mut delta = product.div_euclid(p);
                if i == j {
                    delta = delta.checked_sub(d - 1).unwrap();
                }
                let old = rows[i].get(&j).copied().unwrap_or(0);
                let entry = old.checked_add(delta).unwrap();
                if entry == 0 {
                    rows[i].remove(&j);
                    rows[j].remove(&i);
                } else {
                    rows[i].insert(j, entry);
                    rows[j].insert(i, entry);
                }
                updates += 1;
            }
        }
    }
    Some(updates)
}

#[test]
fn charged_core_has_positive_pivots_in_every_reflection_sector() {
    // Cyclic permutation of labels and polarizations rotates chi and
    // preserves the stencil, giving one sector per Hamming weight.
    for (chi, updates) in [
        ([0, 0, 0], 404_389),
        ([1, 0, 0], 434_038),
        ([1, 1, 1], 405_765),
        ([0, 1, 1], 433_786),
    ] {
        let rows = core(chi, Q);
        let pairs = (rows.iter().map(Row::len).sum::<usize>() - rows.len()) / 2;
        assert_eq!(pairs, 2_621);
        assert_eq!(eliminate(rows), Some(updates), "sector {chi:?}");
    }
}

#[test]
fn the_same_comparison_rejects_one_millionth_less() {
    // A negative control for this replay, not an obstruction for B itself.
    assert_eq!(eliminate(core([0, 0, 0], Q - SCALE / 1_000_000)), None);
}
