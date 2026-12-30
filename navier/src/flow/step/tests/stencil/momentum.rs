//! Check the momentum allowance on the very rates passed to RK3.

use super::*;

const PUSH: [f64; 2] = [1.25, -0.4];
const NU: f64 = 0.07;

// The carrier at the cyclic seam is pinned. Only a tangential
// transported value needs the real wall ghost there.
fn lane(sample: &Field<2>, i: [usize; 2], a: usize, push: f64, nu: f64) -> Reading {
    let grid = sample.u.layout();
    let at = |a, i| Reading::input(sample.face(a, i));
    let u = at(a, i);
    let mut rate = Reading::input(push);
    let mut diffusion = Reading::input(0.0);
    for (b, h) in grid.spacing().into_iter().enumerate() {
        let g = Reading::input(1.0 / h);
        let carrier = |j| at(b, behind(grid, a, j)).plus(&at(b, j));
        let j = next(grid, b, i);
        let mut down = at(a, behind(grid, b, i));
        let mut up = at(a, j);
        if a != b
            && let Some([lo, hi]) = grid.ends()[b].boundaries()
        {
            let ghost = |side| match side {
                Boundary::FreeSlip => at(a, i),
                Boundary::NoSlip(wall) => Reading::input(2.0 * wall[a]).minus(&u),
            };
            if i[b] == 0 {
                down = ghost(lo);
            }
            if j[b] == 0 {
                up = ghost(hi);
            }
        }
        let incoming = carrier(i).times(&down.plus(&u));
        let outgoing = carrier(j).times(&u.plus(&up));
        rate = rate.plus(&Reading::input(0.25 * g.word).times(&incoming.minus(&outgoing)));
        let factor = Reading::input(nu).times(&g.times(&g));
        diffusion = diffusion.plus(&factor.times(&up.minus(&u).plus(&down.minus(&u))));
    }
    rate.plus(&diffusion)
}

pub(super) struct Rates {
    pub(super) field: Faces<2>,
    pub(super) error: BigRational,
    pub(super) allowance: BigRational,
}

pub(super) fn evaluate(sample: &Field<2>) -> Rates {
    let grid = sample.u.layout();
    let mut field = Faces::sample(grid, |a, _| PUSH[a]).unwrap();
    add_convection(&sample.u, &mut field).unwrap();
    add_viscosity(&sample.u, NU, &mut field).unwrap();
    let mut error = exact(0.0);
    let mut allowance = exact(0.0);
    for (a, push) in PUSH.into_iter().enumerate() {
        for x in 0..grid.cells()[0] {
            for y in 0..grid.cells()[1] {
                let i = [x, y];
                if i[a] == 0 && grid.ends()[a].boundaries().is_some() {
                    continue;
                }
                let expected = lane(sample, i, a, push, NU);
                let actual = field.get(a, i).unwrap();
                assert_eq!(actual.to_bits(), expected.word.to_bits());
                let delta = exact(actual) - expected.target;
                assert!(abs(delta.clone()) <= expected.cost);
                let velocity = exact(sample.face(a, i));
                error += &velocity * delta;
                allowance += abs(velocity) * expected.cost;
            }
        }
    }
    Rates {
        field,
        error,
        allowance,
    }
}

pub(super) fn energy(u: &Velocity<2>) -> BigRational {
    u.faces()
        .rows()
        .flat_map(|(_, row)| row)
        .map(|&v| exact(v).pow(2))
        .sum::<BigRational>()
        / BigInt::from(2)
}

// Telescope K(next) - K(base) - share * (K(sample) - K(base)).
// After the pressure and transport pairing, only push, link losses,
// rounded writes and the two squared increments remain.
pub(super) fn other_work(
    base: &Velocity<2>,
    sample: &Field<2>,
    rate: &Faces<2>,
    solved: &Projection<2>,
    share: &BigRational,
    dt: f64,
) -> BigRational {
    let grid = base.layout();
    let inverse = grid.spacing().map(|h| exact(1.0 / h));
    let mut work = exact(0.0);
    let span = share * exact(dt);
    for (a, push) in PUSH.into_iter().enumerate() {
        for x in 0..grid.cells()[0] {
            for y in 0..grid.cells()[1] {
                let i = [x, y];
                let u = exact(sample.face(a, i));
                let z = exact(solved.corrected.face(a, i));
                let b = exact(base.faces().get(a, i).unwrap());
                let jump = exact(solved.potential.get(i).unwrap())
                    - exact(solved.potential.get(behind(grid, a, i)).unwrap());
                let write =
                    &z - &b - share * (&u - &b + exact(dt) * exact(rate.get(a, i).unwrap()))
                        + &inverse[a] * jump;
                work += &u * (write + &span * exact(push));
                work +=
                    ((z - &u).pow(2) - (exact(1.0) - share) * (&u - b).pow(2)) / BigInt::from(2);
                for (axis, g) in inverse.iter().enumerate() {
                    let down = exact(sample.face(a, behind(grid, axis, i)));
                    // At the x seam tangential velocity sees free slip
                    // below and a stationary wall half a cell above.
                    let loss = if a == 1 && axis == 0 && x == 0 {
                        exact(2.0) * down.pow(2)
                    } else {
                        (&u - down).pow(2)
                    };
                    work -= &span * exact(NU) * g.pow(2) * loss;
                }
            }
        }
    }
    work
}
