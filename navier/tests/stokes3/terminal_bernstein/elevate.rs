//! Untrusted producer: exact cubic Hermite to Bernstein degree 6, then
//! rounding onto the packed grid along integer transverse vectors.
use num_bigint::BigInt;
use num_rational::BigRational as R;

/// `[y, y + h y'/3, z - h z'/3, z]`: the degree-3 Bernstein controls of the
/// cubic Hermite interpolant on a cell of width `h`, `s in [0, 1]`.
pub fn hermite_to_bernstein(y: &R, z: &R, dy: &R, dz: &R, h: &R) -> [R; 4] {
    let third = h / R::from_integer(3.into());
    [y.clone(), y + &third * dy, z - &third * dz, z.clone()]
}

/// Degree elevation 3 to 6:
/// `Q_i = sum_j C(3, j) C(3, i - j) / C(6, i) P_j`.
pub fn elevate(p: &[R; 4]) -> [R; 7] {
    let binomial3 = [1, 3, 3, 1];
    let binomial6 = [1, 6, 15, 20, 15, 6, 1];
    std::array::from_fn(|i| {
        let mut sum = R::from_integer(0.into());
        for (j, pj) in p.iter().enumerate() {
            if j <= i && i - j <= 3 {
                let weight = R::new(
                    BigInt::from(binomial3[j] * binomial3[i - j]),
                    BigInt::from(binomial6[i]),
                );
                sum += weight * pj;
            }
        }
        sum
    })
}

fn dot(a: [i64; 3], b: [i64; 3]) -> i64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// `b1 = n_j e_a - n_a e_j`, `b2 = n x b1`, with `j` the first index of
/// largest `|n_j|` and `a = j + 1 mod 3`.
pub fn transverse(n: [i64; 3]) -> [[i64; 3]; 2] {
    let mut j = 0;
    for i in 1..3 {
        if n[i].abs() > n[j].abs() {
            j = i;
        }
    }
    let a = (j + 1) % 3;
    let mut first = [0; 3];
    first[a] = n[j];
    first[j] = -n[a];
    let second = std::array::from_fn(|i| {
        let (p, q) = ((i + 1) % 3, (i + 2) % 3);
        n[p] * first[q] - n[q] * first[p]
    });
    [first, second]
}

/// The mantissa of the solenoidal `c`, `n · c = 0`, at the scale `unit`:
/// exact when `c/unit` is an integer vector, else the nearest point
/// `a1 b1 + a2 b2` with integer `a`, still exactly solenoidal.
pub fn pack(c: &[R; 3], n: [i64; 3], unit: &R) -> [i64; 3] {
    let t: Vec<R> = c.iter().map(|x| x / unit).collect();
    let integer = |x: &R| i64::try_from(x.to_integer()).unwrap();
    if t.iter().all(R::is_integer) {
        return std::array::from_fn(|a| integer(&t[a]));
    }
    let mut out = [0_i64; 3];
    for b in transverse(n) {
        let projection: R = t
            .iter()
            .zip(b)
            .map(|(x, y)| x * R::from_integer(y.into()))
            .sum();
        let coordinate = integer(&(projection / R::from_integer(dot(b, b).into())).round());
        for (slot, y) in out.iter_mut().zip(b) {
            *slot += coordinate * y;
        }
    }
    assert_eq!(dot(out, n), 0);
    out
}
