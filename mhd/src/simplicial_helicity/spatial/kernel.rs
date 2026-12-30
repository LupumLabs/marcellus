//! Exact local operations on a cube with cyclic axes (a,b,c).

pub(crate) trait Ring: Sized {
    fn plus(&self, rhs: &Self) -> Self;
    fn minus(&self, rhs: &Self) -> Self;
    fn times(&self, rhs: &Self) -> Self;
    fn scale(&self, coefficient: u8) -> Self;
}

/// Four a-edges, named by the displacement of the lower vertex.
pub(crate) struct Edges<'a, T> {
    pub(crate) origin: &'a T,
    pub(crate) b: &'a T,
    pub(crate) c: &'a T,
    pub(crate) bc: &'a T,
}

pub(crate) struct Faces<T> {
    pub(crate) lower: T,
    pub(crate) upper: T,
}

/// Integrate two transverse components while the longitudinal edge is zero.
pub(crate) fn advance<T: Ring>(ay: &T, az: &T, by: &T, bz: &T) -> (T, T) {
    (ay.plus(bz), az.minus(by))
}

/// Net circulation around both faces normal to a.
pub(crate) fn curl<T: Ring>(b: &Edges<'_, T>, c: &Edges<'_, T>) -> Faces<T> {
    Faces {
        lower: c.c.minus(c.origin).minus(&b.b.minus(b.origin)),
        upper: c.bc.minus(c.b).minus(&b.bc.minus(b.c)),
    }
}

/// Contribution from the four a-edges to 72 times the Kuhn pairing.
pub(crate) fn pair<T: Ring>(edges: &Edges<'_, T>, a: &Faces<T>, b: &Faces<T>, c: &Faces<T>) -> T {
    let common = a.lower.plus(&a.upper).scale(7);
    let start = a
        .lower
        .scale(6)
        .plus(&a.upper.scale(16))
        .plus(&b.upper)
        .plus(&c.upper);
    let end = a
        .lower
        .scale(16)
        .plus(&a.upper.scale(6))
        .plus(&b.lower)
        .plus(&c.lower);
    let along_b = common.minus(&b.upper).minus(&c.lower);
    let along_c = common.minus(&b.lower).minus(&c.upper);
    edges
        .origin
        .times(&start)
        .plus(&edges.b.times(&along_b))
        .plus(&edges.c.times(&along_c))
        .plus(&edges.bc.times(&end))
}
