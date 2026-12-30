// Positive x edges precede positive y edges. On each Kuhn triangle,
// a closed edge field is the differential of a linear potential.
// Clockwise rotation gives the in-plane flux for the +Z orientation.
@group(0) @binding(2) var<storage, read> increments: array<f32>;

// Up to 14 eighth-cell steps in either direction stay within one
// neighboring tile. Adding a floating period first can erase a crossing.
fn periodic(cell: vec2i, shape: vec2u) -> vec2u {
    return vec2u(cell + vec2i(shape)) % shape;
}

fn direction(p: vec2f) -> vec2f {
    let corner = floor(p);
    let c = periodic(vec2i(corner), plane.cells);
    let nx = plane.cells.x;
    let ex = c.x + nx * c.y;
    let ey = nx * (plane.cells.y + 1u) + c.x + (nx + 1u) * c.y;
    // Near zero, fract of a negative coordinate can round to one.
    // Compare offsets from the nearer integer in each half of the cell.
    let upper = p >= corner + 0.5;
    let local = p - select(corner, corner + 1.0, upper);
    let lower = select(upper.x, local.x >= local.y, upper.x == upper.y);
    let dx = increments[select(ex + nx, ex, lower)];
    let dy = increments[select(ey, ey + 1u, lower)];
    let b = vec2f(dy, -dx);
    let scale = max(abs(dx), abs(dy));
    if scale == 0.0 { return vec2f(0.0); }
    return normalize(b / scale);
}

fn noise(p: vec2f) -> f32 {
    // Eight fixed grains per lattice unit, repeated at the periodic seam.
    let c = periodic(vec2i(floor(p * 8.0)), plane.cells * 8u);
    var h = ((c.x + 1u) * 0x9e3779b1u) ^ ((c.y + 1u) * 0x85ebca77u);
    h = (h ^ (h >> 16u)) * 0x7feb352du;
    h = (h ^ (h >> 15u)) * 0x846ca68bu;
    return f32(h ^ (h >> 16u)) * (1.0 / 4294967296.0) - 0.5;
}

fn convolve(p: vec2f, step: f32) -> vec2f {
    var q = p;
    var sum = vec2f(0.0);
    let steps = min(plane.step_count / 2u, 14u);
    for (var i = 0u; i < steps; i++) {
        let v = direction(q);
        let mid = direction(q + (0.5 * step) * v);
        if dot(v, v) == 0.0 || dot(mid, mid) == 0.0 { break; }
        q += step * mid;
        let weight = f32(steps - i);
        sum += vec2f(noise(q), 1.0) * weight;
    }
    return sum;
}

fn lic(p: vec2f) -> f32 {
    let sum = convolve(p, -0.125) + convolve(p, 0.125);
    if sum.y == 0.0 { return 0.0; }
    let weight = 1.0 + f32(min(14u, plane.step_count / 2u));
    return (sum.x + weight * noise(p)) / (sum.y + weight);
}
