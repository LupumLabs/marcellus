// Dual-grid samples are x-fastest. A brick contains 4³ cubes and
// its range includes the extra row of vertices on every upper face.
struct Medium {
    shape: vec4u,   // sample counts and per-ray work ceiling
    style: vec4f,   // density and tint references, extinction, RGB tolerance
    image: vec4u,   // width, height, adapt, skip
}
struct Sight {
    origin: vec3f,
    span: f32,
    direction: vec3f,
}
struct Exposure {
    value: vec4f,    // linear emission and integrated scalar optical depth
    counts: vec4u,   // visits, trial intervals, accepted intervals, chords
    quality: vec4f,  // covered distance, source error estimate, skips, status
}
@group(0) @binding(0) var<uniform> medium: Medium;
@group(0) @binding(1) var<storage, read> samples: array<vec2f>;
@group(0) @binding(2) var<storage, read> bricks: array<vec2f>;
@group(0) @binding(3) var<storage, read> sights: array<Sight>;
@group(0) @binding(4) var<storage, read_write> pixels: array<Exposure>;

const bands = vec3f(0.93, 1.04, 1.23);
// A linear ramp can give the smallest dyadic leaf just 2^-24 of
// its chord's depth. Keep eight further bits of exponent headroom.
const boost = 4294967296.0;
const normal = 1.17549435e-38;

fn largest(x: vec3f) -> f32 { return max(max(x.x, x.y), x.z); }

// Stable -expm1(-t), including intervals too thin for 1 - exp(-t).
fn scaled_absorption(scaled_depth: f32) -> vec3f {
    let t = bands * (scaled_depth / boost);
    let q = min(t, vec3f(0.0625));
    let p = scaled_depth * bands * (1.0 - q * (0.5 - q * (1.0 / 6.0 - q * (1.0 / 24.0 - q / 120.0))));
    return select(boost * (1.0 - exp(-t)), p, t < vec3f(0.0625));
}

// Color encodes a signed scalar. The source is a display transfer in linear RGB.
fn radiance(s: f32, field: f32) -> vec3f {
    let b = clamp(field, -1.0, 1.0);
    let shadow = vec3f(0.094, 0.045, 0.102);
    let umber = vec3f(0.66, 0.251, 0.092);
    let ivory = vec3f(1.0, 0.94, 0.77);
    let warm = mix(shadow, umber, smoothstep(0.0, 0.46, s));
    let heat = mix(warm, ivory, smoothstep(0.42, 1.16, s));
    let negative = vec3f(0.026, 0.52, 0.81);
    let positive = vec3f(1.0, 0.24, 0.095);
    let hue = select(negative, positive, b > 0.0);
    return mix(heat, hue, 0.62 * abs(b) * (1.0 - smoothstep(0.7, 1.35, s)));
}

fn address(cell: vec3i, size: vec3u) -> u32 {
    let p = vec3u(cell);
    return p.x + size.x * (p.y + size.y * p.z);
}

// Evaluate the continuous piecewise affine interpolant. On a tie,
// a zero weight removes the vertex where the two chains disagree.
fn evaluate(base: u32, point: vec3f) -> vec2f {
    let q = clamp(point, vec3f(0.0), vec3f(1.0));
    let size = medium.shape.xyz;
    let stride = vec3u(1u, size.x, size.x * size.y);
    var a = 0u;
    var b = 1u;
    var c = 2u;
    if q[a] < q[b] { let prev = a; a = b; b = prev; }
    if q[b] < q[c] { let prev = b; b = c; c = prev; }
    if q[a] < q[b] { let prev = a; a = b; b = prev; }
    let v1 = base + stride[a];
    let v2 = v1 + stride[b];
    let v3 = v2 + stride[c];
    let weights = vec4f(1.0 - q[a], q[a] - q[b], q[b] - q[c], q[c]);
    let scale = vec2f(boost) / medium.style.xy;
    let p0 = samples[base] * scale;
    let p1 = samples[v1] * scale;
    let p2 = samples[v2] * scale;
    let p3 = samples[v3] * scale;
    let result = p0 * weights.x + p1 * weights.y + p2 * weights.z + p3 * weights.w;
    if result.x < normal * boost {
        let support = vec4f(p0.x, p1.x, p2.x, p3.x) > vec4f(0.0);
        if any(support & (weights > vec4f(0.0))) { return vec2f(-1.0); }
    }
    return result;
}

// The opacity-weighted centroid of a linear density lies in [1/3,2/3].
// Absorption can shift it by at most depth / 4 (bounded covariance).
// The signed tint has derivative jumps at -1, 0 and 1. Use a first
// derivative bound there and a curvature estimate on each smooth piece.
fn variation(a: vec2f, b: vec2f, depth: f32) -> f32 {
    if min(a.x, b.x) >= 1.35 { return 0.0; }
    let ds = abs(b.x - a.x);
    let lo = min(a.y, b.y);
    let hi = max(a.y, b.y);
    let db = clamp(hi, -1.0, 1.0) - clamp(lo, -1.0, 1.0);
    let slope = 5.5 * ds + 0.62 * db;
    let coarse = min(1.0, (2.0 / 3.0) * slope);
    if (lo < 0.0 && hi > 0.0) || (lo < -1.0 && hi > -1.0) || (lo < 1.0 && hi > 1.0) {
        return coarse;
    }
    let shift = min(2.0 / 3.0, depth * 0.25);
    let second = 64.0 * ds * ds + 9.0 * ds * db;
    let moment = min(4.0 / 9.0, 0.25 + shift * shift);
    return min(coarse, slope * shift + 0.5 * second * moment);
}

fn has_work(state: Exposure) -> bool {
    return state.counts.x + state.counts.y < medium.shape.w;
}

// Depth is integrated once per chord. Bisection only adapts the
// varying emission source. All partitions see the same transmittance.
fn illuminate(incoming: Exposure, a: vec2f, b: vec2f, length: f32, total: f32) -> Exposure {
    var result = incoming;
    result.counts.w += 1u;
    if min(a.x, b.x) < 0.0 {
        result.quality.w = 5.0;
        return result;
    }
    let optical = medium.style.z * length;
    let full = 0.5 * optical * (a.x + b.x) / boost;
    if a.x + b.x == 0.0 { return result; }
    if full < normal {
        result.quality.w = 5.0;
        return result;
    }
    var offset = 0u;
    var span = 4096u;
    for (var trial = 0u; trial < 512u; trial++) {
        if !has_work(result) {
            result.quality.w = 1.0;
            return result;
        }
        result.counts.y += 1u;
        let t = f32(offset) / 4096.0;
        let dt = f32(span) / 4096.0;
        let lo = mix(a, b, t);
        let hi = mix(a, b, t + dt);
        // Keep depth, weight and error scaled through every split.
        // Only transmittance and the color transfer use physical units.
        let prefix = incoming.value.w + 0.5 * optical * t * (a.x + lo.x) / boost;
        let scaled = 0.5 * optical * dt * (lo.x + hi.x);
        if scaled < normal {
            result.quality.w = 5.0;
            return result;
        }
        let weight = exp(-bands * prefix) * scaled_absorption(scaled);
        let influence = largest(weight);
        let deviation = variation(lo / boost, hi / boost, (scaled / boost) * bands.z);
        let estimate = deviation * influence;
        // Allocate by emitted mass in each band plus physical length.
        let allowance = medium.style.w * (0.8 * influence + 0.2 * boost * length * dt / total);
        if medium.image.z != 0u && estimate > allowance {
            if span == 1u {
                result.quality.w = 2.0;
                return result;
            }
            span >>= 1u;
            continue;
        }
        let centroid = (1.0 + hi.x / (lo.x + hi.x)) / 3.0;
        let v = mix(lo, hi, centroid) / boost;
        result.value = vec4f(result.value.xyz + weight * radiance(v.x, v.y), incoming.value.w);
        result.counts.z += 1u;
        result.quality.y += estimate;
        // The lowest set bit is the largest aligned next interval.
        offset += span;
        if offset == 4096u {
            result.value.w += full;
            return result;
        }
        span = offset & (0u - offset);
    }
    result.quality.w = 1.0;
    return result;
}

// Half-open ownership after a plane hit. Rounded positions can land
// on the next integer early. Resolve ownership with absolute ray times.
fn owner(origin: vec3f, d: vec3f, t: f32, extent: vec3i) -> vec3i {
    var cell = vec3i(floor(origin + t * d));
    for (var k = 0u; k < 3u; k++) {
        if d[k] == 0.0 { continue; }
        let dir = select(-1, 1, d[k] > 0.0);
        let lower = (f32(cell[k]) - origin[k]) / d[k];
        let upper = (f32(cell[k] + 1) - origin[k]) / d[k];
        if min(lower, upper) > t { cell[k] -= dir; }
        else if max(lower, upper) <= t { cell[k] += dir; }
    }
    return clamp(cell, vec3i(0), extent - 1);
}

fn diagonal(cell: vec3i, origin: vec3f, d: vec3f, a: u32, b: u32,
            start: f32, end: f32) -> f32 {
    if d[a] == d[b] { return end; }
    let difference = f32(cell[a] - cell[b]) - (origin[a] - origin[b]);
    return clamp(difference / (d[a] - d[b]), start, end);
}

fn traverse(ray: Sight) -> Exposure {
    var state: Exposure;
    let extent = vec3i(medium.shape.xyz) - 1;
    let shape = (extent + 3) / 4;
    let far = ray.span;
    if far == 0.0 { return state; }
    let origin = ray.origin;
    let d = ray.direction;
    let scale = length(d);
    let total = far * scale;
    let positive = d > vec3f(0.0);
    var cell = owner(origin, d, 0.0, extent);
    var start = 0.0;
    for (var count = 0u; count < 512u; count++) {
        if !has_work(state) { state.quality.w = 1.0; return state; }
        if any(cell < vec3i(0)) || any(cell >= extent) {
            state.quality.w = 3.0;
            return state;
        }
        state.counts.x += 1u;
        let tile = cell / 4;
        let empty = medium.image.w != 0u && bricks[address(tile, vec3u(shape))].y == 0.0;
        var wall = select(cell, cell + 1, positive);
        if empty {
            wall = select(tile * 4, min(extent, tile * 4 + 4), positive);
        }
        var hit = vec3f(far);
        for (var k = 0u; k < 3u; k++) {
            // Use the host's clipped span on the outside wall. A second
            // quotient can round to the preceding time and invent a cell.
            if d[k] != 0.0 && wall[k] > 0 && wall[k] < extent[k] {
                hit[k] = (f32(wall[k]) - origin[k]) / d[k];
            }
        }
        let end = min(min(hit.x, hit.y), min(hit.z, far));
        if end <= start {
            state.quality.w = 3.0;
            return state;
        }
        if empty {
            state.quality.z += 1.0;
            state.quality.x += (end - start) * scale;
        } else {
            // Three pairwise coordinate equalities divide an open
            // cube chord into at most four open Kuhn tetrahedron chords.
            let a = diagonal(cell, origin, d, 0u, 1u, start, end);
            let b = diagonal(cell, origin, d, 1u, 2u, start, end);
            let c = diagonal(cell, origin, d, 0u, 2u, start, end);
            let first = min(a, b);
            let last = max(a, b);
            let stop = vec4f(min(first, c), clamp(c, first, last), max(last, c), end);
            let base = address(cell, medium.shape.xyz);
            let local = origin - vec3f(cell);
            var t = start;
            var left = evaluate(base, local + t * d);
            for (var j = 0u; j < 4u; j++) {
                let u = stop[j];
                if u <= t { continue; }
                let right = evaluate(base, local + u * d);
                let distance = (u - t) * scale;
                state = illuminate(state, left, right, distance, total);
                if state.quality.w != 0.0 { return state; }
                state.quality.x += distance;
                left = right;
                t = u;
            }
        }
        if end == far {
            if abs(state.quality.x - total) > 0.00002 * total { state.quality.w = 4.0; }
            return state;
        }
        if empty {
            cell = owner(origin, d, end, extent);
        } else {
            let inc = select(vec3i(-1), vec3i(1), positive);
            cell += select(vec3i(0), inc, hit == vec3f(end));
        }
        start = end;
    }
    state.quality.w = 1.0;
    return state;
}

@compute @workgroup_size(8, 8)
fn volume(@builtin(global_invocation_id) id: vec3u) {
    if any(id.xy >= medium.image.xy) { return; }
    let pixel = id.x + medium.image.x * id.y;
    var out = traverse(sights[pixel]);
    // Withhold partial radiance. The host rejects an incomplete frame.
    if out.quality.w != 0.0 {
        out.value = vec4f(0.0);
    } else {
        out.value = vec4f(out.value.xyz / boost, out.value.w);
        out.quality.y /= boost;
        // A cleared or misplaced record must not look like a completed miss.
        out.quality.w = -f32(pixel + 1u);
    }
    pixels[pixel] = out;
}
