struct Plane {
    cells: vec2u,
    layers: u32,
    level_count: u32,
    limit: f32,
    emphasized: u32,
    step_count: u32,
    padding: u32,
}

@group(0) @binding(0) var<storage, read> axial: array<f32>;
@group(0) @binding(1) var<storage, read> potential: array<f32>;
@group(0) @binding(3) var<storage, read> levels: array<f32>;
@group(0) @binding(4) var<uniform> plane: Plane;

struct Fragment {
    @builtin(position) position: vec4f,
    @location(0) lattice: vec2f,
}

@vertex
fn sheet_vertex(@builtin(vertex_index) id: u32) -> Fragment {
    let uv = vec2f(f32((id << 1u) & 2u), f32(id & 2u));
    return Fragment(vec4f(uv * 2.0 - 1.0, 0.0, 1.0), uv * vec2f(plane.cells));
}

fn vertices(c: vec2u) -> vec4f {
    let stride = plane.cells.x + 1u;
    let i = c.x + stride * c.y;
    return vec4f(potential[i], potential[i + 1u],
                 potential[i + stride], potential[i + stride + 1u]);
}

fn centers(p: vec2f) -> vec4f {
    let n = plane.cells;
    let a = periodic(vec2i(floor(p)), n);
    let b = (a + 1u) % n;
    return vec4f(axial[a.x + n.x * a.y], axial[b.x + n.x * a.y],
                 axial[a.x + n.x * b.y], axial[b.x + n.x * b.y]);
}

fn stroke(distance: f32, half_width: f32) -> f32 {
    return 1.0 - smoothstep(half_width - 0.55, half_width + 0.55, distance);
}

// a and b straddle the level. Scale each edge independently by an
// exact power of two so even adjacent minimum normals subtract cleanly.
fn intercept(a: f32, b: f32, level: f32) -> f32 {
    let exponent = bitcast<u32>(max(abs(a), abs(b))) >> 23u;
    let scale = bitcast<f32>((254u - min(253u, exponent)) << 23u);
    let start = a * scale;
    return clamp((level * scale - start) / (b * scale - start), 0.0, 1.0);
}

fn crossing(v: vec4f, xy: vec2f, pixel: vec2f, level: f32, width: f32) -> f32 {
    // Values at 00, 10, 01, 11. Both triangles include the 00 to 11 diagonal.
    let lower = xy.x >= xy.y;
    let field = vec3f(v.x, select(v.z, v.y, lower), v.w);
    let range_min = min(min(field.x, field.y), field.z);
    let range_max = max(max(field.x, field.y), field.z);
    if level < range_min || level > range_max || range_min == range_max {
        return 0.0;
    }

    // Isolate the one vertex opposite the other two in sign. At an
    // extremum this includes a shared level edge or an isolated point.
    let t = vec3f(level);
    let below = select(field < t, field <= t, level == range_min);
    let i = select(select(2u, 1u, below.x == below.z), 0u, below.y == below.z);
    let j = (i + 1u) % 3u;
    let k = (i + 2u) % 3u;
    let middle = select(vec2f(0.0, 1.0), vec2f(1.0, 0.0), lower);
    let points = array(vec2f(0.0), middle, vec2f(1.0));
    let a = mix(points[i], points[j], intercept(field[i], field[j], level));
    let b = mix(points[i], points[k], intercept(field[i], field[k], level));

    // Measure distance to the finite segment in target pixels.
    let delta = (xy - a) / pixel;
    let edge = (b - a) / pixel;
    var along = 0.0;
    let squared = dot(edge, edge);
    if squared > 1e-12 {
        along = clamp(dot(delta, edge) / squared, 0.0, 1.0);
    }
    return stroke(length(delta - along * edge), width);
}

@fragment
fn sheet_fragment(in: Fragment) -> @location(0) vec4f {
    let shape = vec2f(plane.cells);
    let p = in.lattice;
    let pixel = fwidth(p);
    let cell = min(vec2u(p), plane.cells - 1u);
    let value = axial[cell.x + plane.cells.x * cell.y];
    var rgb = bipolar(value / plane.limit);
    if (plane.layers & 1u) != 0u {
        rgb *= 1.0 + clamp(lic(p) * 3.6, -0.6, 0.6);
    }
    if (plane.layers & 4u) != 0u {
        let q = p - 0.5;
        let alpha = crossing(centers(q), fract(q), pixel, 0.0, 0.38);
        rgb = mix(rgb, vec3f(0.04, 0.18, 0.25), alpha * 0.65);
    }
    if (plane.layers & 2u) != 0u {
        let az = vertices(cell);
        for (var i = 0u; i < plane.level_count; i++) {
            let major = i >= plane.level_count - plane.emphasized;
            let width = select(0.54, 0.85, major);
            let alpha = crossing(az, p - vec2f(cell), pixel, levels[i], width);
            let ink = select(vec3f(0.68, 0.77, 0.85), vec3f(0.94), major);
            rgb = mix(rgb, ink, alpha * select(0.29, 0.82, major));
        }
    }
    if (plane.layers & 8u) != 0u {
        let edge = min(p, shape - p) / pixel;
        let ticks = abs(fract(16.0 * p / shape + 0.5) - 0.5) * shape / (16.0 * pixel);
        let tick = (ticks.x < 0.65 && edge.y < 5.0) || (ticks.y < 0.65 && edge.x < 5.0);
        let rim = min(edge.x, edge.y) < 0.9;
        rgb = mix(rgb, vec3f(0.53, 0.69, 0.81), select(0.0, 0.66, tick || rim));
    }
    if (plane.layers & 16u) != 0u {
        // Fixed double Harris sites, independent of the measured field.
        let y = select(0.25, 0.75, p.y >= 0.5 * shape.y);
        let d = abs((p - vec2f(0.5, y) * shape) / pixel);
        let offset = max(0.7071 * abs(d.x - d.y), max(d.x, d.y) - 4.4);
        rgb = mix(rgb, vec3f(0.005), stroke(offset, 2.2) * 0.92);
        rgb = mix(rgb, vec3f(1.0), stroke(offset, 1.0));
    }
    return vec4f(rgb, 1.0);
}
