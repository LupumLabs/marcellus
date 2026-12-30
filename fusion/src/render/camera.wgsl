// The host uploads projected x, y and signed depth toward the eye.
// The rows retain physical axes and their projection gains for shading.
struct Camera {
    right: vec4f,
    up: vec4f,
    eye: vec4f,
    style: vec4f,
}
@group(0) @binding(0) var<uniform> camera: Camera;

fn project(p: vec3f) -> vec4f {
    return vec4f(p.xy, 0.5 - p.z, 1.0);
}

fn unit_or(v: vec3f, fallback: vec3f) -> vec3f {
    let scale = max(max(abs(v.x), abs(v.y)), abs(v.z));
    if scale == 0.0 { return fallback; }
    return normalize(v / scale);
}
