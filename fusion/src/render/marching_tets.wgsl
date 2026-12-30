struct Shell {
    @builtin(position) clip: vec4f,
    @location(0) @interpolate(linear, centroid) normal: vec3f,
    @location(1) @interpolate(linear, centroid) color: f32,
}

@vertex
fn shell_vertex(@location(0) position: vec3f, @location(1) normal: vec3f,
                @location(2) color: f32) -> Shell {
    return Shell(project(position), normal, color);
}

// The surface normal points toward larger values. Keep the winding
// for transmission even when the smoothed normal crosses the silhouette.
@fragment
fn shell_fragment(in: Shell, @builtin(front_facing) front: bool) -> @location(0) vec4f {
    let v = camera.eye.xyz;
    let inward = unit_or(in.normal, v);
    let n = select(-inward, inward, dot(inward, v) >= 0.0);
    let l = normalize(-0.52 * camera.right.xyz + 0.77 * camera.up.xyz + 0.5 * v);
    let h = normalize(l + v);
    let nv = clamp(dot(n, v), 0.0, 1.0);
    let nl = clamp(dot(n, l), 0.0, 1.0);
    let nh = clamp(dot(n, h), 0.0, 1.0);
    let mu = clamp(dot(h, v), 0.0, 1.0);
    let color = clamp(in.color, -1.0, 1.0);
    let edge = pow(1.0 - nv, 2.6);
    // Keep grazing structure visible against the dark background.
    let cool = vec3f(0.063, 0.145, 0.242);
    let warm = vec3f(0.97, 0.831, 0.59);
    let facing = 0.5 + 0.5 * dot(n, l);
    let gooch = mix(cool, warm, facing * facing);
    let pigment = select(vec3f(0.035, 0.49, 0.78), vec3f(1.0, 0.31, 0.096), color > 0.0);
    let tint = mix(gooch, pigment, 0.57 * sqrt(abs(color)));
    // GGX distribution, Schlick masking and dielectric Fresnel.
    let alpha = 0.19;
    let alpha2 = alpha * alpha;
    let denom = nh * nh * (alpha2 - 1.0) + 1.0;
    let distribution = alpha2 / (3.14159265 * denom * denom);
    let k = 0.5 * alpha;
    let visibility = 1.0 / (4.0 * mix(k, 1.0, nv) * mix(k, 1.0, nl));
    let fresnel = 0.04 + 0.96 * pow(1.0 - mu, 5.0);
    let glint = min(1.0, 1.8 * nl * fresnel * distribution * visibility);
    let light = tint + glint * vec3f(1.0, 0.95, 0.85);
    let rim = mix(vec3f(0.49, 0.79, 0.96), tint, 0.58);
    let rgb = mix(light, rim, 0.78 * edge);
    let alpha_face = select(0.198, 0.047, front);
    let opacity = min(0.86, mix(alpha_face, 0.62, edge) + 0.48 * glint);
    return vec4f(rgb, opacity * camera.style.w);
}
