struct Ribbon {
    @builtin(position) clip: vec4f,
    @location(0) @interpolate(linear, centroid) data: vec4f,
}

@vertex
fn ribbon_vertex(@location(0) position: vec3f, @location(1) data: vec4f) -> Ribbon {
    // The host checks winding after expansion. Preserve its planar coordinates.
    return Ribbon(project(position), data);
}

@fragment
fn ribbon_fragment(in: Ribbon) -> @location(0) vec4f {
    // The host supplies step fraction, signed side, local turn
    // and seed phase. Pulses follow increasing step fraction.
    let u = in.data.x;
    let offset = abs(in.data.y);
    let turn = clamp(2.5 * in.data.z, -1.0, 1.0);
    let angle = fract(2.5 * u - camera.style.z + in.data.w);
    let distance = fract(0.53 - angle);
    let pulse = (1.0 - smoothstep(0.01, 0.183, distance)) * smoothstep(0.0, 0.01, distance);
    let cool = vec3f(0.035, 0.54, 0.75);
    let warm = vec3f(0.99, 0.375, 0.075);
    let tint = select(cool, warm, turn > 0.0);
    let strand = mix(vec3f(0.22, 0.38, 0.473), tint, sqrt(abs(turn)));
    // Salience controls display emphasis independently of the path.
    let salience = clamp(camera.style.x, 0.0, 1.0);
    let quiet = vec3f(dot(strand, vec3f(0.2126, 0.7152, 0.0722)));
    let color = mix(quiet, strand, 0.19 + 0.81 * salience);
    let edge = 1.0 - smoothstep(0.31, 1.0, offset);
    let shine = vec3f(1.0, 0.928, 0.72);
    let coverage = (0.11 + 0.45 * pulse) * edge * (0.35 + 0.65 * salience);
    return vec4f(mix(color, shine, 0.37 * pulse * salience), coverage * camera.style.w);
}
