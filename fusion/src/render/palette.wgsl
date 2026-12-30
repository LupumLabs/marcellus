// Palette anchors are encoded sRGB. Blend overlays and write to an
// sRGB target in linear light.
fn linear_rgb(encoded: vec3f) -> vec3f {
    return select(pow((encoded + 0.055) / 1.055, vec3f(2.4)),
                  encoded / 12.92, encoded <= vec3f(0.04045));
}

fn bipolar(value: f32) -> vec3f {
    const stops = array<vec3f, 9>(
        vec3f(158, 242, 255), vec3f(34, 187, 227), vec3f(20, 115, 153),
        vec3f(19, 64, 96), vec3f(13, 31, 49), vec3f(89, 41, 56),
        vec3f(177, 73, 61), vec3f(245, 119, 68), vec3f(255, 205, 129)
    );
    let x = 4.0 + 4.0 * clamp(value, -1.0, 1.0);
    let i = min(7u, u32(x));
    return linear_rgb(mix(stops[i], stops[i + 1u], x - f32(i)) / 255.0);
}
