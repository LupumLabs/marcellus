use std::f64::consts::TAU;

/// Independent analytic volume/face averages of the continuum manufactured field.
/// No production coordinates, stencils, transforms, or solver participate.
pub fn sinc(value: f64) -> f64 {
    if value == 0.0 {
        1.0
    } else {
        value.sin() / value
    }
}

fn each(shape: [usize; 3], mut visit: impl FnMut(usize, [f64; 3], [f64; 3])) {
    let h = shape.map(|n| TAU / n as f64);
    for z in 0..shape[2] {
        for y in 0..shape[1] {
            for x in 0..shape[0] {
                let index = x + shape[0] * (y + shape[1] * z);
                let center = [
                    (x as f64 + 0.5) * h[0],
                    (y as f64 + 0.5) * h[1],
                    (z as f64 + 0.5) * h[2],
                ];
                let face = [
                    (x as f64 + 1.0) * h[0],
                    (y as f64 + 1.0) * h[1],
                    (z as f64 + 1.0) * h[2],
                ];
                visit(index, center, face);
            }
        }
    }
}

/// Low (1,0,1) and high (1,2,1) wave-number contributions to U.
pub fn velocity_modes(shape: [usize; 3]) -> (Vec<f64>, Vec<f64>) {
    let n = shape.into_iter().product::<usize>();
    let h = shape.map(|n| TAU / n as f64);
    let s1 = h.map(|h| sinc(h / 2.0));
    let s2y = sinc(h[1]);
    let mut low = vec![0.0; 3 * n];
    let mut high = vec![0.0; 3 * n];
    each(shape, |cell, [x, y, z], [xf, yf, zf]| {
        high[cell] = 2.0 * (2.0 * y).sin() * s2y * xf.cos() * z.sin() * s1[2];
        low[n + cell] = 0.5 * x.sin() * s1[0] * z.sin() * s1[2];
        high[n + cell] = -0.5 * (2.0 * yf).cos() * x.sin() * s1[0] * z.sin() * s1[2];
        high[2 * n + cell] = -(2.0 * y).sin() * s2y * x.sin() * s1[0] * zf.cos();
    });
    (low, high)
}

/// u=e^-t U, integrated over each component's transverse face.
pub fn velocity(shape: [usize; 3], time: f64) -> Vec<f64> {
    let n = shape.into_iter().product::<usize>();
    let h = shape.map(|n| TAU / n as f64);
    let s1 = h.map(|h| sinc(h / 2.0));
    let s2y = sinc(h[1]);
    let decay = (-time).exp();
    let mut result = vec![0.0; 3 * n];
    each(shape, |cell, [x, y, z], [xf, yf, zf]| {
        result[cell] = decay * 2.0 * (2.0 * y).sin() * s2y * xf.cos() * z.sin() * s1[2];
        result[n + cell] = decay * yf.sin().powi(2) * x.sin() * s1[0] * z.sin() * s1[2];
        result[2 * n + cell] = -decay * (2.0 * y).sin() * s2y * x.sin() * s1[0] * zf.cos();
    });
    result
}

/// Cell averages of p=e^-t cos(x)cos(y)cos(z), subtracting cell zero.
pub fn pressure(shape: [usize; 3], time: f64) -> Vec<f64> {
    let n = shape.into_iter().product::<usize>();
    let average = shape
        .map(|n| sinc(TAU / (2.0 * n as f64)))
        .into_iter()
        .product::<f64>();
    let decay = (-time).exp();
    let mut result = vec![0.0; n];
    each(shape, |cell, [x, y, z], _| {
        result[cell] = decay * average * x.cos() * y.cos() * z.cos();
    });
    let gauge = result[0];
    for value in &mut result {
        *value -= gauge;
    }
    result
}

/// Exact analytic transverse averages of f=u_t-nu*Delta(u)+grad(p).
/// Ux and Uz have Laplacian -6U; Uy contains two different Fourier modes.
pub fn force(shape: [usize; 3], viscosity: f64, time: f64) -> Vec<f64> {
    let n = shape.into_iter().product::<usize>();
    let h = shape.map(|n| TAU / n as f64);
    let s1 = h.map(|h| sinc(h / 2.0));
    let s2y = sinc(h[1]);
    let decay = (-time).exp();
    let mut result = vec![0.0; 3 * n];
    each(shape, |cell, [x, y, z], [xf, yf, zf]| {
        let ux = 2.0 * (2.0 * y).sin() * s2y * xf.cos() * z.sin() * s1[2];
        let uz = -(2.0 * y).sin() * s2y * x.sin() * s1[0] * zf.cos();
        let grad_x = -xf.sin() * y.cos() * s1[1] * z.cos() * s1[2];
        let grad_y = -x.cos() * s1[0] * yf.sin() * z.cos() * s1[2];
        let grad_z = -x.cos() * s1[0] * y.cos() * s1[1] * zf.sin();
        result[cell] = decay * ((6.0 * viscosity - 1.0) * ux + grad_x);
        result[n + cell] = decay
            * (((viscosity - 0.5) + (0.5 - 3.0 * viscosity) * (2.0 * yf).cos())
                * x.sin()
                * s1[0]
                * z.sin()
                * s1[2]
                + grad_y);
        result[2 * n + cell] = decay * ((6.0 * viscosity - 1.0) * uz + grad_z);
    });
    result
}

pub fn discrete_eigenvalue(shape: [usize; 3], wave: [usize; 3]) -> f64 {
    let h = shape.map(|n| TAU / n as f64);
    (0..3)
        .map(|i| 4.0 * ((wave[i] as f64 * h[i] / 2.0).sin() / h[i]).powi(2))
        .sum()
}

/// A separate real-mode discrete reference for one continuum-forced BE step.
/// On a uniform cube, continuum grad(p) equals G(p_cell/sinc(h/2)^2).
pub fn cube_discrete_step(n: usize, viscosity: f64, timestep: f64) -> (Vec<f64>, Vec<f64>) {
    let shape = [n; 3];
    let (low, high) = velocity_modes(shape);
    let decay = (-timestep).exp();
    let low_factor = (1.0 + timestep * decay * (2.0 * viscosity - 1.0))
        / (1.0 + timestep * viscosity * discrete_eigenvalue(shape, [1, 0, 1]));
    let high_factor = (1.0 + timestep * decay * (6.0 * viscosity - 1.0))
        / (1.0 + timestep * viscosity * discrete_eigenvalue(shape, [1, 2, 1]));
    let velocity = low
        .iter()
        .zip(high)
        .map(|(low, high)| low_factor * low + high_factor * high)
        .collect();
    let factor = sinc(TAU / (2.0 * n as f64)).powi(2);
    let pressure = pressure(shape, timestep)
        .into_iter()
        .map(|value| value / factor)
        .collect();
    (velocity, pressure)
}

/// Exact continuous-time response of the spatially discrete cube equations to
/// the actual continuum forcing. This separates time error from spatial error.
pub fn cube_semidiscrete_response(n: usize, viscosity: f64, time: f64) -> (Vec<f64>, Vec<f64>) {
    let shape = [n; 3];
    let (low, high) = velocity_modes(shape);
    let response = |wave, continuum_eigenvalue| {
        let mu = viscosity * discrete_eigenvalue(shape, wave);
        let homogeneous = (-mu * time).exp();
        let forced = if (mu - 1.0).abs() < 1e-12 {
            time * (-time).exp()
        } else {
            ((-time).exp() - homogeneous) / (mu - 1.0)
        };
        homogeneous + (viscosity * continuum_eigenvalue - 1.0) * forced
    };
    let low_factor = response([1, 0, 1], 2.0);
    let high_factor = response([1, 2, 1], 6.0);
    let velocity = low
        .iter()
        .zip(high)
        .map(|(low, high)| low_factor * low + high_factor * high)
        .collect();
    let factor = sinc(TAU / (2.0 * n as f64)).powi(2);
    let pressure = pressure(shape, time)
        .into_iter()
        .map(|value| value / factor)
        .collect();
    (velocity, pressure)
}

/// Minified JSON fixtures for the N4 terminal traction tests.
/// SHA-256 pins both files. Parsing uses a minimal JSON reader, and no
/// bundle code runs.
pub mod reference {
    use navier::cartesian::{CertificateRational, ReferenceData};
    use std::sync::OnceLock;

    pub const CURVE: &[u8] = include_bytes!("fixtures/curve_N4_M20.json");
    pub const PROBLEM: &[u8] = include_bytes!("fixtures/exact_problem_and_surfaces.json");
    /// SHA-256 of the tracked `fixtures/curve_N4_M20.json`.
    pub const CURVE_SHA256: &str =
        "963e04cc2de9c9812a736d2914c08d07e85a5e14bcefff5f001c4a8fc9e2d567";
    /// SHA-256 of the bundle's `data/curve_N4_M20.json`, its `curve_sha256`.
    pub const CURVE_SOURCE_SHA256: &str =
        "c581d04245eb2ab6fd07d800a4fff16650b83ec73bf76c8a5dc5336f7b3157ca";
    /// SHA-256 of the tracked `fixtures/exact_problem_and_surfaces.json`.
    pub const PROBLEM_SHA256: &str =
        "5379cef5435d38b2615d06ce62ad783201346652d5ecf31e8468c6bdb33aa2aa";
    /// SHA-256 of the bundle's `data/exact_problem_and_surfaces.json`.
    pub const PROBLEM_SOURCE_SHA256: &str =
        "3286e160bd51f94f84550e03eac51955867adce05c78e15b7261d57bb483378f";

    /// FIPS 180-4 SHA-256.
    pub fn sha256(bytes: &[u8]) -> [u8; 32] {
        const K: [u32; 64] = [
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
            0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
            0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
            0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
            0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
            0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
            0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
            0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
            0xc67178f2,
        ];
        let mut h: [u32; 8] = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        let mut message = bytes.to_vec();
        message.push(0x80);
        while message.len() % 64 != 56 {
            message.push(0);
        }
        message.extend_from_slice(&(bytes.len() as u64 * 8).to_be_bytes());
        for block in message.as_chunks::<64>().0 {
            let mut w = [0_u32; 64];
            for (i, word) in block.as_chunks::<4>().0.iter().enumerate() {
                w[i] = u32::from_be_bytes(*word);
            }
            for i in 16..64 {
                let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
                let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
                w[i] = w[i - 16]
                    .wrapping_add(s0)
                    .wrapping_add(w[i - 7])
                    .wrapping_add(s1);
            }
            let mut v = h;
            for i in 0..64 {
                let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
                let choice = (v[4] & v[5]) ^ (!v[4] & v[6]);
                let t1 = v[7]
                    .wrapping_add(s1)
                    .wrapping_add(choice)
                    .wrapping_add(K[i])
                    .wrapping_add(w[i]);
                let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
                let majority = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
                let t2 = s0.wrapping_add(majority);
                v = [
                    t1.wrapping_add(t2),
                    v[0],
                    v[1],
                    v[2],
                    v[3].wrapping_add(t1),
                    v[4],
                    v[5],
                    v[6],
                ];
            }
            for (state, value) in h.iter_mut().zip(v) {
                *state = state.wrapping_add(value);
            }
        }
        let mut out = [0; 32];
        for (chunk, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(h) {
            *chunk = word.to_be_bytes();
        }
        out
    }

    pub fn hex(digest: &[u8; 32]) -> String {
        digest.iter().map(|b| format!("{b:02x}")).collect()
    }

    pub fn digest(text: &str) -> [u8; 32] {
        std::array::from_fn(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap())
    }

    /// Refuses bytes whose SHA-256 is not `pinned`.
    pub fn pinned<'a>(bytes: &'a [u8], pinned: &str) -> Result<&'a str, String> {
        let actual = hex(&sha256(bytes));
        if actual != pinned {
            return Err(format!(
                "fixture digest {actual} is not the pinned {pinned}"
            ));
        }
        std::str::from_utf8(bytes).map_err(|e| e.to_string())
    }

    #[derive(Debug, Clone, PartialEq)]
    pub enum Json {
        Null,
        Bool(bool),
        Number(String),
        Text(String),
        Array(Vec<Json>),
        Object(Vec<(String, Json)>),
    }

    impl Json {
        pub fn parse(text: &str) -> Result<Self, String> {
            let mut reader = Reader {
                bytes: text.as_bytes(),
                at: 0,
            };
            let value = reader.value()?;
            reader.space();
            if reader.at != reader.bytes.len() {
                return Err(format!("trailing bytes at {}", reader.at));
            }
            Ok(value)
        }
        pub fn get(&self, key: &str) -> &Json {
            match self {
                Json::Object(fields) => &fields.iter().find(|(k, _)| k == key).unwrap().1,
                _ => panic!("{key} of a non-object"),
            }
        }
        pub fn items(&self) -> &[Json] {
            match self {
                Json::Array(items) => items,
                _ => panic!("items of a non-array"),
            }
        }
        pub fn text(&self) -> &str {
            match self {
                Json::Text(text) => text,
                _ => panic!("text of a non-string"),
            }
        }
        pub fn integer(&self) -> i64 {
            match self {
                Json::Number(n) => n.parse().unwrap(),
                _ => panic!("integer of a non-number"),
            }
        }
        /// An exact `n/d` or integer spelling, from a string or an integer.
        pub fn rational(&self) -> CertificateRational {
            let text = match self {
                Json::Text(text) => text.as_str(),
                Json::Number(n) => n.as_str(),
                _ => panic!("rational of {self:?}"),
            };
            let (n, d) = text.split_once('/').unwrap_or((text, "1"));
            CertificateRational::new(n.parse().unwrap(), d.parse().unwrap()).unwrap()
        }
    }

    struct Reader<'a> {
        bytes: &'a [u8],
        at: usize,
    }

    impl Reader<'_> {
        fn space(&mut self) {
            while self.bytes.get(self.at).is_some_and(u8::is_ascii_whitespace) {
                self.at += 1;
            }
        }
        fn eat(&mut self, byte: u8) -> bool {
            self.space();
            let hit = self.bytes.get(self.at) == Some(&byte);
            self.at += usize::from(hit);
            hit
        }
        fn word(&mut self, word: &str, value: Json) -> Result<Json, String> {
            let end = self.at + word.len();
            if self.bytes.get(self.at..end) != Some(word.as_bytes()) {
                return Err(format!("bad literal at {}", self.at));
            }
            self.at = end;
            Ok(value)
        }
        fn string(&mut self) -> Result<String, String> {
            let mut out = String::new();
            loop {
                let byte = *self.bytes.get(self.at).ok_or("unterminated string")?;
                self.at += 1;
                match byte {
                    b'"' => return Ok(out),
                    b'\\' => {
                        let escape = *self.bytes.get(self.at).ok_or("bad escape")?;
                        self.at += 1;
                        out.push(match escape {
                            b'"' | b'\\' | b'/' => char::from(escape),
                            b'n' => '\n',
                            b't' => '\t',
                            _ => return Err(format!("unsupported escape at {}", self.at)),
                        });
                    }
                    _ => {
                        let start = self.at - 1;
                        let len = match byte {
                            0..0x80 => 1,
                            0xe0..0xf0 => 3,
                            0xf0.. => 4,
                            _ => 2,
                        };
                        self.at = start + len;
                        let piece = self.bytes.get(start..self.at).ok_or("truncated text")?;
                        out.push_str(std::str::from_utf8(piece).map_err(|e| e.to_string())?);
                    }
                }
            }
        }
        fn value(&mut self) -> Result<Json, String> {
            self.space();
            let byte = *self.bytes.get(self.at).ok_or("unexpected end")?;
            match byte {
                b'{' => {
                    self.at += 1;
                    let mut fields = Vec::new();
                    if self.eat(b'}') {
                        return Ok(Json::Object(fields));
                    }
                    loop {
                        if !self.eat(b'"') {
                            return Err(format!("expected a key at {}", self.at));
                        }
                        let key = self.string()?;
                        if !self.eat(b':') {
                            return Err(format!("expected ':' at {}", self.at));
                        }
                        fields.push((key, self.value()?));
                        if self.eat(b'}') {
                            return Ok(Json::Object(fields));
                        }
                        if !self.eat(b',') {
                            return Err(format!("expected ',' at {}", self.at));
                        }
                    }
                }
                b'[' => {
                    self.at += 1;
                    let mut items = Vec::new();
                    if self.eat(b']') {
                        return Ok(Json::Array(items));
                    }
                    loop {
                        items.push(self.value()?);
                        if self.eat(b']') {
                            return Ok(Json::Array(items));
                        }
                        if !self.eat(b',') {
                            return Err(format!("expected ',' at {}", self.at));
                        }
                    }
                }
                b'"' => {
                    self.at += 1;
                    Ok(Json::Text(self.string()?))
                }
                b't' => self.word("true", Json::Bool(true)),
                b'f' => self.word("false", Json::Bool(false)),
                b'n' => self.word("null", Json::Null),
                _ => {
                    let start = self.at;
                    while self
                        .bytes
                        .get(self.at)
                        .is_some_and(|b| b.is_ascii_digit() || b"+-.eE".contains(b))
                    {
                        self.at += 1;
                    }
                    if start == self.at {
                        return Err(format!("unexpected byte at {start}"));
                    }
                    let text = std::str::from_utf8(&self.bytes[start..self.at]).unwrap();
                    Ok(Json::Number(text.to_owned()))
                }
            }
        }
    }

    fn table(value: &Json) -> Vec<Vec<[CertificateRational; 3]>> {
        let vector = |z: &Json| {
            let z = z.items();
            assert_eq!(z.len(), 3);
            std::array::from_fn(|a| z[a].rational())
        };
        value
            .items()
            .iter()
            .map(|row| row.items().iter().map(vector).collect())
            .collect()
    }

    /// The pinned curve as supplier data; `finder` is ignored. The digest is
    /// the bundle's, since the tracked bytes are its minification.
    pub fn curve_data(json: &Json) -> ReferenceData {
        let modes = json.get("mode_order").items().iter().map(|m| {
            let m = m.items();
            std::array::from_fn(|a| i32::try_from(m[a].integer()).unwrap())
        });
        ReferenceData {
            schema: json.get("schema").text().to_owned(),
            order: u32::try_from(json.get("N").integer()).unwrap(),
            cells: u32::try_from(json.get("M").integer()).unwrap(),
            time_degree: u32::try_from(json.get("time_degree").integer()).unwrap(),
            time: json.get("T").rational(),
            viscosity: json.get("nu").rational(),
            analytic_radius: json.get("rho").rational(),
            modes: modes.collect(),
            nodes: table(json.get("nodes")),
            slopes: table(json.get("slopes")),
            digest: digest(CURVE_SOURCE_SHA256),
        }
    }

    /// The pinned N4 curve, parsed once.
    pub fn curve() -> &'static ReferenceData {
        static CURVE_DATA: OnceLock<ReferenceData> = OnceLock::new();
        CURVE_DATA.get_or_init(|| {
            let text = pinned(CURVE, CURVE_SHA256).unwrap();
            curve_data(&Json::parse(text).unwrap())
        })
    }

    /// The pinned problem record.
    pub fn problem() -> Json {
        Json::parse(pinned(PROBLEM, PROBLEM_SHA256).unwrap()).unwrap()
    }
}
