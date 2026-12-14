//! Explicit Stress coefficient formulas and complete ordered-entry moments.

use super::{
    Affine, Check, MOMENT_LCM, Natural, PoloidalRefusal, PoloidalStage, Quadratic, Signed, WAVES,
    add, checked, multiply, product, scale, times,
};

type AccelerationProfile = [[Signed; 5]; 3];

pub(super) struct TensorScales {
    pub(super) denominator: Natural,
    nonlinear: Natural,
    temporal: Natural,
    viscous: Natural,
}

impl TensorScales {
    pub(super) fn new(rden: &Natural, qden: &Natural) -> Check<Self> {
        let stage = PoloidalStage::Tensor;
        let temporal = product(qden, qden, stage)?;
        Ok(Self {
            // K=120*R*Q^2. Acceleration profiles below have denominator
            // 2*R*Q^2; multiplying their primitives by 60 clears every divisor.
            denominator: times(&product(rden, &temporal, stage)?, 120, stage)?,
            nonlinear: rden.clone(),
            temporal,
            viscous: times(&product(rden, qden, stage)?, 120, stage)?,
        })
    }
}

fn linear_product(a: &Affine, b: &Affine) -> Check<Quadratic> {
    let stage = PoloidalStage::Acceleration;
    Ok([
        multiply(&a[0], &b[0], stage)?,
        add(
            &multiply(&a[0], &b[1], stage)?,
            &multiply(&a[1], &b[0], stage)?,
            stage,
        )?,
        multiply(&a[1], &b[1], stage)?,
    ])
}
fn scaled_product(a: &Affine, b: &Affine, scales: &TensorScales) -> Check<Quadratic> {
    let p = linear_product(a, b)?;
    Ok([
        checked(p[0].scale(&scales.nonlinear), PoloidalStage::Acceleration)?,
        checked(p[1].scale(&scales.nonlinear), PoloidalStage::Acceleration)?,
        checked(p[2].scale(&scales.nonlinear), PoloidalStage::Acceleration)?,
    ])
}

pub(super) struct AccelerationProfiles {
    // Horizontal sine components 0,1, followed by vertical cosine component 2.
    // Each coefficient has denominator 2*R*Q^2, before any primitive.
    coefficients: [AccelerationProfile; 3],
}

impl AccelerationProfiles {
    fn zero() -> Self {
        Self {
            coefficients: [const { [const { [const { Signed::ZERO }; 5] }; 3] }; 3],
        }
    }
    fn insert(&mut self, component: usize, time: usize, depth: usize, value: &Signed) -> Check<()> {
        if component >= 3 || time >= 3 || depth >= 5 {
            return Err(PoloidalRefusal::PolynomialBandwidth);
        }
        self.coefficients[component][time][depth] = add(
            &self.coefficients[component][time][depth],
            value,
            PoloidalStage::Acceleration,
        )?;
        Ok(())
    }
    fn add_product(
        &mut self,
        component: usize,
        depth: usize,
        value: &Quadratic,
        coefficient: i64,
    ) -> Check<()> {
        let mut time = 0;
        while time < 3 {
            self.insert(
                component,
                time,
                depth,
                &scale(&value[time], coefficient, PoloidalStage::Acceleration)?,
            )?;
            time += 1;
        }
        Ok(())
    }
    fn add_rate(
        &mut self,
        component: usize,
        depth: usize,
        value: &Signed,
        coefficient: i64,
        scales: &TensorScales,
    ) -> Check<()> {
        let value = checked(value.scale(&scales.temporal), PoloidalStage::Acceleration)?;
        self.insert(
            component,
            0,
            depth,
            &scale(&value, coefficient, PoloidalStage::Acceleration)?,
        )
    }

    // These are exactly horizontalCoefficients and verticalCoefficients from
    // FreeSurfacePoloidalTriadStress, with their coefficients doubled to use
    // denominator 2*R*Q^2. The temporal velocity is the original fixed rate.
    pub(super) fn new(
        a: &[Affine; 4],
        rate: &[Signed; 4],
        mode: usize,
        scales: &TensorScales,
    ) -> Check<Self> {
        let mut out = Self::zero();
        match mode {
            0 => {
                let bc = scaled_product(&a[1], &a[2], scales)?;
                out.add_rate(0, 1, &rate[3], 4, scales)?;
                out.add_rate(0, 2, &rate[3], -6, scales)?;
                out.add_rate(1, 1, &rate[0], 2, scales)?;
                out.add_rate(2, 2, &rate[3], -2, scales)?;
                out.add_rate(2, 3, &rate[3], 2, scales)?;
                out.add_product(0, 2, &bc, -8)?;
                out.add_product(1, 2, &bc, 2)?;
            }
            1 => {
                let ac = scaled_product(&a[0], &a[2], scales)?;
                let cd = scaled_product(&a[2], &a[3], scales)?;
                out.add_rate(0, 1, &rate[1], -4, scales)?;
                out.add_product(0, 2, &ac, 4)?;
                out.add_product(0, 2, &cd, 2)?;
                out.add_product(0, 3, &cd, -2)?;
                out.add_product(1, 2, &ac, -4)?;
                out.add_product(1, 2, &cd, -3)?;
                out.add_product(1, 3, &cd, 4)?;
                out.add_product(2, 3, &cd, -2)?;
                out.add_product(2, 4, &cd, 2)?;
            }
            2 => {
                let ab = scaled_product(&a[0], &a[1], scales)?;
                let bd = scaled_product(&a[1], &a[3], scales)?;
                out.add_rate(0, 1, &rate[2], -4, scales)?;
                out.add_rate(1, 1, &rate[2], 2, scales)?;
                out.add_product(0, 2, &ab, -4)?;
                out.add_product(0, 2, &bd, -2)?;
                out.add_product(0, 3, &bd, 4)?;
                out.add_product(1, 2, &ab, -2)?;
                out.add_product(2, 3, &bd, 2)?;
                out.add_product(2, 4, &bd, -2)?;
            }
            3 => {
                let ab = scaled_product(&a[0], &a[1], scales)?;
                let bd = scaled_product(&a[1], &a[3], scales)?;
                out.add_product(0, 2, &ab, -4)?;
                out.add_product(0, 2, &bd, 2)?;
                out.add_product(0, 3, &bd, -4)?;
                out.add_product(1, 2, &ab, 2)?;
                out.add_product(2, 3, &bd, -2)?;
                out.add_product(2, 4, &bd, 2)?;
            }
            4 => {
                let ac = scaled_product(&a[0], &a[2], scales)?;
                let cd = scaled_product(&a[2], &a[3], scales)?;
                out.add_product(0, 2, &ac, -4)?;
                out.add_product(0, 2, &cd, -6)?;
                out.add_product(0, 3, &cd, 10)?;
                out.add_product(1, 2, &cd, 1)?;
                out.add_product(1, 3, &cd, -2)?;
                out.add_product(2, 3, &cd, 2)?;
                out.add_product(2, 4, &cd, -2)?;
            }
            5 => {
                let bc = scaled_product(&a[1], &a[2], scales)?;
                out.add_product(1, 2, &bc, -2)?;
            }
            6 => {
                let dd = scaled_product(&a[3], &a[3], scales)?;
                let ad = scaled_product(&a[0], &a[3], scales)?;
                out.add_product(0, 2, &dd, 2)?;
                out.add_product(0, 3, &dd, -4)?;
                out.add_product(0, 4, &dd, 3)?;
                out.add_product(1, 2, &ad, 1)?;
                out.add_product(1, 3, &ad, -2)?;
            }
            _ => return Err(PoloidalRefusal::PolynomialBandwidth),
        }
        Ok(out)
    }
}

#[derive(Debug)]
pub(super) struct TensorPolynomial {
    // Normalized time tau in [0,1], followed by physical depth r in [0,1].
    pub(super) coefficients: [[Signed; 7]; 3],
}

impl TensorPolynomial {
    pub(super) fn zero() -> Self {
        Self {
            coefficients: [const { [const { Signed::ZERO }; 7] }; 3],
        }
    }
    pub(super) fn insert(&mut self, time: usize, depth: usize, value: &Signed) -> Check<()> {
        if time >= 3 || depth >= 7 {
            return Err(PoloidalRefusal::PolynomialBandwidth);
        }
        self.coefficients[time][depth] = add(
            &self.coefficients[time][depth],
            value,
            PoloidalStage::Tensor,
        )?;
        Ok(())
    }
    pub(super) fn square_moment(&self) -> Check<Signed> {
        let mut sum = Signed::ZERO;
        let mut pair = 0;
        while pair < 441 {
            let first = pair / 21;
            let second = pair % 21;
            let ti = first / 7;
            let ri = first % 7;
            let tj = second / 7;
            let rj = second % 7;
            let value = multiply(
                &self.coefficients[ti][ri],
                &self.coefficients[tj][rj],
                PoloidalStage::Moment,
            )?;
            let divisor = ((ti + tj + 1) * (ri + rj + 1)) as u64;
            let value = checked(
                value.scale_word(MOMENT_LCM / divisor),
                PoloidalStage::Moment,
            )?;
            sum = add(&sum, &value, PoloidalStage::Moment)?;
            pair += 1;
        }
        Ok(sum)
    }
    fn insert_viscous(
        &mut self,
        time: usize,
        depth: usize,
        value: &Signed,
        coefficient: i64,
        scales: &TensorScales,
    ) -> Check<()> {
        let value = scale(value, coefficient, PoloidalStage::Tensor)?;
        let value = checked(value.scale(&scales.viscous), PoloidalStage::Tensor)?;
        self.insert(time, depth, &value)
    }
    fn add_primitive(&mut self, profile: &AccelerationProfile) -> Check<()> {
        let mut result = Ok(());
        let mut coefficient = 0;
        // Time remains the outer coordinate, depth power the inner coordinate.
        while coefficient < 15 {
            result = match result {
                Ok(()) => self.add_primitive_coefficient(profile, coefficient),
                Err(error) => Err(error),
            };
            coefficient += 1;
        }
        result
    }
    fn add_primitive_coefficient(
        &mut self,
        profile: &AccelerationProfile,
        coefficient: usize,
    ) -> Check<()> {
        let time = coefficient / 5;
        let power = coefficient % 5;
        let value = scale(
            &profile[time][power],
            60 / (power as i64 + 1),
            PoloidalStage::Tensor,
        )?;
        self.insert(time, 0, &value)?;
        self.insert(time, power + 1, &value.negate())
    }
    fn add_double_primitive(&mut self, profile: &AccelerationProfile, wave: i32) -> Check<()> {
        let mut result = Ok(());
        let mut coefficient = 0;
        while coefficient < 15 {
            result = match result {
                Ok(()) => self.add_double_primitive_coefficient(profile, wave, coefficient),
                Err(error) => Err(error),
            };
            coefficient += 1;
        }
        result
    }
    fn add_double_primitive_coefficient(
        &mut self,
        profile: &AccelerationProfile,
        wave: i32,
        coefficient: usize,
    ) -> Check<()> {
        let time = coefficient / 5;
        let power = coefficient % 5;
        let n = power as i64;
        let value = scale(
            &profile[time][power],
            i64::from(wave),
            PoloidalStage::Tensor,
        )?;
        self.insert(
            time,
            0,
            &scale(&value, 60 / (n + 2), PoloidalStage::Tensor)?,
        )?;
        self.insert(
            time,
            1,
            &scale(&value, -60 / (n + 1), PoloidalStage::Tensor)?,
        )?;
        self.insert(
            time,
            power + 2,
            &scale(&value, 60 / ((n + 1) * (n + 2)), PoloidalStage::Tensor)?,
        )
    }
}

fn base_amplitude(a: &[Affine; 4], mode: usize, component: usize, time: usize) -> Check<Signed> {
    Ok(match (mode, component) {
        (0, 1) => a[0][time].clone(),
        (1, 0) => scale(&a[1][time], -2, PoloidalStage::Tensor)?,
        (2, 0) => scale(&a[2][time], -2, PoloidalStage::Tensor)?,
        (2, 1) => a[2][time].clone(),
        _ => Signed::ZERO,
    })
}

// Add grad(U)+grad(U)^T before squaring; S has no horizontal-horizontal
// entries. The poloidal (2,2) entry retains -2*D*f', including its top trace.
fn add_viscous(
    out: &mut TensorPolynomial,
    a: &[Affine; 4],
    mode: usize,
    i: usize,
    j: usize,
    scales: &TensorScales,
) -> Check<()> {
    let mut time = 0;
    while time < 2 {
        if i < 2 && j < 2 {
            let first = scale(
                &base_amplitude(a, mode, i, time)?,
                i64::from(WAVES[mode][j]),
                PoloidalStage::Tensor,
            )?;
            let second = scale(
                &base_amplitude(a, mode, j, time)?,
                i64::from(WAVES[mode][i]),
                PoloidalStage::Tensor,
            )?;
            out.insert_viscous(
                time,
                1,
                &add(&first, &second, PoloidalStage::Tensor)?,
                1,
                scales,
            )?;
            if mode == 0 && i == 0 && j == 0 {
                out.insert_viscous(time, 1, &a[3][time], 4, scales)?;
                out.insert_viscous(time, 2, &a[3][time], -6, scales)?;
            }
        } else if i == 2 && j == 2 {
            if mode == 0 {
                out.insert_viscous(time, 1, &a[3][time], -4, scales)?;
                out.insert_viscous(time, 2, &a[3][time], 6, scales)?;
            }
        } else {
            let component = if i < 2 { i } else { j };
            out.insert_viscous(
                time,
                0,
                &base_amplitude(a, mode, component, time)?,
                1,
                scales,
            )?;
            if mode == 0 && component == 0 {
                // D*(f''+f): both vertical transport and the depth derivative.
                out.insert_viscous(time, 0, &a[3][time], 2, scales)?;
                out.insert_viscous(time, 1, &a[3][time], -6, scales)?;
                out.insert_viscous(time, 2, &a[3][time], 1, scales)?;
                out.insert_viscous(time, 3, &a[3][time], -1, scales)?;
            }
        }
        time += 1;
    }
    Ok(())
}

pub(super) fn tensor_component(
    a: &[Affine; 4],
    acceleration: &AccelerationProfiles,
    mode: usize,
    i: usize,
    j: usize,
    scales: &TensorScales,
) -> Check<TensorPolynomial> {
    if mode >= 7 || i >= 3 || j >= 3 {
        return Err(PoloidalRefusal::PolynomialBandwidth);
    }
    let mut out = TensorPolynomial::zero();
    add_viscous(&mut out, a, mode, i, j, scales)?;
    if i == 2 && j == 2 {
        out.add_primitive(&acceleration.coefficients[2])?;
        out.add_double_primitive(&acceleration.coefficients[0], WAVES[mode][0])?;
        out.add_double_primitive(&acceleration.coefficients[1], WAVES[mode][1])?;
    } else if i == 2 || j == 2 {
        let component = if i < 2 { i } else { j };
        out.add_primitive(&acceleration.coefficients[component])?;
    }
    Ok(out)
}

pub(super) fn mean_component(a: &[Affine; 4], scales: &TensorScales) -> Check<TensorPolynomial> {
    let dd = scaled_product(&a[3], &a[3], scales)?;
    let mut out = TensorPolynomial::zero();
    let mut result = Ok(());
    let mut time = 0;
    while time < 3 {
        result = match result {
            Ok(()) => add_mean_time(&mut out, &dd, time),
            Err(error) => Err(error),
        };
        time += 1;
    }
    result?;
    Ok(out)
}

fn add_mean_time(out: &mut TensorPolynomial, dd: &Quadratic, time: usize) -> Check<()> {
    // S33(mean)=-D^2*f^2/2, retaining depth powers four, five and six.
    out.insert(time, 4, &scale(&dd[time], -60, PoloidalStage::Tensor)?)?;
    out.insert(time, 5, &scale(&dd[time], 120, PoloidalStage::Tensor)?)?;
    out.insert(time, 6, &scale(&dd[time], -60, PoloidalStage::Tensor)?)
}

// Separate the entry loop for extraction, carrying the original running sum
// and preserving the first refusal without any further arithmetic calls.
fn add_mode_moment(
    moment: &Signed,
    a: &[Affine; 4],
    rate: &[Signed; 4],
    mode: usize,
    scales: &TensorScales,
) -> Check<Signed> {
    let acceleration = AccelerationProfiles::new(a, rate, mode, scales)?;
    let mut sum = Ok(moment.clone());
    let mut component = 0;
    while component < 9 {
        sum = match sum {
            Ok(value) => add_component_moment(&value, a, &acceleration, mode, component, scales),
            Err(error) => Err(error),
        };
        component += 1;
    }
    sum
}

fn add_component_moment(
    moment: &Signed,
    a: &[Affine; 4],
    acceleration: &AccelerationProfiles,
    mode: usize,
    component: usize,
    scales: &TensorScales,
) -> Check<Signed> {
    let polynomial = tensor_component(a, acceleration, mode, component / 3, component % 3, scales)?;
    add(moment, &polynomial.square_moment()?, PoloidalStage::Moment)
}

pub(super) fn complete_moment(
    a: &[Affine; 4],
    rate: &[Signed; 4],
    scales: &TensorScales,
) -> Check<Signed> {
    let mut sum = Signed::ZERO;
    let mut mode = 0;
    while mode < 7 {
        sum = add_mode_moment(&sum, a, rate, mode, scales)?;
        mode += 1;
    }
    // Nonzero sine/cosine modes have horizontal weight 1/2; the mean has
    // weight 1. In this doubled normalization only the mean gets weight 2.
    // The caller divides by 4*L*K^2: horizontal 1/2 and tensorSquared 1/2.
    add(
        &sum,
        &scale(
            &mean_component(a, scales)?.square_moment()?,
            2,
            PoloidalStage::Moment,
        )?,
        PoloidalStage::Moment,
    )
}
