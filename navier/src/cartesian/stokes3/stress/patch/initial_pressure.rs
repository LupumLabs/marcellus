//! Exact initial nonlinear pressure for three original rational sine modes.
//!
//! This is the mean-zero correction `pi = -Delta^-1 div((U·grad)U)`.
//! It is independent of viscosity and of a baseline pressure added consistently
//! to the common forcing. It does not advance a velocity or interpret a native
//! frame. Surface endpoints are finite Q48 enclosures, not a source theorem.

use super::{PatchOrientation3, PeriodicPatch3, RationalTurn3, geometry::Ratio, weights};

mod rational;
pub use rational::ExactRational3;

/// The calculation has fixed storage for at most six pair cosine rows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InitialPressure3Error {
    Geometry,
    Divergence,
    Capacity,
}

/// An original sine mode `velocity * sin(2*pi*(frequency·xi + phase))`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InitialSineMode3 {
    frequency: [i32; 3],
    velocity: [ExactRational3; 3],
    phase: RationalTurn3,
}

impl InitialSineMode3 {
    pub fn new(frequency: [i32; 3], velocity: [ExactRational3; 3], phase: RationalTurn3) -> Self {
        Self {
            frequency,
            velocity,
            phase,
        }
    }
    pub fn frequency(self) -> [i32; 3] {
        self.frequency
    }
    pub fn velocity(self) -> [ExactRational3; 3] {
        self.velocity
    }
    pub fn phase(self) -> RationalTurn3 {
        self.phase
    }
}

/// A derived cosine row, with canonical positive first nonzero frequency.
#[derive(Debug, Clone, Copy)]
pub struct InitialPressureCosine3 {
    frequency: [i32; 3],
    coefficient: ExactRational3,
    phase: Ratio,
    pair: [u8; 2],
    combination: i32,
}

impl InitialPressureCosine3 {
    pub fn frequency(self) -> [i32; 3] {
        self.frequency
    }
    pub fn coefficient(self) -> ExactRational3 {
        self.coefficient
    }
    pub fn phase_numerator(self) -> u128 {
        self.phase.n
    }
    pub fn phase_denominator(self) -> u128 {
        self.phase.d
    }
    pub fn input_pair(self) -> [u8; 2] {
        self.pair
    }
    /// `1` is the original sum and `-1` the original difference.
    pub fn combination(self) -> i32 {
        self.combination
    }
}

/// Original exact operands and their complete mean-zero pressure polynomial.
/// Coincident cosine rows remain separate signed contributions.
#[derive(Debug, Clone, Copy)]
pub struct InitialPressure3 {
    lengths: [ExactRational3; 3],
    modes: [InitialSineMode3; 3],
    rows: [InitialPressureCosine3; 6],
    count: usize,
}

fn dot(
    a: [ExactRational3; 3],
    b: [ExactRational3; 3],
) -> Result<ExactRational3, InitialPressure3Error> {
    a[0].multiply(b[0])?
        .add(a[1].multiply(b[1])?)?
        .add(a[2].multiply(b[2])?)
}

fn physical(
    frequency: [i32; 3],
    lengths: [ExactRational3; 3],
) -> Result<[ExactRational3; 3], InitialPressure3Error> {
    Ok([
        ExactRational3::integer(frequency[0]).divide(lengths[0])?,
        ExactRational3::integer(frequency[1]).divide(lengths[1])?,
        ExactRational3::integer(frequency[2]).divide(lengths[2])?,
    ])
}

fn turn(value: RationalTurn3) -> Result<ExactRational3, InitialPressure3Error> {
    ExactRational3::new(
        i128::from(value.numerator()),
        i128::from(value.denominator()),
    )
}

fn residue(value: ExactRational3) -> Result<Ratio, InitialPressure3Error> {
    Ratio::new(value.n.rem_euclid(value.d) as u128, value.d as u128)
        .map_err(|_| InitialPressure3Error::Capacity)
}

fn combine_frequency(a: i32, b: i32, combination: i32) -> Result<i32, InitialPressure3Error> {
    b.checked_mul(combination)
        .and_then(|right| a.checked_add(right))
        .ok_or(InitialPressure3Error::Capacity)
}

fn append_cosine(
    output: &mut InitialPressure3,
    i: usize,
    j: usize,
    combination: i32,
    product: ExactRational3,
) -> Result<(), InitialPressure3Error> {
    let first = output.modes[i];
    let second = output.modes[j];
    let mut frequency = [
        combine_frequency(first.frequency[0], second.frequency[0], combination)?,
        combine_frequency(first.frequency[1], second.frequency[1], combination)?,
        combine_frequency(first.frequency[2], second.frequency[2], combination)?,
    ];
    if frequency == [0; 3] {
        // Solenoidal parallel inputs must have zero product.
        return Err(InitialPressure3Error::Divergence);
    }
    let mut phase = turn(first.phase)?
        .add(turn(second.phase)?.multiply(ExactRational3::integer(combination))?)?;
    let negative = frequency[0] < 0
        || (frequency[0] == 0 && frequency[1] < 0)
        || (frequency[0] == 0 && frequency[1] == 0 && frequency[2] < 0);
    if negative {
        frequency = [
            frequency[0]
                .checked_neg()
                .ok_or(InitialPressure3Error::Capacity)?,
            frequency[1]
                .checked_neg()
                .ok_or(InitialPressure3Error::Capacity)?,
            frequency[2]
                .checked_neg()
                .ok_or(InitialPressure3Error::Capacity)?,
        ];
        phase = phase.negate();
    }
    let q = physical(frequency, output.lengths)?;
    let coefficient = product.divide(dot(q, q)?)?;
    if output.count >= output.rows.len() {
        return Err(InitialPressure3Error::Capacity);
    }
    output.rows[output.count] = InitialPressureCosine3 {
        frequency,
        coefficient,
        phase: residue(phase)?,
        pair: [i as u8, j as u8],
        combination,
    };
    output.count += 1;
    Ok(())
}

fn append_pair(
    output: &mut InitialPressure3,
    wave: [[ExactRational3; 3]; 3],
    i: usize,
    j: usize,
) -> Result<(), InitialPressure3Error> {
    let product = dot(output.modes[i].velocity, wave[j])?
        .multiply(dot(output.modes[j].velocity, wave[i])?)?;
    if product.n == 0 {
        return Ok(());
    }
    append_cosine(output, i, j, 1, product)?;
    append_cosine(output, i, j, -1, product)
}

fn admit_length(length: ExactRational3) -> Result<(), InitialPressure3Error> {
    if length.n <= 0 {
        Err(InitialPressure3Error::Geometry)
    } else {
        Ok(())
    }
}

fn admit_mode(
    mode: InitialSineMode3,
    lengths: [ExactRational3; 3],
) -> Result<[ExactRational3; 3], InitialPressure3Error> {
    if mode.frequency == [0; 3] {
        return Err(InitialPressure3Error::Geometry);
    }
    let wave = physical(mode.frequency, lengths)?;
    if dot(wave, mode.velocity)?.n != 0 {
        return Err(InitialPressure3Error::Divergence);
    }
    Ok(wave)
}

/// Build the pressure from actual physical quadratic operands.
///
/// For each original pair, `D=(v_i·(k_j/L))*(v_j·(k_i/L))` and each
/// nonzero output `ell=k_i±k_j` gives `D/|ell/L|²`. The factors `4*pi²`
/// cancel in Poisson's equation. Diagonal interactions vanish after the exact
/// divergence checks. Zero pair products and the pressure zero mode are omitted.
/// No allocation or input-sized traversal occurs; the triad has at most six rows.
pub fn initial_pressure3(
    lengths: [ExactRational3; 3],
    modes: [InitialSineMode3; 3],
) -> Result<InitialPressure3, InitialPressure3Error> {
    admit_length(lengths[0])?;
    admit_length(lengths[1])?;
    admit_length(lengths[2])?;
    let wave = [
        admit_mode(modes[0], lengths)?,
        admit_mode(modes[1], lengths)?,
        admit_mode(modes[2], lengths)?,
    ];
    let mut output = InitialPressure3 {
        lengths,
        modes,
        rows: [InitialPressureCosine3 {
            frequency: [0; 3],
            coefficient: ExactRational3::ZERO,
            phase: Ratio { n: 0, d: 1 },
            pair: [0; 2],
            combination: 1,
        }; 6],
        count: 0,
    };
    // Fixed triad order; helper boundaries avoid unsupported outer-loop
    // continuations in the pinned backend while retaining refusal order.
    append_pair(&mut output, wave, 0, 1)?;
    append_pair(&mut output, wave, 0, 2)?;
    append_pair(&mut output, wave, 1, 2)?;
    Ok(output)
}

/// Closed endpoints divided by `2^48`, in the documented physical units.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InitialPressureInterval3 {
    lower: i128,
    upper: i128,
}

impl InitialPressureInterval3 {
    const ZERO: Self = Self { lower: 0, upper: 0 };
    pub fn lower_q48(self) -> i128 {
        self.lower
    }
    pub fn upper_q48(self) -> i128 {
        self.upper
    }
    fn exact(value: ExactRational3) -> Result<Self, InitialPressure3Error> {
        let numerator = value
            .n
            .checked_mul(weights::SCALE)
            .filter(|n| *n != i128::MIN)
            .ok_or(InitialPressure3Error::Capacity)?;
        Ok(Self {
            lower: numerator.div_euclid(value.d),
            upper: weights::ceil(numerator, value.d),
        })
    }
    fn add(self, other: Self) -> Result<Self, InitialPressure3Error> {
        Ok(Self {
            lower: self
                .lower
                .checked_add(other.lower)
                .ok_or(InitialPressure3Error::Capacity)?,
            upper: self
                .upper
                .checked_add(other.upper)
                .ok_or(InitialPressure3Error::Capacity)?,
        })
    }
    fn negate(self) -> Result<Self, InitialPressure3Error> {
        Ok(Self {
            lower: self
                .upper
                .checked_neg()
                .ok_or(InitialPressure3Error::Capacity)?,
            upper: self
                .lower
                .checked_neg()
                .ok_or(InitialPressure3Error::Capacity)?,
        })
    }
    fn multiply(self, other: Self) -> Result<Self, InitialPressure3Error> {
        let products = [
            self.lower.checked_mul(other.lower),
            self.lower.checked_mul(other.upper),
            self.upper.checked_mul(other.lower),
            self.upper.checked_mul(other.upper),
        ];
        let first = products[0]
            .filter(|n| *n != i128::MIN)
            .ok_or(InitialPressure3Error::Capacity)?;
        let second = products[1]
            .filter(|n| *n != i128::MIN)
            .ok_or(InitialPressure3Error::Capacity)?;
        let third = products[2]
            .filter(|n| *n != i128::MIN)
            .ok_or(InitialPressure3Error::Capacity)?;
        let fourth = products[3]
            .filter(|n| *n != i128::MIN)
            .ok_or(InitialPressure3Error::Capacity)?;
        let lo = first.min(second).min(third).min(fourth);
        let hi = first.max(second).max(third).max(fourth);
        Ok(Self {
            lower: lo.div_euclid(weights::SCALE),
            upper: weights::ceil(hi, weights::SCALE),
        })
    }
    fn absolute(self) -> Result<Self, InitialPressure3Error> {
        if self.lower >= 0 {
            Ok(self)
        } else if self.upper <= 0 {
            self.negate()
        } else {
            Ok(Self {
                lower: 0,
                upper: self
                    .lower
                    .checked_neg()
                    .ok_or(InitialPressure3Error::Capacity)?
                    .max(self.upper),
            })
        }
    }
}

fn cosine(phase: Ratio) -> Result<InitialPressureInterval3, InitialPressure3Error> {
    let value = weights::trig(phase).map_err(|_| InitialPressure3Error::Capacity)?[0];
    Ok(InitialPressureInterval3 {
        lower: i128::from(value.lower_q48()),
        upper: i128::from(value.upper_q48()),
    })
}

fn tangent(
    mode: i32,
    span: super::TurnSpan3,
) -> Result<InitialPressureInterval3, InitialPressure3Error> {
    if mode == 0 {
        return InitialPressureInterval3::exact(ExactRational3::new(
            i128::from(span.numerator()),
            i128::from(span.denominator()),
        )?);
    }
    let magnitude = i128::from(mode).abs();
    let numerator = magnitude * i128::from(span.numerator());
    let denominator = i128::from(span.denominator());
    if numerator % denominator == 0 {
        return Ok(InitialPressureInterval3::ZERO);
    }
    let phase = Ratio::new(numerator as u128, (2 * denominator) as u128)
        .map_err(|_| InitialPressure3Error::Capacity)?;
    let value = weights::trig(phase).map_err(|_| InitialPressure3Error::Capacity)?[1];
    // Integral over a centered tangent interval: sin(pi*k*h)/(pi*k).
    Ok(InitialPressureInterval3 {
        lower: weights::quotient(
            i128::from(value.lower_q48()) * weights::SCALE,
            weights::PI_LO * magnitude,
            (weights::PI_LO + 1) * magnitude,
            false,
        ),
        upper: weights::quotient(
            i128::from(value.upper_q48()) * weights::SCALE,
            weights::PI_LO * magnitude,
            (weights::PI_LO + 1) * magnitude,
            true,
        ),
    })
}

fn surface_phase(
    row: InitialPressureCosine3,
    coordinates: [ExactRational3; 3],
) -> Result<Ratio, InitialPressure3Error> {
    let phase = ExactRational3::new(
        i128::try_from(row.phase.n).map_err(|_| InitialPressure3Error::Capacity)?,
        i128::try_from(row.phase.d).map_err(|_| InitialPressure3Error::Capacity)?,
    )?;
    residue(
        phase
            .add(coordinates[0].multiply(ExactRational3::integer(row.frequency[0]))?)?
            .add(coordinates[1].multiply(ExactRational3::integer(row.frequency[1]))?)?
            .add(coordinates[2].multiply(ExactRational3::integer(row.frequency[2]))?)?,
    )
}

impl InitialPressure3 {
    pub fn lengths(&self) -> [ExactRational3; 3] {
        self.lengths
    }
    pub fn modes(&self) -> &[InitialSineMode3; 3] {
        &self.modes
    }
    pub fn row_count(&self) -> usize {
        self.count
    }
    pub fn rows(&self) -> &[InitialPressureCosine3] {
        &self.rows[..self.count]
    }

    fn row_integral(
        &self,
        index: usize,
        coordinates: [ExactRational3; 3],
        patch: PeriodicPatch3,
        area_factor: InitialPressureInterval3,
    ) -> Result<InitialPressureInterval3, InitialPressure3Error> {
        if index >= self.count {
            return Ok(InitialPressureInterval3::ZERO);
        }
        let row = self.rows[index];
        let tangents = patch.tangents();
        let spans = patch.spans();
        let first = tangent(row.frequency[tangents[0]], spans[0])?;
        let second = tangent(row.frequency[tangents[1]], spans[1])?;
        if first == InitialPressureInterval3::ZERO || second == InitialPressureInterval3::ZERO {
            return Ok(InitialPressureInterval3::ZERO);
        }
        let phase = surface_phase(row, coordinates)?;
        InitialPressureInterval3::exact(row.coefficient)?
            .multiply(cosine(phase)?)?
            .multiply(first)?
            .multiply(second)?
            .multiply(area_factor)
    }

    /// Integrate the signed pressure before applying the normal orientation.
    /// Starts are periodic; the centered character formula keeps both wrapped
    /// pieces. Tangent factors include spans, and lengths supply physical area.
    pub fn traction(
        &self,
        patch: PeriodicPatch3,
    ) -> Result<InitialPressureTraction3<'_>, InitialPressure3Error> {
        if self.count > self.rows.len() {
            return Err(InitialPressure3Error::Capacity);
        }
        let tangents = patch.tangents();
        let starts = patch.starts();
        let spans = patch.spans();
        let mut coordinates = [ExactRational3::ZERO; 3];
        coordinates[patch.axis().index()] = turn(patch.plane())?;
        coordinates[tangents[0]] = turn(starts[0])?.add(ExactRational3::new(
            i128::from(spans[0].numerator()),
            2 * i128::from(spans[0].denominator()),
        )?)?;
        coordinates[tangents[1]] = turn(starts[1])?.add(ExactRational3::new(
            i128::from(spans[1].numerator()),
            2 * i128::from(spans[1].denominator()),
        )?)?;
        let area_factor = InitialPressureInterval3::exact(
            self.lengths[tangents[0]].multiply(self.lengths[tangents[1]])?,
        )?;
        let integral = InitialPressureInterval3::ZERO
            .add(self.row_integral(0, coordinates, patch, area_factor)?)?
            .add(self.row_integral(1, coordinates, patch, area_factor)?)?
            .add(self.row_integral(2, coordinates, patch, area_factor)?)?
            .add(self.row_integral(3, coordinates, patch, area_factor)?)?
            .add(self.row_integral(4, coordinates, patch, area_factor)?)?
            .add(self.row_integral(5, coordinates, patch, area_factor)?)?;
        let normal = if patch.orientation() == PatchOrientation3::Positive {
            integral.negate()?
        } else {
            integral
        };
        let mut vector = [InitialPressureInterval3::ZERO; 3];
        vector[patch.axis().index()] = normal;
        Ok(InitialPressureTraction3 {
            source: self,
            patch,
            pressure_integral: integral,
            vector,
            norm: integral.absolute()?,
        })
    }
}

/// Initial pressure-only traction correction in unnormalized m^4/s^2.
#[derive(Debug, Clone, Copy)]
pub struct InitialPressureTraction3<'p> {
    source: &'p InitialPressure3,
    patch: PeriodicPatch3,
    pressure_integral: InitialPressureInterval3,
    vector: [InitialPressureInterval3; 3],
    norm: InitialPressureInterval3,
}

impl InitialPressureTraction3<'_> {
    pub fn source(&self) -> &InitialPressure3 {
        self.source
    }
    pub fn patch(&self) -> PeriodicPatch3 {
        self.patch
    }
    pub fn pressure_integral(&self) -> InitialPressureInterval3 {
        self.pressure_integral
    }
    pub fn vector(&self) -> [InitialPressureInterval3; 3] {
        self.vector
    }
    pub fn norm(&self) -> InitialPressureInterval3 {
        self.norm
    }
}

#[cfg(test)]
mod tests;
