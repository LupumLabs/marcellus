//! Integration of the stored height modes over a rectangle and time exposure.
use super::{
    Calc, FOOTPRINT_TURN_Q64 as PERIOD, FootprintRefusal, scaled::ScaledInterval as Scaled,
};
use crate::free_surface::{
    phase::{self, TurnCoordinate},
    response::{MODES, Method, Phase, WAVES},
};

mod interval;
mod rotation;
pub use interval::FootprintInterval;
pub(super) use interval::FootprintInterval as Interval;
use rotation::Rotation;

type ModalPhases = [[Scaled; 2]; MODES];
// The two axial pairs include the mixed mode averaged across the other
// axis. The third pair retains the mixed mode before either average.
type SpatialCoefficients = [[Scaled; 2]; 3];
const CENTERED_TERMS: usize = 8;
const _: () = assert!(matches!(WAVES, [[1, 0], [0, 2], [1, 2]]));
const Q48: f64 = 281_474_976_710_656.0;
const HALF: Interval = Interval::point(0.5);
// The neighboring words also enclose the exact constants used by the real model.
const PI: Interval = Interval::round(std::f64::consts::PI);
const SQRT_TWO: Interval = Interval::round(std::f64::consts::SQRT_2);
const THIRD: Interval = Interval::round(1.0 / 3.0);
const TIME_SQUARE_MEANS: [Interval; 3] = [Interval::ONE, THIRD, Interval::round(4.0 / 45.0)];

#[derive(Clone, Copy, Debug)]
pub(super) struct Moments {
    pub(super) height: Interval,
    pub(super) slope: [Interval; 2],
    pub(super) covariance: [Interval; 3],
}

fn symmetric_entries<T>(f: impl Fn(usize, usize) -> T) -> [T; 3] {
    [f(0, 0), f(0, 1), f(1, 1)]
}

/// The first covered cell's stored source, shared by the centered time means.
pub(super) struct ExposureReference {
    height: ModalPhases,
    k0: Scaled,
}

impl ExposureReference {
    pub(super) fn new(height: [Phase; MODES], k0: f64) -> Calc<Self> {
        if !k0.is_finite() || k0 <= 0.0 || height.iter().flatten().any(|x| !x.is_finite()) {
            return Err(FootprintRefusal::ArithmeticCapacity);
        }
        Ok(Self {
            height: height.map(|mode| mode.map(Scaled::point)),
            k0: Scaled::point(k0),
        })
    }
}

#[derive(Clone, Copy)]
struct ModalMean {
    absolute: Scaled,
    offset: Scaled,
}

impl ModalMean {
    const ZERO: Self = Self {
        absolute: Scaled::ZERO,
        offset: Scaled::ZERO,
    };

    fn new(source: Scaled, change: Scaled, reference: Scaled) -> Self {
        Self {
            absolute: source.add(change),
            offset: source.sub(reference).add(change),
        }
    }

    fn add(self, rhs: Self) -> Self {
        Self {
            absolute: self.absolute.add(rhs.absolute),
            offset: self.offset.add(rhs.offset),
        }
    }

    fn weighted(self, duration: Scaled) -> Self {
        Self {
            absolute: self.absolute.mul(duration),
            offset: self.offset.mul(duration),
        }
    }

    fn normalized(self, duration: Scaled) -> Calc<Self> {
        Ok(Self {
            absolute: self.absolute.div_positive(duration)?,
            offset: self.offset.div_positive(duration)?,
        })
    }

    // Center before weighting so identical stationary cells have an exact
    // zero difference, independent of the durations. The uncentered path
    // also bounds the difference if the reference is large and far away.
    fn difference(self, rhs: Self) -> Calc<Scaled> {
        self.absolute
            .sub(rhs.absolute)
            .intersect(self.offset.sub(rhs.offset))
    }

    fn value(self, reference: Scaled) -> Calc<Scaled> {
        self.absolute.intersect(reference.add(self.offset))
    }
}

pub(super) struct ScaledMoments {
    mean: [[ModalMean; 2]; MODES],
    covariance: [Scaled; 3],
}

impl ScaledMoments {
    pub(super) fn encode(self, space: &Space, reference: &ExposureReference) -> Calc<Moments> {
        self.encode_over(space, reference, Scaled::point(1.0))
    }

    fn encode_over(
        self,
        space: &Space,
        reference: &ExposureReference,
        duration: Scaled,
    ) -> Calc<Moments> {
        let mut heights = [[Scaled::ZERO; 2]; MODES];
        for (mode, row) in heights.iter_mut().enumerate() {
            for (phase, height) in row.iter_mut().enumerate() {
                *height = self.mean[mode][phase]
                    .normalized(duration)?
                    .value(reference.height[mode][phase])?;
            }
        }
        let field = space.grouped(heights);
        let [x, y] = space.slope_means(field);
        let k0_square = reference.k0.square();
        let covariance = |entry: Scaled| entry.div_positive(duration)?.mul(k0_square).encode();
        let [xx, xy, yy] = self.covariance;
        Ok(Moments {
            height: space.height_mean(heights, field)?.encode()?,
            slope: [x.mul(reference.k0).encode()?, y.mul(reference.k0).encode()?],
            covariance: [covariance(xx)?, covariance(xy)?, covariance(yy)?],
        })
    }

    fn weighted(&self, duration: Scaled) -> Self {
        Self {
            mean: self
                .mean
                .map(|row| row.map(|entry| entry.weighted(duration))),
            covariance: self.covariance.map(|entry| entry.mul(duration)),
        }
    }
}

/// Running integrals of the modal means and of slope products centered about
/// the current mean. Physical wavenumber scaling is shared by the entire
/// authenticated history and is applied at publication.
pub(super) struct ExposureMoments {
    duration: Scaled,
    integrals: ScaledMoments,
}

impl ExposureMoments {
    pub(super) fn new(cell: ScaledMoments, duration: Scaled) -> Self {
        Self {
            duration,
            integrals: cell.weighted(duration),
        }
    }

    pub(super) fn add_cell(
        &mut self,
        cell: ScaledMoments,
        duration: Scaled,
        space: &Space,
    ) -> Calc<()> {
        let total = self.duration.add(duration);
        let mut modal_difference = [[Scaled::ZERO; 2]; MODES];
        for (mode, row) in modal_difference.iter_mut().enumerate() {
            for (phase, value) in row.iter_mut().enumerate() {
                *value = self.integrals.mean[mode][phase]
                    .normalized(self.duration)?
                    .difference(cell.mean[mode][phase])?;
            }
        }
        let difference = space.slope_means(space.grouped(modal_difference));
        // For group durations a and b, the integral of the variation between
        // group means is a*b/(a+b) times the outer product of their difference.
        let between = self.duration.mul(duration).div_positive(total)?;
        let incoming = cell.weighted(duration);
        for (sum, next) in self.integrals.mean.iter_mut().zip(incoming.mean) {
            for (sum, next) in sum.iter_mut().zip(next) {
                *sum = sum.add(next);
            }
        }
        self.integrals.covariance = symmetric_entries(|i, j| {
            let entry = i + j;
            let spread = if i == j {
                difference[i].square()
            } else {
                difference[i].mul(difference[j])
            };
            self.integrals.covariance[entry]
                .add(incoming.covariance[entry])
                .add(between.mul(spread))
        });
        self.duration = total;
        Ok(())
    }

    pub(super) fn encode(self, space: &Space, reference: &ExposureReference) -> Calc<Moments> {
        self.integrals.encode_over(space, reference, self.duration)
    }
}

// Midpoints of odd widths have an additional fractional bit. Discarding it
// moves the phase by at most 2*pi/2^65, which changes either normalized
// component by less than one Q48 unit. Reduce modulo one turn in the cast.
fn phase_q65(turns: u128) -> Calc<[Interval; 2]> {
    let phase = phase::evaluate(
        [1, 0],
        [
            TurnCoordinate::from_word((turns / 2) as u64),
            TurnCoordinate::from_word(0),
        ],
    );
    let extra = (turns & 1) as i64;
    let component = |enclosure: phase::Q48Interval, shift: u128| {
        let value = Interval::from_bounds(
            (enclosure.lower_q48() - extra) as f64 / Q48,
            (enclosure.upper_q48() + extra) as f64 / Q48,
        )?;
        // The distance to a zero also bounds the magnitude. This retains
        // information arbitrarily near an axis of the phase circle.
        let half_turn = (turns + shift) % PERIOD;
        let distance = Interval::from_q64(half_turn.min(PERIOD - half_turn));
        let bound = SQRT_TWO.mul(PI)?.mul(distance)?.upper();
        value.intersect(Interval::from_bounds(-bound, bound)?)
    };
    Ok([
        component(phase.cosine(), PERIOD / 2)?,
        component(phase.sine(), 0)?,
    ])
}

#[derive(Clone, Copy)]
struct Sinc {
    value: Interval,
    loss: Interval,
}

impl Sinc {
    const ONE: Self = Self {
        value: Interval::ONE,
        loss: Interval::ZERO,
    };
    const ZERO: Self = Self {
        value: Interval::ZERO,
        loss: Interval::ONE,
    };

    /// sinc(pi * turns/2^64) and its loss from unity. Argument frequencies
    /// fit in [0,4] turns for the sum and difference waves of the catalogue.
    fn new(turns: u128) -> Calc<Self> {
        if turns == 0 {
            return Ok(Self::ONE);
        }
        if turns.is_multiple_of(PERIOD) {
            return Ok(Self::ZERO);
        }
        let angle = PI.mul(Interval::from_q64(turns))?;
        if turns <= PERIOD / 8 {
            // At z <= pi/8, 1-sinc(z) has decreasing alternating terms
            // z^(2n)/(2n+1)!, starting at n=1. Terms 6 and 7 bracket its sum.
            let square = angle.square()?;
            let mut term = Interval::ONE;
            let mut sum = Interval::ZERO;
            for n in 1..=6 {
                term = term
                    .mul(square)?
                    .div(Interval::point(f64::from(2 * n * (2 * n + 1))))?;
                sum = if n % 2 == 0 {
                    sum.sub(term)?
                } else {
                    sum.add(term)?
                };
            }
            let upper = sum.add(term.mul(square)?.div(Interval::point(210.0))?)?;
            let loss = Interval::from_bounds(sum.lower(), upper.upper())?.nonnegative()?;
            Ok(Self {
                value: Interval::ONE.sub(loss)?,
                loss,
            })
        } else {
            let sine = phase_q65(turns)?[1].div(SQRT_TWO)?;
            let value = sine.div(angle)?;
            Ok(Self {
                value,
                loss: Interval::ONE.sub(value)?,
            })
        }
    }
}

/// Univariate factors for one positive harmonic on a centered axis.
struct Axis {
    cosine_mean: Scaled,
    small_cosine_loss: Option<Scaled>,
    cosine_variance: Scaled,
    sine_square: Scaled,
}

impl Axis {
    fn new(turns: u128) -> Calc<Self> {
        let sinc = Sinc::new(turns)?;
        let mean = sinc.value;
        let small = turns <= PERIOD / 8;
        let sine_square = Sinc::new(2 * turns)?.loss.mul(HALF)?.nonnegative()?;
        let cosine_variance = if small {
            Self::small_cosine_variance(turns)?
        } else {
            Interval::ONE
                .sub(sine_square)?
                .sub(mean.square()?)?
                .nonnegative()?
        };
        Ok(Self {
            cosine_mean: mean.into(),
            small_cosine_loss: small.then(|| sinc.loss.into()),
            cosine_variance: cosine_variance.into(),
            sine_square: sine_square.into(),
        })
    }

    fn small_cosine_variance(turns: u128) -> Calc<Interval> {
        // For half-angle A, Var(cos) = (1+sinc(2A))/2 - sinc(A)^2.
        // Expanding the two trigonometric functions gives coefficients
        // (-1)^n (n-1)/(2n+2)! in powers (2A)^(2n), starting at n=2.
        // At 2A <= pi/4 the terms decrease in magnitude.
        let square = PI.mul(Interval::from_q64(2 * turns))?.square()?;
        let mut term = square.square()?.div(Interval::point(720.0))?;
        let mut sum = term;
        for n in 2..7 {
            term = term
                .mul(square)?
                .mul(Interval::point(f64::from(n)))?
                .div(Interval::point(f64::from(
                    (n - 1) * (2 * n + 3) * (2 * n + 4),
                )))?;
            sum = if n % 2 == 0 {
                sum.sub(term)?
            } else {
                sum.add(term)?
            };
        }
        // Terms through n=7 give the lower sum and n=8 gives the upper sum.
        let upper = sum.add(
            term.mul(square)?
                .mul(Interval::point(7.0))?
                .div(Interval::point(6.0 * 17.0 * 18.0))?,
        )?;
        Interval::from_bounds(sum.lower(), upper.upper())?.nonnegative()
    }
}

pub(super) struct Space {
    rotations: [Rotation; MODES],
    axial_rotations: [Rotation; 2],
    cosine_means: [Scaled; 2],
    small_cosine_losses: [Option<Scaled>; 2],
    centered_squares: [Scaled; CENTERED_TERMS],
}

impl Space {
    pub(super) fn new(origin: [u64; 2], span: [u128; 2]) -> Calc<Self> {
        if span.iter().any(|&width| width == 0 || width > PERIOD) {
            return Err(FootprintRefusal::Rectangle);
        }
        let centers = [
            u128::from(origin[0]) * 2 + span[0],
            2 * (u128::from(origin[1]) * 2 + span[1]),
        ];
        let x = Axis::new(span[0])?;
        let y = Axis::new(2 * span[1])?;
        let mx = x.cosine_mean;
        let my = y.cosine_mean;
        let cx = x.cosine_variance;
        let cy = y.cosine_variance;
        let sx = x.sine_square;
        let sy = y.sine_square;
        Ok(Self {
            rotations: [centers[0], centers[1], centers[0] + centers[1]].map(Rotation::new),
            axial_rotations: centers.map(Rotation::unit),
            cosine_means: [mx, my],
            small_cosine_losses: [x.small_cosine_loss, y.small_cosine_loss],
            centered_squares: [
                cx,
                sx,
                cy,
                sy,
                cx.mul(cy),
                sx.mul(sy),
                sx.mul(cy),
                cx.mul(sy),
            ],
        })
    }

    pub(super) fn cell(
        &self,
        reference: &ExposureReference,
        method: Method,
        heights: [[Phase; MODES]; 3],
        theta: [f64; 2],
    ) -> Calc<ScaledMoments> {
        if heights[..=method.stages()]
            .iter()
            .flatten()
            .flatten()
            .any(|x| !x.is_finite())
        {
            return Err(FootprintRefusal::ArithmeticCapacity);
        }
        let time = TimeChart::new(theta);
        let mut result = ScaledMoments {
            mean: [[ModalMean::ZERO; 2]; MODES],
            covariance: [Scaled::ZERO; 3],
        };
        let [source, first, last] = heights.map(|stage| stage.map(|pair| pair.map(Scaled::point)));
        let delta = |stage: ModalPhases| {
            std::array::from_fn(|mode| {
                std::array::from_fn(|phase| stage[mode][phase].sub(source[mode][phase]))
            })
        };
        let first = delta(first);
        let last = if method == Method::RadauIIA {
            delta(last)
        } else {
            [[Scaled::ZERO; 2]; MODES]
        };
        for (mode, row) in result.mean.iter_mut().enumerate() {
            for (phase, mean) in row.iter_mut().enumerate() {
                let [change, _, _] =
                    time.coefficients(method, first[mode][phase], last[mode][phase]);
                *mean = ModalMean::new(source[mode][phase], change, reference.height[mode][phase]);
            }
        }

        // The spatial map is shared across time. Group the original source
        // and stage differences before rounding the temporal coefficients.
        let [source, first, last] = [source, first, last].map(|field| self.grouped(field));
        let mut coefficients = [[[Scaled::ZERO; 2]; MODES]; 3];
        for (mode, pair) in source.into_iter().enumerate() {
            for (phase, source) in pair.into_iter().enumerate() {
                let mut terms = time.coefficients(method, first[mode][phase], last[mode][phase]);
                terms[0] = source.add(terms[0]);
                for (row, term) in coefficients.iter_mut().zip(terms) {
                    row[mode][phase] = term;
                }
            }
        }
        for (n, (field, time_square)) in coefficients.into_iter().zip(TIME_SQUARE_MEANS).enumerate()
        {
            let mean = self.slope_means(field);
            let centered = std::array::from_fn(|axis| self.centered(field, axis));
            result.covariance = symmetric_entries(|i, j| {
                let spatial = self.covariance(&centered, i, j);
                // Only the time-varying terms contribute the covariance of
                // the spatial means. The time basis is mutually orthogonal.
                let value = match n {
                    0 => spatial,
                    _ if i == j => spatial.add(mean[i].square()),
                    _ => spatial.add(mean[i].mul(mean[j])),
                };
                result.covariance[i + j].add(value.mul(time_square.into()))
            });
        }
        Ok(result)
    }

    fn grouped(&self, field: ModalPhases) -> SpatialCoefficients {
        let mixed = field[2];
        let [x, y] = std::array::from_fn(|axis| {
            let other = 1 - axis;
            let rotation = self.axial_rotations[other];
            let shifted = rotation.apply(mixed[0], mixed[1]);
            // The mixed wave shares this axis's rotation with its pure
            // wave. Average across the other axis before applying that
            // shared rotation. At small widths retain the loss from unity
            // separately so the two modal coefficients can cancel.
            let [cosine, sine] = if let Some(loss) = self.small_cosine_losses[other] {
                let sum = rotation.add(field[axis], mixed);
                std::array::from_fn(|phase| sum[phase].sub(shifted[phase].mul(loss)))
            } else {
                let mean = self.cosine_means[other];
                std::array::from_fn(|phase| field[axis][phase].add(shifted[phase].mul(mean)))
            };
            self.rotations[axis].apply(cosine, sine)
        });
        [x, y, self.rotations[2].apply(mixed[0], mixed[1])]
    }

    fn slope_means(&self, field: SpatialCoefficients) -> [Scaled; 2] {
        std::array::from_fn(|axis| {
            field[axis][1]
                .mul(self.cosine_means[axis])
                .mul(Scaled::point(f64::from(WAVES[2][axis])))
        })
    }

    fn height_mean(&self, raw: ModalPhases, grouped: SpatialCoefficients) -> Calc<Scaled> {
        let [mx, my] = self.cosine_means;
        let [x, _] = self.rotations[0].apply(raw[0][0], raw[0][1]);
        let [y, _] = self.rotations[1].apply(raw[1][0], raw[1][1]);
        let x_then_y = grouped[0][0].mul(mx).add(y.mul(my));
        let y_then_x = grouped[1][0].mul(my).add(x.mul(mx));
        x_then_y.intersect(y_then_x)
    }

    fn centered(&self, field: SpatialCoefficients, axis: usize) -> [Scaled; CENTERED_TERMS] {
        let [a, b] = [field[axis][1], field[axis][0].negate()];
        let [e, f] = [field[2][1], field[2][0].negate()];
        let [mx, my] = self.cosine_means;
        let [cx, sx, cy, sy] = if axis == 0 {
            [a, b, e.mul(mx), f.mul(mx)]
        } else {
            [e.mul(my), f.mul(my), a, b]
        };
        // Write each axial cosine as its mean plus its centered part C.
        // With S the axial sine, the basis in order is Cx, Sx, Cy, Sy,
        // CxCy, SxSy, SxCy, CxSy. The product measure and axial parity make
        // these eight functions mutually orthogonal and mean zero.
        let wave = Scaled::point(f64::from(WAVES[2][axis]));
        [cx, sx, cy, sy, e, e.negate(), f, f].map(|entry| entry.mul(wave))
    }

    fn covariance(&self, field: &[[Scaled; CENTERED_TERMS]; 2], i: usize, j: usize) -> Scaled {
        self.centered_squares
            .into_iter()
            .enumerate()
            .fold(Scaled::ZERO, |sum, (term, weight)| {
                let a = field[i][term];
                let product = if i == j {
                    a.square()
                } else {
                    a.mul(field[j][term])
                };
                sum.add(weight.mul(product))
            })
    }
}

struct TimeChart {
    center: Scaled,
    half_width: Scaled,
}

impl TimeChart {
    fn new(theta: [f64; 2]) -> Self {
        let [start, end] = theta.map(Scaled::point);
        let half = HALF.into();
        Self {
            center: start.add(end).mul(half),
            half_width: end.sub(start).mul(half),
        }
    }

    // Relative to our clipped local window, theta = center + half_width*z
    // with uniform z in [-1,1]. The three coefficients multiply 1, z, and
    // z^2-1/3 respectively, whose squared means are 1, 1/3, and 4/45.
    fn coefficients(&self, method: Method, first_delta: Scaled, last_delta: Scaled) -> [Scaled; 3] {
        let (linear, quadratic) = match method {
            Method::BackwardEuler => (first_delta, Scaled::ZERO),
            Method::RadauIIA => {
                // Interpolate the three stored values at 0, 1/3, and 1.
                let stage_delta = first_delta.mul(Scaled::point(9.0));
                let half = HALF.into();
                (
                    stage_delta.sub(last_delta).mul(half),
                    last_delta
                        .mul(Scaled::point(3.0))
                        .sub(stage_delta)
                        .mul(half),
                )
            }
        };
        let curvature = self.half_width.square().mul(quadratic);
        let center_curvature = self.center.mul(quadratic);
        let at_center = self.center.mul(linear.add(center_curvature));
        [
            at_center.add(curvature.mul(THIRD.into())),
            self.half_width
                .mul(linear.add(center_curvature.mul(Scaled::point(2.0)))),
            curvature,
        ]
    }
}
