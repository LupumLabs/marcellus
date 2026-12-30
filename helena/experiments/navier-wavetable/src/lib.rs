//! Offline scanning of Navier's finite, linear free-surface response.

use std::{fmt, sync::OnceLock};

use navier::free_surface::{
    phase::{TurnCoordinate, evaluate},
    response::{
        self, Budget, Coefficients, Limits, Loads, MAX_VERTICAL, MODES, Method, ModeCoefficients,
        Operator, Parameters, Phase, Prepared, Receipt, State, Traction, VerticalOrder, WAVES,
    },
};

mod guarded;

pub use guarded::{CueOutcome, GuardedRender, VelocityWindow, render_guarded_restrike};

pub const SAMPLE_RATE: u32 = 48_000;
/// The half-open window of the paired edit on the 48 kHz PCM clock.
pub const PAIRED_STROKE_WINDOW: std::ops::Range<usize> =
    RESTRIKE_CELL * CELL_SAMPLES..(RESTRIKE_CELL + STROKE_END) * CELL_SAMPLES;
const SECONDS: usize = 4;
const SAMPLE_COUNT: usize = SAMPLE_RATE as usize * SECONDS;
const CELL_RATE: usize = 250;
const CELL_SAMPLES: usize = SAMPLE_RATE as usize / CELL_RATE;
const CELL_COUNT: usize = CELL_RATE * SECONDS;
const CELL_DURATION: f64 = 1.0 / CELL_RATE as f64;
const CELL_WORK: u64 = 1_000_000;
const SCAN_HZ: u32 = 110;
const SCAN_PERIOD: usize = 4_800;
const TAPER_SAMPLES: usize = SAMPLE_RATE as usize / 20;
const RESTRIKE_CELL: usize = CELL_RATE * 4 / 5;
const STROKE_END: usize = 20;

// h, rho, dynamic viscosity, g, surface tension, k0, in SI units.
const PARAMETERS: [f64; 6] = [0.02, 1_000.0, 0.2, 9.81, 0.072, 20.0];
const NORMAL_PA: f64 = -2.0;
const SHEAR_PA: f64 = 0.25;
const PROFILE: Phase = [1.0, 0.25];
const HEIGHT_GAIN: f64 = 1_000.0;
const VELOCITY_GAIN: f64 = 40.0;
const HEIGHT_CEILING_M: f64 = 0.001;
const VELOCITY_CEILING_M_S: f64 = 0.02;
const ENERGY_CEILING_J_M2: f64 = 0.1;
const AUDIO_CEILING: f64 = 0.95;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gesture {
    PressRelease,
    StrokeRelease,
    Restrike,
}

impl Gesture {
    pub const ALL: [Self; 3] = [Self::PressRelease, Self::StrokeRelease, Self::Restrike];

    pub const fn slug(self) -> &'static str {
        match self {
            Self::PressRelease => "press-release",
            Self::StrokeRelease => "stroke-release",
            Self::Restrike => "restrike",
        }
    }
}

/// One canonical transverse pulse, its inverse, or zero traction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stroke {
    Neutral,
    Positive,
    Negative,
}

impl Stroke {
    fn amplitude(self, cell: usize, start: usize) -> f64 {
        match self {
            Self::Neutral => 0.0,
            Self::Positive => stroke_pulse(cell, start),
            Self::Negative => -stroke_pulse(cell, start),
        }
    }
}

#[derive(Debug)]
pub struct Render {
    pub height: Vec<f32>,
    pub velocity: Vec<f32>,
}

#[derive(Debug)]
pub enum RenderError {
    Response(response::Error),
    Ceiling {
        quantity: &'static str,
        value: f64,
        limit: f64,
    },
}

impl fmt::Display for RenderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Response(error) => write!(f, "Navier response: {error}"),
            Self::Ceiling {
                quantity,
                value,
                limit,
            } => {
                write!(
                    f,
                    "{quantity}={value} must be finite with magnitude at most {limit}"
                )
            }
        }
    }
}

impl std::error::Error for RenderError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Response(error) => Some(error),
            Self::Ceiling { .. } => None,
        }
    }
}

impl From<response::Error> for RenderError {
    fn from(error: response::Error) -> Self {
        Self::Response(error)
    }
}

fn operator() -> Result<Operator, response::Error> {
    Operator::new(Parameters::new(PARAMETERS)?, VerticalOrder::new(4, 4)?)
}

fn pulse(cell: usize, start: usize, hold_end: usize, end: usize) -> f64 {
    let Some(offset) = cell.checked_sub(start) else {
        return 0.0;
    };
    if offset < 5 {
        offset as f64 / 5.0
    } else if offset < hold_end {
        1.0
    } else if offset < end {
        (end - offset) as f64 / (end - hold_end) as f64
    } else {
        0.0
    }
}

fn stroke_pulse(cell: usize, start: usize) -> f64 {
    pulse(cell, start, 15, STROKE_END)
}

#[derive(Clone, Copy)]
enum Score {
    Press,
    Stroke,
    RestrikeAt(usize),
    PairedStroke { prior: Stroke, edit: Stroke },
}

impl From<Gesture> for Score {
    fn from(gesture: Gesture) -> Self {
        match gesture {
            Gesture::PressRelease => Self::Press,
            Gesture::StrokeRelease => Self::Stroke,
            Gesture::Restrike => Self::RestrikeAt(RESTRIKE_CELL),
        }
    }
}

fn loads(score: Score, cell: usize) -> Loads {
    let mut result = [Traction::ZERO; MODES];
    let amplitude = match score {
        Score::Press => pulse(cell, 0, 25, 30),
        Score::Stroke => stroke_pulse(cell, 0),
        Score::RestrikeAt(start) => stroke_pulse(cell, 0) + stroke_pulse(cell, start),
        Score::PairedStroke { prior, edit } => {
            let amplitude = prior.amplitude(cell, 0) + edit.amplitude(cell, RESTRIKE_CELL);
            if amplitude == 0.0 {
                return result;
            }
            amplitude
        }
    };
    for (phase, profile) in PROFILE.into_iter().enumerate() {
        match score {
            Score::Press => result[0].normal[phase] = NORMAL_PA * amplitude * profile,
            Score::Stroke | Score::RestrikeAt(_) | Score::PairedStroke { .. } => {
                // Integer k_perp preserves zero longitudinal shear exactly.
                let shear = SHEAR_PA * amplitude * profile;
                result[2].shear[0][phase] = -f64::from(WAVES[2][1]) * shear;
                result[2].shear[1][phase] = f64::from(WAVES[2][0]) * shear;
            }
        }
    }
    result
}

fn prepare_cell<'s, 'o>(
    state: &'s mut State<'o>,
    score: Score,
    cell_index: usize,
    budget: &mut Budget,
) -> Result<Prepared<'s, 'o>, response::Error> {
    let cell = state.operator().traction_cell(
        state.time(),
        CELL_DURATION,
        loads(score, cell_index),
        loads(score, cell_index + 1),
    )?;
    state.prepare(&cell, Method::RadauIIA, Limits::default(), budget)
}

type Quadratures = [Phase; MODES];

fn diagonal_point(sample: usize) -> [TurnCoordinate; 2] {
    let numerator = sample as u128 * u128::from(SCAN_HZ);
    let remainder = numerator % u128::from(SAMPLE_RATE);
    let word = ((remainder << 64) / u128::from(SAMPLE_RATE)) as u64;
    [TurnCoordinate::from_word(word); 2]
}

fn quadratures(point: [TurnCoordinate; 2]) -> Quadratures {
    WAVES.map(|wave| {
        let value = evaluate(wave, point);
        [value.cosine(), value.sine()]
            .map(|interval| (interval.lower_q48() + 64) as f64 / 281_474_976_710_656.0)
    })
}

fn scan() -> &'static [Quadratures] {
    static SCAN: OnceLock<Vec<Quadratures>> = OnceLock::new();
    SCAN.get_or_init(|| {
        (0..SCAN_PERIOD)
            .map(|sample| quadratures(diagonal_point(sample)))
            .collect()
    })
}

struct Pickup {
    transverse: [[f64; MAX_VERTICAL]; MODES],
}

impl Pickup {
    fn new(operator: &Operator) -> Result<Self, response::Error> {
        let zero = [TurnCoordinate::from_word(0); 2];
        let root = quadratures(zero)[0][0];
        let mut transverse = [[0.0; MAX_VERTICAL]; MODES];
        for (mode, weights) in transverse.iter_mut().enumerate() {
            for (vertical, weight) in weights
                .iter_mut()
                .enumerate()
                .take(operator.order().transverse())
            {
                let mut unit = [ModeCoefficients::ZERO; MODES];
                unit[mode].transverse[vertical][0] = 1.0;
                let physical = operator.readout(&unit, zero, 1.0)?;
                *weight = (physical.velocity[1] - physical.velocity[0])
                    * std::f64::consts::FRAC_1_SQRT_2
                    / root;
            }
        }
        Ok(Self { transverse })
    }

    fn frame(&self, values: &Coefficients) -> Frame {
        let mut frame = Frame::ZERO;
        for (mode, value) in values.iter().enumerate() {
            frame.height[mode] = value.height;
            for (vertical, weight) in self.transverse[mode].iter().enumerate() {
                for phase in 0..2 {
                    frame.velocity[mode][phase] += weight * value.transverse[vertical][phase];
                }
            }
        }
        frame
    }
}

#[derive(Clone, Copy)]
struct Frame {
    height: Quadratures,
    velocity: Quadratures,
}

impl Frame {
    const ZERO: Self = Self {
        height: [[0.0; 2]; MODES],
        velocity: [[0.0; 2]; MODES],
    };

    fn read(&self, phase: &Quadratures) -> [f64; 2] {
        let mut result = [0.0; 2];
        for (mode, phase) in phase.iter().enumerate() {
            for (component, phase) in phase.iter().enumerate() {
                result[0] += self.height[mode][component] * phase;
                result[1] += self.velocity[mode][component] * phase;
            }
        }
        result
    }
}

struct CellPickups {
    source: Frame,
    linear: Frame,
    quadratic: Frame,
}

impl CellPickups {
    fn new(pickup: &Pickup, receipt: &Receipt<'_>) -> Self {
        let source = pickup.frame(receipt.source());
        let first = pickup.frame(&receipt.stages()[0]);
        let endpoint = pickup.frame(receipt.endpoint());
        let mut linear = Frame::ZERO;
        let mut quadratic = Frame::ZERO;
        for (source, first, endpoint, linear, quadratic) in [
            (
                &source.height,
                &first.height,
                &endpoint.height,
                &mut linear.height,
                &mut quadratic.height,
            ),
            (
                &source.velocity,
                &first.velocity,
                &endpoint.velocity,
                &mut linear.velocity,
                &mut quadratic.velocity,
            ),
        ] {
            for mode in 0..MODES {
                for phase in 0..2 {
                    linear[mode][phase] = -4.0 * source[mode][phase] + 4.5 * first[mode][phase]
                        - 0.5 * endpoint[mode][phase];
                    quadratic[mode][phase] = 3.0 * source[mode][phase] - 4.5 * first[mode][phase]
                        + 1.5 * endpoint[mode][phase];
                }
            }
        }
        Self {
            source,
            linear,
            quadratic,
        }
    }

    fn sample(&self, theta: f64) -> Frame {
        let mut result = Frame::ZERO;
        for (source, linear, quadratic, result) in [
            (
                &self.source.height,
                &self.linear.height,
                &self.quadratic.height,
                &mut result.height,
            ),
            (
                &self.source.velocity,
                &self.linear.velocity,
                &self.quadratic.velocity,
                &mut result.velocity,
            ),
        ] {
            for mode in 0..MODES {
                for phase in 0..2 {
                    result[mode][phase] = source[mode][phase]
                        + theta * (linear[mode][phase] + theta * quadratic[mode][phase]);
                }
            }
        }
        result
    }
}

fn bounded(quantity: &'static str, value: f64, limit: f64) -> Result<(), RenderError> {
    if value.is_finite() && value.abs() <= limit {
        Ok(())
    } else {
        Err(RenderError::Ceiling {
            quantity,
            value,
            limit,
        })
    }
}

fn taper(sample: usize) -> f64 {
    let start = SAMPLE_COUNT - TAPER_SAMPLES;
    if sample < start {
        1.0
    } else {
        let theta = (sample - start) as f64 / (TAPER_SAMPLES - 1) as f64;
        0.5 * (1.0 + (std::f64::consts::PI * theta).cos())
    }
}

struct Voice<'o> {
    state: State<'o>,
    pickup: Pickup,
    audio: Render,
}

struct FinalizedCell {
    index: usize,
    velocity: [f32; CELL_SAMPLES],
}

impl<'o> Voice<'o> {
    fn open(operator: &'o Operator) -> Result<Self, RenderError> {
        Ok(Self {
            pickup: Pickup::new(operator)?,
            state: operator.rest(0.0)?,
            audio: Render {
                height: Vec::with_capacity(SAMPLE_COUNT),
                velocity: Vec::with_capacity(SAMPLE_COUNT),
            },
        })
    }

    fn next_cell(&self) -> usize {
        self.state.steps() as usize
    }

    fn push(&mut self, score: Score, budget: &mut Budget) -> Result<FinalizedCell, RenderError> {
        let cell = self.next_cell();
        debug_assert!(cell < CELL_COUNT);
        let scan = scan();
        let prepared = prepare_cell(&mut self.state, score, cell, budget)?;
        let receipt = prepared.receipt();
        bounded(
            "response energy J/m2",
            receipt.diagnostics().endpoint_energy.total(),
            ENERGY_CEILING_J_M2,
        )?;
        // Linear pickup commutes with the receipt's quadratic Radau polynomial.
        let pickups = CellPickups::new(&self.pickup, receipt);
        let mut height_pcm = [0.0; CELL_SAMPLES];
        let mut velocity_pcm = [0.0; CELL_SAMPLES];
        for (offset, (height_out, velocity_out)) in
            height_pcm.iter_mut().zip(&mut velocity_pcm).enumerate()
        {
            let sample = cell * CELL_SAMPLES + offset;
            let frame = pickups.sample(offset as f64 / CELL_SAMPLES as f64);
            let [height, velocity] = frame.read(&scan[sample % SCAN_PERIOD]);
            bounded("surface height m", height, HEIGHT_CEILING_M)?;
            bounded("transverse velocity m/s", velocity, VELOCITY_CEILING_M_S)?;
            let window = taper(sample);
            let height = height * HEIGHT_GAIN * window;
            let velocity = velocity * VELOCITY_GAIN * window;
            bounded("height audio", height, AUDIO_CEILING)?;
            bounded("velocity audio", velocity, AUDIO_CEILING)?;
            *height_out = height as f32;
            *velocity_out = velocity as f32;
        }
        // Install only a cell whose entire PCM block passed the bounds.
        prepared.commit();
        self.audio.height.extend_from_slice(&height_pcm);
        self.audio.velocity.extend_from_slice(&velocity_pcm);
        Ok(FinalizedCell {
            index: cell,
            velocity: velocity_pcm,
        })
    }

    fn finish(mut self, score: Score) -> Result<Render, RenderError> {
        while self.next_cell() < CELL_COUNT {
            self.push(score, &mut Budget::new(CELL_WORK))?;
        }
        Ok(self.audio)
    }
}

/// Four seconds at 48 kHz. Fixed SI-to-audio gains and one shared tail taper.
pub fn render(gesture: Gesture) -> Result<Render, RenderError> {
    Voice::open(&operator()?)?.finish(gesture.into())
}

/// Render one arm of the paired-stroke experiment. The prior pulse starts at
/// zero. The edit starts at 800 ms on that arm's continuing physical owner.
pub fn render_paired_stroke(prior: Stroke, edit: Stroke) -> Result<Render, RenderError> {
    let operator = operator()?;
    let mut voice = Voice::open(&operator)?;
    let prefix = Score::PairedStroke {
        prior,
        edit: Stroke::Neutral,
    };
    for _ in 0..RESTRIKE_CELL {
        voice.push(prefix, &mut Budget::new(CELL_WORK))?;
    }
    voice.finish(Score::PairedStroke { prior, edit })
}

#[cfg(test)]
mod tests;
