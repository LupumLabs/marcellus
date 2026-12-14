//! Exact stored-trajectory rates at one cell endpoint and their physical
//! energy. A later join kernel consumes the theta=1 rate of one cell and the
//! theta=0 rate of the next; no join or history is assessed here.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RateEndpoint {
    /// theta=0: D^-1(-4 U0 + 9/2 Y1 - 1/2 Y2).
    Start,
    /// theta=1: D^-1(2 U0 - 9/2 Y1 + 5/2 Y2).
    End,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RateField {
    /// V_t in m/s².
    Poloidal,
    /// W_t, the inherited depth primitive of V_t, in m/s².
    Vertical,
    /// B_t in m²/s².
    Transverse,
}

#[derive(Clone, Copy, Debug)]
pub struct RateCoefficient<'a> {
    pub negative: bool,
    pub magnitude: &'a Register<16>,
}

#[derive(Clone, Debug)]
struct BlockRate {
    height: Small,
    poloidal: [[Small; 10]; 9],
    vertical: [[Small; 10]; 9],
    transverse: [[Small; 10]; 9],
}

impl BlockRate {
    const ZERO: Self = Self {
        height: Small::ZERO,
        poloidal: [const { [const { Small::ZERO }; 10] }; 9],
        vertical: [const { [const { Small::ZERO }; 10] }; 9],
        transverse: [const { [const { Small::ZERO }; 10] }; 9],
    };
}

/// Coefficient i of element e multiplies s^i, with normalized depth
/// r=left_e+width_e*s, and denotes coefficient/scale; eta_t is in m/s. Here
/// scale=2*M*D_int, M=2520²*93*2^91 and D_int=D*2^F with F=fractional_bits.
/// The energy is half(rho*h*(|W_t|²+|V_t|²/Q+q²|B_t|²)+R*eta_t²) summed
/// over all modes and phases, in J/(m²*s²). Only assessment constructs one.
#[derive(Clone, Debug)]
pub struct ExactEndpointRate {
    endpoint: RateEndpoint,
    fractional_bits: u32,
    scale: NonZeroRegister<CHARGE_LIMBS>,
    energy: ExactChargeRatio,
    blocks: Box<[BlockRate]>,
    statistics: ChargeStatistics,
}

fn coefficient(value: &Small) -> RateCoefficient<'_> {
    RateCoefficient {
        negative: value.negative,
        magnitude: &value.magnitude,
    }
}

impl ExactEndpointRate {
    pub const fn endpoint(&self) -> RateEndpoint {
        self.endpoint
    }
    pub const fn fractional_bits(&self) -> u32 {
        self.fractional_bits
    }
    pub const fn scale(&self) -> &NonZeroRegister<CHARGE_LIMBS> {
        &self.scale
    }
    pub const fn energy(&self) -> &ExactChargeRatio {
        &self.energy
    }
    pub const fn statistics(&self) -> ChargeStatistics {
        self.statistics
    }
    fn block(&self, mode: usize, phase: usize) -> Option<&BlockRate> {
        if mode < 3 && phase < 2 {
            self.blocks.get(2 * mode + phase)
        } else {
            None
        }
    }
    pub fn height(&self, mode: usize, phase: usize) -> Option<RateCoefficient<'_>> {
        self.block(mode, phase).map(|b| coefficient(&b.height))
    }
    pub fn coefficient(
        &self,
        mode: usize,
        phase: usize,
        field: RateField,
        element: usize,
        power: usize,
    ) -> Option<RateCoefficient<'_>> {
        let block = self.block(mode, phase)?;
        let rows = match field {
            RateField::Poloidal => &block.poloidal,
            RateField::Vertical => &block.vertical,
            RateField::Transverse => &block.transverse,
        };
        rows.get(element)?.get(power).map(coefficient)
    }
}

/// The selected endpoint rate as row 0 of a theta-constant tensor.
fn at(ctx: &mut Context, value: &Raw, endpoint: RateEndpoint) -> Calc<Raw> {
    let rate = poly::theta_derivative(ctx, value)?;
    match endpoint {
        RateEndpoint::Start => {
            let mut out = poly::raw_zero();
            out[0] = rate[0].clone();
            Ok(out)
        }
        RateEndpoint::End => poly::endpoint(ctx, &rate),
    }
}

fn scalar_at(ctx: &mut Context, value: &[Small; 3], endpoint: RateEndpoint) -> Calc<Small> {
    let rate = scalar_rate(ctx, value)?;
    match endpoint {
        RateEndpoint::Start => Ok(rate[0].clone()),
        RateEndpoint::End => ctx.add(&rate[0], &rate[1]),
    }
}

fn energy_term(ctx: &mut Context, value: &Raw, weight: &Nat, sum: &mut Nat, e: usize) -> Calc<()> {
    let flux = poly::promote(ctx, value)?;
    let square = poly::square(ctx, &flux, e)?;
    let weighted: Nat = ctx.mul_nat(&square, weight)?;
    add_positive(ctx, sum, &weighted)
}

struct EndpointPosition {
    endpoint: RateEndpoint,
    fractional: u32,
    mode: usize,
    phase: usize,
}

// Flat shared loans follow the parent kernel's translator boundary.
#[allow(clippy::too_many_arguments)]
fn evaluate_element(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    position: &EndpointPosition,
    weights: &[Nat; 4],
    w_prefix: &mut [Small; 3],
    out: &mut BlockRate,
    energy: &mut Nat,
    e: usize,
) -> Calc<()> {
    let EndpointPosition {
        endpoint,
        fractional,
        mode,
        phase,
    } = *position;
    ctx.stage = ChargeStage::Shapes;
    let primal = &DualNodeWords::ZERO;
    let v = poly::field(
        ctx,
        packet,
        primal,
        poly::selection(mode, phase, e, false, false),
        fractional,
    )?;
    let w = poly::primitive(ctx, &v, e, w_prefix)?;
    *w_prefix = poly::top(ctx, &w)?;
    let b = poly::field(
        ctx,
        packet,
        primal,
        poly::selection(mode, phase, e, true, false),
        fractional,
    )?;
    ctx.stage = ChargeStage::Energy;
    let v = at(ctx, &v, endpoint)?;
    let w = at(ctx, &w, endpoint)?;
    let b = at(ctx, &b, endpoint)?;
    energy_term(ctx, &w, &weights[0], energy, e)?;
    energy_term(ctx, &v, &weights[1], energy, e)?;
    energy_term(ctx, &b, &weights[2], energy, e)?;
    let [v, _, _] = v;
    let [w, _, _] = w;
    let [b, _, _] = b;
    out.poloidal[e] = v;
    out.vertical[e] = w;
    out.transverse[e] = b;
    Ok(())
}

fn evaluate_block(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    chart: &Chart,
    position: &EndpointPosition,
    weights: &[Nat; 4],
    out: &mut BlockRate,
    energy: &mut Nat,
) -> Calc<()> {
    ctx.stage = ChargeStage::Shapes;
    let eta = height(ctx, packet, position.mode, position.phase, chart.fractional)?;
    out.height = scalar_at(ctx, &eta, position.endpoint)?;
    let mut w_prefix = poly::row_zero();
    let mut e = 0;
    while e < 9 {
        evaluate_element(
            ctx,
            packet,
            position,
            weights,
            &mut w_prefix,
            out,
            energy,
            e,
        )?;
        e += 1;
    }
    ctx.stage = ChargeStage::Energy;
    let eta = &out.height.magnitude;
    let eta_squared: Nat = ctx.mul_nat(eta, eta)?;
    let eta_squared: Nat = ctx.mul_nat(&eta_squared, &chart.norm)?;
    let eta_energy: Nat = ctx.mul_nat(&eta_squared, &weights[3])?;
    add_positive(ctx, energy, &eta_energy)
}

/// Exact endpoint rate of the actual stored trajectory. Dual words do not
/// enter; loads enter only the admission chart.
pub fn evaluate_endpoint(
    packet: &PiecewiseCellWordsV1,
    endpoint: RateEndpoint,
) -> Result<ExactEndpointRate, ChargeRefusal> {
    let mut ctx = Context::new();
    let (fractional, _) = admission(&mut ctx, packet, &DualNodeWords::ZERO)?;
    ctx.stage = ChargeStage::Factors;
    let chart = chart(&mut ctx, packet, fractional)?;
    let mut blocks = vec![BlockRate::ZERO; 6].into_boxed_slice();
    let mut energy = Nat::ZERO;
    let mut mode = 0;
    while mode < 3 {
        let n = (WAVES[mode][0] * WAVES[mode][0] + WAVES[mode][1] * WAVES[mode][1]) as u64;
        ctx.stage = ChargeStage::Factors;
        let weights = mode_energy_weights(&mut ctx, &chart, n)?;
        let mut phase = 0;
        while phase < 2 {
            let position = EndpointPosition {
                endpoint,
                fractional,
                mode,
                phase,
            };
            let out = &mut blocks[2 * mode + phase];
            evaluate_block(
                &mut ctx,
                packet,
                &chart,
                &position,
                &weights,
                out,
                &mut energy,
            )?;
            phase += 1;
        }
        mode += 1;
    }
    ctx.stage = ChargeStage::Combine;
    // E(D^-1 x) with raw x: the endpoint-energy denominator times (D_int/P)².
    let d = &chart.parameters[6].magnitude;
    let p2 = power(&mut ctx, fractional, 2)?;
    let numerator: Nat = ctx.mul_nat(&energy, &p2)?;
    let c2: Nat = ctx.mul_nat(&chart.common, &chart.common)?;
    let den: Nat = ctx.mul_nat(&c2, &chart.norm)?;
    let den: Nat = ctx.mul_nat(&den, &chart.energy_denominator)?;
    let den: Nat = ctx.mul_nat(&den, d)?;
    let den: Nat = ctx.mul_nat(&den, d)?;
    let energy = ctx.positive_ratio(numerator, den)?;
    let m = ctx.natural::<160>(poly::SHAPE_ODD)?;
    let m = ctx.shift(&m, poly::SHAPE_SHIFT)?;
    let m = ctx.word_nat(&m, 2)?;
    let scale: Nat = ctx.mul_nat(&m, d)?;
    ctx.note(&scale)?;
    let scale = NonZeroRegister::new(scale).ok_or(ChargeRefusal::ArithmeticInvariant(ctx.stage))?;
    Ok(ExactEndpointRate {
        endpoint,
        fractional_bits: fractional,
        scale,
        energy,
        blocks,
        statistics: ctx.stats,
    })
}

/// Zero theta=0 load words on the actual packet and the exact Start rate.
/// The actual solution starting at rest remains an external premise.
#[derive(Clone, Debug)]
pub struct RestStartRate {
    rate: ExactEndpointRate,
}

impl RestStartRate {
    pub const fn rate(&self) -> &ExactEndpointRate {
        &self.rate
    }
    pub const fn energy(&self) -> &ExactChargeRatio {
        &self.rate.energy
    }
}

fn unloaded_start(packet: &PiecewiseCellWordsV1) -> bool {
    let mut zero = true;
    let mut mode = 0;
    while mode < 3 {
        let mut component = 0;
        while component < 3 {
            let words = packet.endpoint_load[0][mode][component];
            zero &= words[0] << 1 == 0 && words[1] << 1 == 0;
            component += 1;
        }
        mode += 1;
    }
    zero
}

/// Admission refusals precede the load check; a nonzero theta=0 load word,
/// including a signed subnormal, refuses with `LoadedRestStart`.
pub fn evaluate_rest_start(packet: &PiecewiseCellWordsV1) -> Result<RestStartRate, RateRefusal> {
    let rate = evaluate_endpoint(packet, RateEndpoint::Start)?;
    if !unloaded_start(packet) {
        return Err(RateRefusal::LoadedRestStart);
    }
    Ok(RestStartRate { rate })
}
