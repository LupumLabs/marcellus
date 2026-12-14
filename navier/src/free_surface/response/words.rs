//! Complete owned original-word row capture. No residual evaluation or privilege.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TemporalDescriptor {
    pub stages: usize,
    pub scale: i16,
    pub matrix: [[i16; 2]; 2],
    pub source: [i16; 2],
    pub weights: [u8; 2],
    pub denominator: u8,
}
impl Method {
    pub const fn descriptor(self) -> TemporalDescriptor {
        match self {
            Self::BackwardEuler => TemporalDescriptor {
                stages: 1,
                scale: 1,
                matrix: [[1, 0], [0, 0]],
                source: [1, 0],
                weights: [1, 0],
                denominator: 1,
            },
            Self::RadauIIA => TemporalDescriptor {
                stages: 2,
                scale: 2,
                matrix: [[3, 1], [-9, 5]],
                source: [4, -4],
                weights: [3, 1],
                denominator: 4,
            },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Equation {
    Poloidal(usize),
    Transverse(usize),
    Kinematic,
}

/// Source and stages contain all poloidal, transverse and height coefficients
/// in the selected mode/phase. Other-phase shear is retained for its quarterturn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowWords {
    pub parameters: [u64; 6],
    pub integer_wave: [i32; 2],
    pub order: [usize; 2],
    pub temporal: TemporalDescriptor,
    pub equation: Equation,
    pub phase: usize,
    pub stage: usize,
    pub start: u64,
    pub duration: u64,
    pub stage_times: [u64; 2],
    pub source_poloidal: [u64; MAX_VERTICAL],
    pub source_transverse: [u64; MAX_VERTICAL],
    pub source_height: u64,
    pub stage_poloidal: [[u64; MAX_VERTICAL]; 2],
    pub stage_transverse: [[u64; MAX_VERTICAL]; 2],
    pub stage_height: [u64; 2],
    /// Endpoint, Cartesian component (normal,x,y), real phase.
    pub original_load: [[[u64; 2]; 3]; 2],
}

// Fixed-size owned copies avoid carrying mutable nested-array loans through a
// loop fixed point in extraction. The actual receipt supplies every operand.
fn phase_words(values: [Phase; MAX_VERTICAL], phase: usize) -> [u64; MAX_VERTICAL] {
    [
        values[0][phase].to_bits(),
        values[1][phase].to_bits(),
        values[2][phase].to_bits(),
        values[3][phase].to_bits(),
        values[4][phase].to_bits(),
        values[5][phase].to_bits(),
        values[6][phase].to_bits(),
        values[7][phase].to_bits(),
    ]
}

fn load_words(load: Traction) -> [[u64; 2]; 3] {
    [
        [load.normal[0].to_bits(), load.normal[1].to_bits()],
        [load.shear[0][0].to_bits(), load.shear[0][1].to_bits()],
        [load.shear[1][0].to_bits(), load.shear[1][1].to_bits()],
    ]
}

impl Receipt<'_> {
    /// Captures actual immutable receipt fields. Integer/rational descriptors
    /// determine the equation; rounded proposal matrices never enter this root.
    pub fn capture(
        &self,
        mode: usize,
        phase: usize,
        stage: usize,
        equation: Equation,
    ) -> Option<RowWords> {
        if mode >= MODES || phase >= 2 || stage >= self.method.stages() {
            return None;
        }
        match equation {
            Equation::Poloidal(i) if i >= self.operator.order.poloidal => return None,
            Equation::Transverse(i) if i >= self.operator.order.transverse => return None,
            _ => (),
        }
        let source = self.source[mode];
        let first = self.stages[0][mode];
        let stage_poloidal = match self.method {
            Method::BackwardEuler => [phase_words(first.poloidal, phase), [0; MAX_VERTICAL]],
            Method::RadauIIA => [
                phase_words(first.poloidal, phase),
                phase_words(self.stages[1][mode].poloidal, phase),
            ],
        };
        let stage_transverse = match self.method {
            Method::BackwardEuler => [phase_words(first.transverse, phase), [0; MAX_VERTICAL]],
            Method::RadauIIA => [
                phase_words(first.transverse, phase),
                phase_words(self.stages[1][mode].transverse, phase),
            ],
        };
        let stage_height = match self.method {
            Method::BackwardEuler => [first.height[phase].to_bits(), 0],
            Method::RadauIIA => [
                first.height[phase].to_bits(),
                self.stages[1][mode].height[phase].to_bits(),
            ],
        };
        Some(RowWords {
            parameters: self.operator.parameters.bits(),
            integer_wave: WAVES[mode],
            order: [self.operator.order.poloidal, self.operator.order.transverse],
            temporal: self.method.descriptor(),
            equation,
            phase,
            stage,
            start: self.start.to_bits(),
            duration: self.duration.to_bits(),
            stage_times: [self.stage_times[0].to_bits(), self.stage_times[1].to_bits()],
            source_poloidal: phase_words(source.poloidal, phase),
            source_transverse: phase_words(source.transverse, phase),
            source_height: source.height[phase].to_bits(),
            stage_poloidal,
            stage_transverse,
            stage_height,
            original_load: [
                load_words(self.start_load[mode]),
                load_words(self.end_load[mode]),
            ],
        })
    }
}
impl Prepared<'_, '_> {
    pub fn capture(
        &self,
        mode: usize,
        phase: usize,
        stage: usize,
        equation: Equation,
    ) -> Option<RowWords> {
        self.receipt.capture(mode, phase, stage, equation)
    }
}
