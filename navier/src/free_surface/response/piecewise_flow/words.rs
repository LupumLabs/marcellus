use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PiecewiseModeWords {
    pub poloidal: [[u64; 2]; T9_DOF],
    pub transverse: [[u64; 2]; T9_DOF],
    pub height: [u64; 2],
}

/// Complete actual receipt words. The exact future reference polynomial is
/// U(theta)=(3theta^2-4theta+1)U0+(9/2)(theta-theta^2)Y1
///          +(3theta^2/2-theta/2)Y2, with d/dt=D^-1 d/dtheta.
/// The exact forcing is `(1-theta)*endpoint_load[0]+theta*endpoint_load[1]`.
/// `stage_load` records the actual rounded evaluations used by the proposer;
/// it does not redefine that affine forcing or assert exact collocation.
/// Every coefficient word denotes its exact finite IEEE binary64 value.
/// Capturing this packet grants no exact-checker or continuum authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PiecewiseCellWordsV1 {
    pub descriptor: DepthDescriptorV1,
    pub parameters: [u64; 6],
    pub integer_waves: [[i32; 2]; MODES],
    pub start: u64,
    pub duration: u64,
    pub stage_times: [u64; 2],
    pub source: [PiecewiseModeWords; MODES],
    pub stages: [[PiecewiseModeWords; MODES]; 2],
    /// Endpoint, mode, Cartesian component (normal,x,y), phase.
    pub endpoint_load: [[[[u64; 2]; 3]; MODES]; 2],
    /// Stage, mode, Cartesian component (normal,x,y), phase.
    pub stage_load: [[[[u64; 2]; 3]; MODES]; 2],
}

fn mode_words(value: &PiecewiseModeCoefficients) -> PiecewiseModeWords {
    PiecewiseModeWords {
        poloidal: value.poloidal.map(|v| v.map(f64::to_bits)),
        transverse: value.transverse.map(|v| v.map(f64::to_bits)),
        height: value.height.map(f64::to_bits),
    }
}
fn load_words(loads: &Loads) -> [[[u64; 2]; 3]; MODES] {
    loads.map(|v| {
        [
            v.normal.map(f64::to_bits),
            v.shear[0].map(f64::to_bits),
            v.shear[1].map(f64::to_bits),
        ]
    })
}

impl PiecewiseReceipt<'_> {
    pub fn capture(&self) -> PiecewiseCellWordsV1 {
        PiecewiseCellWordsV1 {
            descriptor: self.operator.descriptor(),
            parameters: self.operator.parameters.bits(),
            integer_waves: WAVES,
            start: self.start.to_bits(),
            duration: self.duration.to_bits(),
            stage_times: self.stage_times.map(f64::to_bits),
            source: self.source.each_ref().map(mode_words),
            stages: self.stages.each_ref().map(|v| v.each_ref().map(mode_words)),
            endpoint_load: [load_words(&self.start_load), load_words(&self.end_load)],
            stage_load: self.stage_loads.each_ref().map(load_words),
        }
    }
}
