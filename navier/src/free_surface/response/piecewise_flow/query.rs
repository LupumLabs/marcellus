use super::*;
use crate::free_surface::phase::{TurnCoordinate, evaluate};

/// Approximate one-sided normalized-depth field values of one mode/phase.
#[derive(Clone, Copy, Debug, Default)]
pub struct PiecewiseFieldReadout {
    pub w: f64,
    pub v: f64,
    pub w_second: f64,
    pub b: f64,
    pub b_prime: f64,
}

/// Approximate physical finite-field readout. The graph normal is a display of
/// the finite height, not a moving-domain solution or certified observation.
#[derive(Clone, Copy, Debug, Default)]
pub struct PiecewiseReadout {
    pub height: f64,
    pub gradient: [f64; 2],
    pub velocity: [f64; 3],
    pub graph_normal: [f64; 3],
}

impl PiecewiseOperator {
    pub fn field(
        &self,
        values: &PiecewiseCoefficients,
        mode: usize,
        phase: usize,
        element: usize,
        s: f64,
    ) -> Result<PiecewiseFieldReadout, PiecewiseFlowError> {
        validate_values(values)?;
        if mode >= MODES
            || phase >= 2
            || element >= T9_ELEMENTS
            || !s.is_finite()
            || !(0.0..=1.0).contains(&s)
        {
            return Err(PiecewiseFlowError::Query);
        }
        let f = basis::Field::new(&values[mode], phase).at(element, s);
        for v in f {
            finite(v, "field query")?;
        }
        Ok(PiecewiseFieldReadout {
            w: f[0],
            v: f[1],
            w_second: f[2],
            b: f[3],
            b_prime: f[4],
        })
    }

    /// Coordinates are exact turns in the physical period 2pi/k0. Phase
    /// interval midpoints and floating accumulation make this approximate.
    pub fn readout(
        &self,
        values: &PiecewiseCoefficients,
        point: [TurnCoordinate; 2],
        depth: f64,
    ) -> Result<PiecewiseReadout, PiecewiseFlowError> {
        validate_values(values)?;
        if !depth.is_finite() || !(0.0..=1.0).contains(&depth) {
            return Err(PiecewiseFlowError::Query);
        }
        let mut e = T9_ELEMENTS - 1;
        for i in 0..T9_ELEMENTS {
            if depth < DepthDescriptorV1::NODES_Q32[i + 1] as f64 / 4_294_967_296.0 {
                e = i;
                break;
            }
        }
        let s =
            (depth - DepthDescriptorV1::NODES_Q32[e] as f64 / 4_294_967_296.0) / basis::width(e);
        let h = self.parameters.values()[0];
        let mut out = PiecewiseReadout::default();
        for (m, wave) in WAVES.iter().enumerate() {
            let phases = evaluate(*wave, point);
            let c = (phases.cosine().lower_q48() + 64) as f64 / 281_474_976_710_656.0;
            let s_phase = (phases.sine().lower_q48() + 64) as f64 / 281_474_976_710_656.0;
            let f0 = basis::Field::new(&values[m], 0).at(e, s);
            let f1 = basis::Field::new(&values[m], 1).at(e, s);
            let mat = &self.matrices[m];
            out.height += values[m].height[0] * c + values[m].height[1] * s_phase;
            let slope = values[m].height[1] * c - values[m].height[0] * s_phase;
            let longitudinal = (f1[1] * c - f0[1] * s_phase) / (mat.square * h);
            let transverse = f0[3] * c + f1[3] * s_phase;
            out.velocity[0] += mat.wave[0] * longitudinal - mat.wave[1] * transverse;
            out.velocity[1] += mat.wave[1] * longitudinal + mat.wave[0] * transverse;
            out.velocity[2] += f0[0] * c + f1[0] * s_phase;
            for j in 0..2 {
                out.gradient[j] += mat.wave[j] * slope;
            }
        }
        let length = positive(
            1.0_f64.hypot(out.gradient[0]).hypot(out.gradient[1]),
            "graph normal length",
        )?;
        out.graph_normal = [
            -out.gradient[0] / length,
            -out.gradient[1] / length,
            1.0 / length,
        ];
        for v in [out.height]
            .into_iter()
            .chain(out.velocity)
            .chain(out.gradient)
            .chain(out.graph_normal)
        {
            finite(v, "physical readout")?;
        }
        Ok(out)
    }
}
