use navier_tunnel::{Probe, ProbeError, ProbeObservation};

#[derive(Clone, Copy, Debug)]
pub enum Controller {
    Passive,
    WindBlind,
    WindAware,
}

impl Controller {
    pub const ALL: [Self; 3] = [Self::Passive, Self::WindBlind, Self::WindAware];

    pub fn name(self) -> &'static str {
        match self {
            Self::Passive => "passive",
            Self::WindBlind => "wind-blind",
            Self::WindAware => "wind-aware",
        }
    }
}

/// Runs a fresh episode with one command per tick until a terminal event.
pub fn rollout(
    probe: &mut Probe<'_>,
    controller: Controller,
) -> Result<ProbeObservation, ProbeError> {
    let config = probe.config();
    let grid = probe.flow().grid();
    let tunnel_width_m = grid.upper_m()[1] - grid.origin_m()[1];
    let limit_m_s = config.max_lateral_velocity_m_s;
    // In still air, a quarter-width error calls for full lateral speed.
    // Bound the response time below by the command interval.
    let response_s = (0.25 * tunnel_width_m / limit_m_s).max(config.tick_s);

    let mut observation = probe.reset();
    while observation.outcome.is_none() {
        let feedback_m_s = (config.target_y_m - observation.position_m[1]) / response_s;
        let command_m_s = match controller {
            Controller::Passive => 0.0,
            Controller::WindBlind => feedback_m_s,
            Controller::WindAware => feedback_m_s - observation.ambient_velocity_m_s[1],
        };
        observation = probe.step(command_m_s.clamp(-limit_m_s, limit_m_s))?;
    }
    Ok(observation)
}
