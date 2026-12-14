use super::{
    CellReconstruction, Chart, Error, InitialCore, Parameters24, Producer, Q44Phase, ledger,
    packet, profile,
};
use crate::reference::free_surface as arithmetic;

fn height_range(eta: Q44Phase) -> Result<(), Error> {
    if arithmetic::decode(eta.words[0]).magnitude > u128::from(profile::HEIGHT_COMPONENT)
        || arithmetic::decode(eta.words[1]).magnitude > u128::from(profile::HEIGHT_COMPONENT)
    {
        return Err(Error::InitialRange);
    }
    Ok(())
}

fn q_numerators(
    parameters: Parameters24,
    force: Q44Phase,
    eta: Q44Phase,
) -> Result<[arithmetic::Signed; 2], Error> {
    let q0 = match arithmetic::q_numerator(
        force.words[0],
        eta.words[0],
        parameters.kappa_numerator,
        parameters.kappa_denominator,
    ) {
        Ok(value) => value,
        Err(_) => return Err(Error::Arithmetic),
    };
    let q1 = match arithmetic::q_numerator(
        force.words[1],
        eta.words[1],
        parameters.kappa_numerator,
        parameters.kappa_denominator,
    ) {
        Ok(value) => value,
        Err(_) => return Err(Error::Arithmetic),
    };
    let q = [q0, q1];
    match arithmetic::within_q(q, parameters.kappa_denominator) {
        Ok(true) => Ok(q),
        Ok(false) => Err(Error::Invariant),
        Err(_) => Err(Error::Arithmetic),
    }
}

fn chart_after(chart: Chart, swap: bool) -> Chart {
    if swap { chart.swapped() } else { chart }
}

impl Producer {
    /// Bounded setup; allocates no heap but initializes the entire fixed ring.
    ///
    /// The redundant height guard follows from the admitted amplitude, q ball
    /// and kappa lower bound. It rejects huge words before wide norm products.
    pub fn new(parameters: Parameters24, initial: InitialCore) -> Result<Self, Error> {
        height_range(initial.eta)?;
        packet::amplitude(initial.force)?;
        q_numerators(parameters, initial.force, initial.eta)?;
        Ok(Self {
            parameters,
            origin: initial,
            current: initial,
            ledger: ledger::Ledger::new(),
            sequence: 0,
        })
    }

    pub(super) fn candidate(&self, piece: &packet::Piece) -> Result<CellReconstruction, Error> {
        let old_chart = self.current.chart;
        let chart = chart_after(old_chart, piece.swap);
        let q = q_numerators(self.parameters, piece.force_start, self.current.eta)?;
        let eta0 = match arithmetic::advance(
            self.current.eta.words[0],
            q[0],
            chart.beta_q48(),
            self.parameters.kappa_denominator,
        ) {
            Ok(value) => value,
            Err(_) => return Err(Error::Arithmetic),
        };
        let eta1 = match arithmetic::advance(
            self.current.eta.words[1],
            q[1],
            chart.beta_q48(),
            self.parameters.kappa_denominator,
        ) {
            Ok(value) => value,
            Err(_) => return Err(Error::Arithmetic),
        };
        let eta_end = Q44Phase::from_words([eta0, eta1]);
        height_range(eta_end)?;
        q_numerators(self.parameters, piece.force_end, eta_end)?;
        Ok(CellReconstruction {
            parameters: self.parameters,
            origin: self.origin,
            eta_start: self.current.eta,
            eta_end,
            force_start: piece.force_start,
            force_end: piece.force_end,
            old_chart,
            chart,
            sequence: self.sequence,
        })
    }
}
