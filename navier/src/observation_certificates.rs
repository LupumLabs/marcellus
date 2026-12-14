//! Exact finite evidence for a stationary readout at its limiting variance rate.
//!
//! Supply canonical sparse transitions and strictly positive stationary masses.
//! Poisson potentials and orbit coordinates share one positive denominator.
//! The checker follows the full source action on supplied vectors, so a
//! projected closure or a repeated scalar output cannot substitute for a
//! block image. Arithmetic and work exhaustion have distinct outcomes.

mod replay;

pub use replay::Edge;

use core::fmt;

use replay::{
    Comparison, MAX_EDGES, MAX_ENTRY, MAX_GENERATORS, MAX_PERIOD, MAX_STATES, check_signs,
    fold_forward, fold_pairing, fold_weighted_adjoint,
};

const MAX_REPLAY_TERMS: usize = 262_144;

/// Why admission or equality-budget replay did not produce a certificate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum Refusal {
    /// A shape, work, or allocation limit was exceeded.
    #[error("stationary replay capacity exceeded")]
    Capacity,
    /// An exact checked integer operation exceeded signed word range.
    #[error("stationary replay arithmetic range exceeded")]
    Arithmetic,
    /// Every declared denominator must be positive.
    #[error("stationary replay denominator must be positive")]
    Denominator,
    /// The law or a witness has an invalid shape.
    #[error("invalid stationary law or witness shape")]
    Shape,
    /// A stationary mass was nonpositive.
    #[error("nonpositive stationary mass at state {0}")]
    Mass(usize),
    /// An edge is nonpositive, out of range, or out of canonical order.
    #[error("invalid sparse transition at edge {0}")]
    Edge(usize),
    /// A transition row does not sum to one.
    #[error("transition row {0} does not sum to one")]
    Row(usize),
    /// The supplied masses fail the stationary equation.
    #[error("stationary flux differs at state {0}")]
    Stationarity(usize),
    /// The forward Poisson equation or its shifted seed is inconsistent.
    #[error("forward Poisson equation differs at state {0}")]
    Primal(usize),
    /// The weighted adjoint Poisson equation is inconsistent.
    #[error("weighted adjoint Poisson equation differs at state {0}")]
    Adjoint(usize),
    /// A prefix vector is not the next source-action vector.
    #[error("source-action prefix differs at horizon {horizon}, state {state}")]
    PrefixStep {
        /// Index of the proposed next vector.
        horizon: usize,
        /// First disagreeing source coordinate.
        state: usize,
    },
    /// A generator trajectory is inconsistent with the source action.
    #[error("generator {generator} differs at step {step}, state {state}")]
    GeneratorStep {
        /// Generator index.
        generator: usize,
        /// Index of the proposed next vector.
        step: usize,
        /// First disagreeing source coordinate.
        state: usize,
    },
    /// A conic combination uses a negative coefficient.
    #[error("negative conic combination coefficient")]
    NegativeCoefficient,
    /// The cone entry does not reconstruct the reached vector and height one.
    #[error("cone entry differs from the reached endpoint")]
    Entry,
    /// A conic combination does not equal the full block image.
    #[error("cone block image differs at generator {0}")]
    Block(usize),
    /// The normalized cumulative residual variance exceeds the limiting rate.
    #[error("normalized residual variance exceeds the limiting rate at horizon {0}")]
    PrefixExceeds(usize),
    /// A generator's signed output fails an intermediate phase check.
    #[error("signed output is positive at generator {generator}, residue {residue}")]
    UnsafeResidue {
        /// Generator index.
        generator: usize,
        /// Offset within its checked block.
        residue: usize,
    },
}

/// One admitted law on the positive stationary support.
///
/// Edges are in strictly increasing (source, target) order. Each edge is a
/// positive numerator over the common transition denominator. Masses are
/// normalized by their checked positive integer sum.
pub struct StationaryLaw<'a> {
    edges: &'a [Edge],
    masses: &'a [i128],
    transition_denominator: i128,
    mass_sum: i128,
    outgoing_offsets: [usize; MAX_STATES + 1],
    incoming_offsets: [usize; MAX_STATES + 1],
    incoming: Vec<usize>,
}

impl fmt::Debug for StationaryLaw<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StationaryLaw")
            .field("states", &self.masses.len())
            .field("edges", &self.edges.len())
            .finish_non_exhaustive()
    }
}

/// Forward and weighted adjoint Poisson witnesses for one residual.
#[derive(Clone, Copy)]
pub struct PoissonWitness<'a> {
    /// Positive shared denominator of all readout and orbit coordinates.
    pub denominator: i128,
    /// Residual numerator words in source-state order.
    pub residual: &'a [i128],
    /// Forward potential numerator words.
    pub primal: &'a [i128],
    /// Backward potential numerator words.
    pub dual: &'a [i128],
}

/// Full-source prefix and block orbit, including homogeneous coordinates.
///
/// The prefix contains (entry_time + 1) state vectors starting at K w.
/// The trajectories contain (period + 1) state vectors per generator,
/// stored generator by generator. Each generator's height is constant along
/// its trajectory. The last vector of each trajectory is the block image.
/// Entry and image coefficients have one common positive denominator.
#[derive(Clone, Copy)]
pub struct BlockWitness<'a> {
    /// Horizon at which the reached vector enters the cone.
    pub entry_time: usize,
    /// Positive length of the checked block.
    pub period: usize,
    /// Prefix state vectors in horizon order.
    pub prefix: &'a [i128],
    /// State vectors in generator, step, then state order.
    pub trajectories: &'a [i128],
    /// Homogeneous coordinate of each generator, at the Poisson scale.
    pub heights: &'a [i128],
    /// Positive denominator of the conic combination coefficients.
    pub coefficient_denominator: i128,
    /// Initial coefficients in generator order.
    pub entry_weights: &'a [i128],
    /// Block coefficients in image generator, then coefficient order.
    pub block_weights: &'a [i128],
}

/// A checked bound on normalized cumulative residual variance.
///
/// For a chain started in the admitted stationary distribution, let S_n
/// be the sum of the residual over the first n steps. The certificate
/// gives Var(S_n) / n <= rate for every n > 0.
///
/// The exact variance rate is rate_numerator divided by the sum of the
/// stationary mass words and by the square of the coordinate denominator.
/// Its denominator factors are retained separately.
pub struct VarianceCertificate<'a> {
    law: &'a StationaryLaw<'a>,
    residual: &'a [i128],
    coordinate_denominator: i128,
    rate_numerator: i128,
}

impl fmt::Debug for VarianceCertificate<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VarianceCertificate")
            .field("law", self.law)
            .finish_non_exhaustive()
    }
}

impl<'a> VarianceCertificate<'a> {
    /// The exact stationary law used by the certificate.
    pub fn law(&self) -> &'a StationaryLaw<'a> {
        self.law
    }

    /// The exact residual, as numerator words and their common denominator.
    pub fn residual(&self) -> (&'a [i128], i128) {
        (self.residual, self.coordinate_denominator)
    }

    /// Exact rate parts (numerator, mass sum, coordinate denominator).
    ///
    /// The value is numerator / mass sum / coordinate denominator squared.
    pub fn variance_rate_parts(&self) -> (i128, i128, i128) {
        (
            self.rate_numerator,
            self.law.mass_sum,
            self.coordinate_denominator,
        )
    }
}

impl<'a> StationaryLaw<'a> {
    /// Admit a finite sparse law with a common transition denominator.
    ///
    /// # Errors
    ///
    /// Rejects an invalid law, more than 128 states or 8192 edges, or an
    /// unrepresentable checked sum or allocation.
    pub fn new(
        transition_denominator: i128,
        masses: &'a [i128],
        edges: &'a [Edge],
    ) -> Result<Self, Refusal> {
        let states = masses.len();
        if states > MAX_STATES || edges.len() > MAX_EDGES {
            return Err(Refusal::Capacity);
        }
        if states == 0 {
            return Err(Refusal::Shape);
        }
        if transition_denominator <= 0 {
            return Err(Refusal::Denominator);
        }
        let mass_sum = masses
            .iter()
            .enumerate()
            .try_fold(0i128, |sum, (state, &mass)| {
                if mass <= 0 {
                    return Err(Refusal::Mass(state));
                }
                sum.checked_add(mass).ok_or(Refusal::Arithmetic)
            })?;
        let mut outgoing_offsets = [0; MAX_STATES + 1];
        let mut incoming_offsets = [0; MAX_STATES + 1];
        let mut previous = None;
        for (index, edge) in edges.iter().enumerate() {
            let key = (edge.source, edge.target);
            if edge.source >= states
                || edge.target >= states
                || edge.weight <= 0
                || previous.is_some_and(|last| last >= key)
            {
                return Err(Refusal::Edge(index));
            }
            previous = Some(key);
            outgoing_offsets[edge.source + 1] += 1;
            incoming_offsets[edge.target + 1] += 1;
        }
        for state in 0..states {
            outgoing_offsets[state + 1] += outgoing_offsets[state];
            incoming_offsets[state + 1] += incoming_offsets[state];
        }
        let mut incoming = Vec::new();
        incoming
            .try_reserve_exact(edges.len())
            .map_err(|_| Refusal::Capacity)?;
        incoming.resize(edges.len(), 0);
        let mut cursors = incoming_offsets;
        for (index, edge) in edges.iter().enumerate() {
            incoming[cursors[edge.target]] = index;
            cursors[edge.target] += 1;
        }
        let law = Self {
            edges,
            masses,
            transition_denominator,
            mass_sum,
            outgoing_offsets,
            incoming_offsets,
            incoming,
        };
        let ones = &[1; MAX_STATES][..states];
        for (state, mass) in masses.iter().enumerate() {
            if law.forward(state, ones)? != transition_denominator {
                return Err(Refusal::Row(state));
            }
            let expected = mass
                .checked_mul(transition_denominator)
                .ok_or(Refusal::Arithmetic)?;
            if law.weighted_adjoint(state, ones)? != expected {
                return Err(Refusal::Stationarity(state));
            }
        }
        Ok(law)
    }

    /// Transition numerators in canonical order and their denominator.
    pub fn transitions(&self) -> (&[Edge], i128) {
        (self.edges, self.transition_denominator)
    }

    /// Positive stationary mass numerators and their normalization sum.
    pub fn stationary_masses(&self) -> (&[i128], i128) {
        (self.masses, self.mass_sum)
    }

    fn forward(&self, state: usize, values: &[i128]) -> Result<i128, Refusal> {
        let row = &self.edges[self.outgoing_offsets[state]..self.outgoing_offsets[state + 1]];
        fold_forward(row, state, values).ok_or(Refusal::Arithmetic)
    }

    fn weighted_adjoint(&self, state: usize, values: &[i128]) -> Result<i128, Refusal> {
        let incoming =
            &self.incoming[self.incoming_offsets[state]..self.incoming_offsets[state + 1]];
        fold_weighted_adjoint(self.edges, incoming, state, self.masses, values)
            .ok_or(Refusal::Arithmetic)
    }

    fn pairing(&self, left: &[i128], right: &[i128]) -> Result<i128, Refusal> {
        fold_pairing(self.masses, left, right).ok_or(Refusal::Arithmetic)
    }

    fn differing_coordinate(
        &self,
        before: &[i128],
        after: &[i128],
    ) -> Result<Option<usize>, Refusal> {
        for (state, value) in after.iter().enumerate() {
            let expected = value
                .checked_mul(self.transition_denominator)
                .ok_or(Refusal::Arithmetic)?;
            if self.forward(state, before)? != expected {
                return Ok(Some(state));
            }
        }
        Ok(None)
    }

    fn check_poisson(&self, poisson: PoissonWitness<'_>, seed: &[i128]) -> Result<(), Refusal> {
        if let Some(state) = self.differing_coordinate(poisson.primal, seed)? {
            return Err(Refusal::Primal(state));
        }
        for (state, ((&residual, &primal), &dual)) in poisson
            .residual
            .iter()
            .zip(poisson.primal)
            .zip(poisson.dual)
            .enumerate()
        {
            if primal.checked_sub(seed[state]).ok_or(Refusal::Arithmetic)? != residual {
                return Err(Refusal::Primal(state));
            }
            let expected = dual
                .checked_sub(residual)
                .and_then(|delta| delta.checked_mul(self.masses[state]))
                .and_then(|weighted| weighted.checked_mul(self.transition_denominator))
                .ok_or(Refusal::Arithmetic)?;
            if self.weighted_adjoint(state, poisson.dual)? != expected {
                return Err(Refusal::Adjoint(state));
            }
        }
        Ok(())
    }

    /// Check that the normalized residual variance stays within its limiting rate.
    ///
    /// Success verifies both Poisson equations, the complete early prefix,
    /// entry in the cone, nonnegative combinations for the full block images,
    /// and the signed output at every residue. Entry and period each admit
    /// at most 128 steps, and the cone admits at most 32 generators. An
    /// aggregate cap of 262,144 terms counts edge visits, pairing terms,
    /// and combination terms.
    ///
    /// # Errors
    ///
    /// Reports invalid evidence, bounded capacity or arithmetic exhaustion,
    /// or a checked prefix whose normalized variance exceeds the rate.
    /// Failure on an individual generator
    /// identifies the failing residue of the proposed cone.
    pub fn check_equality<'w>(
        &'w self,
        poisson: PoissonWitness<'w>,
        orbit: BlockWitness<'_>,
    ) -> Result<VarianceCertificate<'w>, Refusal> {
        let states = self.masses.len();
        let layout = orbit.layout(states, self.edges.len())?;
        if poisson.denominator <= 0 {
            return Err(Refusal::Denominator);
        }
        if [poisson.residual, poisson.primal, poisson.dual]
            .iter()
            .any(|vector| vector.len() != states)
        {
            return Err(Refusal::Shape);
        }
        let seed = &orbit.prefix[..states];
        self.check_poisson(poisson, seed)?;
        let threshold = self.pairing(poisson.dual, seed)?;
        let mut prefix = comparison_buffer(layout.early)?;
        let mut residues = comparison_buffer(layout.residues)?;
        let prefix_rows = orbit.prefix.chunks_exact(states);
        for (step, (before, after)) in prefix_rows.clone().zip(prefix_rows.skip(1)).enumerate() {
            let horizon = step + 1;
            if let Some(state) = self.differing_coordinate(before, after)? {
                return Err(Refusal::PrefixStep { horizon, state });
            }
            if horizon < orbit.entry_time {
                prefix.push(Comparison {
                    lhs: self.pairing(poisson.dual, after)?,
                    rhs: threshold,
                });
            }
        }
        if !orbit.combines(
            layout.stride,
            &orbit.prefix[orbit.entry_time * states..],
            poisson.denominator,
            orbit.entry_weights,
        )? {
            return Err(Refusal::Entry);
        }
        for (generator, trace) in orbit.trajectories.chunks_exact(layout.stride).enumerate() {
            let height = orbit.heights[generator];
            let rhs = threshold.checked_mul(height).ok_or(Refusal::Arithmetic)?;
            let rows = trace.chunks_exact(states);
            for (residue, (before, after)) in rows.clone().zip(rows.skip(1)).enumerate() {
                if let Some(state) = self.differing_coordinate(before, after)? {
                    return Err(Refusal::GeneratorStep {
                        generator,
                        step: residue + 1,
                        state,
                    });
                }
                let lhs = self
                    .pairing(poisson.dual, before)?
                    .checked_mul(poisson.denominator)
                    .ok_or(Refusal::Arithmetic)?;
                residues.push(Comparison { lhs, rhs });
            }
            let offset = generator * orbit.heights.len();
            let coefficients = &orbit.block_weights[offset..offset + orbit.heights.len()];
            if !orbit.combines(
                layout.stride,
                &trace[orbit.period * states..],
                height,
                coefficients,
            )? {
                return Err(Refusal::Block(generator));
            }
        }
        if !check_signs(
            &prefix,
            &residues,
            orbit.entry_time,
            orbit.period,
            orbit.heights.len(),
        ) {
            if let Some(index) = prefix.iter().position(|pair| pair.lhs > pair.rhs) {
                return Err(Refusal::PrefixExceeds(index + 1));
            }
            if let Some(index) = residues.iter().position(|pair| pair.lhs > pair.rhs) {
                return Err(Refusal::UnsafeResidue {
                    generator: index / orbit.period,
                    residue: index % orbit.period,
                });
            }
            return Err(Refusal::Shape);
        }
        let rate_numerator = self
            .pairing(poisson.primal, poisson.primal)?
            .checked_sub(self.pairing(seed, seed)?)
            .ok_or(Refusal::Arithmetic)?;
        Ok(VarianceCertificate {
            law: self,
            residual: poisson.residual,
            coordinate_denominator: poisson.denominator,
            rate_numerator,
        })
    }
}

struct OrbitLayout {
    stride: usize,
    early: usize,
    residues: usize,
}

impl BlockWitness<'_> {
    fn layout(self, states: usize, edges: usize) -> Result<OrbitLayout, Refusal> {
        let generators = self.heights.len();
        if generators > MAX_GENERATORS || self.period > MAX_PERIOD || self.entry_time > MAX_ENTRY {
            return Err(Refusal::Capacity);
        }
        if self.period == 0 || generators == 0 {
            return Err(Refusal::Shape);
        }
        if self.coefficient_denominator <= 0 {
            return Err(Refusal::Denominator);
        }
        let stride = (self.period + 1) * states;
        let early = self.entry_time.saturating_sub(1);
        let residues = self.period * generators;
        if self.prefix.len() != (self.entry_time + 1) * states
            || self.trajectories.len() != stride * generators
            || self.entry_weights.len() != generators
            || self.block_weights.len() != generators * generators
        {
            return Err(Refusal::Shape);
        }
        // Edge visits for the Poisson checks and all adjacent vectors,
        // pairing terms, and entry plus block combinations including height.
        let work = (2 + self.entry_time + residues) * edges
            + (3 + early + residues) * states
            + (generators + 1) * generators * (states + 1);
        if work > MAX_REPLAY_TERMS {
            return Err(Refusal::Capacity);
        }
        if self
            .entry_weights
            .iter()
            .chain(self.block_weights)
            .any(|&weight| weight < 0)
        {
            return Err(Refusal::NegativeCoefficient);
        }
        Ok(OrbitLayout {
            stride,
            early,
            residues,
        })
    }

    fn combines(
        self,
        stride: usize,
        target: &[i128],
        height: i128,
        coefficients: &[i128],
    ) -> Result<bool, Refusal> {
        for (coord, &expected) in target.iter().enumerate() {
            let words = self
                .trajectories
                .chunks_exact(stride)
                .map(|trace| trace[coord]);
            if !self.combination_matches(expected, coefficients, words)? {
                return Ok(false);
            }
        }
        self.combination_matches(height, coefficients, self.heights.iter().copied())
    }

    fn combination_matches(
        self,
        expected: i128,
        coefficients: &[i128],
        words: impl Iterator<Item = i128>,
    ) -> Result<bool, Refusal> {
        let sum = coefficients
            .iter()
            .zip(words)
            .try_fold(0i128, |sum, (&c, w)| {
                c.checked_mul(w)
                    .and_then(|product| sum.checked_add(product))
                    .ok_or(Refusal::Arithmetic)
            })?;
        let scaled = expected
            .checked_mul(self.coefficient_denominator)
            .ok_or(Refusal::Arithmetic)?;
        Ok(sum == scaled)
    }
}

fn comparison_buffer(length: usize) -> Result<Vec<Comparison>, Refusal> {
    let mut buffer = Vec::new();
    buffer
        .try_reserve_exact(length)
        .map_err(|_| Refusal::Capacity)?;
    Ok(buffer)
}

#[cfg(test)]
mod tests;
