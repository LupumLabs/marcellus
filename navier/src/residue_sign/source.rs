use core::num::NonZeroU64;

use super::{Budget, Magnitude, Refusal, Scale, Term, add_mod, magnitude_word, mul_mod};

/// Owns the bound and its scale while borrowing exactly the terms used for replay.
pub(super) struct AdmittedSource<'a> {
    terms: &'a [Term],
    candidate: Term,
    scale: Scale,
    bound: Magnitude,
}

impl<'a> AdmittedSource<'a> {
    pub(super) fn new(
        terms: &'a [Term],
        candidate: Term,
        scale: Scale,
        budget: &mut Budget,
    ) -> Result<Self, Refusal> {
        let bound = match scale {
            Scale::Product => product_bound(terms, candidate, budget)?,
            Scale::Common(common) => common_bound(terms, candidate, common.get(), budget)?,
        };
        Ok(Self {
            terms,
            candidate,
            scale,
            bound,
        })
    }

    pub(super) fn bound(&self) -> &Magnitude {
        &self.bound
    }

    pub(super) fn residue(&self, modulus: NonZeroU64, budget: &mut Budget) -> Result<u64, Refusal> {
        let m = modulus.get();
        match self.scale {
            Scale::Product => self.product_residue(m, budget),
            Scale::Common(common) => self.common_residue(m, common.get(), budget),
        }
    }

    fn product_residue(&self, m: u64, budget: &mut Budget) -> Result<u64, Refusal> {
        let mut denominator = 1;
        let mut numerator = 0;
        for term in self.terms {
            let term = budget.read_term(term)?;
            let q = term.denominator.get() % m;
            let p = signed_mod(term.numerator, m);
            // Both updates use the old denominator product.
            numerator = add_mod(m, mul_mod(m, numerator, q)?, mul_mod(m, p, denominator)?)?;
            denominator = mul_mod(m, denominator, q)?;
        }
        let candidate = budget.read_term(&self.candidate)?;
        let left = mul_mod(m, numerator, candidate.denominator.get() % m)?;
        let right = mul_mod(m, denominator, signed_mod(candidate.numerator, m))?;
        add_mod(m, left, negate_mod(right, m))
    }

    fn common_residue(&self, m: u64, common: u64, budget: &mut Budget) -> Result<u64, Refusal> {
        let mut sum = 0;
        for term in self.terms {
            let term = budget.read_term(term)?;
            sum = add_mod(m, sum, scaled_term(term, common, m)?)?;
        }
        let candidate = budget.read_term(&self.candidate)?;
        let right = scaled_term(candidate, common, m)?;
        add_mod(m, sum, negate_mod(right, m))
    }
}

fn scaled_term(term: Term, common: u64, m: u64) -> Result<u64, Refusal> {
    mul_mod(
        m,
        signed_mod(term.numerator, m),
        (common / term.denominator) % m,
    )
}

fn negate_mod(value: u64, m: u64) -> u64 {
    if value == 0 { 0 } else { m - value }
}

fn signed_mod(value: i64, m: u64) -> u64 {
    let residue = value.unsigned_abs() % m;
    if value < 0 {
        negate_mod(residue, m)
    } else {
        residue
    }
}

fn product_bound(
    terms: &[Term],
    candidate: Term,
    budget: &mut Budget,
) -> Result<Magnitude, Refusal> {
    let mut denominator = magnitude_word(1);
    let mut bound = Magnitude::ZERO;
    for term in terms {
        let term = budget.read_term(term)?;
        let q = term.denominator.get();
        let contribution = scale_bound(&denominator, term.numerator.unsigned_abs())?;
        bound = scale_bound(&bound, q)?;
        add_bound(&mut bound, &contribution)?;
        denominator = scale_bound(&denominator, q)?;
    }

    let candidate = budget.read_term(&candidate)?;
    bound = scale_bound(&bound, candidate.denominator.get())?;
    let contribution = scale_bound(&denominator, candidate.numerator.unsigned_abs())?;
    add_bound(&mut bound, &contribution)?;
    Ok(bound)
}

fn common_bound(
    terms: &[Term],
    candidate: Term,
    common: u64,
    budget: &mut Budget,
) -> Result<Magnitude, Refusal> {
    let mut bound = Magnitude::ZERO;
    for (index, term) in terms.iter().chain(core::iter::once(&candidate)).enumerate() {
        let term = budget.read_term(term)?;
        let q = term.denominator.get();
        if !common.is_multiple_of(q) {
            return Err(Refusal::IncompatibleScale { index });
        }
        let magnitude = magnitude_word(term.numerator.unsigned_abs());
        add_bound(&mut bound, &scale_bound(&magnitude, common / q)?)?;
    }
    Ok(bound)
}

fn add_bound(bound: &mut Magnitude, contribution: &Magnitude) -> Result<(), Refusal> {
    if bound.overflowing_add(contribution) {
        Err(Refusal::MagnitudeCapacity)
    } else {
        Ok(())
    }
}

fn scale_bound(bound: &Magnitude, factor: u64) -> Result<Magnitude, Refusal> {
    let (product, carry) = bound.mul_word(factor);
    if carry == 0 {
        Ok(product)
    } else {
        Err(Refusal::MagnitudeCapacity)
    }
}
