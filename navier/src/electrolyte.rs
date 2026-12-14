//! Dilute binary electrolyte on the periodic ring.
//!
//! One salt, two ions, constant diffusivities D± > 0 and valences
//! z+ > 0 > z−. The ion concentrations are c± = ν± c with the coprime
//! stoichiometry ν+ = |z−|/g, ν− = z+/g, g = gcd(z+, |z−|). Thus
//! z+ ν+ + z− ν− = 0 by representation, not by a check.
//!
//! On the ring, the resolved two-ion system reduces exactly to one linear
//! salt equation, ∂t c + u ∂x c = D_s ∂x² c, for every loop current I(t).
//! The current adds the same offset t± I/(z± F) to every face flux of one
//! ion. An offset that is equal on all faces has zero divergence. The
//! centred discrete closure has the same property for every positive face
//! mean. Therefore [`BinarySalt::transport`] is the exact generator of the
//! resolved discrete system, and the current never enters the state.
//!
//! The electric quantities are readouts. They are pure functions of the
//! salt field and an imposed current; they do not feed back into the state.
//! They use the logarithmic face mean. With it, the diffusion potential
//! telescopes to zero around the ring, and zero current gives zero loop EMF.
//! A readout refuses a nonpositive cell; it never floors.
//!
//! [`bernoulli`] and [`scharfetter_gummel_flux`] support resolved
//! Scharfetter–Gummel cross-checks. They are not a production lane.
//!
//! Range. The readouts evaluate products, quotients and sums on a
//! significand pair with a separate exponent, so an intermediate value such
//! as R T or D/h never overflows or underflows on its own. A result that is
//! a nonzero finite binary64, normal or subnormal, is returned; a result
//! certified to overflow or round to zero is refused with
//! [`ElectrolyteError::Nonfinite`]. An unresolved range boundary returns
//! [`ElectrolyteError::Indeterminate`]. Products and quotients are within one ulp
//! of their exact value; a signed sum is within a few ulps of its largest
//! term.
//!
//! Not modelled: a third ion, fixed charge, electrodes or membranes (where
//! t+ changes), concentration-dependent D± or activity, and charged layers.
//! Units are SI.

use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;

use crate::{
    NumericalError,
    periodic::PeriodicTransport,
    positive,
    scaled::{ExactDyadic, Scaled, round_rational_status},
};

/// Electrolyte readout refusal, including bounded certification exhaustion.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum ElectrolyteError {
    /// Invalid physical input.
    #[error("invalid parameter: {0}")]
    Parameter(&'static str),
    /// A computed value cannot be represented as a nonzero finite binary64.
    #[error("nonfinite numerical value")]
    Nonfinite,
    /// Negative dissolved amount in a cell.
    #[error("negative dissolved amount at cell {cell}: {value}")]
    Negative { cell: usize, value: f64 },
    /// The finite refinement budget could not certify a range boundary.
    #[error("electrolyte result indeterminate within the precision budget")]
    Indeterminate,
    /// Refusal from the shared transport boundary.
    #[error(transparent)]
    Transport(NumericalError),
}

impl From<NumericalError> for ElectrolyteError {
    fn from(error: NumericalError) -> Self {
        match error {
            NumericalError::Parameter(name) => Self::Parameter(name),
            NumericalError::Nonfinite => Self::Nonfinite,
            NumericalError::Negative { cell, value } => Self::Negative { cell, value },
            other => Self::Transport(other),
        }
    }
}

/// Faraday constant F = N_A e [C/mol]; exact in the 2019 SI.
pub const FARADAY: f64 = 96_485.332_123_310_01;

/// Molar gas constant R = N_A k_B [J/(mol K)]; exact in the 2019 SI.
pub const GAS_CONSTANT: f64 = 8.314_462_618_153_24;

/// Largest admitted ionic charge number.
const MAX_VALENCE: i32 = 4;

/// Below this |s|, B(s) = 1 − s/2. The omitted s²/12 is below 8.4e-18.
const SERIES_LIMIT: f64 = 1e-8;

/// Above this |s|, e^−|s| < 2^−53 and the limit forms are exact to rounding.
const EXPONENT_LIMIT: f64 = 36.8;

/// At larger gaps, cancellation may conceal a range-boundary result.
const CANCELLATION_GAP: i32 = 40;

/// Dilute ideal binary salt with constant ionic diffusivities.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BinarySalt {
    z_plus: i32,
    z_minus: i32,
    nu_plus: u32,
    nu_minus: u32,
    d_plus: f64,
    d_minus: f64,
    salt: f64,
    gap: f64,
}

impl BinarySalt {
    /// Valences 1 ≤ z+ ≤ 4 and −4 ≤ z− ≤ −1; diffusivities D± [m²/s],
    /// finite and positive.
    ///
    /// Derives ν± from the valences and computes D_s once. Refuses a
    /// valence out of range, a nonpositive or nonfinite diffusivity,
    /// Γ = z+ D+ − z− D− that overflows, and diffusivities so far apart that
    /// t+ or t− rounds to zero (both `Nonfinite`).
    pub fn new(
        z_plus: i32,
        z_minus: i32,
        d_plus: f64,
        d_minus: f64,
    ) -> Result<Self, ElectrolyteError> {
        if !(1..=MAX_VALENCE).contains(&z_plus) {
            return Err(ElectrolyteError::Parameter("cation valence in 1..=4"));
        }
        if !(-MAX_VALENCE..=-1).contains(&z_minus) {
            return Err(ElectrolyteError::Parameter("anion valence in -4..=-1"));
        }
        positive(d_plus, "cation diffusivity")?;
        positive(d_minus, "anion diffusivity")?;
        let cation = z_plus.unsigned_abs();
        let anion = z_minus.unsigned_abs();
        let common = gcd(cation, anion);
        let (zp, za) = (f64::from(cation), f64::from(anion));
        let gap = zp * d_plus + za * d_minus;
        if !gap.is_finite() {
            return Err(ElectrolyteError::Nonfinite);
        }
        // The transference getters return these words; neither may be zero.
        if zp * d_plus / gap == 0.0 || za * d_minus / gap == 0.0 {
            return Err(ElectrolyteError::Nonfinite);
        }
        let salt = if z_plus == 1 && z_minus == -1 {
            // Keeps the stored rate words of the existing 1:1 lane.
            PeriodicTransport::ambipolar(d_plus, d_minus)?
        } else {
            // D+ D− (z+ + |z−|)/Γ with an exact Γ. The value lies between D+
            // and D−, so the one rounding cannot leave the range.
            let numerator = ExactDyadic::word(d_plus)
                .mul(ExactDyadic::word(d_minus))
                .mul(ExactDyadic::word(zp + za));
            let denominator = ExactDyadic::word(zp)
                .mul(ExactDyadic::word(d_plus))
                .add(ExactDyadic::word(za).mul(ExactDyadic::word(d_minus)));
            numerator.div_round(denominator)?
        };
        positive(salt, "salt diffusivity")?;
        Ok(Self {
            z_plus,
            z_minus,
            nu_plus: anion / common,
            nu_minus: cation / common,
            d_plus,
            d_minus,
            salt,
            gap,
        })
    }

    /// (z+, z−).
    pub fn valences(&self) -> (i32, i32) {
        (self.z_plus, self.z_minus)
    }

    /// (ν+, ν−): ions per formula unit. They are coprime.
    pub fn stoichiometry(&self) -> (u32, u32) {
        (self.nu_plus, self.nu_minus)
    }

    /// (D+, D−) [m²/s].
    pub fn diffusivities(&self) -> (f64, f64) {
        (self.d_plus, self.d_minus)
    }

    /// D_s = D+ D− (z+ − z−)/(z+ D+ − z− D−) [m²/s].
    ///
    /// The 1:1 value is the word of [`PeriodicTransport::ambipolar`]. The
    /// direct formula can differ from it by one ulp. Other salts store the
    /// exact value rounded once (within one ulp).
    pub fn salt_diffusivity(&self) -> f64 {
        self.salt
    }

    /// t+ = z+ D+/(z+ D+ − z− D−).
    ///
    /// In (0, 1]: [`Self::new`] refuses a salt whose t+ or t− rounds to zero.
    pub fn transference_plus(&self) -> f64 {
        f64::from(self.z_plus) * self.d_plus / self.gap
    }

    /// t− = −z− D−/(z+ D+ − z− D−) = 1 − t+.
    pub fn transference_minus(&self) -> f64 {
        f64::from(self.z_minus.unsigned_abs()) * self.d_minus / self.gap
    }

    /// κ = (F²/RT) Σ z±² D± ν± c [S/m] at salt concentration c [mol/m³]
    /// and temperature T `[K]`.
    ///
    /// Zero concentration gives zero. R T, F² and the weight sum can leave
    /// the binary64 range while κ stays in it; see the module range notes.
    /// At an output range edge, the input-word weight is summed exactly.
    pub fn conductivity(
        &self,
        concentration: f64,
        temperature: f64,
    ) -> Result<f64, ElectrolyteError> {
        if !concentration.is_finite() || concentration < 0.0 {
            return Err(ElectrolyteError::Parameter("salt concentration"));
        }
        let molar = self.molar_conductivity(temperature)?;
        if concentration == 0.0 {
            return Ok(0.0);
        }
        if let Ok(word) = molar.mul(Scaled::new(concentration)).round()
            && interior_normal(word)
        {
            return Ok(word);
        }
        ExactDyadic::word(FARADAY)
            .mul(ExactDyadic::word(FARADAY))
            .mul(self.exact_weight())
            .mul(ExactDyadic::word(concentration))
            .div_round(ExactDyadic::word(GAS_CONSTANT).mul(ExactDyadic::word(temperature)))
            .map_err(Into::into)
    }

    /// Ionic amounts (ν+ n, ν− n) of salt amounts n `[mol]`.
    ///
    /// ν n is exact for ν ∈ {1, 2, 4}; ν = 3 rounds. Refuses a nonfinite
    /// or negative amount.
    pub fn species_amounts(
        &self,
        salt_amounts: &[f64],
    ) -> Result<(Vec<f64>, Vec<f64>), ElectrolyteError> {
        let (plus, minus) = (f64::from(self.nu_plus), f64::from(self.nu_minus));
        let mut cations = Vec::with_capacity(salt_amounts.len());
        let mut anions = Vec::with_capacity(salt_amounts.len());
        for (cell, &value) in salt_amounts.iter().enumerate() {
            if !value.is_finite() {
                return Err(ElectrolyteError::Nonfinite);
            }
            if value < 0.0 {
                return Err(ElectrolyteError::Negative { cell, value });
            }
            cations.push(finite(plus * value)?);
            anions.push(finite(minus * value)?);
        }
        Ok((cations, anions))
    }

    /// The salt transport on the ring: [`PeriodicTransport`] with D = D_s.
    ///
    /// This is the exact generator of the resolved discrete two-ion system
    /// for every loop current. The current is not an input.
    pub fn transport(
        &self,
        cells: usize,
        length: f64,
        velocity: f64,
    ) -> Result<PeriodicTransport, ElectrolyteError> {
        PeriodicTransport::new(cells, length, self.salt, velocity).map_err(Into::into)
    }

    /// Effective potential gradient ∂x φ_eff [V/m] on face j → j+1 mod N.
    ///
    /// g_j = −I/κ_j − (RT/F) β ln(c_{j+1}/c_j)/h, with β = (D+ − D−)/Γ and
    /// κ_j = κ(m_j) at the logarithmic mean m_j of the two cells. The field
    /// is E_j = −g_j. Around the ring, Σ g_j h = −I R': the diffusion part
    /// cancels. Inputs: salt concentrations [mol/m³], current density
    /// I `[A/m²]`, spacing h `[m]`, temperature T `[K]`. Refuses fewer than three
    /// cells, a nonpositive cell and a face conductance κ_j that rounds to
    /// zero (`Parameter`). Refuses a g_j that overflows or rounds to zero
    /// (`Nonfinite`); both terms of g_j keep their own exponent until the sum.
    /// At a range edge or severe cancellation, the original rational
    /// coefficients are combined before the face logarithm is enclosed.
    pub fn potential_gradient_faces(
        &self,
        salt: &[f64],
        current: f64,
        spacing: f64,
        temperature: f64,
    ) -> Result<Vec<f64>, ElectrolyteError> {
        let faces = self.faces(salt, current, spacing, temperature)?;
        // (RT/F) β/h with β = (D+ − D−)/Γ; `None` when D+ = D−.
        let diffusion = Scaled::sum(self.d_plus, -self.d_minus).map(|difference| {
            Scaled::new(GAS_CONSTANT)
                .mul(Scaled::new(temperature))
                .div(Scaled::new(FARADAY))
                .mul(difference.div(Scaled::new(self.gap)))
                .div(Scaled::new(spacing))
        });
        let current_scaled = Scaled::word(current);
        faces
            .into_iter()
            .enumerate()
            .map(|(j, face)| {
                let ohmic = current_scaled.map(|i| i.div(face.conductivity).neg());
                let potential = diffusion
                    .zip(Scaled::word(face.log_ratio))
                    .map(|(scale, log_ratio)| scale.mul(log_ratio).neg());
                match Scaled::round_sum([ohmic, potential]) {
                    Ok(word) if interior_normal(word) => {
                        let word_exponent = ((word.abs().to_bits() >> 52) & 0x7ff) as i32 - 1023;
                        let severe = matches!((ohmic, potential), (Some(a), Some(b))
                            if a.is_negative() != b.is_negative()
                            && a.exponent().max(b.exponent()) > word_exponent + CANCELLATION_GAP);
                        if severe {
                            self.certified_gradient_face(
                                salt[j],
                                salt[(j + 1) % salt.len()],
                                current,
                                spacing,
                                temperature,
                            )
                        } else {
                            Ok(word)
                        }
                    }
                    _ => self.certified_gradient_face(
                        salt[j],
                        salt[(j + 1) % salt.len()],
                        current,
                        spacing,
                        temperature,
                    ),
                }
            })
            .collect()
    }

    /// Loop resistance R' = Σ h/κ_j [Ω m²] with log-mean faces.
    ///
    /// Same inputs and parameter refusals as
    /// [`Self::potential_gradient_faces`]. Refuses an R' that overflows or
    /// rounds to zero (`Nonfinite`), or is indeterminate within the bounded
    /// log-mean refinement budget (`Indeterminate`).
    pub fn loop_resistance(
        &self,
        salt: &[f64],
        spacing: f64,
        temperature: f64,
    ) -> Result<f64, ElectrolyteError> {
        let resistance = self.resistance(salt, spacing, temperature)?;
        self.resistance_word(resistance, salt, spacing, temperature)
    }

    fn resistance_word(
        &self,
        resistance: Scaled,
        salt: &[f64],
        spacing: f64,
        temperature: f64,
    ) -> Result<f64, ElectrolyteError> {
        if let Ok(word) = resistance.round()
            && interior_normal(word)
        {
            return Ok(word);
        }
        match self.uniform_resistance_terms(salt, spacing, temperature) {
            Some((numerator, denominator)) => numerator.div_round(denominator).map_err(Into::into),
            None => {
                self.certified_loop_readout(salt, spacing, temperature, LoopReadout::Resistance)
            }
        }
    }

    /// Loop EMF 𝓔 = I R' `[V]` for an imposed current density I `[A/m²]`.
    ///
    /// Only the ohmic part remains: the diffusion potential cancels exactly
    /// around the ring. Galvanostatic readout; linear in I. When R' is a
    /// normal binary64, 𝓔 is I times that word, rounded once, so it equals
    /// `I * loop_resistance(..)` bit for bit when the product is safely normal.
    /// At a result range edge, 𝓔 uses the unrounded R'. Zero current
    /// gives zero; an 𝓔 certified to overflow or round to zero is refused.
    pub fn loop_emf(
        &self,
        salt: &[f64],
        current: f64,
        spacing: f64,
        temperature: f64,
    ) -> Result<f64, ElectrolyteError> {
        if !current.is_finite() {
            return Err(ElectrolyteError::Parameter("loop current"));
        }
        let resistance = self.resistance(salt, spacing, temperature)?;
        if current == 0.0 {
            return Ok(current);
        }
        if let Ok(word) = self.resistance_word(resistance, salt, spacing, temperature)
            && word.is_normal()
        {
            let rounded = ExactDyadic::word(current)
                .mul(ExactDyadic::word(word))
                .round();
            if let Ok(output) = rounded
                && interior_normal(output)
            {
                return Ok(output);
            }
        }
        if let Some((numerator, denominator)) =
            self.uniform_resistance_terms(salt, spacing, temperature)
        {
            return numerator
                .mul(ExactDyadic::word(current))
                .div_round(denominator)
                .map_err(Into::into);
        }
        let approximate = Scaled::new(current).mul(resistance).round();
        if let Ok(word) = approximate
            && interior_normal(word)
        {
            return Ok(word);
        }
        self.certified_loop_readout(salt, spacing, temperature, LoopReadout::Emf(current))
    }

    /// Loop current density I = 𝓔/R' `[A/m²]` for an imposed loop EMF `[V]`.
    ///
    /// Divides by the normal R' word when the quotient is safely normal, as
    /// [`Self::loop_emf`] multiplies by it. Zero EMF gives zero; an I that overflows or rounds
    /// to zero is refused. A nonuniform boundary that cannot be certified
    /// within the finite budget returns `Indeterminate`.
    pub fn loop_current(
        &self,
        salt: &[f64],
        emf: f64,
        spacing: f64,
        temperature: f64,
    ) -> Result<f64, ElectrolyteError> {
        if !emf.is_finite() {
            return Err(ElectrolyteError::Parameter("loop EMF"));
        }
        let resistance = self.resistance(salt, spacing, temperature)?;
        if emf == 0.0 {
            return Ok(emf);
        }
        if let Ok(word) = self.resistance_word(resistance, salt, spacing, temperature)
            && word.is_normal()
        {
            let rounded = ExactDyadic::word(emf).div_round(ExactDyadic::word(word));
            if let Ok(output) = rounded
                && interior_normal(output)
            {
                return Ok(output);
            }
        }
        if let Some((numerator, denominator)) =
            self.uniform_resistance_terms(salt, spacing, temperature)
        {
            return denominator
                .mul(ExactDyadic::word(emf))
                .div_round(numerator)
                .map_err(Into::into);
        }
        let approximate = Scaled::new(emf).div(resistance).round();
        if let Ok(word) = approximate
            && interior_normal(word)
        {
            return Ok(word);
        }
        self.certified_loop_readout(salt, spacing, temperature, LoopReadout::Current(emf))
    }

    /// Exact input-word R' numerator and denominator when every face mean
    /// is the same concentration word.
    fn uniform_resistance_terms(
        &self,
        salt: &[f64],
        spacing: f64,
        temperature: f64,
    ) -> Option<(ExactDyadic, ExactDyadic)> {
        let &concentration = salt.first()?;
        if !salt.iter().all(|&value| value == concentration) {
            return None;
        }
        let numerator = ExactDyadic::count(salt.len())
            .mul(ExactDyadic::word(spacing))
            .mul(ExactDyadic::word(GAS_CONSTANT))
            .mul(ExactDyadic::word(temperature));
        let denominator = ExactDyadic::word(FARADAY)
            .mul(ExactDyadic::word(FARADAY))
            .mul(self.exact_weight())
            .mul(ExactDyadic::word(concentration));
        Some((numerator, denominator))
    }

    fn exact_weight(&self) -> ExactDyadic {
        let term = |z: i32, nu: u32, diffusivity: f64| {
            let coefficient = z.unsigned_abs().pow(2) * nu;
            ExactDyadic::word(f64::from(coefficient)).mul(ExactDyadic::word(diffusivity))
        };
        term(self.z_plus, self.nu_plus, self.d_plus).add(term(
            self.z_minus,
            self.nu_minus,
            self.d_minus,
        ))
    }

    fn exact_gap(&self) -> ExactDyadic {
        ExactDyadic::word(f64::from(self.z_plus.unsigned_abs()))
            .mul(ExactDyadic::word(self.d_plus))
            .add(
                ExactDyadic::word(f64::from(self.z_minus.unsigned_abs()))
                    .mul(ExactDyadic::word(self.d_minus)),
            )
    }

    fn certify_face_conductivity(
        &self,
        a: f64,
        b: f64,
        temperature: f64,
    ) -> Result<(), ElectrolyteError> {
        let factor = ExactDyadic::word(FARADAY).rational()
            * ExactDyadic::word(FARADAY).rational()
            * self.exact_weight().rational()
            / (ExactDyadic::word(GAS_CONSTANT).rational()
                * ExactDyadic::word(temperature).rational());
        let classify = |low: BigRational, high: BigRational| {
            let lower = round_rational_status(&low);
            let upper = round_rational_status(&high);
            match lower {
                Err(crate::scaled::RangeRefusal::RoundedZero { .. }) => {
                    matches!(upper, Err(crate::scaled::RangeRefusal::RoundedZero { .. }))
                        .then_some(Err(ElectrolyteError::Parameter("face conductivity")))
                }
                _ => Some(Ok(())),
            }
        };
        let coarse_low = &factor * ExactDyadic::word(a.min(b)).rational();
        let coarse_high = &factor * ExactDyadic::word(a.max(b)).rational();
        if let Some(result) = classify(coarse_low, coarse_high) {
            return result;
        }
        for bits in [128, 256, 512, 1024] {
            let (reciprocal_low, reciprocal_high) = reciprocal_mean_bounds(a, b, bits)?;
            if let Some(result) = classify(&factor / reciprocal_high, &factor / reciprocal_low) {
                return result;
            }
        }
        Err(ElectrolyteError::Indeterminate)
    }

    /// Combine the rational coefficients before enclosing the face log.
    fn certified_gradient_face(
        &self,
        a: f64,
        b: f64,
        current: f64,
        spacing: f64,
        temperature: f64,
    ) -> Result<f64, ElectrolyteError> {
        let faraday = ExactDyadic::word(FARADAY).rational();
        let thermal =
            ExactDyadic::word(GAS_CONSTANT).rational() * ExactDyadic::word(temperature).rational();
        let weight = self.exact_weight().rational();
        let current = ExactDyadic::word(current).rational();
        if a == b {
            let gradient = -current * thermal
                / (faraday.clone() * faraday * weight * ExactDyadic::word(a).rational());
            return round_rational_status(&gradient).map_err(|_| ElectrolyteError::Nonfinite);
        }
        let concentration_difference = ExactDyadic::word(b).sub(ExactDyadic::word(a)).rational();
        let diffusivity_difference = ExactDyadic::word(self.d_plus)
            .sub(ExactDyadic::word(self.d_minus))
            .rational();
        let ohmic = current / (faraday.clone() * &faraday * weight * concentration_difference);
        let diffusion = diffusivity_difference
            / (faraday * self.exact_gap().rational() * ExactDyadic::word(spacing).rational());
        let coefficient = -thermal * (ohmic + diffusion);
        if coefficient == rational_integer(0) {
            return Ok(0.0);
        }
        for bits in [128, 256, 512, 1024] {
            let (low, high) = log_ratio_bounds(a, b, bits)?;
            let a = round_rational_status(&(&coefficient * low));
            let b = round_rational_status(&(&coefficient * high));
            if let Some(result) = same_rounding(a, b) {
                return result;
            }
        }
        Err(ElectrolyteError::Indeterminate)
    }

    /// Range classification from bounded log-mean reciprocals.
    fn certified_loop_readout(
        &self,
        salt: &[f64],
        spacing: f64,
        temperature: f64,
        readout: LoopReadout,
    ) -> Result<f64, ElectrolyteError> {
        if salt.len() > 64 {
            return Err(ElectrolyteError::Indeterminate);
        }
        let factor = ExactDyadic::word(spacing).rational()
            * ExactDyadic::word(GAS_CONSTANT).rational()
            * ExactDyadic::word(temperature).rational()
            / (ExactDyadic::word(FARADAY).rational()
                * ExactDyadic::word(FARADAY).rational()
                * self.exact_weight().rational());
        let mut coarse_low = rational_integer(0);
        let mut coarse_high = rational_integer(0);
        for j in 0..salt.len() {
            let (a, b) = (salt[j], salt[(j + 1) % salt.len()]);
            coarse_low += rational_integer(1) / ExactDyadic::word(a.max(b)).rational();
            coarse_high += rational_integer(1) / ExactDyadic::word(a.min(b)).rational();
        }
        let a = round_rational_status(&readout.apply(&(&factor * coarse_low)));
        let b = round_rational_status(&readout.apply(&(&factor * coarse_high)));
        if let Some(result) = same_rounding(a, b) {
            return result;
        }
        for bits in [128, 256, 512, 1024] {
            let mut low = rational_integer(0);
            let mut high = rational_integer(0);
            for j in 0..salt.len() {
                let (face_low, face_high) =
                    reciprocal_mean_bounds(salt[j], salt[(j + 1) % salt.len()], bits)?;
                low += face_low;
                high += face_high;
            }
            let (low, high) = (factor.clone() * low, factor.clone() * high);
            let a = round_rational_status(&readout.apply(&low));
            let b = round_rational_status(&readout.apply(&high));
            if let Some(result) = same_rounding(a, b) {
                return result;
            }
        }
        Err(ElectrolyteError::Indeterminate)
    }

    /// Unrounded R' = Σ h/κ_j.
    fn resistance(
        &self,
        salt: &[f64],
        spacing: f64,
        temperature: f64,
    ) -> Result<Scaled, ElectrolyteError> {
        let faces = self.faces(salt, 0.0, spacing, temperature)?;
        let spacing = Scaled::new(spacing);
        // A sum of positive terms is not zero.
        Scaled::total(
            faces
                .iter()
                .map(|face| Some(spacing.div(face.conductivity))),
        )
        .ok_or(ElectrolyteError::Nonfinite)
    }

    /// K = κ/c = (F²/RT) Σ z±² D± ν± [S m²/mol], unrounded.
    fn molar_conductivity(&self, temperature: f64) -> Result<Scaled, ElectrolyteError> {
        positive(temperature, "temperature")?;
        let (zp, za) = (
            f64::from(self.z_plus),
            f64::from(self.z_minus.unsigned_abs()),
        );
        let term = |z: f64, nu: u32, d: f64| Scaled::new(z * z * f64::from(nu)).mul(Scaled::new(d));
        // A sum of positive terms is not zero.
        let weight = Scaled::total([
            Some(term(zp, self.nu_plus, self.d_plus)),
            Some(term(za, self.nu_minus, self.d_minus)),
        ])
        .ok_or(ElectrolyteError::Nonfinite)?;
        let faraday = Scaled::new(FARADAY);
        Ok(faraday
            .mul(faraday)
            .mul(weight)
            .div(Scaled::new(GAS_CONSTANT).mul(Scaled::new(temperature))))
    }

    /// Log-mean faces. Shape and parameters before cells.
    fn faces(
        &self,
        salt: &[f64],
        current: f64,
        spacing: f64,
        temperature: f64,
    ) -> Result<Vec<Face>, ElectrolyteError> {
        if salt.len() < 3 {
            return Err(ElectrolyteError::Parameter("at least three periodic cells"));
        }
        if !current.is_finite() {
            return Err(ElectrolyteError::Parameter("loop current"));
        }
        positive(spacing, "cell spacing")?;
        let molar = self.molar_conductivity(temperature)?;
        for &value in salt {
            if !value.is_finite() {
                return Err(ElectrolyteError::Nonfinite);
            }
            if value <= 0.0 {
                return Err(ElectrolyteError::Parameter(
                    "electric readout needs positive salt in every cell",
                ));
            }
        }
        let cells = salt.len();
        let mut faces = Vec::with_capacity(cells);
        for j in 0..cells {
            let (left, right) = (salt[j], salt[(j + 1) % cells]);
            let log_ratio = log_ratio(left, right);
            // (right − left)/ln(right/left), with an exact difference.
            let mean = match Scaled::sum(right, -left) {
                Some(difference) if log_ratio != 0.0 => difference.div(Scaled::new(log_ratio)),
                _ => Scaled::new(left),
            };
            let conductivity = molar.mul(mean);
            // κ_j may overflow (R' and I/κ_j stay finite), not round to zero.
            if conductivity.exponent() <= -1060 {
                self.certify_face_conductivity(left, right, temperature)?;
            }
            faces.push(Face {
                log_ratio,
                conductivity,
            });
        }
        Ok(faces)
    }
}

struct Face {
    log_ratio: f64,
    conductivity: Scaled,
}

#[derive(Clone, Copy)]
enum LoopReadout {
    Resistance,
    Emf(f64),
    Current(f64),
}

impl LoopReadout {
    fn apply(self, resistance: &BigRational) -> BigRational {
        match self {
            Self::Resistance => resistance.clone(),
            Self::Emf(current) => ExactDyadic::word(current).rational() * resistance,
            Self::Current(emf) => ExactDyadic::word(emf).rational() / resistance,
        }
    }
}

fn rational_integer(value: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(value))
}

fn rational_power_two(exponent: i64) -> BigRational {
    if exponent >= 0 {
        BigRational::from_integer(BigInt::from(1_u8) << exponent as usize)
    } else {
        BigRational::new(
            BigInt::from(1_u8),
            BigInt::from(1_u8) << (-exponent) as usize,
        )
    }
}

/// Directed log bounds on [1, 2]. The positive atanh series has a geometric
/// tail, since (m-1)/(m+1) is at most 1/3.
fn unit_log_bounds(
    value: &BigRational,
    bits: usize,
) -> Result<(BigRational, BigRational), ElectrolyteError> {
    let one = rational_integer(1);
    let x = (value - &one) / (value + &one);
    if x == rational_integer(0) {
        return Ok((rational_integer(0), rational_integer(0)));
    }
    let x2 = &x * &x;
    let target = rational_power_two(-(bits as i64));
    let mut power = x;
    let mut partial = rational_integer(0);
    for n in 0..512 {
        partial += rational_integer(2) * &power / rational_integer(2 * n + 1);
        power *= &x2;
        let tail = rational_integer(2) * &power / rational_integer(2 * n + 3) / (&one - &x2);
        if tail <= target {
            let high = &partial + tail;
            return Ok((partial, high));
        }
    }
    Err(ElectrolyteError::Indeterminate)
}

/// Enclose ln(b/a) from exact positive binary64 inputs.
fn log_ratio_bounds(
    a: f64,
    b: f64,
    bits: usize,
) -> Result<(BigRational, BigRational), ElectrolyteError> {
    let a = ExactDyadic::word(a).rational();
    let b = ExactDyadic::word(b).rational();
    if a == b {
        return Ok((rational_integer(0), rational_integer(0)));
    }
    let ratio = &b / &a;
    let top = ratio.numer().magnitude().bits() as i64 - ratio.denom().magnitude().bits() as i64;
    let exponent = top - i64::from(ratio < rational_power_two(top));
    let normalized = ratio / rational_power_two(exponent);
    let (unit_low, unit_high) = unit_log_bounds(&normalized, bits)?;
    let (two_low, two_high) = unit_log_bounds(&rational_integer(2), bits)?;
    let multiplier = BigRational::from_integer(BigInt::from(exponent));
    Ok(if exponent >= 0 {
        (
            &multiplier * two_low + unit_low,
            multiplier * two_high + unit_high,
        )
    } else {
        (
            &multiplier * two_high + unit_low,
            multiplier * two_low + unit_high,
        )
    })
}

/// 1/log_mean(a,b) = ln(b/a)/(b-a), with exact binary64 inputs.
fn reciprocal_mean_bounds(
    a: f64,
    b: f64,
    bits: usize,
) -> Result<(BigRational, BigRational), ElectrolyteError> {
    if a == b {
        let reciprocal = rational_integer(1) / ExactDyadic::word(a).rational();
        return Ok((reciprocal.clone(), reciprocal));
    }
    let (log_low, log_high) = log_ratio_bounds(a, b, bits)?;
    let (a, b) = (
        ExactDyadic::word(a).rational(),
        ExactDyadic::word(b).rational(),
    );
    let difference = b - a;
    if difference > rational_integer(0) {
        Ok((log_low / &difference, log_high / difference))
    } else {
        Ok((log_high / &difference, log_low / difference))
    }
}

/// ln(b/a) for positive finite a, b; exactly 0 only when a = b.
///
/// Uses ln_1p((b − a)/a) near 1, where b − a is exact (Sterbenz).
fn log_ratio(a: f64, b: f64) -> f64 {
    if a == b {
        return 0.0;
    }
    let quotient = b / a;
    if quotient.is_finite() && quotient.is_normal() {
        if (0.5..=2.0).contains(&quotient) {
            ((b - a) / a).ln_1p()
        } else {
            quotient.ln()
        }
    } else {
        b.ln() - a.ln()
    }
}

/// Bernoulli function B(s) = s/(e^s − 1), B(0) = 1.
///
/// Five branches: s = 0 gives 1; |s| < 1e-8 gives 1 − s/2; |s| ≤ 36.8
/// gives s/expm1(s); s > 36.8 gives (s e^{−s/2}) e^{−s/2}; s < −36.8 gives
/// −s. The split exponent avoids a subnormal e^{−s} for 708.4 < s < 715.
/// Relative error ≤ 2.7u on normal outputs; B is subnormal for s > 715.
/// For s > 751.8, B rounds to zero and is refused (`Nonfinite`). Refuses a
/// nonfinite argument.
pub fn bernoulli(s: f64) -> Result<f64, ElectrolyteError> {
    if !s.is_finite() {
        return Err(ElectrolyteError::Nonfinite);
    }
    match bernoulli_word(s) {
        0.0 => Err(ElectrolyteError::Nonfinite),
        value => Ok(value),
    }
}

/// The five branches of [`bernoulli`]; 0 where B rounds to zero.
fn bernoulli_word(s: f64) -> f64 {
    if s == 0.0 {
        1.0
    } else if s.abs() < SERIES_LIMIT {
        1.0 - 0.5 * s
    } else if s > EXPONENT_LIMIT {
        let half = (-0.5 * s).exp();
        (s * half) * half
    } else if s < -EXPONENT_LIMIT {
        -s
    } else {
        s / s.exp_m1()
    }
}

/// Scharfetter–Gummel flux from the left cell to the right cell.
///
/// F = (D/h) [B(Δψ) c_L − B(−Δψ) c_R], with Δψ the dimensionless
/// potential jump z f (φ_R − φ_L) of this species. F = 0 when
/// c_R = c_L e^{−Δψ}. At Δψ = 0 the words equal (D/h) c_L − (D/h) c_R.
/// Refuses a negative or nonfinite D, a nonpositive spacing and a
/// nonfinite concentration or jump.
///
/// Ordinary range: if D/h, B(±Δψ), (D/h) B(±Δψ) and both terms are normal
/// words (or exact zeros from a zero factor), and the final difference is
/// safely inside the normal range, F is that binary64 evaluation. Otherwise,
/// for example D/h out of range or a jump
/// |Δψ| > 708, the fallback evaluates an enclosure of the flux from exact
/// input words. The ordinary path is within a few ulps of the gross flux
/// |T_L| + |T_R|. A flux that
/// overflows or rounds to zero is refused (`Nonfinite`). At a range boundary,
/// the fallback keeps D, h and both concentrations as exact input words and
/// uses B(−s) = B(s) + s to retain the small decaying term. It bounds the
/// exponential with directed integer arithmetic and returns `Indeterminate`
/// if its finite refinement budget cannot certify the rounded result. At
/// zero jump it rounds the exact rational D(c_L − c_R)/h.
pub fn scharfetter_gummel_flux(
    diffusivity: f64,
    spacing: f64,
    c_left: f64,
    c_right: f64,
    delta_psi: f64,
) -> Result<f64, ElectrolyteError> {
    if !diffusivity.is_finite() || diffusivity < 0.0 {
        return Err(ElectrolyteError::Parameter("diffusivity"));
    }
    positive(spacing, "cell spacing")?;
    if !c_left.is_finite() || !c_right.is_finite() || !delta_psi.is_finite() {
        return Err(ElectrolyteError::Nonfinite);
    }
    let rate = diffusivity / spacing;
    let (b_forward, b_backward) = (bernoulli_word(delta_psi), bernoulli_word(-delta_psi));
    let (forward, backward) = (rate * b_forward, rate * b_backward);
    let (left, right) = (forward * c_left, backward * c_right);
    // A zero is kept only when a factor is exactly zero, not by underflow.
    let ordinary = (rate.is_normal() || diffusivity == 0.0)
        && b_forward.is_normal()
        && b_backward.is_normal()
        && (forward.is_normal() || rate == 0.0)
        && (backward.is_normal() || rate == 0.0)
        && (left.is_normal() || forward == 0.0 || c_left == 0.0)
        && (right.is_normal() || backward == 0.0 || c_right == 0.0);
    if ordinary {
        let flux = left - right;
        let largest_term = left.abs().max(right.abs());
        if (interior_normal(flux) && flux.abs() > largest_term * 2f64.powi(-40))
            || (left == 0.0 && right == 0.0)
        {
            return Ok(flux);
        }
        if interior_normal(flux) && delta_psi != 0.0 {
            return certified_sg_boundary(diffusivity, spacing, c_left, c_right, delta_psi);
        }
    }
    if diffusivity == 0.0 {
        return Ok(0.0);
    }
    if delta_psi == 0.0 {
        return ExactDyadic::word(diffusivity)
            .mul(ExactDyadic::word(c_left).sub(ExactDyadic::word(c_right)))
            .div_round(ExactDyadic::word(spacing))
            .map_err(Into::into);
    }
    certified_sg_boundary(diffusivity, spacing, c_left, c_right, delta_psi)
}

/// A positive rational bound for B(|s|), kept as a dyadic numerator over
/// an unsigned integer denominator.
struct BernoulliBound {
    numerator: ExactDyadic,
    denominator: BigUint,
}

fn certified_sg_boundary(
    diffusivity: f64,
    spacing: f64,
    c_left: f64,
    c_right: f64,
    jump: f64,
) -> Result<f64, ElectrolyteError> {
    let difference = ExactDyadic::word(c_left).sub(ExactDyadic::word(c_right));
    let drift = if jump > 0.0 {
        ExactDyadic::word(-jump).mul(ExactDyadic::word(c_right))
    } else {
        ExactDyadic::word(-jump).mul(ExactDyadic::word(c_left))
    };
    let evaluate = |bound: BernoulliBound| {
        diffusivity_boundary(
            ExactDyadic::word(diffusivity),
            ExactDyadic::word(spacing),
            difference.clone(),
            drift.clone(),
            bound,
        )
    };
    let t = jump.abs();
    if t > 8192.0 {
        let pure_decay = drift.is_zero() && !difference.is_zero();
        let floor = t.floor().min(1_000_000.0) as i64;
        let lower = if t <= 1_000_000.0 {
            // e < 4, so B(t) > t·2^(-2⌈t⌉).
            ExactDyadic::word(t).shift(-2 * t.ceil() as i64)
        } else {
            ExactDyadic::word(0.0)
        };
        let lower = BernoulliBound {
            numerator: lower,
            denominator: BigUint::from(1_u8),
        };
        // e > 2 and 1/(1-e^-t) < 2 for t > 1.
        let upper = BernoulliBound {
            numerator: ExactDyadic::word(t).shift(1 - floor),
            denominator: BigUint::from(1_u8),
        };
        let left = evaluate(lower);
        let right = evaluate(upper);
        if pure_decay && matches!(right, Err(crate::scaled::RangeRefusal::RoundedZero { .. })) {
            return Err(ElectrolyteError::Nonfinite);
        }
        return agree_rounding(left, right);
    }
    for bits in [128, 256, 512, 1024, 2048, 4096] {
        let (exp_low, exp_high) = exp_fixed_bounds(t, bits)?;
        let unit = BigUint::from(1_u8) << bits;
        if exp_low <= unit {
            continue;
        }
        let numerator = ExactDyadic::word(t).shift(bits as i64);
        let lower = BernoulliBound {
            numerator: numerator.clone(),
            denominator: exp_high - &unit,
        };
        let upper = BernoulliBound {
            numerator,
            denominator: exp_low - &unit,
        };
        if let Some(value) = same_rounding(evaluate(lower), evaluate(upper)) {
            return value;
        }
    }
    Err(ElectrolyteError::Indeterminate)
}

fn diffusivity_boundary(
    diffusivity: ExactDyadic,
    spacing: ExactDyadic,
    difference: ExactDyadic,
    drift: ExactDyadic,
    bound: BernoulliBound,
) -> Result<f64, crate::scaled::RangeRefusal> {
    diffusivity
        .mul(
            bound
                .numerator
                .mul(difference)
                .add(drift.mul_unsigned(&bound.denominator)),
        )
        .div_round_status(spacing.mul_unsigned(&bound.denominator))
}

fn same_rounding(
    lower: Result<f64, crate::scaled::RangeRefusal>,
    upper: Result<f64, crate::scaled::RangeRefusal>,
) -> Option<Result<f64, ElectrolyteError>> {
    match (lower, upper) {
        (Ok(a), Ok(b)) if a.to_bits() == b.to_bits() => Some(Ok(a)),
        (Err(a), Err(b)) if a == b => Some(Err(ElectrolyteError::Nonfinite)),
        _ => None,
    }
}

fn agree_rounding(
    lower: Result<f64, crate::scaled::RangeRefusal>,
    upper: Result<f64, crate::scaled::RangeRefusal>,
) -> Result<f64, ElectrolyteError> {
    same_rounding(lower, upper).unwrap_or(Err(ElectrolyteError::Indeterminate))
}

/// Directed fixed-point bounds on exp(t), with t reduced into (0, 1/2].
/// The omitted positive Taylor tail is at most twice its first term.
fn exp_fixed_bounds(t: f64, bits: usize) -> Result<(BigUint, BigUint), ElectrolyteError> {
    let mut reduced = t;
    let mut squares = 0;
    while reduced > 0.5 {
        reduced *= 0.5;
        squares += 1;
    }
    let (mantissa, exponent) = ExactDyadic::word(reduced).positive_parts();
    let shift = usize::try_from(-exponent).expect("positive reduced dyadic has negative exponent");
    let mut power = BigUint::from(1_u8);
    let mut factorial = BigUint::from(1_u8);
    let mut terms = 0;
    // The exact tail bound must be below one fixed-point unit. The cap
    // bounds both CPU work and temporary integer size.
    for n in 1..=512_usize {
        power *= &mantissa;
        factorial *= n;
        if (&power << (bits + 1)) <= (&factorial << (shift * n)) {
            terms = n - 1;
            break;
        }
    }
    if terms == 0 && (&mantissa << (bits + 1)) > (BigUint::from(1_u8) << shift) {
        return Err(ElectrolyteError::Indeterminate);
    }
    let mut factorial_total = BigUint::from(1_u8);
    for n in 1..=terms {
        factorial_total *= n;
    }
    let denominator = &factorial_total << (shift * terms);
    let mut sum = BigUint::from(0_u8);
    let mut term_power = BigUint::from(1_u8);
    let mut term_factorial = BigUint::from(1_u8);
    for n in 0..=terms {
        if n > 0 {
            term_power *= &mantissa;
            term_factorial *= n;
        }
        sum += (&term_power * (&factorial_total / &term_factorial)) << (shift * (terms - n));
    }
    let mut low = (&sum << bits) / denominator;
    let mut high = &low + BigUint::from(2_u8);
    for _ in 0..squares {
        low = (&low * &low) >> bits;
        let high_squared = &high * &high;
        high = (high_squared + (&(BigUint::from(1_u8) << bits) - BigUint::from(1_u8))) >> bits;
    }
    Ok((low, high))
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn finite(x: f64) -> Result<f64, ElectrolyteError> {
    if x.is_finite() {
        Ok(x)
    } else {
        Err(ElectrolyteError::Nonfinite)
    }
}

/// A word with room for the accumulated rounding error at both range ends.
fn interior_normal(x: f64) -> bool {
    x.is_normal() && x.abs() > 2.0 * f64::MIN_POSITIVE && x.abs() < 0.5 * f64::MAX
}
