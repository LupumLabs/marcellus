use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::{HAAR_BANDS, HaarNormalization};

use super::{CodeIdentity, HaarMacroPriorSourceIdentity, HaarMacroPriorTokenDiagnostics};
use crate::detail::band::validate_placement;
use crate::detail::probe::{pack_band_blocks, unpack_band_blocks};
use crate::detail::{
    BandSignalSet, FactorizedPhysicalHaarToken, HighBand, HighMidBand, LowBand, LowMidBand,
    OwnedBandTensor,
};

/// Squared physical-unit smoothing floor used by the energy distance.
pub const HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED: f32 = 1e-12;

/// One deterministic prediction over an exact normalized physical Haar token.
pub struct HaarMacroPhysicalPrediction {
    pub(super) location: Tensor<3>,
    pub(super) output: CodeIdentity,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
}

/// One deterministic bounded factorized physical prediction.
pub struct HaarMacroFactorizedPhysicalPrediction {
    pub(super) token: FactorizedPhysicalHaarToken,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
}

/// One stochastic physical sample carrying its exact context identity.
pub struct HaarMacroPredictedStochasticPhysicalToken {
    pub(super) bands: BandSignalSet,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
}

/// One physical token carrying the exact prior-context checkpoint identity.
pub struct HaarMacroPredictedPhysicalToken {
    pub(super) bands: BandSignalSet,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
}

/// One factorized physical token carrying its exact prior-context identity.
pub struct HaarMacroPredictedFactorizedPhysicalToken {
    token: FactorizedPhysicalHaarToken,
    source_identity: HaarMacroPriorSourceIdentity,
}

impl HaarMacroPhysicalPrediction {
    /// Return the deterministic location as a source-branded physical token.
    pub fn mean(self) -> Result<HaarMacroPredictedPhysicalToken> {
        Ok(HaarMacroPredictedPhysicalToken {
            bands: repack_physical(self.output, self.location)?,
            source_identity: self.source_identity,
        })
    }

    /// Emit the physical mean and synchronize its normalized RMS error.
    pub fn diagnose(
        self,
        target: BandSignalSet,
    ) -> Result<(
        HaarMacroPredictedPhysicalToken,
        HaarMacroPriorTokenDiagnostics,
    )> {
        self.validate_target(&target)?;
        let (_, target) = pack_physical(target)?;
        let values = (target - self.location.clone())
            .square()
            .mean()
            .sqrt()
            .reshape([1])
            .try_into_data()
            .map_err(burn::tensor::TensorReadError::from)
            .and_then(|data| data.try_into_vec::<f32>().map_err(Into::into))
            .map_err(|error| {
                Error::validation(format!("invalid physical macro prior diagnostic: {error}"))
            })?;
        let [error] = values.as_slice() else {
            return Err(Error::validation(
                "physical macro prior diagnostic must contain one value",
            ));
        };
        if !error.is_finite() {
            return Err(Error::validation(
                "physical macro prior diagnostic must be finite",
            ));
        }
        Ok((
            self.mean()?,
            HaarMacroPriorTokenDiagnostics::deterministic(*error),
        ))
    }

    fn validate_target(&self, target: &BandSignalSet) -> Result<()> {
        let identity = physical_identity(target)?;
        if identity.config != self.output.config
            || identity.original_len != self.output.original_len
            || identity.normalization != self.output.normalization
            || identity.batch != self.output.batch
            || identity.frames != self.output.frames
        {
            return Err(Error::validation(
                "physical macro prior target does not match the predicted token identity",
            ));
        }
        validate_placement(
            &self.location,
            target.low().tensor(),
            "physical macro prior and target",
        )
    }
}

impl HaarMacroFactorizedPhysicalPrediction {
    /// Emit the composed token while retaining its causal-source identity.
    pub fn mean(self) -> HaarMacroPredictedFactorizedPhysicalToken {
        HaarMacroPredictedFactorizedPhysicalToken {
            token: self.token,
            source_identity: self.source_identity,
        }
    }

    /// Emit the normalized physical token and synchronize its RMS error.
    pub fn diagnose(
        self,
        target: BandSignalSet,
        normalization: &HaarNormalization,
    ) -> Result<(
        HaarMacroPredictedFactorizedPhysicalToken,
        HaarMacroPriorTokenDiagnostics,
    )> {
        let prediction = self.mean();
        let normalized = prediction.normalized(normalization)?;
        let diagnostics = deterministic_physical_diagnostics(&normalized, target)?;
        Ok((prediction, diagnostics))
    }
}

/// One normalized physical-token diagnostic shared by every physical topology.
pub(super) fn deterministic_physical_diagnostics(
    predicted: &BandSignalSet,
    target: BandSignalSet,
) -> Result<HaarMacroPriorTokenDiagnostics> {
    let predicted_identity = physical_identity(predicted)?;
    let target_identity = physical_identity(&target)?;
    if predicted_identity.config != target_identity.config
        || predicted_identity.original_len != target_identity.original_len
        || predicted_identity.normalization != target_identity.normalization
        || predicted_identity.batch != target_identity.batch
        || predicted_identity.frames != target_identity.frames
    {
        return Err(Error::validation(
            "factorized physical target does not match the predicted token identity",
        ));
    }
    validate_placement(
        predicted.low().tensor(),
        target.low().tensor(),
        "physical prediction and target",
    )?;
    let (_, predicted) = pack_physical(predicted.clone())?;
    let (_, target) = pack_physical(target)?;
    let values = (target - predicted)
        .square()
        .mean()
        .sqrt()
        .reshape([1])
        .try_into_data()
        .map_err(burn::tensor::TensorReadError::from)
        .and_then(|data| data.try_into_vec::<f32>().map_err(Into::into))
        .map_err(|error| {
            Error::validation(format!(
                "invalid factorized macro prior diagnostic: {error}"
            ))
        })?;
    let [error] = values.as_slice() else {
        return Err(Error::validation(
            "factorized macro prior diagnostic must contain one value",
        ));
    };
    if !error.is_finite() {
        return Err(Error::validation(
            "factorized macro prior diagnostic must be finite",
        ));
    }
    Ok(HaarMacroPriorTokenDiagnostics::deterministic(*error))
}

impl HaarMacroPredictedFactorizedPhysicalToken {
    /// Exact trained attention checkpoint that conditioned this token.
    pub const fn source_identity(&self) -> HaarMacroPriorSourceIdentity {
        self.source_identity
    }

    /// Consume the provenance wrapper at the physical-objective boundary.
    pub fn into_token(self) -> FactorizedPhysicalHaarToken {
        self.token
    }

    /// Borrow the composed denormalized physical token.
    pub const fn token(&self) -> &FactorizedPhysicalHaarToken {
        &self.token
    }

    /// Derive the source-matched normalized feedback token.
    pub fn normalized(&self, normalization: &HaarNormalization) -> Result<BandSignalSet> {
        self.token.normalized(normalization)
    }

    /// Normalize the composed token for the authenticated feedback encoder.
    pub fn into_normalized(
        self,
        normalization: &HaarNormalization,
    ) -> Result<HaarMacroPredictedPhysicalToken> {
        Ok(HaarMacroPredictedPhysicalToken {
            bands: self.token.into_normalized(normalization)?,
            source_identity: self.source_identity,
        })
    }
}

impl HaarMacroPredictedPhysicalToken {
    /// Exact trained attention checkpoint that conditioned this token.
    pub const fn source_identity(&self) -> HaarMacroPriorSourceIdentity {
        self.source_identity
    }

    /// Borrow the predicted normalized physical bands with their prior identity.
    pub const fn bands(&self) -> &BandSignalSet {
        &self.bands
    }

    /// Consume the provenance wrapper at an explicit physical composition boundary.
    pub fn into_bands(self) -> BandSignalSet {
        self.bands
    }
}

impl HaarMacroPredictedStochasticPhysicalToken {
    /// Exact trained attention checkpoint that conditioned this sample.
    pub const fn source_identity(&self) -> HaarMacroPriorSourceIdentity {
        self.source_identity
    }

    /// Borrow the bounded normalized physical sample.
    pub const fn bands(&self) -> &BandSignalSet {
        &self.bands
    }

    /// Consume the sample at an explicit physical composition boundary.
    pub fn into_bands(self) -> BandSignalSet {
        self.bands
    }

    /// Diagnose this sample against one identity-matched physical target.
    pub fn diagnose(self, target: BandSignalSet) -> Result<(Self, HaarMacroPriorTokenDiagnostics)> {
        let diagnostics = deterministic_physical_diagnostics(&self.bands, target)?;
        Ok((self, diagnostics))
    }
}

pub(super) fn pack_physical(bands: BandSignalSet) -> Result<(CodeIdentity, Tensor<3>)> {
    let identity = physical_identity(&bands)?;
    Ok((
        identity,
        Tensor::cat(
            vec![
                pack_band_blocks(bands.low.into_tensor()),
                pack_band_blocks(bands.low_mid.into_tensor()),
                pack_band_blocks(bands.high_mid.into_tensor()),
                pack_band_blocks(bands.high.into_tensor()),
            ],
            1,
        ),
    ))
}

pub(super) fn physical_identity(bands: &BandSignalSet) -> Result<CodeIdentity> {
    let config = crate::detail::HaarDetailProbeConfig::four_channel_v1();
    let frames = config.code_frames(bands.original_len())?;
    Ok(CodeIdentity {
        config,
        original_len: bands.original_len(),
        normalization: bands.normalization(),
        batch: bands.batch(),
        frames,
    })
}

/// Smoothed RMS distance in denormalized physical Haar units.
pub fn physical_haar_energy_distance(
    left: &BandSignalSet,
    right: &BandSignalSet,
    normalization: &HaarNormalization,
) -> Result<Tensor<1>> {
    let left_identity = physical_identity(left)?;
    let right_identity = physical_identity(right)?;
    if left_identity.config != right_identity.config
        || left_identity.original_len != right_identity.original_len
        || left_identity.normalization != normalization.fingerprint()
        || right_identity.normalization != normalization.fingerprint()
        || left_identity.batch != right_identity.batch
        || left_identity.frames != right_identity.frames
    {
        return Err(Error::validation(
            "physical Haar energy-distance inputs do not share one identity",
        ));
    }
    validate_placement(
        left.low().tensor(),
        right.low().tensor(),
        "physical energy-distance inputs",
    )?;
    let left = [
        left.low().tensor().clone(),
        left.low_mid().tensor().clone(),
        left.high_mid().tensor().clone(),
        left.high().tensor().clone(),
    ];
    let right = [
        right.low().tensor().clone(),
        right.low_mid().tensor().clone(),
        right.high_mid().tensor().clone(),
        right.high().tensor().clone(),
    ];
    Ok(physical_haar_energy_distance_tensors(
        &left,
        &right,
        normalization,
    ))
}

fn physical_haar_energy_distance_tensors(
    left: &[Tensor<3>; HAAR_BANDS],
    right: &[Tensor<3>; HAAR_BANDS],
    normalization: &HaarNormalization,
) -> Tensor<1> {
    let bands = [
        helena_dsp::HaarBand::Low,
        helena_dsp::HaarBand::LowMid,
        helena_dsp::HaarBand::HighMid,
        helena_dsp::HaarBand::High,
    ];
    let terms = std::array::from_fn::<_, HAAR_BANDS, _>(|index| {
        (left[index].clone() - right[index].clone())
            .square()
            .mean()
            .mul_scalar(normalization.band(bands[index]).scale().powi(2) / HAAR_BANDS as f64)
            .reshape([1])
    });
    let mean_square = terms[0].clone() + terms[1].clone() + terms[2].clone() + terms[3].clone();
    let epsilon_squared = f64::from(HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED);
    mean_square
        .add_scalar(epsilon_squared)
        .sqrt()
        .sub_scalar(epsilon_squared.sqrt())
}

pub(super) fn slice_physical_tokens(
    bands: BandSignalSet,
    start_token: usize,
    tokens: usize,
) -> Result<BandSignalSet> {
    if tokens == 0 {
        return Err(Error::validation(
            "physical macro slice must contain at least one token",
        ));
    }
    let token_samples =
        super::super::HaarMacroAttentionConfig::macro_64x1024_v1().token_waveform_samples();
    let frames_per_token = token_samples / helena_dsp::HAAR_DECIMATION;
    let start = start_token
        .checked_mul(frames_per_token)
        .ok_or_else(|| Error::validation("physical macro slice offset overflows usize"))?;
    let frames = tokens
        .checked_mul(frames_per_token)
        .ok_or_else(|| Error::validation("physical macro slice extent overflows usize"))?;
    let end = start
        .checked_add(frames)
        .ok_or_else(|| Error::validation("physical macro slice end overflows usize"))?;
    if end > bands.frames() {
        return Err(Error::validation(format!(
            "physical macro slice ends at frame {end} but the source has {}",
            bands.frames()
        )));
    }
    let original_len = tokens
        .checked_mul(token_samples)
        .ok_or_else(|| Error::validation("physical macro slice samples overflow usize"))?;
    BandSignalSet::new(
        original_len,
        bands.normalization,
        OwnedBandTensor::new(bands.low.into_tensor().narrow(2, start, frames)),
        OwnedBandTensor::new(bands.low_mid.into_tensor().narrow(2, start, frames)),
        OwnedBandTensor::new(bands.high_mid.into_tensor().narrow(2, start, frames)),
        OwnedBandTensor::new(bands.high.into_tensor().narrow(2, start, frames)),
    )
}

pub(super) fn repack_physical(identity: CodeIdentity, packed: Tensor<3>) -> Result<BandSignalSet> {
    let channels = identity.config.code_channels();
    let expected = [identity.batch, 4 * channels, identity.frames];
    if packed.dims() != expected {
        return Err(Error::shape(expected.to_vec(), packed.dims().to_vec()));
    }
    BandSignalSet::new(
        identity.original_len,
        identity.normalization,
        OwnedBandTensor::<LowBand>::new(unpack_band_blocks(packed.clone().narrow(1, 0, channels))),
        OwnedBandTensor::<LowMidBand>::new(unpack_band_blocks(
            packed.clone().narrow(1, channels, channels),
        )),
        OwnedBandTensor::<HighMidBand>::new(unpack_band_blocks(packed.clone().narrow(
            1,
            2 * channels,
            channels,
        ))),
        OwnedBandTensor::<HighBand>::new(unpack_band_blocks(packed.narrow(
            1,
            3 * channels,
            channels,
        ))),
    )
}
