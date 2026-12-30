use helena::{ChannelLayout, Error, Pcm, Result, SampleRate};
use helena_dsp::{HAAR_BANDS, HaarBand, HaarBands, HaarFilterbank};
use helena_model::HaarMacroPriorTopology;

use crate::reports::{
    HaarMacroPriorOracleBandReport, HaarMacroPriorOracleGainShapeReport, HaarMacroPriorOracleScope,
};

const BANDS: [HaarBand; HAAR_BANDS] = [
    HaarBand::Low,
    HaarBand::LowMid,
    HaarBand::HighMid,
    HaarBand::High,
];

pub(super) struct DirectPhysicalOracleDiagnostics {
    report: HaarMacroPriorOracleGainShapeReport,
    controls: [OracleControl; 3],
}

pub(super) struct OracleControl {
    name: &'static str,
    definition: &'static str,
    residuals: Vec<Pcm>,
}

impl DirectPhysicalOracleDiagnostics {
    pub(super) fn controls(&self) -> &[OracleControl; 3] {
        &self.controls
    }

    pub(super) fn into_report(self) -> HaarMacroPriorOracleGainShapeReport {
        self.report
    }
}

impl OracleControl {
    pub(super) const fn name(&self) -> &'static str {
        self.name
    }

    pub(super) const fn definition(&self) -> &'static str {
        self.definition
    }

    pub(super) fn residuals(&self) -> &[Pcm] {
        &self.residuals
    }
}

pub(super) fn direct_physical_oracle_diagnostics(
    topology: HaarMacroPriorTopology,
    targets: &[Pcm],
    predictions: &[Pcm],
    token_samples: usize,
) -> Result<Option<DirectPhysicalOracleDiagnostics>> {
    if topology != HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1 {
        return Ok(None);
    }
    compute_direct_physical_oracle_diagnostics(targets, predictions, token_samples).map(Some)
}

fn compute_direct_physical_oracle_diagnostics(
    targets: &[Pcm],
    predictions: &[Pcm],
    token_samples: usize,
) -> Result<DirectPhysicalOracleDiagnostics> {
    if targets.is_empty() || targets.len() != predictions.len() || token_samples == 0 {
        return Err(Error::validation(
            "direct physical oracle needs matching nonempty sets and a nonzero token size",
        ));
    }
    let pairs = targets
        .iter()
        .zip(predictions)
        .map(|(target, prediction)| AnalyzedPair::new(target, prediction, token_samples))
        .collect::<Result<Vec<_>>>()?;
    let layout = pairs[0].layout;
    let tokens_per_excerpt = pairs[0].tokens.len();
    if pairs
        .iter()
        .any(|pair| pair.layout != layout || pair.tokens.len() != tokens_per_excerpt)
    {
        return Err(Error::validation(
            "direct physical oracle excerpts must share layout and token count",
        ));
    }
    let mut stats = std::array::from_fn(|_| BandStats::default());
    for pair in &pairs {
        pair.accumulate(&mut stats)?;
    }
    let mut oracle_gain = Vec::new();
    let mut predicted_gain_oracle_shape = Vec::new();
    let mut oracle_gain_predicted_shape = Vec::new();
    oracle_gain
        .try_reserve_exact(pairs.len())
        .map_err(allocation_error)?;
    predicted_gain_oracle_shape
        .try_reserve_exact(pairs.len())
        .map_err(allocation_error)?;
    oracle_gain_predicted_shape
        .try_reserve_exact(pairs.len())
        .map_err(allocation_error)?;
    for pair in &pairs {
        let [gain, gain_with_oracle_shape, oracle_gain_with_shape] = pair.synthesize()?;
        oracle_gain.push(gain);
        predicted_gain_oracle_shape.push(gain_with_oracle_shape);
        oracle_gain_predicted_shape.push(oracle_gain_with_shape);
    }
    Ok(DirectPhysicalOracleDiagnostics {
        report: HaarMacroPriorOracleGainShapeReport {
            scope: HaarMacroPriorOracleScope::TeacherForcedTokenBand,
            excerpts: pairs.len(),
            channels: layout.channels(),
            tokens_per_excerpt,
            token_samples,
            bands: BANDS
                .into_iter()
                .enumerate()
                .map(|(index, band)| stats[index].report(band))
                .collect::<Result<Vec<_>>>()?,
        },
        controls: [
            OracleControl {
                name: "teacher_forced_oracle_band_gain",
                definition: "teacher-forced direct physical prediction with one target-informed nonnegative least-squares gain per token and Haar band",
                residuals: oracle_gain,
            },
            OracleControl {
                name: "teacher_forced_predicted_gain_oracle_shape",
                definition: "teacher-forced per-token predicted band RMS applied to the target-informed unit-RMS band shape",
                residuals: predicted_gain_oracle_shape,
            },
            OracleControl {
                name: "teacher_forced_oracle_gain_predicted_shape",
                definition: "teacher-forced target-informed per-token band RMS applied to the predicted unit-RMS band shape",
                residuals: oracle_gain_predicted_shape,
            },
        ],
    })
}

fn allocation_error(error: std::collections::TryReserveError) -> Error {
    Error::validation(format!(
        "cannot allocate direct physical oracle outputs: {error}"
    ))
}

#[derive(Default)]
struct BandStats {
    coefficients: u64,
    tokens: usize,
    zero_target_tokens: usize,
    zero_prediction_tokens: usize,
    target_squared: f64,
    predicted_squared: f64,
    dot: f64,
    gain_sum: f64,
    gain_minimum: f64,
    gain_maximum: f64,
}

impl BandStats {
    fn push(&mut self, moments: BandMoments) -> Result<()> {
        self.coefficients = self
            .coefficients
            .checked_add(moments.coefficients)
            .ok_or_else(|| {
                Error::validation("direct physical oracle coefficient count overflow")
            })?;
        self.tokens = self
            .tokens
            .checked_add(1)
            .ok_or_else(|| Error::validation("direct physical oracle token count overflow"))?;
        self.target_squared += moments.target_squared;
        self.predicted_squared += moments.predicted_squared;
        self.dot += moments.dot;
        let gain = moments.nonnegative_gain();
        self.zero_target_tokens += usize::from(moments.target_squared == 0.0);
        self.zero_prediction_tokens += usize::from(moments.predicted_squared == 0.0);
        self.gain_sum += gain;
        if self.tokens == 1 {
            self.gain_minimum = gain;
            self.gain_maximum = gain;
        } else {
            self.gain_minimum = self.gain_minimum.min(gain);
            self.gain_maximum = self.gain_maximum.max(gain);
        }
        Ok(())
    }

    fn report(&self, band: HaarBand) -> Result<HaarMacroPriorOracleBandReport> {
        if self.coefficients == 0 || self.tokens == 0 {
            return Err(Error::validation(
                "direct physical oracle band has no observations",
            ));
        }
        let denominator = self.coefficients as f64;
        let target_rms = (self.target_squared / denominator).sqrt();
        let predicted_rms = (self.predicted_squared / denominator).sqrt();
        Ok(HaarMacroPriorOracleBandReport {
            band,
            coefficients: self.coefficients,
            target_rms,
            predicted_rms,
            predicted_to_target_rms_ratio: (target_rms > 0.0).then_some(predicted_rms / target_rms),
            cosine_similarity: (self.target_squared > 0.0 && self.predicted_squared > 0.0)
                .then_some(self.dot / (self.target_squared * self.predicted_squared).sqrt()),
            oracle_gain_mean: self.gain_sum / self.tokens as f64,
            oracle_gain_minimum: self.gain_minimum,
            oracle_gain_maximum: self.gain_maximum,
            zero_target_tokens: self.zero_target_tokens,
            zero_prediction_tokens: self.zero_prediction_tokens,
        })
    }
}

#[derive(Clone, Copy, Default)]
struct BandMoments {
    coefficients: u64,
    target_squared: f64,
    predicted_squared: f64,
    dot: f64,
}

impl BandMoments {
    fn push(&mut self, target: &[f32], prediction: &[f32]) -> Result<()> {
        if target.len() != prediction.len() {
            return Err(Error::shape(vec![target.len()], vec![prediction.len()]));
        }
        self.coefficients = self
            .coefficients
            .checked_add(target.len() as u64)
            .ok_or_else(|| {
                Error::validation("direct physical oracle coefficient count overflow")
            })?;
        for (&target, &prediction) in target.iter().zip(prediction) {
            let target = f64::from(target);
            let prediction = f64::from(prediction);
            self.target_squared += target * target;
            self.predicted_squared += prediction * prediction;
            self.dot += target * prediction;
        }
        Ok(())
    }

    fn nonnegative_gain(self) -> f64 {
        if self.predicted_squared == 0.0 {
            0.0
        } else {
            (self.dot / self.predicted_squared).max(0.0)
        }
    }

    fn target_rms(self) -> f64 {
        (self.target_squared / self.coefficients as f64).sqrt()
    }

    fn predicted_rms(self) -> f64 {
        (self.predicted_squared / self.coefficients as f64).sqrt()
    }
}

struct AnalyzedPair {
    rate: SampleRate,
    layout: ChannelLayout,
    tokens: Vec<AnalyzedToken>,
}

struct AnalyzedToken {
    channels: Vec<AnalyzedChannelPair>,
}

struct AnalyzedChannelPair {
    target: HaarBands,
    prediction: HaarBands,
}

impl AnalyzedPair {
    fn new(target: &Pcm, prediction: &Pcm, token_samples: usize) -> Result<Self> {
        if target.rate() != prediction.rate()
            || target.layout() != prediction.layout()
            || target.frames() != prediction.frames()
            || target.frames() == 0
            || !target.frames().is_multiple_of(token_samples)
        {
            return Err(Error::validation(
                "direct physical oracle target and prediction token shapes differ",
            ));
        }
        let target_channels = deinterleave(target);
        let prediction_channels = deinterleave(prediction);
        let token_count = target.frames() / token_samples;
        let tokens = (0..token_count)
            .map(|token| {
                let start = token * token_samples;
                let end = start + token_samples;
                AnalyzedToken {
                    channels: target_channels
                        .iter()
                        .zip(&prediction_channels)
                        .map(|(target, prediction)| AnalyzedChannelPair {
                            target: HaarFilterbank::analyze(&target[start..end]),
                            prediction: HaarFilterbank::analyze(&prediction[start..end]),
                        })
                        .collect(),
                }
            })
            .collect();
        Ok(Self {
            rate: target.rate(),
            layout: target.layout(),
            tokens,
        })
    }

    fn accumulate(&self, stats: &mut [BandStats; HAAR_BANDS]) -> Result<()> {
        for token in &self.tokens {
            for (index, band) in BANDS.into_iter().enumerate() {
                stats[index].push(token.moments(band)?)?;
            }
        }
        Ok(())
    }

    fn synthesize(&self) -> Result<[Pcm; 3]> {
        let channels = self.layout.channels();
        let mut output: [Vec<Vec<f32>>; 3] =
            std::array::from_fn(|_| (0..channels).map(|_| Vec::new()).collect());
        for token in &self.tokens {
            let synthesized = token.synthesize()?;
            for variant in 0..output.len() {
                for channel in 0..channels {
                    output[variant][channel].extend_from_slice(&synthesized[variant][channel]);
                }
            }
        }
        let [
            oracle_gain,
            predicted_gain_oracle_shape,
            oracle_gain_predicted_shape,
        ] = output;
        Ok([
            interleave(self.rate, self.layout, oracle_gain)?,
            interleave(self.rate, self.layout, predicted_gain_oracle_shape)?,
            interleave(self.rate, self.layout, oracle_gain_predicted_shape)?,
        ])
    }
}

impl AnalyzedToken {
    fn moments(&self, band: HaarBand) -> Result<BandMoments> {
        let mut moments = BandMoments::default();
        for channel in &self.channels {
            moments.push(channel.target.band(band), channel.prediction.band(band))?;
        }
        if moments.coefficients == 0 {
            return Err(Error::validation(
                "direct physical oracle token band has no coefficients",
            ));
        }
        Ok(moments)
    }

    fn synthesize(&self) -> Result<[Vec<Vec<f32>>; 3]> {
        let channels = self.channels.len();
        let mut bands: [Vec<[Vec<f32>; HAAR_BANDS]>; 3] = std::array::from_fn(|_| {
            (0..channels)
                .map(|_| std::array::from_fn(|_| Vec::new()))
                .collect()
        });
        for (band_index, band) in BANDS.into_iter().enumerate() {
            let moments = self.moments(band)?;
            let target_rms = moments.target_rms();
            let prediction_rms = moments.predicted_rms();
            for (channel_index, channel) in self.channels.iter().enumerate() {
                let target = channel.target.band(band);
                let prediction = channel.prediction.band(band);
                bands[0][channel_index][band_index] =
                    scale(prediction, moments.nonnegative_gain())?;
                bands[1][channel_index][band_index] = if target_rms == 0.0 {
                    vec![0.0; target.len()]
                } else {
                    scale(target, prediction_rms / target_rms)?
                };
                bands[2][channel_index][band_index] = if prediction_rms == 0.0 {
                    vec![0.0; prediction.len()]
                } else {
                    scale(prediction, target_rms / prediction_rms)?
                };
            }
        }
        let original_len = self.channels[0].target.original_len();
        let mut output: [Vec<Vec<f32>>; 3] = std::array::from_fn(|_| Vec::new());
        for (variant_index, variant) in bands.into_iter().enumerate() {
            output[variant_index] = variant
                .into_iter()
                .map(|bands| synthesize_bands(original_len, bands))
                .collect::<Result<Vec<_>>>()?;
        }
        Ok(output)
    }
}

fn deinterleave(pcm: &Pcm) -> Vec<Vec<f32>> {
    let channels = pcm.channels();
    (0..channels)
        .map(|channel| {
            pcm.samples()
                .iter()
                .skip(channel)
                .step_by(channels)
                .copied()
                .collect()
        })
        .collect()
}

fn scale(values: &[f32], gain: f64) -> Result<Vec<f32>> {
    values
        .iter()
        .map(|&value| {
            let scaled = f64::from(value) * gain;
            if !scaled.is_finite() || scaled.abs() > f64::from(f32::MAX) {
                return Err(Error::validation(
                    "direct physical oracle produced a non-finite coefficient",
                ));
            }
            Ok(scaled as f32)
        })
        .collect()
}

fn synthesize_bands(original_len: usize, bands: [Vec<f32>; HAAR_BANDS]) -> Result<Vec<f32>> {
    let bands = HaarBands::new(original_len, bands)
        .map_err(|error| Error::validation(format!("direct physical oracle bands: {error}")))?;
    Ok(HaarFilterbank::synthesize(&bands))
}

fn interleave(rate: SampleRate, layout: ChannelLayout, channels: Vec<Vec<f32>>) -> Result<Pcm> {
    if channels.len() != layout.channels()
        || channels.is_empty()
        || channels
            .iter()
            .any(|channel| channel.len() != channels[0].len())
    {
        return Err(Error::validation(
            "direct physical oracle synthesized inconsistent channels",
        ));
    }
    let sample_count = channels[0]
        .len()
        .checked_mul(channels.len())
        .ok_or_else(|| Error::validation("direct physical oracle sample count overflow"))?;
    let mut samples = Vec::new();
    samples
        .try_reserve_exact(sample_count)
        .map_err(allocation_error)?;
    for frame in 0..channels[0].len() {
        for channel in &channels {
            samples.push(channel[frame]);
        }
    }
    Pcm::new(rate, layout, samples)
}

#[cfg(test)]
mod tests;
