use helena::{Error, Pcm, Result};
use helena_dsp::{FrameSpec, SpectralLadder};
use helena_eval::{ReconstructionResponsiveness, SpectralDistance};
use helena_infer::VaeDecodeAttribution;

use crate::reports::{
    ReconstructionResponsivenessReport, SpectralReport, VaeCarrierProjectionResponsivenessReport,
    VaeFilmCounterfactualResponsivenessReport,
};

pub(super) fn spectral_metrics(
    original: &Pcm,
    reconstruction: &Pcm,
) -> Result<Option<SpectralReport>> {
    let Some(ladder) = fitting_ladder(original.frames()) else {
        return Ok(None);
    };
    let windows = ladder.rungs().iter().map(|r| r.window().get()).collect();
    let distance = SpectralDistance::measure(original, reconstruction, &ladder)?;
    Ok(Some(SpectralReport::new(&distance, windows)))
}

fn fitting_ladder(frames: usize) -> Option<SpectralLadder> {
    let rungs: Vec<FrameSpec> = SpectralLadder::standard()
        .rungs()
        .iter()
        .copied()
        .filter(|r| r.window().get() <= frames)
        .collect();
    SpectralLadder::new(rungs).ok()
}

pub(in crate::commands) fn reconstruction_responsiveness(
    originals: &[Pcm],
    reconstructions: &[Pcm],
) -> Result<Option<ReconstructionResponsivenessReport>> {
    if originals.len() < 2 {
        return Ok(None);
    }
    let min_frames = originals.iter().map(Pcm::frames).min().unwrap_or(0);
    let Some(ladder) = fitting_ladder(min_frames) else {
        return Ok(None);
    };
    Ok(Some(
        ReconstructionResponsiveness::measure(originals, reconstructions, &ladder)?.into(),
    ))
}

pub(in crate::commands::vae_reconstruct) fn film_counterfactual_responsiveness(
    originals: &[Pcm],
    attributions: &[VaeDecodeAttribution],
) -> Result<Option<VaeFilmCounterfactualResponsivenessReport>> {
    let counterfactuals = attributions
        .iter()
        .map(FilmCounterfactualWaveforms::try_from)
        .collect::<Result<Vec<_>>>()?;
    film_counterfactual_responsiveness_from_waveforms(originals, &counterfactuals)
}

pub(in crate::commands::vae_reconstruct) fn carrier_projection_responsiveness(
    originals: &[Pcm],
    attributions: &[VaeDecodeAttribution],
) -> Result<Option<VaeCarrierProjectionResponsivenessReport>> {
    if originals.len() != attributions.len() {
        return Err(Error::validation(format!(
            "carrier projection responsiveness has {} original(s) and {} attribution(s)",
            originals.len(),
            attributions.len()
        )));
    }
    let weight_only = attributions
        .iter()
        .map(|attribution| attribution.carrier_projection().weight_only().clone())
        .collect::<Vec<_>>();
    let centered_weight_only = attributions
        .iter()
        .map(|attribution| {
            attribution
                .carrier_projection()
                .temporally_centered_weight_only()
                .clone()
        })
        .collect::<Vec<_>>();
    let bias_only = attributions
        .iter()
        .map(|attribution| attribution.carrier_projection().bias_only().clone())
        .collect::<Vec<_>>();
    let weight_only = reconstruction_responsiveness(originals, &weight_only)?;
    let temporally_centered_weight_only =
        reconstruction_responsiveness(originals, &centered_weight_only)?;
    let bias_only = reconstruction_responsiveness(originals, &bias_only)?;
    if weight_only.is_none() && temporally_centered_weight_only.is_none() && bias_only.is_none() {
        return Ok(None);
    }
    Ok(Some(VaeCarrierProjectionResponsivenessReport {
        weight_only,
        temporally_centered_weight_only,
        bias_only,
    }))
}

#[derive(Clone, Copy)]
enum FilmCounterfactualWaveforms<'a> {
    Disabled,
    InputFilm {
        identity: &'a Pcm,
        zero_conditioning: &'a Pcm,
    },
    BodyFilm {
        identity: &'a Pcm,
        zero_conditioning: &'a Pcm,
    },
}

impl<'a> TryFrom<&'a VaeDecodeAttribution> for FilmCounterfactualWaveforms<'a> {
    type Error = Error;

    fn try_from(attribution: &'a VaeDecodeAttribution) -> Result<Self> {
        match (attribution.input_film(), attribution.body_film()) {
            (None, None) => Ok(Self::Disabled),
            (Some(input_film), None) => Ok(Self::InputFilm {
                identity: input_film.waveform_without_input_film(),
                zero_conditioning: input_film.waveform_with_zero_conditioning(),
            }),
            (None, Some(body_film)) => Ok(Self::BodyFilm {
                identity: body_film.waveform_without_body_film(),
                zero_conditioning: body_film.waveform_with_zero_conditioning(),
            }),
            (Some(_), Some(_)) => Err(Error::validation(
                "input- and body-FiLM responsiveness attribution cannot coexist",
            )),
        }
    }
}

fn film_counterfactual_responsiveness_from_waveforms(
    originals: &[Pcm],
    counterfactuals: &[FilmCounterfactualWaveforms<'_>],
) -> Result<Option<VaeFilmCounterfactualResponsivenessReport>> {
    if originals.len() != counterfactuals.len() {
        return Err(Error::validation(format!(
            "FiLM responsiveness has {} original(s) and {} counterfactual(s)",
            originals.len(),
            counterfactuals.len()
        )));
    }
    let Some(first) = counterfactuals.first() else {
        return Ok(None);
    };
    match first {
        FilmCounterfactualWaveforms::Disabled => {
            if counterfactuals.iter().any(|counterfactual| {
                !matches!(counterfactual, FilmCounterfactualWaveforms::Disabled)
            }) {
                return Err(Error::validation(
                    "FiLM responsiveness attribution is inconsistent across reconstructions",
                ));
            }
            Ok(None)
        }
        FilmCounterfactualWaveforms::InputFilm { .. } => {
            let mut identity = Vec::with_capacity(counterfactuals.len());
            let mut zero_conditioning = Vec::with_capacity(counterfactuals.len());
            for counterfactual in counterfactuals {
                let FilmCounterfactualWaveforms::InputFilm {
                    identity: item_identity,
                    zero_conditioning: item_zero,
                } = counterfactual
                else {
                    return Err(Error::validation(
                        "input-FiLM responsiveness attribution is inconsistent across reconstructions",
                    ));
                };
                identity.push((*item_identity).clone());
                zero_conditioning.push((*item_zero).clone());
            }
            Ok(Some(VaeFilmCounterfactualResponsivenessReport::InputFilm {
                identity: reconstruction_responsiveness(originals, &identity)?,
                zero_conditioning: reconstruction_responsiveness(originals, &zero_conditioning)?,
            }))
        }
        FilmCounterfactualWaveforms::BodyFilm { .. } => {
            let mut identity = Vec::with_capacity(counterfactuals.len());
            let mut zero_conditioning = Vec::with_capacity(counterfactuals.len());
            for counterfactual in counterfactuals {
                let FilmCounterfactualWaveforms::BodyFilm {
                    identity: item_identity,
                    zero_conditioning: item_zero,
                } = counterfactual
                else {
                    return Err(Error::validation(
                        "body-FiLM responsiveness attribution is inconsistent across reconstructions",
                    ));
                };
                identity.push((*item_identity).clone());
                zero_conditioning.push((*item_zero).clone());
            }
            Ok(Some(VaeFilmCounterfactualResponsivenessReport::BodyFilm {
                identity: reconstruction_responsiveness(originals, &identity)?,
                zero_conditioning: reconstruction_responsiveness(originals, &zero_conditioning)?,
            }))
        }
    }
}

#[cfg(test)]
mod tests;
