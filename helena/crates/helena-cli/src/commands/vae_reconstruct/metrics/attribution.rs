use helena::{Error, Pcm, Result};
use helena_infer::{VaeBoundedLatentSkipCounterfactual, VaeDecodeAttribution};

use crate::reports::{
    VaeBoundedLatentSkipAttributionReport, VaeBoundedLatentSkipCounterfactualReport,
    VaeBoundedLatentSkipGainReport, VaeBoundedLatentSkipProjectionDecompositionReport,
    VaeCarrierProjectionAttributionReport, VaeDecoderAttributionReport,
    VaeDecoderBodyFilmAttributionReport, VaeDecoderBodyFilmModulationReport,
    VaeDecoderInputFilmAttributionReport, VaeDecoderInputFilmModulationReport,
    VaeEnergyEnvelopeReport, VaeFilmValueStatsReport, VaeLatentSkipAttributionReport,
};

use super::reconstruction::finite_ratio;

pub(in crate::commands::vae_reconstruct) fn decoder_attribution_report(
    attribution: &VaeDecodeAttribution,
) -> Result<VaeDecoderAttributionReport> {
    let waveform = attribution.waveform();
    let carrier = attribution.carrier();
    ensure_same_shape(waveform, carrier, "carrier")?;
    if let Some(fine_detail) = attribution.fine_detail() {
        ensure_same_shape(waveform, fine_detail, "fine_detail")?;
    }

    let waveform_rms = pcm_rms(waveform);
    let carrier_rms = pcm_rms(carrier);
    let carrier_projection = attribution.carrier_projection();
    let weight_only = carrier_projection.weight_only();
    let centered_weight_only = carrier_projection.temporally_centered_weight_only();
    let bias_only = carrier_projection.bias_only();
    for (label, component) in [
        ("carrier_weight_only", weight_only),
        (
            "carrier_temporally_centered_weight_only",
            centered_weight_only,
        ),
        ("carrier_bias_only", bias_only),
    ] {
        ensure_same_shape(waveform, component, label)?;
    }
    let weight_only_rms = pcm_rms(weight_only);
    let centered_weight_only_rms = pcm_rms(centered_weight_only);
    let bias_only_rms = pcm_rms(bias_only);
    let fine_detail_rms = attribution.fine_detail().map(pcm_rms);
    let latent_skip = attribution
        .latent_skip()
        .map(|latent_skip| -> Result<VaeLatentSkipAttributionReport> {
            let without_skip = latent_skip.fine_detail_without_latent_skip();
            let effect = latent_skip.effect();
            ensure_same_shape(waveform, without_skip, "fine_detail_without_latent_skip")?;
            ensure_same_shape(waveform, effect, "latent_skip_effect")?;
            let without_skip_rms = pcm_rms(without_skip);
            let effect_rms = pcm_rms(effect);
            let bounded = latent_skip
                .bounded()
                .map(|bounded| -> Result<VaeBoundedLatentSkipAttributionReport> {
                    let maximum = bounded_counterfactual_report(
                        waveform,
                        bounded.positive_maximum_effect(),
                        bounded.negative_maximum_effect(),
                        effect_rms,
                        "latent_skip",
                    )?;
                    let projection_decomposition = bounded
                        .projection_decomposition()
                        .map(|decomposition| -> Result<_> {
                            Ok(VaeBoundedLatentSkipProjectionDecompositionReport {
                                weight_only: bounded_counterfactual_component_report(
                                    waveform,
                                    decomposition.weight_only(),
                                    effect_rms,
                                    "weight_only_latent_skip",
                                )?,
                                temporally_centered_weight_only:
                                    bounded_counterfactual_component_report(
                                        waveform,
                                        decomposition.temporally_centered_weight_only(),
                                        effect_rms,
                                        "temporally_centered_weight_only_latent_skip",
                                    )?,
                                bias_only: bounded_counterfactual_component_report(
                                    waveform,
                                    decomposition.bias_only(),
                                    effect_rms,
                                    "bias_only_latent_skip",
                                )?,
                            })
                        })
                        .transpose()?;
                    let gain = bounded.gain();
                    Ok(VaeBoundedLatentSkipAttributionReport {
                        gain: VaeBoundedLatentSkipGainReport {
                            maximum_absolute: gain.maximum_absolute(),
                            effective: gain.effective(),
                            absolute_fraction_of_maximum: gain.absolute_fraction_of_maximum(),
                        },
                        positive_maximum_effect_rms: maximum.positive_maximum_effect_rms,
                        positive_maximum_effect_to_effect_rms_ratio: maximum
                            .positive_maximum_effect_to_effect_rms_ratio,
                        negative_maximum_effect_rms: maximum.negative_maximum_effect_rms,
                        negative_maximum_effect_to_effect_rms_ratio: maximum
                            .negative_maximum_effect_to_effect_rms_ratio,
                        projection_decomposition,
                    })
                })
                .transpose()?;
            Ok(VaeLatentSkipAttributionReport {
                fine_detail_without_latent_skip_rms: without_skip_rms,
                fine_detail_without_latent_skip_to_waveform_rms_ratio: finite_ratio(
                    without_skip_rms,
                    waveform_rms,
                ),
                effect_rms,
                effect_to_waveform_rms_ratio: finite_ratio(effect_rms, waveform_rms),
                effect_to_fine_detail_rms_ratio: fine_detail_rms
                    .and_then(|fine_detail_rms| finite_ratio(effect_rms, fine_detail_rms)),
                bounded,
            })
        })
        .transpose()?;
    let input_film = attribution
        .input_film()
        .map(
            |input_film| -> Result<VaeDecoderInputFilmAttributionReport> {
                let without = input_film.waveform_without_input_film();
                let with_zero = input_film.waveform_with_zero_conditioning();
                let total = input_film.total_effect();
                let zero = input_film.zero_conditioning_effect();
                let feature = input_film.feature_effect();
                for (label, component) in [
                    ("waveform_without_input_film", without),
                    ("waveform_with_zero_conditioning", with_zero),
                    ("input_film_total_effect", total),
                    ("input_film_zero_conditioning_effect", zero),
                    ("input_film_feature_effect", feature),
                ] {
                    ensure_same_shape(waveform, component, label)?;
                }
                let without_rms = pcm_rms(without);
                let with_zero_rms = pcm_rms(with_zero);
                let total_rms = pcm_rms(total);
                let zero_rms = pcm_rms(zero);
                let feature_rms = pcm_rms(feature);
                let modulation = input_film.modulation();
                Ok(VaeDecoderInputFilmAttributionReport {
                    waveform_without_input_film_rms: without_rms,
                    waveform_without_input_film_to_waveform_rms_ratio: finite_ratio(
                        without_rms,
                        waveform_rms,
                    ),
                    waveform_with_zero_conditioning_rms: with_zero_rms,
                    waveform_with_zero_conditioning_to_waveform_rms_ratio: finite_ratio(
                        with_zero_rms,
                        waveform_rms,
                    ),
                    total_effect_rms: total_rms,
                    total_effect_to_waveform_rms_ratio: finite_ratio(total_rms, waveform_rms),
                    zero_conditioning_effect_rms: zero_rms,
                    zero_conditioning_effect_to_waveform_rms_ratio: finite_ratio(
                        zero_rms,
                        waveform_rms,
                    ),
                    zero_conditioning_effect_to_total_effect_rms_ratio: finite_ratio(
                        zero_rms, total_rms,
                    ),
                    feature_effect_rms: feature_rms,
                    feature_effect_to_waveform_rms_ratio: finite_ratio(feature_rms, waveform_rms),
                    feature_effect_to_total_effect_rms_ratio: finite_ratio(feature_rms, total_rms),
                    effect_additive_residual_rms: pcm_additive_residual_rms(total, zero, feature),
                    modulation: VaeDecoderInputFilmModulationReport {
                        latent_dim: modulation.latent_dim(),
                        frames: modulation.frames(),
                        scale_delta: VaeFilmValueStatsReport::from(modulation.scale_delta()),
                        shift: VaeFilmValueStatsReport::from(modulation.shift()),
                        zero_conditioning_scale_delta: VaeFilmValueStatsReport::from(
                            modulation.zero_conditioning_scale_delta(),
                        ),
                        zero_conditioning_shift: VaeFilmValueStatsReport::from(
                            modulation.zero_conditioning_shift(),
                        ),
                        feature_scale_delta: VaeFilmValueStatsReport::from(
                            modulation.feature_scale_delta(),
                        ),
                        feature_shift: VaeFilmValueStatsReport::from(modulation.feature_shift()),
                    },
                })
            },
        )
        .transpose()?;
    let body_film = attribution
        .body_film()
        .map(|body_film| -> Result<VaeDecoderBodyFilmAttributionReport> {
            let without = body_film.waveform_without_body_film();
            let with_zero = body_film.waveform_with_zero_conditioning();
            let total = body_film.total_effect();
            let zero = body_film.zero_conditioning_effect();
            let feature = body_film.feature_effect();
            for (label, component) in [
                ("waveform_without_body_film", without),
                ("waveform_with_zero_conditioning", with_zero),
                ("body_film_total_effect", total),
                ("body_film_zero_conditioning_effect", zero),
                ("body_film_feature_effect", feature),
            ] {
                ensure_same_shape(waveform, component, label)?;
            }
            let without_rms = pcm_rms(without);
            let with_zero_rms = pcm_rms(with_zero);
            let total_rms = pcm_rms(total);
            let zero_rms = pcm_rms(zero);
            let feature_rms = pcm_rms(feature);
            let modulation = body_film.modulation();
            Ok(VaeDecoderBodyFilmAttributionReport {
                waveform_without_body_film_rms: without_rms,
                waveform_without_body_film_to_waveform_rms_ratio: finite_ratio(
                    without_rms,
                    waveform_rms,
                ),
                waveform_with_zero_conditioning_rms: with_zero_rms,
                waveform_with_zero_conditioning_to_waveform_rms_ratio: finite_ratio(
                    with_zero_rms,
                    waveform_rms,
                ),
                total_effect_rms: total_rms,
                total_effect_to_waveform_rms_ratio: finite_ratio(total_rms, waveform_rms),
                zero_conditioning_effect_rms: zero_rms,
                zero_conditioning_effect_to_waveform_rms_ratio: finite_ratio(
                    zero_rms,
                    waveform_rms,
                ),
                zero_conditioning_effect_to_total_effect_rms_ratio: finite_ratio(
                    zero_rms, total_rms,
                ),
                feature_effect_rms: feature_rms,
                feature_effect_to_waveform_rms_ratio: finite_ratio(feature_rms, waveform_rms),
                feature_effect_to_total_effect_rms_ratio: finite_ratio(feature_rms, total_rms),
                effect_additive_residual_rms: pcm_additive_residual_rms(total, zero, feature),
                modulation: VaeDecoderBodyFilmModulationReport {
                    body_channels: modulation.body_channels(),
                    frames: modulation.frames(),
                    scale_delta: VaeFilmValueStatsReport::from(modulation.scale_delta()),
                    shift: VaeFilmValueStatsReport::from(modulation.shift()),
                    zero_conditioning_scale_delta: VaeFilmValueStatsReport::from(
                        modulation.zero_conditioning_scale_delta(),
                    ),
                    zero_conditioning_shift: VaeFilmValueStatsReport::from(
                        modulation.zero_conditioning_shift(),
                    ),
                    feature_scale_delta: VaeFilmValueStatsReport::from(
                        modulation.feature_scale_delta(),
                    ),
                    feature_shift: VaeFilmValueStatsReport::from(modulation.feature_shift()),
                },
            })
        })
        .transpose()?;
    Ok(VaeDecoderAttributionReport {
        waveform_rms,
        carrier_rms,
        carrier_to_waveform_rms_ratio: finite_ratio(carrier_rms, waveform_rms),
        carrier_projection: VaeCarrierProjectionAttributionReport {
            weight_only_rms,
            weight_only_to_carrier_rms_ratio: finite_ratio(weight_only_rms, carrier_rms),
            temporally_centered_weight_only_rms: centered_weight_only_rms,
            temporally_centered_weight_only_to_carrier_rms_ratio: finite_ratio(
                centered_weight_only_rms,
                carrier_rms,
            ),
            bias_only_rms,
            bias_only_to_carrier_rms_ratio: finite_ratio(bias_only_rms, carrier_rms),
        },
        fine_detail_rms,
        fine_detail_to_waveform_rms_ratio: fine_detail_rms
            .and_then(|rms| finite_ratio(rms, waveform_rms)),
        latent_skip,
        input_film,
        body_film,
        additive_residual_rms: additive_residual_rms(attribution),
        energy_envelope: attribution
            .energy_envelope()
            .map(VaeEnergyEnvelopeReport::from),
    })
}

fn pcm_additive_residual_rms(total: &Pcm, left: &Pcm, right: &Pcm) -> f64 {
    let sum_squares = total
        .samples()
        .iter()
        .zip(left.samples())
        .zip(right.samples())
        .map(|((&total, &left), &right)| {
            let residual = f64::from(total) - f64::from(left) - f64::from(right);
            residual * residual
        })
        .sum::<f64>();
    (sum_squares / total.samples().len().max(1) as f64).sqrt()
}

fn bounded_counterfactual_component_report(
    waveform: &Pcm,
    counterfactual: &VaeBoundedLatentSkipCounterfactual,
    effect_rms: f64,
    label: &str,
) -> Result<VaeBoundedLatentSkipCounterfactualReport> {
    bounded_counterfactual_report(
        waveform,
        counterfactual.positive_maximum_effect(),
        counterfactual.negative_maximum_effect(),
        effect_rms,
        label,
    )
}

fn bounded_counterfactual_report(
    waveform: &Pcm,
    positive: &Pcm,
    negative: &Pcm,
    effect_rms: f64,
    label: &str,
) -> Result<VaeBoundedLatentSkipCounterfactualReport> {
    ensure_same_shape(
        waveform,
        positive,
        &format!("positive_maximum_{label}_effect"),
    )?;
    ensure_same_shape(
        waveform,
        negative,
        &format!("negative_maximum_{label}_effect"),
    )?;
    let positive_rms = pcm_rms(positive);
    let negative_rms = pcm_rms(negative);
    Ok(VaeBoundedLatentSkipCounterfactualReport {
        positive_maximum_effect_rms: positive_rms,
        positive_maximum_effect_to_effect_rms_ratio: finite_ratio(positive_rms, effect_rms),
        negative_maximum_effect_rms: negative_rms,
        negative_maximum_effect_to_effect_rms_ratio: finite_ratio(negative_rms, effect_rms),
    })
}

fn ensure_same_shape(waveform: &Pcm, component: &Pcm, label: &str) -> Result<()> {
    if waveform.rate() != component.rate()
        || waveform.channels() != component.channels()
        || waveform.frames() != component.frames()
    {
        return Err(Error::validation(format!(
            "VAE decoder attribution {label} shape must match the final waveform"
        )));
    }
    Ok(())
}

fn pcm_rms(pcm: &Pcm) -> f64 {
    let sum_sq = pcm
        .samples()
        .iter()
        .map(|&sample| {
            let sample = f64::from(sample);
            sample * sample
        })
        .sum::<f64>();
    (sum_sq / pcm.samples().len().max(1) as f64).sqrt()
}

fn additive_residual_rms(attribution: &VaeDecodeAttribution) -> f64 {
    let fine_detail = attribution.fine_detail();
    let sum_sq = attribution
        .waveform()
        .samples()
        .iter()
        .zip(attribution.carrier().samples())
        .enumerate()
        .map(|(index, (&waveform, &carrier))| {
            let fine_detail = fine_detail.map_or(0.0, |pcm| f64::from(pcm.samples()[index]));
            let residual = f64::from(waveform) - f64::from(carrier) - fine_detail;
            residual * residual
        })
        .sum::<f64>();
    (sum_sq / attribution.waveform().samples().len().max(1) as f64).sqrt()
}
