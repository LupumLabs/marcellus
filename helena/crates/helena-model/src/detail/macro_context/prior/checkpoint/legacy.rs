use helena::{Fingerprint, Result, SchemaVersion};
use serde::Deserialize;
#[cfg(test)]
use serde::Serialize;

use crate::checkpoint::CheckpointMeta;
use crate::detail::macro_context::prior::{HaarMacroPriorConfig, HaarMacroPriorObjectiveProfile};

use super::{HaarMacroPriorCheckpointMeta, HaarMacroPriorSource};

pub(super) const HAAR_MACRO_PRIOR_V11_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(11);
pub(super) const HAAR_MACRO_PRIOR_V10_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(10);
pub(super) const HAAR_MACRO_PRIOR_V9_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(9);
pub(super) const HAAR_MACRO_PRIOR_V8_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(8);
pub(super) const HAAR_MACRO_PRIOR_V7_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(7);
pub(super) const HAAR_MACRO_PRIOR_V6_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(6);
pub(super) const HAAR_MACRO_PRIOR_PREVIOUS_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(5);
pub(super) const HAAR_MACRO_PRIOR_V4_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(4);
pub(super) const HAAR_MACRO_PRIOR_V3_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(3);
pub(super) const HAAR_MACRO_PRIOR_V2_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(2);
pub(super) const HAAR_MACRO_PRIOR_LEGACY_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(1);

pub(super) fn supported_schema_versions(current: SchemaVersion) -> String {
    format!(
        "{HAAR_MACRO_PRIOR_LEGACY_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V2_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V3_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V4_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_PREVIOUS_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V6_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V7_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V8_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V9_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V10_SIDECAR_SCHEMA}, {HAAR_MACRO_PRIOR_V11_SIDECAR_SCHEMA}, or {current}"
    )
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV1 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV1,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV1 {
    pub(super) topology: HaarMacroPriorTopologyV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV1 {
    Gaussian64V1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV2 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV2,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV3 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV3,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV4 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV3,
    pub(super) objective: HaarMacroPriorObjectiveProfileV4,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV5 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV3,
    pub(super) objective: HaarMacroPriorObjectiveProfileV5,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV6 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV6,
    pub(super) objective: HaarMacroPriorObjectiveProfileV6,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV7 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV7,
    pub(super) objective: HaarMacroPriorObjectiveProfileV7,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV8 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV8,
    pub(super) objective: HaarMacroPriorObjectiveProfileV8,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV9 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV9,
    pub(super) objective: HaarMacroPriorObjectiveProfileV9,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV10 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV10,
    pub(super) objective: HaarMacroPriorObjectiveProfileV10,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorCheckpointMetaV11 {
    pub(super) provenance: CheckpointMeta,
    pub(super) weights: Fingerprint,
    pub(super) config: HaarMacroPriorConfigV11,
    pub(super) objective: HaarMacroPriorObjectiveProfileV11,
    pub(super) source: HaarMacroPriorSource,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV11 {
    pub(super) topology: HaarMacroPriorTopologyV11,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV11 {
    Gaussian64V1,
    DeterministicLocation64V1,
    DeterministicLocationMlp256V1,
    DeterministicPhysicalHaarMlp256V1,
    DeterministicFactorizedPhysicalHaarMlp256V1,
    StochasticPhysicalHaarEnergyMlp256V1,
    StochasticPhysicalHaarEnergyMlp256Cap64V1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorObjectiveProfileV11 {
    GaussianNllV1,
    CodeMseV1,
    DecodedPhysicalMseV1,
    DeployedOneStepPhysicalMseV1,
    DirectPhysicalHaarMseV1,
    FactorizedPhysicalHaarMseV1,
    PhysicalHaarEnergyScoreV1,
    PhysicalHaarEnergyVariogramScoreV1,
    PhysicalHaarEnergyFirstDifferenceScoreV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV10 {
    pub(super) topology: HaarMacroPriorTopologyV10,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV10 {
    Gaussian64V1,
    DeterministicLocation64V1,
    DeterministicLocationMlp256V1,
    DeterministicPhysicalHaarMlp256V1,
    DeterministicFactorizedPhysicalHaarMlp256V1,
    StochasticPhysicalHaarEnergyMlp256V1,
    StochasticPhysicalHaarEnergyMlp256Cap64V1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorObjectiveProfileV10 {
    GaussianNllV1,
    CodeMseV1,
    DecodedPhysicalMseV1,
    DeployedOneStepPhysicalMseV1,
    DirectPhysicalHaarMseV1,
    FactorizedPhysicalHaarMseV1,
    PhysicalHaarEnergyScoreV1,
    PhysicalHaarEnergyVariogramScoreV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV9 {
    pub(super) topology: HaarMacroPriorTopologyV9,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV9 {
    Gaussian64V1,
    DeterministicLocation64V1,
    DeterministicLocationMlp256V1,
    DeterministicPhysicalHaarMlp256V1,
    DeterministicFactorizedPhysicalHaarMlp256V1,
    StochasticPhysicalHaarEnergyMlp256V1,
    StochasticPhysicalHaarEnergyMlp256Cap64V1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorObjectiveProfileV9 {
    GaussianNllV1,
    CodeMseV1,
    DecodedPhysicalMseV1,
    DeployedOneStepPhysicalMseV1,
    DirectPhysicalHaarMseV1,
    FactorizedPhysicalHaarMseV1,
    PhysicalHaarEnergyScoreV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV8 {
    pub(super) topology: HaarMacroPriorTopologyV8,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV8 {
    Gaussian64V1,
    DeterministicLocation64V1,
    DeterministicLocationMlp256V1,
    DeterministicPhysicalHaarMlp256V1,
    DeterministicFactorizedPhysicalHaarMlp256V1,
    StochasticPhysicalHaarEnergyMlp256V1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorObjectiveProfileV8 {
    GaussianNllV1,
    CodeMseV1,
    DecodedPhysicalMseV1,
    DeployedOneStepPhysicalMseV1,
    DirectPhysicalHaarMseV1,
    FactorizedPhysicalHaarMseV1,
    PhysicalHaarEnergyScoreV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV7 {
    pub(super) topology: HaarMacroPriorTopologyV7,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV7 {
    Gaussian64V1,
    DeterministicLocation64V1,
    DeterministicLocationMlp256V1,
    DeterministicPhysicalHaarMlp256V1,
    DeterministicFactorizedPhysicalHaarMlp256V1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorObjectiveProfileV7 {
    GaussianNllV1,
    CodeMseV1,
    DecodedPhysicalMseV1,
    DeployedOneStepPhysicalMseV1,
    DirectPhysicalHaarMseV1,
    FactorizedPhysicalHaarMseV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV6 {
    pub(super) topology: HaarMacroPriorTopologyV6,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV6 {
    Gaussian64V1,
    DeterministicLocation64V1,
    DeterministicLocationMlp256V1,
    DeterministicPhysicalHaarMlp256V1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorObjectiveProfileV6 {
    GaussianNllV1,
    CodeMseV1,
    DecodedPhysicalMseV1,
    DeployedOneStepPhysicalMseV1,
    DirectPhysicalHaarMseV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV3 {
    pub(super) topology: HaarMacroPriorTopologyV3,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV3 {
    Gaussian64V1,
    DeterministicLocation64V1,
    DeterministicLocationMlp256V1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorObjectiveProfileV4 {
    GaussianNllV1,
    CodeMseV1,
    DecodedPhysicalMseV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorObjectiveProfileV5 {
    GaussianNllV1,
    CodeMseV1,
    DecodedPhysicalMseV1,
    DeployedOneStepPhysicalMseV1,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub(super) struct HaarMacroPriorConfigV2 {
    pub(super) topology: HaarMacroPriorTopologyV2,
}

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(rename_all = "snake_case")]
pub(super) enum HaarMacroPriorTopologyV2 {
    Gaussian64V1,
    DeterministicLocation64V1,
}

impl HaarMacroPriorCheckpointMetaV1 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let HaarMacroPriorConfigV1 {
            topology: HaarMacroPriorTopologyV1::Gaussian64V1,
        } = self.config;
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorObjectiveProfile::GaussianNllV1,
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV2 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = match self.config.topology {
            HaarMacroPriorTopologyV2::Gaussian64V1 => HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTopologyV2::DeterministicLocation64V1 => {
                HaarMacroPriorConfig::deterministic_location_64_v1()
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            HaarMacroPriorObjectiveProfile::legacy_for(config),
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV3 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = self.config.migrate();
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            HaarMacroPriorObjectiveProfile::legacy_for(config),
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV4 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = self.config.migrate();
        let objective = match self.objective {
            HaarMacroPriorObjectiveProfileV4::GaussianNllV1 => {
                HaarMacroPriorObjectiveProfile::GaussianNllV1
            }
            HaarMacroPriorObjectiveProfileV4::CodeMseV1 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            HaarMacroPriorObjectiveProfileV4::DecodedPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            objective,
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV5 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = self.config.migrate();
        let objective = match self.objective {
            HaarMacroPriorObjectiveProfileV5::GaussianNllV1 => {
                HaarMacroPriorObjectiveProfile::GaussianNllV1
            }
            HaarMacroPriorObjectiveProfileV5::CodeMseV1 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            HaarMacroPriorObjectiveProfileV5::DecodedPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV5::DeployedOneStepPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            objective,
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV6 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = match self.config.topology {
            HaarMacroPriorTopologyV6::Gaussian64V1 => HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTopologyV6::DeterministicLocation64V1 => {
                HaarMacroPriorConfig::deterministic_location_64_v1()
            }
            HaarMacroPriorTopologyV6::DeterministicLocationMlp256V1 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            HaarMacroPriorTopologyV6::DeterministicPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
            }
        };
        let objective = match self.objective {
            HaarMacroPriorObjectiveProfileV6::GaussianNllV1 => {
                HaarMacroPriorObjectiveProfile::GaussianNllV1
            }
            HaarMacroPriorObjectiveProfileV6::CodeMseV1 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            HaarMacroPriorObjectiveProfileV6::DecodedPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV6::DeployedOneStepPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV6::DirectPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            objective,
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV7 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = match self.config.topology {
            HaarMacroPriorTopologyV7::Gaussian64V1 => HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTopologyV7::DeterministicLocation64V1 => {
                HaarMacroPriorConfig::deterministic_location_64_v1()
            }
            HaarMacroPriorTopologyV7::DeterministicLocationMlp256V1 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            HaarMacroPriorTopologyV7::DeterministicPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV7::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1()
            }
        };
        let objective = match self.objective {
            HaarMacroPriorObjectiveProfileV7::GaussianNllV1 => {
                HaarMacroPriorObjectiveProfile::GaussianNllV1
            }
            HaarMacroPriorObjectiveProfileV7::CodeMseV1 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            HaarMacroPriorObjectiveProfileV7::DecodedPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV7::DeployedOneStepPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV7::DirectPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV7::FactorizedPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            objective,
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV8 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = match self.config.topology {
            HaarMacroPriorTopologyV8::Gaussian64V1 => HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTopologyV8::DeterministicLocation64V1 => {
                HaarMacroPriorConfig::deterministic_location_64_v1()
            }
            HaarMacroPriorTopologyV8::DeterministicLocationMlp256V1 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            HaarMacroPriorTopologyV8::DeterministicPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV8::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV8::StochasticPhysicalHaarEnergyMlp256V1 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1()
            }
        };
        let objective = match self.objective {
            HaarMacroPriorObjectiveProfileV8::GaussianNllV1 => {
                HaarMacroPriorObjectiveProfile::GaussianNllV1
            }
            HaarMacroPriorObjectiveProfileV8::CodeMseV1 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            HaarMacroPriorObjectiveProfileV8::DecodedPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV8::DeployedOneStepPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV8::DirectPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV8::FactorizedPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV8::PhysicalHaarEnergyScoreV1 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            objective,
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV9 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = match self.config.topology {
            HaarMacroPriorTopologyV9::Gaussian64V1 => HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTopologyV9::DeterministicLocation64V1 => {
                HaarMacroPriorConfig::deterministic_location_64_v1()
            }
            HaarMacroPriorTopologyV9::DeterministicLocationMlp256V1 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            HaarMacroPriorTopologyV9::DeterministicPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV9::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV9::StochasticPhysicalHaarEnergyMlp256V1 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1()
            }
            HaarMacroPriorTopologyV9::StochasticPhysicalHaarEnergyMlp256Cap64V1 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
            }
        };
        let objective = match self.objective {
            HaarMacroPriorObjectiveProfileV9::GaussianNllV1 => {
                HaarMacroPriorObjectiveProfile::GaussianNllV1
            }
            HaarMacroPriorObjectiveProfileV9::CodeMseV1 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            HaarMacroPriorObjectiveProfileV9::DecodedPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV9::DeployedOneStepPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV9::DirectPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV9::FactorizedPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV9::PhysicalHaarEnergyScoreV1 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            objective,
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV10 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = match self.config.topology {
            HaarMacroPriorTopologyV10::Gaussian64V1 => HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTopologyV10::DeterministicLocation64V1 => {
                HaarMacroPriorConfig::deterministic_location_64_v1()
            }
            HaarMacroPriorTopologyV10::DeterministicLocationMlp256V1 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            HaarMacroPriorTopologyV10::DeterministicPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV10::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV10::StochasticPhysicalHaarEnergyMlp256V1 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1()
            }
            HaarMacroPriorTopologyV10::StochasticPhysicalHaarEnergyMlp256Cap64V1 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
            }
        };
        let objective = match self.objective {
            HaarMacroPriorObjectiveProfileV10::GaussianNllV1 => {
                HaarMacroPriorObjectiveProfile::GaussianNllV1
            }
            HaarMacroPriorObjectiveProfileV10::CodeMseV1 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            HaarMacroPriorObjectiveProfileV10::DecodedPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV10::DeployedOneStepPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV10::DirectPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV10::FactorizedPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV10::PhysicalHaarEnergyScoreV1 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
            }
            HaarMacroPriorObjectiveProfileV10::PhysicalHaarEnergyVariogramScoreV1 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            objective,
            self.source,
        )
    }
}

impl HaarMacroPriorCheckpointMetaV11 {
    pub(super) fn migrate(self) -> Result<HaarMacroPriorCheckpointMeta> {
        let config = match self.config.topology {
            HaarMacroPriorTopologyV11::Gaussian64V1 => HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTopologyV11::DeterministicLocation64V1 => {
                HaarMacroPriorConfig::deterministic_location_64_v1()
            }
            HaarMacroPriorTopologyV11::DeterministicLocationMlp256V1 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            HaarMacroPriorTopologyV11::DeterministicPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV11::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1()
            }
            HaarMacroPriorTopologyV11::StochasticPhysicalHaarEnergyMlp256V1 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1()
            }
            HaarMacroPriorTopologyV11::StochasticPhysicalHaarEnergyMlp256Cap64V1 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
            }
        };
        let objective = match self.objective {
            HaarMacroPriorObjectiveProfileV11::GaussianNllV1 => {
                HaarMacroPriorObjectiveProfile::GaussianNllV1
            }
            HaarMacroPriorObjectiveProfileV11::CodeMseV1 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            HaarMacroPriorObjectiveProfileV11::DecodedPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV11::DeployedOneStepPhysicalMseV1 => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
            HaarMacroPriorObjectiveProfileV11::DirectPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV11::FactorizedPhysicalHaarMseV1 => {
                HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
            }
            HaarMacroPriorObjectiveProfileV11::PhysicalHaarEnergyScoreV1 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
            }
            HaarMacroPriorObjectiveProfileV11::PhysicalHaarEnergyVariogramScoreV1 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
            }
            HaarMacroPriorObjectiveProfileV11::PhysicalHaarEnergyFirstDifferenceScoreV1 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1
            }
        };
        HaarMacroPriorCheckpointMeta::new(
            self.provenance,
            self.weights,
            config,
            objective,
            self.source,
        )
    }
}

impl HaarMacroPriorConfigV3 {
    pub(super) fn migrate(self) -> HaarMacroPriorConfig {
        match self.topology {
            HaarMacroPriorTopologyV3::Gaussian64V1 => HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTopologyV3::DeterministicLocation64V1 => {
                HaarMacroPriorConfig::deterministic_location_64_v1()
            }
            HaarMacroPriorTopologyV3::DeterministicLocationMlp256V1 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
        }
    }
}
