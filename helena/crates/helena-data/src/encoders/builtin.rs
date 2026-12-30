use helena::config::{DataEncoderSpec, reject_unknown_extra};
use helena::{Conditioning, Error, Result, SourceBatch, SourceEncoder};

use super::categorical::CategoricalEncoder;
use super::settings::{finite_f32, require_latent_dim, required_nonzero_usize};
use super::simple::{ScalarEncoder, VectorEncoder};
use super::temporal::TemporalEncoder;

/// The built-in data encoders helena can construct from a config `kind`.
///
/// The registry is a closed enum for first-party encoders. The [`SourceEncoder`]
/// trait remains the open seam for plugins.
#[derive(Clone, Debug)]
pub enum BuiltinEncoder {
    /// `"vector"`: pass-through feature vectors.
    Vector(VectorEncoder),
    /// `"scalar"`: standardized first feature.
    Scalar(ScalarEncoder),
    /// `"categorical"`: one-hot class index.
    Categorical(CategoricalEncoder),
    /// `"temporal"`: one `[steps, channels]` sequence.
    Temporal(TemporalEncoder),
}

impl BuiltinEncoder {
    const KINDS: &'static [&'static str] = &["vector", "scalar", "categorical", "temporal"];

    /// Construct a built-in encoder from its validated
    /// [`DataEncoderSpec`](helena::config::DataEncoderSpec).
    ///
    /// The spec is already validated (non-empty `kind`, nonzero `latent_dim`);
    /// this resolver interprets the encoder-specific `extra` map. Each `kind`
    /// recognizes a fixed set of `extra` settings; an unrecognized key (a typo,
    /// or a setting for a different encoder) is rejected at the trust boundary
    /// rather than silently ignored (see [`reject_unknown_extra`]). The encoder
    /// `kind` is still a free string here (plugins are an open seam), so an
    /// unknown one is an [`Error::Unsupported`].
    pub fn from_config(config: &DataEncoderSpec) -> Result<Self> {
        let kind = config.kind();
        match kind {
            "vector" => {
                reject_unknown_extra("data_encoder", kind, config.extra(), &[])?;
                Ok(Self::Vector(VectorEncoder))
            }
            "temporal" => {
                reject_unknown_extra("data_encoder", kind, config.extra(), &[])?;
                Ok(Self::Temporal(TemporalEncoder))
            }
            "scalar" => {
                reject_unknown_extra("data_encoder", kind, config.extra(), &["mean", "std"])?;
                let mean = finite_f32(config.extra(), "mean")?.unwrap_or(0.0);
                let std = finite_f32(config.extra(), "std")?.unwrap_or(1.0);
                require_latent_dim(config, 1)?;
                // `ScalarEncoder::new` proves `std != 0` (and finiteness) once,
                // at construction; the encode path never re-checks it.
                Ok(Self::Scalar(ScalarEncoder::new(mean, std)?))
            }
            "categorical" => {
                reject_unknown_extra("data_encoder", kind, config.extra(), &["num_classes"])?;
                let num_classes = required_nonzero_usize(config.extra(), "num_classes")?;
                require_latent_dim(config, num_classes.get())?;
                Ok(Self::Categorical(CategoricalEncoder::new(num_classes)))
            }
            other => Err(Error::Unsupported(format!(
                "data_encoder.type {other:?} (known: {:?})",
                Self::KINDS
            ))),
        }
    }

    /// The canonical config `kind` string for this encoder.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Vector(_) => "vector",
            Self::Scalar(_) => "scalar",
            Self::Categorical(_) => "categorical",
            Self::Temporal(_) => "temporal",
        }
    }
}

impl SourceEncoder for BuiltinEncoder {
    fn encode(&self, batch: &SourceBatch) -> Result<Conditioning> {
        match self {
            Self::Vector(e) => e.encode(batch),
            Self::Scalar(e) => e.encode(batch),
            Self::Categorical(e) => e.encode(batch),
            Self::Temporal(e) => e.encode(batch),
        }
    }
}
