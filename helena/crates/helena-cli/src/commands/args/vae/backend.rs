use clap::ValueEnum;

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[value(rename_all = "kebab-case")]
pub enum VaeDecodeBackend {
    /// Plain CPU ndarray tensors.
    Cpu,
    /// Burn's WGPU backend.
    Wgpu,
}

impl VaeDecodeBackend {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Wgpu => "wgpu",
        }
    }
}

impl From<VaeDecodeBackend> for helena_infer::VaeInferenceBackend {
    fn from(backend: VaeDecodeBackend) -> Self {
        match backend {
            VaeDecodeBackend::Cpu => Self::Cpu,
            VaeDecodeBackend::Wgpu => Self::Wgpu,
        }
    }
}
