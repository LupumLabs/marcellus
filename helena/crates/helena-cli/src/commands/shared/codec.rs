use helena::{Clocked, Conditioning};
use helena_data::BuiltinCodec;

use crate::reports::CodecReport;

pub(in crate::commands) fn codec_report(codec: &BuiltinCodec) -> CodecReport {
    CodecReport {
        kind: codec.kind().to_owned(),
        sample_rate: codec.time_base().sample_rate().get(),
        latent_kind: format!("{:?}", helena::KindTag::Continuous),
    }
}

/// Encoder `z_global` width, if the encoder emits clip-level conditioning.
pub(in crate::commands) fn conditioning_width(conditioning: &Conditioning) -> Option<usize> {
    conditioning.global().map(|global| global.dim())
}

#[cfg(test)]
mod tests {
    use super::*;
    use helena::{GlobalLatent, Tensor};

    #[test]
    fn conditioning_width_is_none_without_global_slot() {
        assert_eq!(conditioning_width(&Conditioning::new()), None);
    }

    #[test]
    fn conditioning_width_reads_global_latent_dimension() {
        let global = GlobalLatent::new(Tensor::new(vec![2, 3], vec![0.0; 6]).unwrap()).unwrap();
        let conditioning = Conditioning::new().with_global(global);

        assert_eq!(conditioning_width(&conditioning), Some(3));
    }
}
