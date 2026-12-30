use helena::eval::SignalPreservation;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub(crate) struct AudioInputDigestReport {
    pub path: String,
    pub sha256: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct SignalPreservationReport {
    pub zero_lag_correlation: f64,
    pub max_abs_correlation: f64,
    pub max_abs_correlation_lag_frames: i64,
    pub scale_invariant_snr_db: Option<f64>,
}

impl From<SignalPreservation> for SignalPreservationReport {
    fn from(signal: SignalPreservation) -> Self {
        Self {
            zero_lag_correlation: signal.zero_lag_correlation(),
            max_abs_correlation: signal.max_abs_correlation(),
            max_abs_correlation_lag_frames: signal.max_abs_correlation_lag_frames(),
            scale_invariant_snr_db: signal.scale_invariant_snr_db(),
        }
    }
}
