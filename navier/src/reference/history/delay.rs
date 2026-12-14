//! Exact field and elapsed-time history updates for one continuous delay.

use super::{AmountRadius, ElapsedTime, HistoryError, HistoryQuantity, checked_sum, decoded};
use crate::reference::{Register, duration::Duration};

impl AmountRadius {
    pub(crate) fn after_delay(&self, local: &Register<132>) -> Result<Self, HistoryError> {
        let sum = checked_sum(&self.0, local, HistoryQuantity::FieldAmount)?;
        Ok(Self(sum))
    }
}

impl ElapsedTime {
    pub(crate) fn age_since(&self, cut: &Self) -> Option<Self> {
        if matches!(self.0.compare(&cut.0), std::cmp::Ordering::Less) {
            return None;
        }
        let mut age = self.0.clone();
        age.subtract(&cut.0);
        Some(Self(age))
    }

    pub(crate) fn after_delay(&self, duration: Duration) -> Result<Self, HistoryError> {
        let elapsed = decoded::<34>(duration.magnitude(), HistoryQuantity::ElapsedTime)?;
        let sum = checked_sum(&self.0, &elapsed, HistoryQuantity::ElapsedTime)?;
        Ok(Self(sum))
    }
}
