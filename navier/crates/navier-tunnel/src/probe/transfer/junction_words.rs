#[derive(Clone, Copy)]
pub(crate) struct RateWindow {
    pub(crate) lower: i64,
    pub(crate) upper: i64,
}

#[derive(Clone, Copy)]
pub(crate) struct EdgeRates {
    pub(crate) first_low: RateWindow,
    pub(crate) first_high: RateWindow,
    pub(crate) second_low: RateWindow,
    pub(crate) second_high: RateWindow,
}

pub(crate) struct EdgeSectors {
    pub(crate) low_low: bool,
    pub(crate) high_low: bool,
    pub(crate) low_high: bool,
    pub(crate) high_high: bool,
}

// Rate words are signed binary64 magnitudes. Their order and zero agree
// with those of the finite physical rates.
fn separated(rate: RateWindow) -> bool {
    rate.lower <= rate.upper && (0 < rate.lower || rate.upper < 0)
}

fn positive(rate: RateWindow) -> bool {
    0 < rate.lower
}

pub(crate) fn check_edge(rates: EdgeRates) -> Option<EdgeSectors> {
    if !separated(rates.first_low)
        || !separated(rates.first_high)
        || !separated(rates.second_low)
        || !separated(rates.second_high)
    {
        return None;
    }
    let first_low = positive(rates.first_low);
    let first_high = positive(rates.first_high);
    let second_low = positive(rates.second_low);
    let second_high = positive(rates.second_high);
    Some(EdgeSectors {
        low_low: !first_low & !second_low,
        high_low: first_low & !second_high,
        low_high: !first_high & second_low,
        high_high: first_high & second_high,
    })
}
