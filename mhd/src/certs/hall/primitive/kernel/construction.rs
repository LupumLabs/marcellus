//! Build both periodic prefix tables from the same ordered sequence of bands.

use super::{Column, Segment, enclosure::Band, extend};

#[derive(Debug)]
pub(crate) struct Prefix {
    bins: Vec<Segment>,
    sum: u128,
}

impl Prefix {
    fn push(&mut self, height: u64) {
        self.bins.push(Segment {
            before: self.sum,
            height,
        });
        self.sum = extend(self.sum, height);
    }
}

pub(crate) fn column(prefix: &Prefix) -> Column<'_> {
    Column {
        bins: &prefix.bins,
        sum: prefix.sum,
    }
}

// The caller validates the count and reserves space in two empty vectors.
// Each sum stays below 2^16 * 2^64, including after the final push.
pub(crate) fn build(bands: &[Band], low: Vec<Segment>, high: Vec<Segment>) -> (Prefix, Prefix) {
    let mut lower = Prefix { bins: low, sum: 0 };
    let mut upper = Prefix { bins: high, sum: 0 };
    let mut i = 0;
    while i < bands.len() {
        let band = bands[i];
        lower.push(band.lower);
        upper.push(band.upper);
        i += 1;
    }
    (lower, upper)
}
