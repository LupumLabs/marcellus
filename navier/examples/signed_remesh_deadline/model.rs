//! A conservative affine history in two charts of the same interval.

use super::rational::Ratio;

const WORD_SCALE: u64 = 16;
pub(super) const COARSE_SCALE: u64 = WORD_SCALE * WORD_SCALE;
pub(super) const REFINED_SCALE: u64 = 2 * COARSE_SCALE;
pub(super) const CUT: u8 = 1;

#[derive(Clone, Copy, Debug)]
pub(super) struct Coordinate(i16);

impl Coordinate {
    pub(super) fn new(word: i16) -> Option<Self> {
        (word.unsigned_abs() <= WORD_SCALE as u16).then_some(Self(word))
    }

    const ENDS: [Self; 2] = [Self(-(WORD_SCALE as i16)), Self(WORD_SCALE as i16)];
}

/// Amount and signed slope, both in sixteenths, for a common coordinate in [-1, 1].
#[derive(Clone, Copy, Debug)]
pub(super) struct Affine {
    pub centre: i16,
    pub slope: i16,
}

impl Affine {
    fn at(self, coordinate: Coordinate) -> i64 {
        i64::from(self.centre) * WORD_SCALE as i64 + i64::from(self.slope) * i64::from(coordinate.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Cut {
    Start,
    Seam,
    End,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum AdmissionError {
    NegativeStock { cut: Cut, cell: usize },
    ChangedTotal(Cut),
}

/// Splits [0, 2) into its two unit cells. The other source cells are [2, 3)
/// and [3, 4). Each child receives its share of the uniform parent mass.
#[derive(Clone, Copy, Debug)]
pub(super) struct SupportedSplit(());

impl SupportedSplit {
    const HALF: Self = Self(());

    pub(super) fn at(cut: u8) -> Option<Self> {
        (cut == CUT).then_some(Self::HALF)
    }

    /// Refined amounts use twice the original scale, including unsplit cells.
    pub(super) fn apply(self, [parent, middle, reservoir]: [i64; 3]) -> [i64; 4] {
        [parent, parent, 2 * middle, 2 * reservoir]
    }
}

/// The stored rows are physical amounts. Between cuts they vary affinely in
/// time. The signed coordinate is fixed for the entire history.
#[derive(Debug)]
pub(super) struct Plan {
    start: [Affine; 3],
    seam: [Affine; 3],
    end: [Affine; 3],
}

impl Plan {
    pub(super) fn admit(
        start: [Affine; 3],
        seam: [Affine; 3],
        end: [Affine; 3],
    ) -> Result<Self, AdmissionError> {
        let totals = |rows: [Affine; 3]| {
            (
                rows.iter().map(|row| i32::from(row.centre)).sum::<i32>(),
                rows.iter().map(|row| i32::from(row.slope)).sum::<i32>(),
            )
        };
        let initial_total = totals(start);
        for (cut, rows) in [(Cut::Start, start), (Cut::Seam, seam), (Cut::End, end)] {
            for (cell, row) in rows.into_iter().enumerate() {
                if i32::from(row.centre) < i32::from(row.slope).abs() {
                    return Err(AdmissionError::NegativeStock { cut, cell });
                }
            }
            if totals(rows) != initial_total {
                return Err(AdmissionError::ChangedTotal(cut));
            }
        }
        Ok(Self { start, seam, end })
    }

    pub(super) fn initial(&self, coordinate: Coordinate) -> [i64; 3] {
        self.start.map(|row| row.at(coordinate))
    }

    pub(super) fn seam(&self, coordinate: Coordinate) -> [i64; 3] {
        self.seam.map(|row| row.at(coordinate))
    }

    /// Apply the second window’s displacement to the installed stock.
    pub(super) fn second_end(
        &self,
        coordinate: Coordinate,
        split: SupportedSplit,
        installed: [i64; 4],
    ) -> [i64; 4] {
        let change =
            std::array::from_fn(|i| self.end[i].at(coordinate) - self.seam[i].at(coordinate));
        let change = split.apply(change);
        std::array::from_fn(|i| installed[i] + change[i])
    }

    /// The two occurrences are the middle-cell guard at the seam and the
    /// subcell guard at the second end, on the counterfactual no-firing path.
    pub(super) fn certify(&self, weights: [u32; 2]) -> Result<Deadline<'_>, DeadlineError> {
        let total_weight = weights.into_iter().map(u64::from).sum::<u64>();
        if total_weight == 0 {
            return Err(DeadlineError::NoWeight);
        }

        // The weighted score is affine. Evaluate its two extremes with a
        // shared coordinate so signed effects can cancel before taking a bound.
        // Two u32 weights times guard words below 2^23 fit in i64.
        let [low, high] = Coordinate::ENDS.map(|coordinate| {
            let seam = self.seam(coordinate);
            let split = SupportedSplit::HALF;
            let end = self.second_end(coordinate, split, split.apply(seam));
            let [middle, _] = coarse_scores(seam);
            let [_, subcell] = refined_scores(end);
            i64::from(weights[0]) * middle + i64::from(weights[1]) * subcell
        });
        let lower = low.min(high);
        let margin = u64::try_from(lower).map_err(|_| DeadlineError::Inconclusive {
            lower,
            total_weight,
        })?;

        Ok(Deadline {
            plan: self,
            margin: Ratio::new(margin, total_weight * REFINED_SCALE),
        })
    }
}

const THRESHOLD: i64 = 2 * REFINED_SCALE as i64;

/// The second query is the mass on [0, 1) in both charts.
pub(super) fn coarse_scores([parent, middle, _]: [i64; 3]) -> [i64; 2] {
    [2 * middle - THRESHOLD, parent - THRESHOLD]
}

pub(super) fn refined_scores([left, _, middle, _]: [i64; 4]) -> [i64; 2] {
    [middle - THRESHOLD, left - THRESHOLD]
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum DeadlineError {
    NoWeight,
    /// The signed lower numerator over total_weight * REFINED_SCALE.
    Inconclusive {
        lower: i64,
        total_weight: u64,
    },
}

/// An enabled sample by t=2 for every coordinate on the model path continued
/// without firing. The live episode authorizes its own first contact.
#[derive(Debug)]
pub(super) struct Deadline<'plan> {
    plan: &'plan Plan,
    margin: Ratio,
}

impl<'plan> Deadline<'plan> {
    pub(super) fn plan(&self) -> &'plan Plan {
        self.plan
    }

    pub(super) fn margin(&self) -> Ratio {
        self.margin
    }
}
