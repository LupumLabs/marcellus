/// The largest time or value that is measured, and the shortest gap or smallest range.
/// Within these no weight, product or sum below comes near the ends of `f64`.
const MOST: f64 = 1e100;
const LEAST: f64 = 1e-100;

/// How a signal swings, over a whole number of its periods.
///
/// The Strouhal number of a body in a stream is the frequency of its lift times its
/// width over the speed of the stream.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct Oscillation {
    /// Rounded to the nearest number that `f64` holds, or the next. Once the mean is 10¹⁰
    /// times the deviation, that is its largest error.
    pub mean: f64,
    /// The root mean square of the distance from the mean.
    pub deviation: f64,
    /// Periods per unit of time.
    pub frequency: f64,
    pub periods: usize,
}

impl Oscillation {
    /// Of `samples`, each a time and a value. The times rise but may be uneven, and
    /// between two of them the signal counts as straight.
    ///
    /// A period runs from one rise through the middle to the next. The middle is the mean
    /// over time of the whole signal, and a rise counts if it goes from half the deviation
    /// of that below the middle to half of it above, so noise well below the swing adds
    /// none. Of several passages on that way the last one counts. Leave out the time before
    /// the swing is steady: it shifts the middle.
    ///
    /// `None` if there is no whole period or a time does not rise, and also for what is not
    /// measured reliably: a number that is not finite or beyond 1e100, times less than
    /// 1e-100 apart, values that all lie within 1e-100 of each other, or a signal of which
    /// rounding could change the number of periods, or another number returned here by more
    /// than a few parts in 10⁶. For the mean those are of the deviation, beside its own
    /// rounding. A long rest at the middle where the first period begins or the last one
    /// ends does that, and so does a swing that ends so near to half the deviation that it
    /// may count or not. Where a period in between begins is not returned, and may be
    /// unclear.
    pub fn of(samples: &[(f64, f64)]) -> Option<Self> {
        let within = |&(time, value): &(f64, f64)| time.abs() <= MOST && value.abs() <= MOST;
        // Only neighbours are subtracted, here and below. So neither a late time nor a
        // gap or a jump elsewhere takes digits from a short swing.
        let pieces = samples.windows(2).map(|pair| Piece {
            time: pair[1].0 - pair[0].0,
            ends: [pair[0].1, pair[1].1],
        });
        if !samples.iter().all(within) || pieces.clone().any(|piece| piece.time < LEAST) {
            return None;
        }
        let values = samples.iter().map(|&(_, value)| value);
        let lowest = values.clone().fold(f64::INFINITY, f64::min);
        if values.fold(f64::NEG_INFINITY, f64::max) - lowest < LEAST {
            return None;
        }
        let all = Moments::of(pieces.clone());
        let heights = pieces.map(|piece| Piece {
            ends: piece.ends.map(|x| all.mean.distance(x)),
            ..piece
        });
        let swing = 0.5 * all.deviation;
        let found = Rises::of(heights.clone(), 0.0, swing)?;

        // How far rounding can move the middle, and the distance of a value from it that
        // makes a rise. A lower middle and a shorter distance only make more rises, each
        // from an earlier passage, and the opposite fewer and later. So these two enclose
        // what exact numbers would give, and if they agree it is what was found.
        let rounding = 4.0 * samples.len() as f64 * f64::EPSILON;
        let [middle, reach] = [all.spread, all.deviation].map(|size| rounding * size);
        let early = Rises::of(heights.clone(), -middle, swing - reach)?;
        let late = Rises::of(heights.clone(), middle, swing + reach)?;
        if early.count != late.count {
            return None;
        }
        let held = |first, last| Moments::of(between(heights.clone(), first, last));
        // The signal that counts lies within the longest and holds the shortest. So no time
        // or square in it is out of their range either.
        let [longest, shortest] = [held(early.first, late.last), held(late.first, early.last)];
        let whole = held(found.first, found.last);
        let sure = 1e-6 * whole.deviation;
        let [near, rest] = [
            longest.mean.near - shortest.mean.near,
            longest.mean.rest - shortest.mean.rest,
        ];
        let alike = longest.time / shortest.time - 1.0 <= 1e-6
            && (near + rest).abs() <= sure
            && (longest.deviation - shortest.deviation).abs() <= sure
            && rounding * (whole.mean.near.abs() + whole.spread) <= sure;
        if !alike {
            return None;
        }

        let periods = found.count - 1;
        Some(Self {
            mean: all.mean.near + (all.mean.rest + whole.mean.near + whole.mean.rest),
            deviation: whole.deviation,
            frequency: periods as f64 / whole.time,
            periods,
        })
    }
}

/// Where a signal passes a level: in the piece of this number.
#[derive(Clone, Copy)]
struct Passage {
    number: usize,
    level: f64,
}

/// The rises of a signal from below `-swing` to above `swing`, two at least.
struct Rises {
    count: usize,
    /// The last passages through `level` in the first rise and in the last.
    first: Passage,
    last: Passage,
}

impl Rises {
    fn of(pieces: impl Iterator<Item = Piece>, level: f64, swing: f64) -> Option<Self> {
        // The passage in a rise that is not yet done, and those in the others.
        let (mut open, mut first, mut last) = (None, None, None);
        let (mut low, mut count) = (false, 0);
        for (number, Piece { ends, .. }) in pieces.enumerate() {
            let [from, to] = ends;
            low |= from < -swing;
            if low && from < level && to >= level {
                open = Some(Passage { number, level });
            }
            if low && to > swing {
                last = open.take();
                first = first.or(last);
                count += 1;
                low = false;
            }
        }
        let (first, last) = (first?, last?);
        (count > 1).then_some(Self { count, first, last })
    }
}

/// The signal from one passage to a later one.
fn between(
    pieces: impl Iterator<Item = Piece> + Clone,
    first: Passage,
    last: Passage,
) -> impl Iterator<Item = Piece> + Clone {
    let pieces = pieces.enumerate().take(last.number + 1).skip(first.number);
    pieces.map(move |(number, piece)| match number {
        _ if number == first.number => piece.above(first.level),
        _ if number == last.number => piece.below(last.level),
        _ => piece,
    })
}

/// A signal that goes straight from one value to the other.
#[derive(Clone, Copy)]
struct Piece {
    time: f64,
    ends: [f64; 2],
}

impl Piece {
    /// What is left of a rise from below `level` once it has reached that.
    fn above(self, level: f64) -> Self {
        let [from, to] = self.ends.map(|x| x - level);
        Self {
            time: self.time / (1.0 - from / to),
            ends: [level, self.ends[1]],
        }
    }

    /// What comes before.
    fn below(self, level: f64) -> Self {
        let [from, to] = self.ends.map(|x| x - level);
        Self {
            time: self.time / (1.0 - to / from),
            ends: [self.ends[0], level],
        }
    }
}

/// `near + rest`, which one `f64` would round.
#[derive(Clone, Copy)]
struct Mean {
    near: f64,
    rest: f64,
}

impl Mean {
    fn distance(self, x: f64) -> f64 {
        (x - self.near) - self.rest
    }
}

struct Moments {
    time: f64,
    /// Over time.
    mean: Mean,
    /// The root mean square of the distance from that.
    deviation: f64,
    /// The mean distance from `mean.near`, at which the last sum for the mean rounds. Not
    /// below a half of `deviation` but for spikes.
    spread: f64,
}

impl Moments {
    fn of(pieces: impl Iterator<Item = Piece> + Clone) -> Self {
        let total: f64 = pieces.clone().map(|piece| piece.time).sum();
        let beyond = |near: f64| {
            let parts = pieces.clone().map(|Piece { time, ends }| {
                let [from, to] = ends.map(|x| x - near);
                let share = time / total;
                [from.midpoint(to), from.abs().midpoint(to.abs())].map(|x| share * x)
            });
            parts.fold([0.0; 2], |sum, part| [sum[0] + part[0], sum[1] + part[1]])
        };
        // The rounding of a sum is a share of its terms. So each one, of what lies beyond
        // the last, gives what that has lost. Of values far from zero the second still
        // sums that loss.
        let [first, _] = beyond(0.0);
        let near = first + beyond(first)[0];
        let [rest, spread] = beyond(near);
        let mean = Mean { near, rest };
        // As a norm, since squares could leave the range of `f64`.
        let deviation = pieces.fold(0.0, |norm: f64, Piece { time, ends }| {
            let ends = ends.map(|x| mean.distance(x));
            let size = ends[0].abs().max(ends[1].abs());
            if size == 0.0 {
                return norm;
            }
            let [a, b] = ends.map(|x| x / size);
            let square = (a * a + a * b + b * b) / 3.0;
            norm.hypot((time / total).sqrt() * size * square.sqrt())
        });
        Self {
            time: total,
            mean,
            deviation,
            spread,
        }
    }
}
