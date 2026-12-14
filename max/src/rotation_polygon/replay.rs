#![allow(
    clippy::question_mark,
    reason = "Keep the checked arithmetic branches explicit for extraction"
)]

use super::words::Wide;
use super::{
    Damping, PolygonInteger, PolygonReplayError, PolygonRotationRow, PolygonRowError,
    PolygonVertex, PolygonWord,
};

fn equal(left: Wide, right: Wide) -> bool {
    left.at_most(right) && right.at_most(left)
}

fn vertex_words_valid(vertex: PolygonVertex, words: u8) -> bool {
    vertex.x.magnitude.fits(words)
        && vertex.y.magnitude.fits(words)
        && vertex.denominator.fits(words)
        && !vertex.denominator.is_zero()
}

fn within_disk(vertex: PolygonVertex) -> Option<bool> {
    let x = vertex.x.magnitude;
    let y = vertex.y.magnitude;
    let d = vertex.denominator;
    let Some(x2) = Wide::from_word(x).mul(x) else {
        return None;
    };
    let Some(y2) = Wide::from_word(y).mul(y) else {
        return None;
    };
    let Some(sum) = x2.add(y2) else {
        return None;
    };
    let Some(scaled) = sum.mul(PolygonWord::from_u64(16)) else {
        return None;
    };
    let Some(d2) = Wide::from_word(d).mul(d) else {
        return None;
    };
    Some(scaled.at_most(d2))
}

fn is_anchor(vertex: PolygonVertex) -> Option<bool> {
    if vertex.x.negative || !vertex.y.magnitude.is_zero() {
        return Some(false);
    }
    let Some(x4) = Wide::from_word(vertex.x.magnitude).mul(PolygonWord::from_u64(4)) else {
        return None;
    };
    Some(equal(x4, Wide::from_word(vertex.denominator)))
}

pub(super) fn check_vertices(
    vertices: &[PolygonVertex],
    words: u8,
) -> Result<(), PolygonReplayError> {
    let mut has_anchor = false;
    let mut i = 0;
    loop {
        if i >= vertices.len() {
            return if has_anchor {
                Ok(())
            } else {
                Err(PolygonReplayError::Anchor)
            };
        }
        let vertex = vertices[i];
        if !vertex_words_valid(vertex, words) {
            return Err(PolygonReplayError::VertexWords(i));
        }
        match within_disk(vertex) {
            Some(true) => (),
            Some(false) => return Err(PolygonReplayError::Disk(i)),
            None => return Err(PolygonReplayError::Arithmetic(i)),
        }
        match is_anchor(vertex) {
            Some(is_anchor) => has_anchor |= is_anchor,
            None => return Err(PolygonReplayError::Arithmetic(i)),
        }
        i += 1;
    }
}

// Two unsigned sums represent their difference. Scaling and balancing use no truncation.
#[derive(Clone, Copy)]
struct CoordinateSum {
    positive: Wide,
    negative: Wide,
}

impl CoordinateSum {
    const ZERO: Self = Self {
        positive: Wide::ZERO,
        negative: Wide::ZERO,
    };

    fn scale(self, factor: PolygonWord) -> Option<Self> {
        let Some(positive) = self.positive.mul(factor) else {
            return None;
        };
        let Some(negative) = self.negative.mul(factor) else {
            return None;
        };
        Some(Self { positive, negative })
    }

    fn extend(self, scale: Wide, coordinate: PolygonInteger) -> Option<Self> {
        let Some(term) = scale.mul(coordinate.magnitude) else {
            return None;
        };
        if coordinate.negative {
            let Some(negative) = self.negative.add(term) else {
                return None;
            };
            Some(Self { negative, ..self })
        } else {
            let Some(positive) = self.positive.add(term) else {
                return None;
            };
            Some(Self { positive, ..self })
        }
    }

    fn matches(self, other: Self) -> Option<bool> {
        let Some(left) = self.positive.add(other.negative) else {
            return None;
        };
        let Some(right) = other.positive.add(self.negative) else {
            return None;
        };
        Some(equal(left, right))
    }
}

#[derive(Clone, Copy)]
struct RowSum {
    denominator: Wide,
    weight: Wide,
    x: CoordinateSum,
    y: CoordinateSum,
}

impl RowSum {
    const EMPTY: Self = Self {
        denominator: Wide::ONE,
        weight: Wide::ZERO,
        x: CoordinateSum::ZERO,
        y: CoordinateSum::ZERO,
    };

    fn push(self, vertex: PolygonVertex, numerator: PolygonWord) -> Option<Self> {
        let Some(denominator) = self.denominator.mul(vertex.denominator) else {
            return None;
        };
        let Some(weight) = self.weight.add(Wide::from_word(numerator)) else {
            return None;
        };
        let Some(scale) = self.denominator.mul(numerator) else {
            return None;
        };
        let Some(x) = self.x.scale(vertex.denominator) else {
            return None;
        };
        let Some(x) = x.extend(scale, vertex.x) else {
            return None;
        };
        let Some(y) = self.y.scale(vertex.denominator) else {
            return None;
        };
        let Some(y) = y.extend(scale, vertex.y) else {
            return None;
        };
        Some(Self {
            denominator,
            weight,
            x,
            y,
        })
    }

    fn transport_matches(
        self,
        source: PolygonVertex,
        row_denominator: PolygonWord,
        damping: Damping,
    ) -> Option<bool> {
        // Clear the row and vertex denominators in the two components of the transpose.
        let Some(scale) = self.denominator.mul(row_denominator) else {
            return None;
        };
        let Some(scale) = scale.mul(PolygonWord::from_u64(damping.numerator)) else {
            return None;
        };
        let transport_denominator = PolygonWord::from_u64(damping.rotation_denominator);
        let Some(x) = self.x.scale(source.denominator) else {
            return None;
        };
        let Some(x) = x.scale(transport_denominator) else {
            return None;
        };
        let Some(target_x) = rotation_component(scale, source.x, source.y) else {
            return None;
        };
        match x.matches(target_x) {
            Some(true) => (),
            verdict => return verdict,
        }
        let Some(y) = self.y.scale(source.denominator) else {
            return None;
        };
        let Some(y) = y.scale(transport_denominator) else {
            return None;
        };
        let minus_x = PolygonInteger {
            negative: !source.x.negative,
            magnitude: source.x.magnitude,
        };
        let Some(target_y) = rotation_component(scale, source.y, minus_x) else {
            return None;
        };
        y.matches(target_y)
    }
}

fn rotation_component(scale: Wide, a: PolygonInteger, b: PolygonInteger) -> Option<CoordinateSum> {
    let Some(three) = scale.mul(PolygonWord::from_u64(3)) else {
        return None;
    };
    let Some(four) = scale.mul(PolygonWord::from_u64(4)) else {
        return None;
    };
    let Some(sum) = CoordinateSum::ZERO.extend(three, a) else {
        return None;
    };
    sum.extend(four, b)
}

fn check_row(
    vertices: &[PolygonVertex],
    at: usize,
    row: PolygonRotationRow,
    weight_words: u8,
    damping: Damping,
) -> Result<(), PolygonRowError> {
    let count = row.term_count as usize;
    if count == 0 || count > 3 {
        return Err(PolygonRowError::TermCount);
    }
    if !row.denominator.fits(weight_words) || row.denominator.is_zero() {
        return Err(PolygonRowError::Words);
    }
    let sum = match collect_row(vertices, row.terms, count, weight_words) {
        Ok(sum) => sum,
        Err(error) => return Err(error),
    };
    if !equal(sum.weight, Wide::from_word(row.denominator)) {
        return Err(PolygonRowError::WeightSum);
    }
    match sum.transport_matches(vertices[at], row.denominator, damping) {
        Some(true) => Ok(()),
        Some(false) => Err(PolygonRowError::AffineMismatch),
        None => Err(PolygonRowError::Arithmetic),
    }
}

fn collect_row(
    vertices: &[PolygonVertex],
    terms: [super::PolygonWeight; 3],
    count: usize,
    weight_words: u8,
) -> Result<RowSum, PolygonRowError> {
    let mut sum = RowSum::EMPTY;
    let mut i = 0;
    while i < count {
        let term = terms[i];
        if term.vertex >= vertices.len() {
            return Err(PolygonRowError::VertexId(term.vertex));
        }
        let numerator = term.numerator;
        if !numerator.magnitude.fits(weight_words) {
            return Err(PolygonRowError::Words);
        }
        if numerator.negative && !numerator.magnitude.is_zero() {
            return Err(PolygonRowError::NegativeWeight(i));
        }
        let Some(next) = sum.push(vertices[term.vertex], numerator.magnitude) else {
            return Err(PolygonRowError::Arithmetic);
        };
        sum = next;
        i += 1;
    }
    Ok(sum)
}

pub(super) fn check_rotation(
    vertices: &[PolygonVertex],
    rotation: &[PolygonRotationRow],
    weight_words: u8,
    damping: Damping,
) -> Result<(), PolygonReplayError> {
    let mut i = 0;
    while i < rotation.len() {
        if let Err(error) = check_row(vertices, i, rotation[i], weight_words, damping) {
            return Err(PolygonReplayError::RotationRow(i, error));
        }
        i += 1;
    }
    Ok(())
}
