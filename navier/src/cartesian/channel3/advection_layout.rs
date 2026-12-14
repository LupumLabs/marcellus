//! Integer-only, positively oriented centered dual transfers on compact faces.
use super::{Axis3, ChannelLayout3};

/// The two Y boundaries remain distinct when their stored rows coincide.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelSide3 {
    Lower,
    Upper,
}

/// A classified dual-face query. Interior indices always follow the positive
/// direction, including periodic seams. No exterior velocity index is invented.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CenteredBoundary3 {
    Interior {
        minus: usize,
        plus: usize,
        advector_minus: usize,
        advector_plus: usize,
    },
    NormalCut {
        side: ChannelSide3,
        face: usize,
    },
    ClosedTangentialWall {
        side: ChannelSide3,
    },
}

impl ChannelLayout3 {
    /// `None` means an invalid input or failed codec contact. Consumers must
    /// refuse it, rather than treating it as a zero transport flux.
    #[allow(clippy::question_mark)] // Keep the actual source contacts explicit.
    pub(super) fn centered_boundary(
        &self,
        face: usize,
        direction: Axis3,
        forward: bool,
    ) -> Option<CenteredBoundary3> {
        let Some(decoded) = self.face(face) else {
            return None;
        };
        if let Some(neighbor) = self.component_neighbor(face, direction, forward) {
            let minus = if forward { face } else { neighbor };
            let plus = if forward { neighbor } else { face };
            let Some(origin) = self.face(minus) else {
                return None;
            };
            let Some(advector_minus) = self.face_index(origin.tail(), direction) else {
                return None;
            };
            let Some(advector_plus) = self.face_index(origin.head(), direction) else {
                return None;
            };
            return Some(CenteredBoundary3::Interior {
                minus,
                plus,
                advector_minus,
                advector_plus,
            });
        }
        if direction != Axis3::Y {
            return None;
        }
        let Some([_, y, _]) = self.coordinates(decoded.tail()) else {
            return None;
        };
        let rows = if decoded.axis() == Axis3::Y {
            self.shape()[1] - 1
        } else {
            self.shape()[1]
        };
        if (forward && y + 1 != rows) || (!forward && y != 0) {
            return None;
        }
        let side = if forward {
            ChannelSide3::Upper
        } else {
            ChannelSide3::Lower
        };
        if decoded.axis() == Axis3::Y {
            Some(CenteredBoundary3::NormalCut { side, face })
        } else {
            Some(CenteredBoundary3::ClosedTangentialWall { side })
        }
    }
}

#[cfg(test)]
mod tests;
