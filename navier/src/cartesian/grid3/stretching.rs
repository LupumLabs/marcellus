//! Cell anchors for the collocated velocity gradient.

use super::{Axis3, layout::Layout3};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StretchingSites3 {
    Normal {
        cell: usize,
    },
    PairEdges {
        here: usize,
        back_component: usize,
        back_direction: usize,
        back_both: usize,
    },
}

/// The normal difference is centered in the cell. Shear differences are
/// centered on the four surrounding edges of the component/direction pair.
#[allow(clippy::question_mark)] // Keep source branches explicit for pinned Aeneas.
pub(super) fn stretching_sites(
    layout: &Layout3,
    cell: usize,
    component: Axis3,
    direction: Axis3,
) -> Option<StretchingSites3> {
    if cell >= layout.cells() {
        return None;
    }
    if component.index() == direction.index() {
        return Some(StretchingSites3::Normal { cell });
    }
    let Some(back_component) = layout.neighbor(cell, component, false) else {
        return None;
    };
    let Some(back_direction) = layout.neighbor(cell, direction, false) else {
        return None;
    };
    let Some(back_both) = layout.neighbor(back_component, direction, false) else {
        return None;
    };
    Some(StretchingSites3::PairEdges {
        here: cell,
        back_component,
        back_direction,
        back_both,
    })
}
