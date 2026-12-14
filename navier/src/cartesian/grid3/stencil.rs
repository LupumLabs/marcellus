use super::{Axis3, layout::Layout3};

/// One complete momentum stencil in component-contiguous positive-face order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct MomentumStencil3 {
    face: usize,
    component: usize,
    tail: usize,
    head: usize,
    ahead: [usize; 3],
    back: [usize; 3],
}

impl MomentumStencil3 {
    #[allow(clippy::question_mark)] // Keep every source neighbor call explicit for Aeneas.
    pub(super) fn new(layout: &Layout3, face: usize) -> Option<Self> {
        // Refuse before quotient/remainder or any neighbor lookup.
        if face >= layout.face_count() {
            return None;
        }
        let cells = layout.cells();
        let component = face / cells;
        let tail = face % cells;
        let axis = if component == 0 {
            Axis3::X
        } else if component == 1 {
            Axis3::Y
        } else {
            Axis3::Z
        };
        let Some(head) = layout.neighbor(tail, axis, true) else {
            return None;
        };
        let Some(x_ahead) = layout.neighbor(tail, Axis3::X, true) else {
            return None;
        };
        let Some(y_ahead) = layout.neighbor(tail, Axis3::Y, true) else {
            return None;
        };
        let Some(z_ahead) = layout.neighbor(tail, Axis3::Z, true) else {
            return None;
        };
        let Some(x_back) = layout.neighbor(tail, Axis3::X, false) else {
            return None;
        };
        let Some(y_back) = layout.neighbor(tail, Axis3::Y, false) else {
            return None;
        };
        let Some(z_back) = layout.neighbor(tail, Axis3::Z, false) else {
            return None;
        };
        // An admitted layout has 3*cells representable faces. Every shifted
        // index below stays in this row's component block.
        let offset = component * cells;
        Some(Self {
            face,
            component,
            tail,
            head,
            ahead: [offset + x_ahead, offset + y_ahead, offset + z_ahead],
            back: [offset + x_back, offset + y_back, offset + z_back],
        })
    }

    pub(crate) fn face(&self) -> usize {
        self.face
    }

    pub(crate) fn component(&self) -> usize {
        self.component
    }

    pub(crate) fn tail(&self) -> usize {
        self.tail
    }

    pub(crate) fn head(&self) -> usize {
        self.head
    }

    pub(crate) fn ahead(&self) -> [usize; 3] {
        self.ahead
    }

    pub(crate) fn back(&self) -> [usize; 3] {
        self.back
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn noncubic_corner_neighbors_stay_in_component_block() {
        let layout = Layout3::new([3, 4, 5]).unwrap();
        for component in 0..3 {
            let offset = component * 60;
            let stencil = MomentumStencil3::new(&layout, offset + 59).unwrap();
            assert_eq!(stencil.face(), offset + 59);
            assert_eq!(stencil.component(), component);
            assert_eq!(stencil.tail(), 59);
            assert_eq!(stencil.head(), [57, 50, 11][component]);
            assert_eq!(stencil.ahead(), [offset + 57, offset + 50, offset + 11]);
            assert_eq!(stencil.back(), [offset + 58, offset + 56, offset + 47]);
        }
    }

    #[test]
    fn momentum_stencil_refuses_face_count_and_usize_max() {
        let layout = Layout3::new([3, 4, 5]).unwrap();
        assert!(MomentumStencil3::new(&layout, layout.face_count()).is_none());
        assert!(MomentumStencil3::new(&layout, usize::MAX).is_none());
        assert!(MomentumStencil3::new(&layout, 0).is_some());
        assert!(MomentumStencil3::new(&layout, layout.face_count() - 1).is_some());
    }
}
