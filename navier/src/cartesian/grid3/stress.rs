//! Integer incidence shared by the located stress, force and work operations.

use super::{Axis3, layout::Layout3};

/// The oriented face pair consumed by one velocity difference.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StressDifference3 {
    positive: usize,
    negative: usize,
}

impl StressDifference3 {
    pub(crate) fn positive(&self) -> usize {
        self.positive
    }

    pub(crate) fn negative(&self) -> usize {
        self.negative
    }
}

/// Cell anchors for the normal and pair-edge stresses incident to one face.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StressForceSites3 {
    component: usize,
    tail: usize,
    head: usize,
    back: [usize; 3],
}

impl StressForceSites3 {
    pub(crate) fn component(&self) -> usize {
        self.component
    }

    pub(crate) fn tail(&self) -> usize {
        self.tail
    }

    pub(crate) fn head(&self) -> usize {
        self.head
    }

    pub(crate) fn back(&self) -> [usize; 3] {
        self.back
    }
}

/// Return indices for `u[positive] - u[negative]` without numerical arithmetic.
#[allow(clippy::question_mark)] // Keep source branches explicit for pinned Aeneas.
pub(super) fn velocity_pair(
    layout: &Layout3,
    cell: usize,
    component: Axis3,
    direction: Axis3,
    forward: bool,
) -> Option<StressDifference3> {
    if cell >= layout.cells() {
        return None;
    }
    let Some(next) = layout.neighbor(cell, direction, forward) else {
        return None;
    };
    let Some(here) = layout.face_index(cell, component) else {
        return None;
    };
    let Some(there) = layout.face_index(next, component) else {
        return None;
    };
    if forward {
        Some(StressDifference3 {
            positive: there,
            negative: here,
        })
    } else {
        Some(StressDifference3 {
            positive: here,
            negative: there,
        })
    }
}

/// Refuse before division; admitted faces select exactly one component and cell.
#[allow(clippy::question_mark)] // Keep source neighbor calls explicit for pinned Aeneas.
pub(super) fn force_sites(layout: &Layout3, face: usize) -> Option<StressForceSites3> {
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
    let Some(x_back) = layout.neighbor(tail, Axis3::X, false) else {
        return None;
    };
    let Some(y_back) = layout.neighbor(tail, Axis3::Y, false) else {
        return None;
    };
    let Some(z_back) = layout.neighbor(tail, Axis3::Z, false) else {
        return None;
    };
    Some(StressForceSites3 {
        component,
        tail,
        head,
        back: [x_back, y_back, z_back],
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

    fn shifted(shape: [usize; 3], cell: usize, axis: usize, forward: bool) -> usize {
        let [nx, ny, _] = shape;
        let mut point = [cell % nx, cell / nx % ny, cell / (nx * ny)];
        point[axis] = (point[axis] + if forward { 1 } else { shape[axis] - 1 }) % shape[axis];
        point[0] + nx * (point[1] + ny * point[2])
    }

    #[test]
    fn stress_incidence_matches_independent_coordinates_for_every_small_grid_site() {
        for nx in 3..=5 {
            for ny in 3..=5 {
                for nz in 3..=5 {
                    let shape = [nx, ny, nz];
                    let layout = Layout3::new(shape).unwrap();
                    let n = nx * ny * nz;
                    for cell in 0..n {
                        for (component, component_axis) in AXES.into_iter().enumerate() {
                            let face = component * n + cell;
                            let sites = force_sites(&layout, face).unwrap();
                            assert_eq!(sites.component(), component);
                            assert_eq!(sites.tail(), cell);
                            assert_eq!(sites.head(), shifted(shape, cell, component, true));
                            assert_eq!(
                                sites.back(),
                                std::array::from_fn(|axis| shifted(shape, cell, axis, false))
                            );
                            for (direction, direction_axis) in AXES.into_iter().enumerate() {
                                for forward in [false, true] {
                                    let pair = velocity_pair(
                                        &layout,
                                        cell,
                                        component_axis,
                                        direction_axis,
                                        forward,
                                    )
                                    .unwrap();
                                    let here = face;
                                    let there =
                                        component * n + shifted(shape, cell, direction, forward);
                                    assert_eq!(
                                        (pair.positive(), pair.negative()),
                                        if forward {
                                            (there, here)
                                        } else {
                                            (here, there)
                                        }
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn stress_incidence_refuses_invalid_cells_and_faces_before_decoding() {
        let layout = Layout3::new([3, 4, 5]).unwrap();
        for cell in [layout.cells(), usize::MAX] {
            for axis in AXES {
                for forward in [false, true] {
                    assert!(velocity_pair(&layout, cell, axis, axis, forward).is_none());
                }
            }
        }
        for face in [layout.face_count(), usize::MAX] {
            assert!(force_sites(&layout, face).is_none());
        }
    }
}
