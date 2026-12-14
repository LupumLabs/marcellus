use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use navier_tunnel::{
    Domain, Face, Grid, LocalVelocityBasisCurrent, LocalVelocityImpedanceError, VelocityComponent,
};

struct MeasuredAllocator;

thread_local! {
    static LARGEST_REQUEST: Cell<usize> = const { Cell::new(0) };
}

#[global_allocator]
static ALLOCATOR: MeasuredAllocator = MeasuredAllocator;

// Allocation and deallocation use the same system allocator. Measurement is thread-local.
unsafe impl GlobalAlloc for MeasuredAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = LARGEST_REQUEST.try_with(|largest| largest.set(largest.get().max(layout.size())));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[test]
fn duplicate_prefix_does_not_reserve_scratch_for_the_remaining_witness() {
    let grid = Grid::new([0.0; 3], [4096, 2, 1], 1.0).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let edge = LocalVelocityBasisCurrent {
        cell: [1, 0, 0],
        face: Face::XMax,
        words: [0, 0],
    };
    let witness = vec![edge; grid.cell_count()];
    for input in [&witness[..2], witness.as_slice()] {
        LARGEST_REQUEST.set(0);
        let result =
            domain.prepare_local_velocity_impedance(edge.cell, VelocityComponent::X, input);
        let largest = LARGEST_REQUEST.get();
        assert_eq!(
            result.unwrap_err(),
            LocalVelocityImpedanceError::InvalidEdge
        );
        // The checker visits one edge and its two endpoints before the duplicate.
        assert!(
            largest < 16 * 1024,
            "requested {largest} bytes for a duplicate prefix"
        );
    }
}
