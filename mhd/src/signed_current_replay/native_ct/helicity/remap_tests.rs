use std::num::NonZeroU8;

use super::{
    Checkpoint, Endpoint, Error, Grid, GuideHistory, MAX_SITES, RemapReceipt, verify_remap,
};

fn grid(extents: [usize; 3], lengths: [u8; 3]) -> Grid {
    Grid::new(
        extents,
        lengths.map(|length| NonZeroU8::new(length).unwrap()),
        MAX_SITES,
    )
    .unwrap()
}

fn checkpoint<'a>(
    flux: &'a [[i16; 3]],
    potential: &'a [[i16; 3]],
    history: i128,
) -> Checkpoint<'a> {
    Checkpoint {
        flux,
        potential,
        history: GuideHistory::from_sixteenths(history),
    }
}

#[test]
fn axial_six_to_three_remap_has_the_same_signed_jump_at_the_seam() {
    let fine_grid = grid([1, 1, 6], [1; 3]);
    let coarse_grid = grid([1, 1, 3], [1, 1, 2]);
    for sign in [1, -1] {
        let fine_flux = [
            [sign, 1, 2],
            [-sign, 1, 2],
            [0, -1, 2],
            [0, -1, 2],
            [0, 0, 2],
            [0, 0, 2],
        ];
        let fine_potential = [
            [0, 0, 0],
            [1, -sign, 0],
            [2, 0, 0],
            [1, 0, 0],
            [0, 0, 0],
            [0, 0, 0],
        ];
        let coarse_flux = [[0, 2, 2], [0, -2, 2], [0, 0, 2]];
        // The independent coarse primitive includes a closed edge shift.
        let coarse_potential = [[3, 1, 4], [5, 1, 4], [3, 1, 4]];
        for shift in [0, 2] {
            let mut b = fine_flux;
            let mut a = fine_potential;
            let mut c = coarse_flux;
            let mut p = coarse_potential;
            b.rotate_right(2 * shift);
            a.rotate_right(2 * shift);
            c.rotate_right(shift);
            p.rotate_right(shift);

            let out = verify_remap(
                fine_grid,
                coarse_grid,
                [0, 0, 2],
                RemapReceipt {
                    fine: checkpoint(&b, &a, 7),
                    coarse: checkpoint(&c, &p, 7),
                },
            )
            .unwrap();
            assert_eq!(out.fine.periods, [0, 0, 2]);
            assert_eq!(out.coarse.periods, out.fine.periods);
            assert_eq!(out.fine.helicity_eighths, -16 * i128::from(sign));
            assert_eq!(out.coarse.helicity_eighths, 0);
            assert_eq!(out.jump_eighths, 16 * i128::from(sign));
            assert_eq!(out.coarse.anchored_eighths, 7);
            assert_eq!(
                out.coarse.anchored_eighths - out.fine.anchored_eighths,
                out.jump_eighths
            );
        }
    }
}

#[test]
fn archived_triangle_rescales_the_transverse_guide_faces() {
    let fine_grid = grid([4, 4, 12], [1; 3]);
    let coarse_grid = grid([2, 2, 4], [2, 2, 3]);
    let flux: Vec<_> = (0..fine_grid.site_count())
        .map(|p| [[1, 0, 1], [0, 1, 1], [-1, -1, 1]][p / 16 % 3])
        .collect();
    let potential: Vec<_> = (0..fine_grid.site_count())
        .map(|p| [[0, 0, 0], [0, -1, 0], [1, -1, 0]][p / 16 % 3])
        .collect();
    let out = verify_remap(
        fine_grid,
        coarse_grid,
        [0, 0, 1],
        RemapReceipt {
            fine: checkpoint(&flux, &potential, -7),
            coarse: checkpoint(&[[0, 0, 4]; 16], &[[0, 0, 0]; 16], -7),
        },
    )
    .unwrap();
    assert_eq!(out.fine.periods, [0, 0, 16]);
    assert_eq!(out.coarse.periods, [0, 0, 16]);
    assert_eq!(out.fine.helicity_eighths, -512);
    assert_eq!(out.jump_eighths, 512);
}

#[test]
fn coarse_edge_includes_the_non_origin_fine_child() {
    let fine_grid = grid([4, 4, 4], [1; 3]);
    let coarse_grid = grid([2, 2, 2], [2; 3]);
    let mut fine_potential = [[0; 3]; 64];
    fine_potential[1] = [1, 0, 0]; // The x-edge at (1, 0, 0).
    let mut fine_flux = [[0; 3]; 64];
    fine_flux[1] = [0, -1, 1];
    fine_flux[13] = [0, 0, -1]; // (1, 3, 0), across the y seam.
    fine_flux[49] = [0, 1, 0]; // (1, 0, 3), across the z seam.

    let mut coarse_potential = [[0; 3]; 8];
    coarse_potential[0] = [1, 0, 0];
    let mut coarse_flux = [[0; 3]; 8];
    coarse_flux[0] = [0, -1, 1];
    coarse_flux[2] = [0, 0, -1];
    coarse_flux[4] = [0, 1, 0];

    let out = verify_remap(
        fine_grid,
        coarse_grid,
        [0; 3],
        RemapReceipt {
            fine: checkpoint(&fine_flux, &fine_potential, 0),
            coarse: checkpoint(&coarse_flux, &coarse_potential, 0),
        },
    )
    .unwrap();
    assert_eq!(out.fine.periods, [0; 3]);
    assert_eq!(out.coarse.periods, [0; 3]);
    assert_eq!(out.jump_eighths, 0);
}

#[test]
fn remap_rejects_other_coarse_flux_and_history() {
    let fine_grid = grid([1, 1, 6], [1; 3]);
    let coarse_grid = grid([1, 1, 3], [1, 1, 2]);
    let fine = checkpoint(&[[0; 3]; 6], &[[0; 3]; 6], 7);
    let forged = checkpoint(
        &[[1, 0, 0], [-1, 0, 0], [0; 3]],
        &[[0; 3], [0, -1, 0], [0; 3]],
        7,
    );
    assert_eq!(
        verify_remap(
            fine_grid,
            coarse_grid,
            [0; 3],
            RemapReceipt {
                fine,
                coarse: forged
            },
        ),
        Err(Error::RemapFluxMismatch { site: 0 })
    );
    let coarse = checkpoint(&[[0; 3]; 3], &[[0; 3]; 3], 8);
    let receipt = RemapReceipt { fine, coarse };
    assert_eq!(
        verify_remap(fine_grid, coarse_grid, [0; 3], receipt),
        Err(Error::HistoryMismatch)
    );
    assert_eq!(
        verify_remap(fine_grid, grid([1, 1, 3], [1; 3]), [0; 3], receipt),
        Err(Error::RemapGridMismatch { axis: 2 })
    );
}

#[test]
fn exact_endpoints_reject_period_or_shape_mismatch() {
    let fine_grid = grid([1, 1, 6], [1; 3]);
    let coarse_grid = grid([1, 1, 3], [1, 1, 2]);
    let coarse = checkpoint(&[[0; 3]; 3], &[[0; 3]; 3], 0);
    let mut b = [[0; 3]; 6];
    b[5][1] = 1;
    let fine = checkpoint(&b, &[[0; 3]; 6], 0);
    assert_eq!(
        verify_remap(
            fine_grid,
            coarse_grid,
            [0; 3],
            RemapReceipt { fine, coarse }
        ),
        Err(Error::InvalidPrimitive {
            endpoint: Endpoint::Before,
            site: 5,
        })
    );
    assert_eq!(
        Grid::new(
            [MAX_SITES as usize + 1, 1, 1],
            [NonZeroU8::MIN; 3],
            u32::MAX
        ),
        Err(Error::Grid(super::NativeCtError::SiteLimit {
            count: MAX_SITES as usize + 1,
            limit: MAX_SITES,
        }))
    );
}

#[test]
fn anchored_word_overflow_is_a_typed_refusal() {
    let grid = grid([1, 1, 3], [1; 3]);
    let flux = [[-1, 0, 0], [1, -1, 0], [0, 1, 0]];
    let potential = [[0, 0, 0], [0, 1, 0], [-1, 0, 0]];
    let fine = checkpoint(&flux, &potential, i128::MIN);
    assert_eq!(
        verify_remap(grid, grid, [0; 3], RemapReceipt { fine, coarse: fine }),
        Err(Error::ArithmeticLimit)
    );
}
