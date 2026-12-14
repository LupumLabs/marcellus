use super::{
    Checkpoint, Endpoint, EndpointLedger, Error, Grid, curl_row, ledger, verify_checkpoint,
};

/// Exact endpoints of an aligned fine-to-coarse event at one physical time.
#[derive(Clone, Copy, Debug)]
pub struct RemapReceipt<'a> {
    /// Fine-grid field and history immediately before restriction.
    pub fine: Checkpoint<'a>,
    /// Coarse-grid field and history at the same time.
    pub coarse: Checkpoint<'a>,
}

/// Native and anchored readouts on the two grids and the signed event jump.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RemapLedger {
    /// Verified fine-grid endpoint.
    pub fine: EndpointLedger,
    /// Verified coarse-grid endpoint.
    pub coarse: EndpointLedger,
    /// Coarse minus fine helicity in eighths, also the anchored increment.
    pub jump_eighths: i128,
}

/// Verify aligned restriction with one common origin on the periodic box.
///
/// The fine guide uses integrated face units. Its coarse lift is derived
/// by summing the corresponding fine guide faces. Both endpoint primitives
/// are checked in their own gauges. The signed face sums and the curl of
/// the restricted fine primitive must reproduce the coarse flux. Work
/// is linear in the fine-grid size and uses constant additional storage.
pub fn verify_remap(
    fine_grid: Grid,
    coarse_grid: Grid,
    fine_guide: [i16; 3],
    receipt: RemapReceipt<'_>,
) -> Result<RemapLedger, Error> {
    let restriction = Restriction::new(fine_grid, coarse_grid)?;
    let fine_guide = fine_guide.map(i64::from);
    let coarse_guide = restriction.coarse_guide(fine_guide);
    let fine = verify_checkpoint(fine_grid, fine_guide, receipt.fine, Endpoint::Before)?;
    let coarse = verify_checkpoint(coarse_grid, coarse_guide, receipt.coarse, Endpoint::After)?;

    for (site, &flux) in receipt.coarse.flux.iter().enumerate() {
        if restriction.face_row(site, receipt.fine.flux) != flux.map(i64::from) {
            return Err(Error::RemapFluxMismatch { site });
        }
        let (_, plus) = coarse_grid.neighbors(site);
        let [x, y, z] = plus.map(|p| restriction.edge_row(p, receipt.fine.potential));
        let curl = curl_row(restriction.edge_row(site, receipt.fine.potential), x, y, z);
        if std::array::from_fn(|i| curl[i] + coarse_guide[i]) != flux.map(i64::from) {
            return Err(Error::RemapCurlMismatch { site });
        }
    }

    let jump_eighths = ledger::remap_delta(
        fine.helicity_eighths,
        coarse.helicity_eighths,
        receipt.fine.history.sixteenths(),
        receipt.coarse.history.sixteenths(),
    )?;
    Ok(RemapLedger {
        fine,
        coarse,
        jump_eighths,
    })
}

pub(super) struct Restriction {
    fine: Grid,
    coarse: Grid,
    ratio: [usize; 3],
}

impl Restriction {
    pub(super) fn new(fine: Grid, coarse: Grid) -> Result<Self, Error> {
        let fine_extent = fine.extents();
        let coarse_extent = coarse.extents();
        let fine_length = fine.axis_lengths();
        let coarse_length = coarse.axis_lengths();
        let mut ratio = [0; 3];
        for (i, r) in ratio.iter_mut().enumerate() {
            *r = fine_extent[i] / coarse_extent[i];
            if !fine_extent[i].is_multiple_of(coarse_extent[i])
                || *r * usize::from(fine_length[i]) != usize::from(coarse_length[i])
            {
                return Err(Error::RemapGridMismatch { axis: i });
            }
        }
        Ok(Self {
            fine,
            coarse,
            ratio,
        })
    }

    pub(super) fn coarse_guide(&self, fine: [i64; 3]) -> [i64; 3] {
        let [x, y, z] = self.ratio.map(|ratio| ratio as i64);
        [y * z * fine[0], z * x * fine[1], x * y * fine[2]]
    }

    fn fine_origin(&self, site: usize) -> [usize; 3] {
        let coarse = self.coarse.coordinates(site);
        std::array::from_fn(|i| coarse[i] * self.ratio[i])
    }

    fn face_row(&self, site: usize, field: &[[i16; 3]]) -> [i64; 3] {
        let origin = self.fine_origin(site);
        std::array::from_fn(|i| {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let mut sum = 0;
            for u in 0..self.ratio[j] {
                for v in 0..self.ratio[k] {
                    let mut child = origin;
                    child[j] += u;
                    child[k] += v;
                    sum += i64::from(field[self.fine.index(child)][i]);
                }
            }
            sum
        })
    }

    fn edge_row(&self, site: usize, field: &[[i16; 3]]) -> [i64; 3] {
        let origin = self.fine_origin(site);
        std::array::from_fn(|i| {
            let mut sum = 0;
            for u in 0..self.ratio[i] {
                let mut child = origin;
                child[i] += u;
                sum += i64::from(field[self.fine.index(child)][i]);
            }
            sum
        })
    }
}
