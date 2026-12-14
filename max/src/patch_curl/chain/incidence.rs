use super::Seam;

#[derive(Clone, Copy)]
pub(super) enum Side {
    Lower,
    Higher,
}

impl Side {
    const fn index(self) -> usize {
        match self {
            Self::Lower => 0,
            Self::Higher => 1,
        }
    }
}

fn append_patch(seams: &[Seam], patch: usize, end: usize, mut ids: Vec<usize>) -> Vec<usize> {
    let mut seam = 0;
    while seam < seams.len() {
        if seams[seam].ends[end] == patch {
            ids.push(seam);
        }
        seam += 1;
    }
    ids
}

// The caller reserves both empty vectors. Each seam belongs to at most one row.
pub(super) fn populate(
    seams: &[Seam],
    patches: usize,
    side: Side,
    mut offsets: Vec<usize>,
    mut ids: Vec<usize>,
) -> (Vec<usize>, Vec<usize>) {
    let end = side.index();
    offsets.push(0);
    let mut patch = 0;
    while patch < patches {
        ids = append_patch(seams, patch, end, ids);
        offsets.push(ids.len());
        patch += 1;
    }
    (offsets, ids)
}
