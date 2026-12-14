// Seam s joins lefts[s] to rights[s]. Return the first seam whose left end
// is not below its right end, whose right end is not below the patch count,
// or whose pair does not strictly follow seam s - 1 in lexicographic order.
pub(super) fn first_bad_seam(lefts: &[usize], rights: &[usize], patches: usize) -> Option<usize> {
    let mut seam = 0;
    while seam < lefts.len() {
        let left = lefts[seam];
        let right = rights[seam];
        if left >= right || right >= patches {
            return Some(seam);
        }
        if seam > 0 {
            let before = lefts[seam - 1];
            if before > left || (before == left && rights[seam - 1] >= right) {
                return Some(seam);
            }
        }
        seam += 1;
    }
    None
}

// Admitted seams have lefts[s] < rights[s] < occurs.len(), so a seam that
// ends at the patch starts at a smaller one.
fn has_earlier_neighbor(occurs: &[bool], lefts: &[usize], rights: &[usize], patch: usize) -> bool {
    let mut seam = 0;
    while seam < rights.len() {
        if rights[seam] == patch && occurs[lefts[seam]] {
            return true;
        }
        seam += 1;
    }
    false
}

// The caller passes one occurrence per patch and admitted seams. Every
// occurring patch after the least needs a seam from a smaller occurring
// patch, which joins the occurrences through declared seams.
pub(super) fn earlier_neighbors(occurs: &[bool], lefts: &[usize], rights: &[usize]) -> bool {
    let mut seen = false;
    let mut patch = 0;
    while patch < occurs.len() {
        if occurs[patch] {
            if seen && !has_earlier_neighbor(occurs, lefts, rights, patch) {
                return false;
            }
            seen = true;
        }
        patch += 1;
    }
    true
}
