// Entry i names the parent of patch i + 1. Return the first patch whose
// parent does not precede it.
pub(super) fn first_late_parent(parents: &[usize]) -> Option<usize> {
    let mut seam = 0;
    while seam < parents.len() {
        if parents[seam] > seam {
            return Some(seam + 1);
        }
        seam += 1;
    }
    None
}

// The caller passes one occurrence per patch and admitted parents. A member
// is a top when it is the root or its parent is absent. Each connected
// component of the induced forest has exactly one top.
pub(super) fn tops_at_most_one(parents: &[usize], occurs: &[bool]) -> bool {
    let mut tops = 0;
    let mut patch = 0;
    while patch < occurs.len() {
        if occurs[patch] && (patch == 0 || !occurs[parents[patch - 1]]) {
            tops += 1;
        }
        patch += 1;
    }
    tops <= 1
}
