use super::super::{ArcUse, RelationshipDisposition, RelationshipKind, RelationshipOccurrence};

pub(super) fn classify_relationships<R: RelationshipKind>(
    relationships: &mut [RelationshipOccurrence<R>],
) {
    // XBRL 2.1 section 3.5.3.9.7.4 leaves order in relationship equivalence.
    let mut indexes = (0..relationships.len()).collect::<Vec<_>>();
    indexes.sort_unstable_by(|left, right| {
        relationships[*left]
            .order()
            .cmp(&relationships[*right].order())
            .then_with(|| {
                relationships[*left]
                    .equivalence_attributes()
                    .cmp(relationships[*right].equivalence_attributes())
            })
            .then_with(|| {
                relationships[*left]
                    .relationship()
                    .cmp(relationships[*right].relationship())
            })
            .then_with(|| left.cmp(right))
    });
    let mut dispositions = vec![RelationshipDisposition::Effective; relationships.len()];
    let mut group_start = 0;
    while group_start < indexes.len() {
        let first = indexes[group_start];
        let mut group_end = group_start + 1;
        while group_end < indexes.len() {
            let candidate = indexes[group_end];
            if relationships[first].order() != relationships[candidate].order()
                || relationships[first].equivalence_attributes()
                    != relationships[candidate].equivalence_attributes()
                || relationships[first].relationship() != relationships[candidate].relationship()
            {
                break;
            }
            group_end += 1;
        }
        let group = &indexes[group_start..group_end];
        let highest_priority = group
            .iter()
            .map(|index| relationships[*index].priority())
            .max()
            .expect("an equivalence group is non-empty");
        let highest_is_prohibiting = group.iter().any(|index| {
            relationships[*index].priority() == highest_priority
                && relationships[*index].arc_use() == ArcUse::Prohibited
        });
        if highest_is_prohibiting {
            for index in group {
                dispositions[*index] = match relationships[*index].arc_use() {
                    ArcUse::Optional => RelationshipDisposition::Prohibited,
                    ArcUse::Prohibited => RelationshipDisposition::Prohibiting,
                };
            }
        } else {
            // Canonical source order makes XBRL's application-dependent choice deterministic.
            let effective = group
                .iter()
                .copied()
                .filter(|index| {
                    relationships[*index].priority() == highest_priority
                        && relationships[*index].arc_use() == ArcUse::Optional
                })
                .min()
                .expect("a non-prohibiting highest priority is optional");
            for index in group {
                dispositions[*index] = if relationships[*index].arc_use() == ArcUse::Prohibited {
                    RelationshipDisposition::Prohibiting
                } else if *index == effective {
                    RelationshipDisposition::Effective
                } else {
                    RelationshipDisposition::Overridden
                };
            }
        }
        group_start = group_end;
    }
    for (relationship, disposition) in relationships.iter_mut().zip(dispositions) {
        relationship.set_disposition(disposition);
    }
}
