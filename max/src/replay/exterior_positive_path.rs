//! Exact controls for positive tail admission, replay, and evaluation.

use crate::replay::whitney::{
    ExteriorCancellationModel, ExteriorDefectRow, ExteriorPathError, ExteriorPathVertex,
    ExteriorPositivePath, ExteriorPrefixError, ExteriorPrefixWitness, ExteriorRowOwner,
    ExteriorStencilTerm,
};

struct OriginalPath {
    scale: i32,
    vertices: Vec<ExteriorPathVertex>,
    retained: Vec<bool>,
    target: Vec<ExteriorStencilTerm>,
    stencils: Vec<(ExteriorRowOwner, Vec<ExteriorStencilTerm>)>,
}

struct RowDirectory {
    rows: Vec<ExteriorDefectRow>,
    entries: Vec<ExteriorStencilTerm>,
}

fn term(column: usize, numerator: i32) -> ExteriorStencilTerm {
    ExteriorStencilTerm { column, numerator }
}

fn active(vertex: usize, swapped: bool) -> usize {
    3 * vertex + 2 * usize::from(swapped)
}

fn half_path(count: usize, scale: i32) -> Vec<ExteriorPathVertex> {
    (0..count)
        .map(|i| ExteriorPathVertex {
            swapped: i.is_multiple_of(2) && i != 0,
            edge: if i + 1 < count { scale / 2 } else { 0 },
            weak: scale,
        })
        .collect()
}

impl OriginalPath {
    fn new(vertices: Vec<ExteriorPathVertex>, prefix: usize, scale: i32) -> Self {
        let count = vertices.len();
        let stencils = (0..3 * count)
            .map(|row| {
                let vertex = row / 3;
                let here = vertices[vertex];
                let active_row = active(vertex, here.swapped);
                let diagonal = if row == active_row || row % 3 == 1 {
                    scale
                } else {
                    here.weak
                };
                let mut stencil = Vec::new();
                if diagonal != 0 {
                    stencil.push(term(row, diagonal));
                }
                if row == active_row && vertex + 1 < count && here.edge != 0 {
                    stencil.push(term(
                        active(vertex + 1, vertices[vertex + 1].swapped),
                        -here.edge,
                    ));
                }
                (ExteriorRowOwner::Vertex(vertex), stencil)
            })
            .collect();
        Self {
            scale,
            vertices,
            retained: (0..count).map(|i| i < prefix).collect(),
            target: vec![term(0, scale / 2)],
            stencils,
        }
    }

    fn directory(&self) -> RowDirectory {
        let mut entries = Vec::new();
        let rows = self
            .stencils
            .iter()
            .map(|(owner, stencil)| {
                entries.extend_from_slice(stencil);
                ExteriorDefectRow {
                    owner: *owner,
                    end: entries.len(),
                }
            })
            .collect();
        RowDirectory { rows, entries }
    }

    fn model<'a>(&'a self, directory: &'a RowDirectory) -> ExteriorCancellationModel<'a> {
        ExteriorCancellationModel::new(
            self.stencils.len(),
            self.scale.try_into().unwrap(),
            &self.retained,
            &directory.rows,
            &directory.entries,
            &self.target,
        )
        .unwrap()
    }

    fn reject(&self, prefix: usize, error: ExteriorPathError) {
        let directory = self.directory();
        assert_eq!(
            ExteriorPositivePath::new(self.model(&directory), &self.vertices, prefix).unwrap_err(),
            error,
        );
    }

    fn apply_words(&self, state: &[i32]) -> Vec<i32> {
        self.stencils
            .iter()
            .map(|(_, stencil)| stencil.iter().map(|t| t.numerator * state[t.column]).sum())
            .collect()
    }
}

#[test]
fn same_signed_witness_survives_the_gap_closure_and_remote_port_swap() {
    const H: usize = 10;
    let mut positive = half_path(14, 16);
    positive[0].edge = -8;
    for vertex in &mut positive[H + 1..] {
        vertex.weak = 1;
    }
    let mut singular = half_path(17, 16);
    singular[0].edge = -8;
    singular[H + 1].swapped = true;
    singular[H + 1].edge = -8;
    for vertex in &mut singular[H + 1..] {
        vertex.weak = 0;
    }
    let weights = [512, -256, -128, -64, -32, -16, -8, -4, -2, -1];
    let prefix = positive[..H].to_vec();
    let witness = ExteriorPrefixWitness {
        model_denominator: 16,
        vertices: &prefix,
        halo_swapped: true,
        factor_denominator: 1024,
        weights: &weights,
    };
    for path in [positive, singular] {
        let original = OriginalPath::new(path, H, 16);
        let directory = original.directory();
        let admitted =
            ExteriorPositivePath::new(original.model(&directory), &original.vertices, H).unwrap();
        let receipt = admitted.verify_prefix(witness).unwrap();
        let (one, tail) = receipt.tail_squared_gain();
        assert_eq!((one, tail), (1, 3_145_728));
        assert!(one * 1_000_000 < tail);
        assert_eq!(receipt.evaluation_squared_gain(), (1, 3));
        assert_eq!(receipt.factor_denominator(), 1024);

        let mut residual = vec![19; original.stencils.len()];
        residual[0] = i32::MAX;
        residual[3] = i32::MIN;
        residual[8] = -17;
        for (i, vertex) in original.vertices.iter().take(H).enumerate().skip(3) {
            residual[active(i, vertex.swapped)] = 0;
        }
        let expected = 512 * i128::from(i32::MAX) - 256 * i128::from(i32::MIN) + 2176;
        assert_eq!(receipt.evaluate(&residual), Ok(expected));
        assert_eq!(
            receipt.evaluate(&residual[1..]),
            Err(ExteriorPrefixError::ResidualLength),
        );
    }
}

#[test]
fn unseen_compatible_unit_halo_residual_has_nonzero_target_error() {
    // Numerators for x from the root through the halo, with denominator 2^h.
    for h in [9, 10] {
        let original = OriginalPath::new(half_path(13, 16), h, 16);
        let directory = original.directory();
        let path =
            ExteriorPositivePath::new(original.model(&directory), &original.vertices, h).unwrap();
        let weights: Vec<_> = (0..h).map(|i| 1_i64 << (h - i - 1)).collect();
        let receipt = path
            .verify_prefix(ExteriorPrefixWitness {
                model_denominator: 16,
                vertices: &original.vertices[..h],
                halo_swapped: original.vertices[h].swapped,
                factor_denominator: 1 << h,
                weights: &weights,
            })
            .unwrap();
        let mut state = vec![0; original.stencils.len()];
        for (i, vertex) in original.vertices.iter().take(h + 1).enumerate() {
            state[active(i, vertex.swapped)] = 1 << i;
        }
        let residual = original.apply_words(&state);
        let halo = active(h, original.vertices[h].swapped);
        let residual_scale = 16 << h;
        assert_eq!(residual[halo], residual_scale);
        assert_eq!(residual.iter().filter(|&&value| value != 0).count(), 1);
        assert_eq!(receipt.evaluate(&residual), Ok(0));
        let target = original.target[0];
        let error_numerator = target.numerator * state[target.column];
        assert_eq!(error_numerator, 8);
        assert!(
            u64::try_from(error_numerator.pow(2)).unwrap() * receipt.tail_squared_gain().1
                <= u64::try_from(residual_scale.pow(2)).unwrap()
        );

        // On denominator 2^(h+1), combine two halo preimages for 2 e_h + e_(h+1).
        for (i, vertex) in original.vertices.iter().take(h + 2).enumerate() {
            let row = active(i, vertex.swapped);
            state[row] = 4 * state[row] + (1 << i);
        }
        let aligned = original.apply_words(&state);
        assert_eq!(receipt.evaluate(&aligned), Ok(0));
        let target_word = i64::from(target.numerator * state[target.column]);
        assert_eq!(target_word, 40);
        let squared_aligned_norm: i64 = aligned.iter().map(|&word| i64::from(word).pow(2)).sum();
        assert_eq!(
            squared_aligned_norm,
            5 * i64::from(2 * residual_scale).pow(2)
        );
        assert_eq!(
            1_000_000 * target_word.pow(2) < squared_aligned_norm,
            h == 10
        );
    }
}

#[test]
fn admission_binds_complete_original_rows_and_halo() {
    let mut original = OriginalPath::new(half_path(6, 16), 2, 16);
    // The last retained row must couple to the actual switched halo port.
    original.stencils[3].1[1].column = 6;
    original.reject(2, ExteriorPathError::Row(3));
    original.stencils[3].1[1].column = 8;
    original.stencils[3].0 = ExteriorRowOwner::Seam(0, 1);
    original.reject(2, ExteriorPathError::Row(3));
    original.stencils[3].0 = ExteriorRowOwner::Vertex(0);
    original.reject(2, ExteriorPathError::Row(3));
    original.stencils[3].0 = ExteriorRowOwner::Vertex(1);

    // An extra coefficient well outside the replay region changes the full operator.
    original.stencils[13].1.push(term(17, 1));
    original.reject(2, ExteriorPathError::Row(13));
    original.stencils[13].1.pop();
    original.stencils[13].1.clear();
    original.reject(2, ExteriorPathError::Row(13));
    original.stencils[13].1.push(term(13, 16));
    let directory = original.directory();
    ExteriorPositivePath::new(original.model(&directory), &original.vertices, 2).unwrap();
}

#[test]
fn admission_rejects_out_of_grammar_completion_data() {
    for edge in [0, -9, 9] {
        let mut vertices = half_path(6, 16);
        vertices[4].edge = edge;
        OriginalPath::new(vertices, 2, 16).reject(2, ExteriorPathError::Coefficients(4));
    }
    for weak in [-1, 17] {
        let mut vertices = half_path(6, 16);
        vertices[5].weak = weak;
        OriginalPath::new(vertices, 2, 16).reject(2, ExteriorPathError::Coefficients(5));
    }
    let mut original = OriginalPath::new(half_path(6, 16), 2, 16);
    original.vertices[4].edge = i32::MIN;
    original.reject(2, ExteriorPathError::Coefficients(4));
    original.vertices[4].edge = 8;
    original.vertices[5].edge = 1;
    original.reject(2, ExteriorPathError::Coefficients(5));
    original.vertices[5].edge = 0;
    original.vertices[0].swapped = true;
    original.reject(2, ExteriorPathError::Root);
    original.vertices[0].swapped = false;
    original.vertices[0].weak = 15;
    original.reject(2, ExteriorPathError::Root);
    original.vertices[0].weak = 16;
    for target in [
        vec![term(0, 7)],
        vec![term(1, 8)],
        vec![term(0, 8), term(1, 1)],
    ] {
        original.target = target;
        original.reject(2, ExteriorPathError::Target);
    }
    original.target = vec![term(0, 8)];
    original.retained[1] = false;
    original.reject(2, ExteriorPathError::Region(1));
    original.retained[1] = true;
    original.retained[5] = true;
    original.reject(2, ExteriorPathError::Region(5));
    original.retained.push(false);
    original.reject(2, ExteriorPathError::OriginalShape);
}

#[test]
fn admission_requires_both_complete_original_directories() {
    let original = OriginalPath::new(half_path(6, 16), 2, 16);
    let directory = original.directory();
    let missing_last = &directory.rows[..17];
    let shortened = &directory.entries[..missing_last.last().unwrap().end];
    for (columns, rows, entries) in [
        (19, &directory.rows[..], &directory.entries[..]),
        (21, &directory.rows[..], &directory.entries[..]),
        (18, missing_last, shortened),
    ] {
        let model = ExteriorCancellationModel::new(
            columns,
            16,
            &original.retained,
            rows,
            entries,
            &original.target,
        )
        .unwrap();
        assert_eq!(
            ExteriorPositivePath::new(model, &original.vertices, 2).unwrap_err(),
            ExteriorPathError::OriginalShape,
        );
    }
}

#[test]
fn replay_checks_every_word_and_exact_signed_recurrence() {
    let mut vertices = half_path(6, 6);
    vertices[0].edge = -2;
    vertices[2].weak = 0;
    let original = OriginalPath::new(vertices, 3, 6);
    let directory = original.directory();
    let path =
        ExteriorPositivePath::new(original.model(&directory), &original.vertices, 3).unwrap();
    let mut witness = ExteriorPrefixWitness {
        model_denominator: 6,
        vertices: &original.vertices[..3],
        halo_swapped: false,
        factor_denominator: 12,
        weights: &[6, -2, -1],
    };
    let valid = witness;
    let check = |witness, error| assert_eq!(path.verify_prefix(witness).unwrap_err(), error);

    witness.model_denominator = 12;
    check(witness, ExteriorPrefixError::ModelScale);
    witness = valid;
    witness.vertices = &valid.vertices[..2];
    check(witness, ExteriorPrefixError::Shape);
    witness = valid;
    witness.weights = &valid.weights[..2];
    check(witness, ExteriorPrefixError::Shape);
    witness = valid;
    witness.factor_denominator = 0;
    check(witness, ExteriorPrefixError::FactorScale);
    witness = valid;
    witness.halo_swapped = true;
    check(witness, ExteriorPrefixError::Halo);
    witness = valid;
    witness.weights = &[5, -2, -1];
    check(witness, ExteriorPrefixError::Weight(0));
    witness.weights = &[6, 2, -1];
    check(witness, ExteriorPrefixError::Weight(1));
    witness.weights = &[6, -2, 1];
    check(witness, ExteriorPrefixError::Weight(2));

    for different in [
        ExteriorPathVertex {
            swapped: false,
            edge: 3,
            weak: 0,
        },
        ExteriorPathVertex {
            swapped: true,
            edge: -3,
            weak: 0,
        },
        ExteriorPathVertex {
            swapped: true,
            edge: 3,
            weak: 1,
        },
    ] {
        let recorded = [valid.vertices[0], valid.vertices[1], different];
        assert_eq!(
            path.verify_prefix(ExteriorPrefixWitness {
                vertices: &recorded,
                ..valid
            })
            .unwrap_err(),
            ExteriorPrefixError::Vertex(2),
        );
    }

    let receipt = path.verify_prefix(valid).unwrap();
    let mut residual = [13; 18];
    residual[0] = 2;
    residual[3] = -3;
    residual[8] = 4;
    assert_eq!(receipt.evaluate(&residual), Ok(14));
}

#[test]
fn replay_horizon_accepts_sixteen_weights_and_requires_a_halo() {
    let original = OriginalPath::new(half_path(18, 16), 16, 16);
    let directory = original.directory();
    let path =
        ExteriorPositivePath::new(original.model(&directory), &original.vertices, 16).unwrap();
    let weights: Vec<_> = (0..16).map(|i| 1_i64 << (62 - i)).collect();
    let receipt = path
        .verify_prefix(ExteriorPrefixWitness {
            model_denominator: 16,
            vertices: &original.vertices[..16],
            halo_swapped: true,
            factor_denominator: 1 << 63,
            weights: &weights,
        })
        .unwrap();
    assert_eq!(receipt.tail_squared_gain(), (1, 3 * 4_u64.pow(16)));
    assert_eq!(
        receipt.evaluate(&[i32::MIN; 54]),
        Ok(i128::from(i32::MIN) * ((1_i128 << 63) - (1_i128 << 47))),
    );

    OriginalPath::new(half_path(18, 16), 17, 16).reject(17, ExteriorPathError::PrefixLength);
    OriginalPath::new(half_path(18, 16), 0, 16).reject(0, ExteriorPathError::PrefixLength);
    OriginalPath::new(half_path(16, 16), 16, 16).reject(16, ExteriorPathError::PrefixLength);
}

#[test]
fn an_admitted_prefix_can_exceed_the_exact_weight_scale() {
    let mut vertices = half_path(15, 32);
    for vertex in &mut vertices[..14] {
        vertex.edge = 1;
    }
    let thirteen = OriginalPath::new(vertices.clone(), 13, 32);
    let directory = thirteen.directory();
    let path =
        ExteriorPositivePath::new(thirteen.model(&directory), &thirteen.vertices, 13).unwrap();
    // The last weight is 1/(2 * 32^12), so this is the minimum common scale.
    let denominator = 1_u64 << 61;
    let mut weights: Vec<_> = (0..13).map(|i| 1_i64 << (5 * (12 - i))).collect();
    let receipt = path
        .verify_prefix(ExteriorPrefixWitness {
            model_denominator: 32,
            vertices: &thirteen.vertices[..13],
            halo_swapped: thirteen.vertices[13].swapped,
            factor_denominator: denominator,
            weights: &weights,
        })
        .unwrap();
    assert_eq!(receipt.factor_denominator(), denominator);

    let fourteen = OriginalPath::new(vertices, 14, 32);
    let directory = fourteen.directory();
    let path =
        ExteriorPositivePath::new(fourteen.model(&directory), &fourteen.vertices, 14).unwrap();
    // Every exact representation of the next weight needs a multiple of 2^66.
    let required = u128::from(denominator) * 32;
    assert_eq!(required, 1_u128 << 66);
    assert!(u64::try_from(required).is_err());
    weights.push(0);
    assert_eq!(
        path.verify_prefix(ExteriorPrefixWitness {
            model_denominator: 32,
            vertices: &fourteen.vertices[..14],
            halo_swapped: fourteen.vertices[14].swapped,
            factor_denominator: denominator,
            weights: &weights,
        })
        .unwrap_err(),
        ExteriorPrefixError::Weight(13),
    );
}
