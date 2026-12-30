use super::*;
use crate::simplicial_helicity::{KuhnAuditMode, audit_kuhn_bridge};
use proptest::prelude::*;

fn wave(x: f64, y: f64) -> [[f64; 3]; 4] {
    [[x, 0.0, 2.0], [0.0, y, 2.0], [-x, 0.0, 2.0], [0.0, -y, 2.0]]
}

#[test]
fn orientation_guide_and_oblique_rejection() {
    let dims = [1, 1, 4];
    assert_eq!(axial_helicity(dims, &wave(2.0, 3.0), Axis3::Z), Ok(-12.0));
    assert_eq!(axial_helicity(dims, &wave(2.0, -3.0), Axis3::Z), Ok(12.0));
    let shifted = wave(2.0, 3.0).map(|[x, y, _]| [x + 5.0, y - 7.0, f64::MAX]);
    assert_eq!(axial_helicity(dims, &shifted, Axis3::Z), Ok(-12.0));
    let oblique = shifted
        .into_iter()
        .flat_map(|r| [r, r.map(|v| -v)])
        .collect::<Vec<_>>();
    assert_eq!(axial_helicity([2, 1, 4], &oblique, Axis3::Z), Ok(0.0));
}

#[test]
fn transverse_mean_cancellation_preserves_the_small_word() {
    let mut rows = Vec::new();
    for row in wave(1.0, 1.0) {
        rows.extend([[f64::MAX; 3], row, [-f64::MAX; 3]]);
    }
    // Three copies of the wave at one third amplitude.
    assert_eq!(axial_helicity([3, 1, 4], &rows, Axis3::Z), Ok(-2.0 / 3.0));
}

#[test]
fn two_half_subnormals_survive_the_final_rounding() {
    let field = wave(2.0_f64.powi(-537), 2.0_f64.powi(-538));
    assert_eq!(
        axial_helicity([1, 1, 4], &field, Axis3::Z),
        Ok(-f64::from_bits(1))
    );
    assert_eq!(
        axial_helicity([1, 1, 4], &wave(f64::MAX, f64::MAX), Axis3::Z),
        Err(AxialError::Overflow)
    );
}

#[test]
fn admission_checks_all_components_and_counts_before_reduction() {
    for dims in [[0, 1, 1], [usize::MAX, 1, 1], [MAX_GRID_EXTENT; 3]] {
        assert_eq!(
            axial_helicity(dims, &[], Axis3::X),
            Err(AxialError::Extents(dims))
        );
    }
    assert_eq!(
        axial_helicity([2; 3], &[], Axis3::Y),
        Err(AxialError::Shape {
            expected: 8,
            actual: 0
        })
    );
    let mut field = wave(1.0, 1.0);
    field[3][2] = f64::NAN;
    assert_eq!(
        axial_helicity([1, 1, 4], &field, Axis3::Z),
        Err(AxialError::NonFinite {
            site: 3,
            component: 2
        })
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn exact_agreement_with_six_tetrahedra_on_all_three_axes(
        potential in prop::collection::vec((-100_i64..=100, -100_i64..=100), 1..=9),
        scale in -30_i32..=30,
    ) {
        let n = potential.len();
        for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
            let z = axis.index();
            let (x,y) = ((z+1)%3,(z+2)%3);
            let mut dims = [1;3];
            dims[x]=2;
            dims[y]=3;
            dims[z]=n;
            let stride = dims[..z].iter().product::<usize>();
            let guide = [3,-4,5];
            let mut alpha = Vec::new();
            let mut flux = Vec::new();
            for site in 0..6*n {
                let j = site / stride % n;
                let (a,b) = potential[j];
                let (c,d) = potential[(j+1)%n];
                let mut edge = [0;3];
                edge[x]=a;
                edge[y]=b;
                alpha.push(edge);
                let mut face = guide;
                face[x] += b - d;
                face[y] += c - a;
                flux.push(face);
            }
            let witness = audit_kuhn_bridge(dims,guide,&alpha,&flux,KuhnAuditMode::ExactPotential).unwrap();
            let input = flux.into_iter().map(|r| r.map(|x| x as f64 * 2_f64.powi(scale))).collect::<Vec<_>>();
            let expected = (witness.kuhn_whitney_108 as f64 / 108.0)*2_f64.powi(2*scale);
            prop_assert_eq!(axial_helicity(dims, &input, axis).unwrap(), expected);
        }
    }
}
