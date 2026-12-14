//! The N4 chain synthesised from its checked reference and the supplied
//! barrier schedule, at `C = 1` and at the real kernel factor `C = 237/250`.
//! Pins are in docs/periodic-terminal-continuation.adoc.
use super::terminal_continuation::{
    GRID_BITS, TERMINAL_RADIUS, UNIT_RADIUS, barriers, operands, rational, synthesise_n4,
};
use super::terminal_reference::residual;
use super::terminal_verdict::{big, from_big};
use navier::cartesian::{CertificateRefusal, ConvectionFactor, SynthesisRefusal};
use num_bigint::BigInt;
use num_rational::BigRational as R;
use std::time::Instant;

/// `r_m` at `C = 1` with one substep per cell.
const SINGLE_RADIUS: &str = "408002792538437923125557242646355462860162873086793453531/1606938044258990275541962092341162602522202993782792835301376";

fn float(x: &R) -> f64 {
    x.numer().to_string().parse::<f64>().unwrap() / x.denom().to_string().parse::<f64>().unwrap()
}

/// `up(x) = ceil(x 2^GRID_BITS)/2^GRID_BITS`.
fn up(x: &R) -> R {
    let grid = R::from_integer(BigInt::from(1) << GRID_BITS);
    (x * &grid).ceil() / grid
}

/// The supplied record rounds `E` and `Rout` to decimal grids and keeps the
/// exact polynomial `alpha`, so no dyadic grid reproduces it. At `2^-200`
/// the synthesised `alpha` is the supplied one rounded up, and every
/// synthesised `r_next` stays at or below the supplied `Rout`.
#[test]
fn the_unit_factor_synthesis_closes_below_the_supplied_record() {
    let residual = residual();
    let start = Instant::now();
    let bound = synthesise_n4(residual, &ConvectionFactor::unit(), 8, barriers()).unwrap();
    println!("C = 1 synthesis, 160 substeps: {:?}", start.elapsed());
    let chain = bound.chain();
    assert_eq!(chain.records().len(), 160);
    let times: Vec<_> = (0..=160).map(|i| rational(&format!("{i}/800"))).collect();
    assert_eq!(chain.times(), times.as_slice());
    let supplied = operands();
    let mut reproduced = 0;
    for (record, given) in chain.records().iter().zip(&supplied) {
        let o = record.operands();
        assert_eq!(big(&o.rate), up(&big(&given.rate)));
        assert!(big(&o.outgoing) <= big(&given.outgoing));
        reproduced += usize::from(o.outgoing == given.outgoing);
    }
    assert_eq!(reproduced, 0);
    assert_eq!(chain.terminal_radius().to_string(), UNIT_RADIUS);
    let (ours, theirs) = (
        big(chain.terminal_radius()),
        big(&rational(TERMINAL_RADIUS)),
    );
    let gap = float(&((&theirs - &ours) / &theirs));
    println!(
        "r_m = {UNIT_RADIUS} ~ {:.16e}, supplied - r_m ~ {gap:.3e} r_T",
        float(&ours)
    );
    assert!(gap > 0.0 && gap < 1e-15);
}

/// A halved barrier is refused where it binds. One substep per cell with the
/// cell's last (largest) barrier passes: `h alpha` from `0.078` to `0.091`, below `1`, and the
/// larger rate costs about `1.3e-5 r_m`.
#[test]
fn n4_synthesis_controls() {
    use CertificateRefusal as E;
    let unit = ConvectionFactor::unit();
    let mut halved = barriers();
    halved[100] = from_big(&(big(&halved[100]) / BigInt::from(2)));
    let refusal = E::BarrierExceeded;
    assert_eq!(
        synthesise_n4(residual(), &unit, 8, halved).unwrap_err(),
        SynthesisRefusal::Substep {
            substep: 100,
            refusal
        }
    );
    let widest: Vec<_> = barriers().chunks(8).map(|cell| cell[7].clone()).collect();
    let single = synthesise_n4(residual(), &unit, 1, widest).unwrap();
    let radius = single.chain().terminal_radius();
    assert_eq!(single.chain().records().len(), 20);
    assert_eq!(radius.to_string(), SINGLE_RADIUS);
    assert!(
        !single
            .chain()
            .terminal_meets(&rational(UNIT_RADIUS))
            .unwrap()
    );
}
