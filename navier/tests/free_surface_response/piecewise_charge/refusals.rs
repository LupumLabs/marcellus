use super::*;

#[derive(Clone, Copy)]
enum Kind {
    Nonfinite,
    Nonpositive,
    Descriptor,
    InputCapacity,
    Arithmetic,
}

fn refuses(packet: PiecewiseCellWordsV1, dual: DualNodeWords, kind: Kind) {
    let p = packet.clone();
    let d = dual.clone();
    let refusal = evaluate_cell(&packet, &dual).unwrap_err();
    assert!(
        matches!(
            (kind, refusal),
            (Kind::Nonfinite, ChargeRefusal::Nonfinite)
                | (Kind::Nonpositive, ChargeRefusal::Nonpositive)
                | (Kind::Descriptor, ChargeRefusal::Descriptor)
                | (Kind::InputCapacity, ChargeRefusal::InputCapacity)
                | (Kind::Arithmetic, ChargeRefusal::ArithmeticCapacity(_))
        ),
        "unexpected refusal {refusal:?}"
    );
    assert_eq!(packet, p);
    assert_eq!(dual, d);
}

#[test]
fn nonfinite_original_dual_and_provenance_words_refuse_without_mutation() {
    let packet = empty([1.0; 6], 1.0);
    for location in 0..6 {
        let mut p = packet.clone();
        match location {
            0 => p.parameters[2] = f64::NAN.to_bits(),
            1 => p.duration = f64::INFINITY.to_bits(),
            2 => p.stages[1][2].transverse[53][1] = f64::NEG_INFINITY.to_bits(),
            3 => p.endpoint_load[1][2][2][1] = f64::NAN.to_bits(),
            4 => p.stage_load[0][1][1][0] = f64::INFINITY.to_bits(),
            _ => p.stage_times[1] = f64::NAN.to_bits(),
        }
        refuses(p, DualNodeWords::ZERO, Kind::Nonfinite);
    }
    let mut dual = DualNodeWords::ZERO;
    dual.values[2][2].poloidal[71][1] = f64::NAN.to_bits();
    refuses(packet, dual, Kind::Nonfinite);
}

#[test]
fn nonpositive_physical_words_and_wrong_literal_waves_refuse_without_mutation() {
    let packet = empty([1.0; 6], 1.0);
    for i in 0..7 {
        for value in [0.0_f64, -0.0, -1.0] {
            let mut p = packet.clone();
            if i == 6 {
                p.duration = value.to_bits();
            } else {
                p.parameters[i] = value.to_bits();
            }
            refuses(p, DualNodeWords::ZERO, Kind::Nonpositive);
        }
    }
    let mut p = packet;
    p.integer_waves[2][1] += 1;
    refuses(p, DualNodeWords::ZERO, Kind::Descriptor);
}

#[test]
fn fractional_integer_subnormal_and_complete_arithmetic_capacity_boundaries_are_explicit() {
    let base = empty([1.0; 6], 1.0);
    let mut p = base.clone();
    p.source[0].height[0] = 2.0_f64.powi(-256).to_bits();
    let admitted = evaluate_cell(&p, &DualNodeWords::ZERO).unwrap();
    assert_eq!(admitted.statistics().fractional_bits, 256);
    p.source[0].height[0] = 2.0_f64.powi(-257).to_bits();
    refuses(p, DualNodeWords::ZERO, Kind::InputCapacity);
    for word in [1_u64, 0x0010_0000_0000_0000] {
        let mut p = base.clone();
        p.parameters[2] = word;
        assert!(Parameters::from_bits(p.parameters).is_ok());
        refuses(p, DualNodeWords::ZERO, Kind::InputCapacity);
    }
    let mut p = base.clone();
    p.parameters[0] = 2.0_f64.powi(63).to_bits();
    assert_eq!(
        evaluate_cell(&p, &DualNodeWords::ZERO)
            .unwrap()
            .statistics()
            .integer_bits,
        64
    );
    p.parameters[0] = 2.0_f64.powi(64).to_bits();
    assert!(Parameters::from_bits(p.parameters).is_ok());
    refuses(p, DualNodeWords::ZERO, Kind::InputCapacity);
    let mut p = empty([2.0_f64.powi(63); 6], 2.0_f64.powi(63));
    p.source[0].height[0] = 2.0_f64.powi(-256).to_bits();
    refuses(p, DualNodeWords::ZERO, Kind::Arithmetic);
}
