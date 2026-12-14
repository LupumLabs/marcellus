use navier::reference::{
    duration::Duration,
    operations::FiniteBinary64,
    rhs::AuditBudget,
    transport::periodic::{
        Periodic,
        audit::{EndpointBudget, EndpointConclusion, EndpointLimit, EndpointReport},
    },
};

#[test]
fn assesses_periodic_endpoint_through_reference_api() {
    let one = 1.0_f64.to_bits();
    let unit = FiniteBinary64::from_bits(one).unwrap();
    let source = [unit; 3];
    let model = Periodic::new(&source, unit, unit).unwrap();
    let duration = Duration::from_bits(one).unwrap();
    let limit = EndpointLimit::from_bits(one).unwrap();

    // The constant source has zero residual, so the bound equals the candidate jump.
    for (first_cell, conclusion) in [
        (2.0_f64, EndpointConclusion::WithinLimit),
        (3.0_f64, EndpointConclusion::Inconclusive),
    ] {
        let candidate = [first_cell.to_bits(), one, one];
        let report: EndpointReport = model
            .assess_endpoint(
                &candidate,
                duration,
                limit,
                &mut AuditBudget::new(2),
                &mut EndpointBudget::new(1),
            )
            .unwrap();
        assert_eq!(report.conclusion(), conclusion);
        assert_eq!(report.candidate(), candidate);
    }
}
