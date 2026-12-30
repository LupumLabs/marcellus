use proptest::prelude::*;

use super::*;

fn clock() -> TimeBase {
    TimeBase::of_samples(crate::SampleRate::try_from(48_000).unwrap())
}

#[test]
fn spans_admit_the_final_representable_endpoint() {
    let span = FrameSpan::new(clock(), FramePosition::new(u64::MAX - 1), Frames(1)).unwrap();
    assert_eq!(span.end().get(), u64::MAX);
    assert_eq!(span.frames(), Frames(1));
    assert_eq!(
        FrameSpan::new(clock(), FramePosition::new(u64::MAX), Frames(1)),
        Err(FrameSpanError::EndpointOverflow)
    );
    assert_eq!(
        FrameSpan::new(clock(), FramePosition::new(5), Frames(0)),
        Err(FrameSpanError::Empty)
    );
}

#[test]
fn abandoned_preparation_and_refusal_preserve_progress() {
    let span = FrameSpan::new(clock(), FramePosition::new(19), Frames(5)).unwrap();
    let mut cursor = FrameCursor::new(span);
    {
        let prepared = cursor.prepare(Frames(2)).unwrap();
        assert_eq!(prepared.span().start().get(), 19);
        assert_eq!(prepared.span().end().get(), 21);
    }
    assert_eq!(cursor.position(), span.start());
    assert_eq!(cursor.remaining(), Frames(5));
    assert!(matches!(
        cursor.prepare(Frames(6)),
        Err(FrameSpanError::BeyondEnd { .. })
    ));
    assert_eq!(cursor.position(), span.start());
    let completed = cursor.prepare(Frames(5)).unwrap().commit();
    assert_eq!(completed, span);
    assert_eq!(cursor.position(), span.end());
    assert_eq!(cursor.remaining(), Frames(0));
    assert!(cursor.prepare(Frames(1)).is_err());
}

proptest! {
    #[test]
    fn admission_matches_unbounded_integer_arithmetic(position: u64, end: u64, count: u64) {
        let target = u128::from(position) + u128::from(count);
        let expected = if count > 0 && target <= u128::from(end) {
            Some(target as u64)
        } else {
            None
        };
        prop_assert_eq!(bounded_end(position, end, count), expected);
    }

    #[test]
    fn committed_prefixes_partition_the_original_span(
        origin in 0u64..1_000_000,
        counts in prop::collection::vec(1u64..1000, 1..100),
    ) {
        let total: u64 = counts.iter().sum();
        let span = FrameSpan::new(clock(), FramePosition::new(origin), Frames(total)).unwrap();
        let mut cursor = FrameCursor::new(span);
        let mut expected = origin;
        for count in counts {
            let completed = cursor.prepare(Frames(count)).unwrap().commit();
            prop_assert_eq!(completed.start().get(), expected);
            prop_assert_eq!(completed.frames().get(), count);
            prop_assert_eq!(completed.time_base(), clock());
            expected += count;
            prop_assert_eq!(cursor.position().get(), expected);
        }
        prop_assert_eq!(cursor.position(), span.end());
        prop_assert_eq!(cursor.remaining(), Frames(0));
    }
}
