use super::*;
use crate::{
    CellPickups, SCAN_PERIOD, VELOCITY_CEILING_M_S, prepare_cell, response::Error, scan,
    tests::renders,
};

fn assert_bits(left: &[f32], right: &[f32]) {
    assert_eq!(left.len(), right.len());
    for (index, (&left, &right)) in left.iter().zip(right).enumerate() {
        assert_eq!(left.to_bits(), right.to_bits(), "sample {index}");
    }
}

#[test]
fn retries_keep_the_earliest_observation_and_continue_the_frozen_score() {
    let stroke = &renders()[1];
    let (expected_cell, expected_mean) = (GUARD.first..GUARD.past)
        .find_map(|cell| {
            let start = cell * CELL_SAMPLES;
            let sum = stroke.velocity[start..start + CELL_SAMPLES]
                .iter()
                .fold(0.0, |sum, &sample| sum + f64::from(sample));
            let mean = sum / CELL_SAMPLES as f64;
            (mean >= GUARD.threshold).then_some((cell, mean))
        })
        .expect("the reference release crosses the threshold");
    assert!(expected_cell > GUARD.first);

    let operator = operator().unwrap();
    let mut cued = GUARD.listen(&operator).unwrap();
    let CueOutcome::Restrike(window) = cued.cue else {
        panic!("the guarded stroke must restrike");
    };
    let onset = expected_cell + 1;
    let cut = onset * CELL_SAMPLES;
    assert_eq!(cued.voice.next_cell(), onset);
    assert_eq!(window.start_sample(), expected_cell * CELL_SAMPLES);
    assert_eq!(window.end_sample(), cut);
    assert_eq!(window.mean().to_bits(), expected_mean.to_bits());
    let time = cued.voice.state.time().to_bits();

    for _ in 0..2 {
        let mut budget = Budget::new(1);
        assert!(matches!(
            cued.voice.push(cued.cue.score(), &mut budget),
            Err(RenderError::Response(Error::Work))
        ));
        assert_eq!(budget.remaining(), 0);
        assert_eq!(cued.voice.state.time().to_bits(), time);
        assert_eq!(cued.voice.next_cell(), onset);
        assert_eq!(cued.voice.audio.height.len(), cut);
        assert_eq!(cued.voice.audio.velocity.len(), cut);
    }
    let actual = cued.finish().unwrap();
    assert_eq!(actual.cue, CueOutcome::Restrike(window));
    assert_bits(&actual.audio.velocity[..cut], &stroke.velocity[..cut]);
    let next_cell = cut..cut + CELL_SAMPLES;
    assert!(
        actual.audio.velocity[next_cell.clone()]
            .iter()
            .zip(&stroke.velocity[next_cell])
            .any(|(left, right)| left.to_bits() != right.to_bits()),
        "restrike must affect the first cell after cue sample {cut}"
    );

    let fixed = Voice::open(&operator)
        .unwrap()
        .finish(Score::RestrikeAt(onset))
        .unwrap();
    assert_bits(&actual.audio.height, &fixed.height);
    assert_bits(&actual.audio.velocity, &fixed.velocity);
}

#[test]
fn missed_cut_drains_the_original_release() {
    let operator = operator().unwrap();
    let guard = Guard::new(STROKE_END, STROKE_END + 2, 1.0);
    let actual = guard.listen(&operator).unwrap().finish().unwrap();
    let CueOutcome::Release(window) = actual.cue else {
        panic!("the threshold is above the sample ceiling");
    };
    assert_eq!(window.start_sample(), (guard.past - 1) * CELL_SAMPLES);
    assert_eq!(window.end_sample(), guard.past * CELL_SAMPLES);
    let stroke = &renders()[1];
    assert_bits(&actual.audio.height, &stroke.height);
    assert_bits(&actual.audio.velocity, &stroke.velocity);
}

#[test]
fn threshold_equality_on_the_final_cell_authorizes_restrike() {
    let last = STROKE_END;
    let guard = Guard::new(last, last + 1, 0.125);
    let window = VelocityWindow::observe(FinalizedCell {
        index: last,
        velocity: [0.125; CELL_SAMPLES],
    });
    assert_eq!(guard.decide(window), Some(CueOutcome::Restrike(window)));
}

#[test]
fn late_pcm_failure_keeps_the_committed_prefix_and_endpoint() {
    let operator = operator().unwrap();
    let mut voice = Voice::open(&operator).unwrap();
    voice
        .push(Score::Stroke, &mut Budget::new(CELL_WORK))
        .unwrap();
    let cell = voice.next_cell();
    assert_eq!(cell, 1);
    let time = voice.state.time().to_bits();
    let coefficients = *voice.state.values();
    let height = voice.audio.height.clone();
    let velocity = voice.audio.velocity.clone();

    // The second cell grows past the velocity ceiling with this pickup gain.
    for weight in voice.pickup.transverse.iter_mut().flatten() {
        *weight *= 32.0;
    }
    let candidate = prepare_cell(
        &mut voice.state,
        Score::Stroke,
        cell,
        &mut Budget::new(CELL_WORK),
    )
    .unwrap();
    let pickups = CellPickups::new(&voice.pickup, candidate.receipt());
    let first_invalid = (0..CELL_SAMPLES)
        .find(|&offset| {
            let sample = cell * CELL_SAMPLES + offset;
            let frame = pickups.sample(offset as f64 / CELL_SAMPLES as f64);
            let velocity = frame.read(&scan()[sample % SCAN_PERIOD])[1];
            !velocity.is_finite() || velocity.abs() > VELOCITY_CEILING_M_S
        })
        .expect("the candidate crosses the velocity ceiling");
    assert!(first_invalid >= 8, "first rejected offset {first_invalid}");
    candidate.cancel();

    assert!(matches!(
        voice.push(Score::Stroke, &mut Budget::new(CELL_WORK)),
        Err(RenderError::Ceiling {
            quantity: "transverse velocity m/s",
            ..
        })
    ));
    assert_eq!(voice.next_cell(), cell);
    assert_eq!(voice.state.time().to_bits(), time);
    assert_eq!(voice.state.values(), &coefficients);
    assert_bits(&voice.audio.height, &height);
    assert_bits(&voice.audio.velocity, &velocity);
}
