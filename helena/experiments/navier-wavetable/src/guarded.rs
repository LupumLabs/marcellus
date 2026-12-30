//! Select a restrike from a finalized velocity window on the continuing voice.

use super::{
    Budget, CELL_COUNT, CELL_RATE, CELL_SAMPLES, CELL_WORK, FinalizedCell, Operator, RESTRIKE_CELL,
    Render, RenderError, STROKE_END, Score, Voice, operator,
};

const GUARD: Guard = Guard::new(CELL_RATE * 2 / 5, RESTRIKE_CELL, 0.017);

/// The half-open PCM extent and signed mean of one completed 4 ms cell.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct VelocityWindow {
    cell: usize,
    mean: f64,
}

impl VelocityWindow {
    fn observe(finalized: FinalizedCell) -> Self {
        let sum = finalized.velocity.into_iter().map(f64::from).sum::<f64>();
        Self {
            cell: finalized.index,
            mean: sum / CELL_SAMPLES as f64,
        }
    }

    /// First included sample on the 48 kHz PCM clock.
    pub fn start_sample(&self) -> usize {
        self.cell * CELL_SAMPLES
    }

    /// First excluded sample, aligned to the next control cell.
    pub fn end_sample(&self) -> usize {
        self.next_cell() * CELL_SAMPLES
    }

    /// Signed mean of the normalized velocity samples before WAV quantization.
    pub fn mean(&self) -> f64 {
        self.mean
    }

    fn next_cell(&self) -> usize {
        self.cell + 1
    }
}

/// Decision and its observation from the completed run.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum CueOutcome {
    /// First qualifying window. Its exclusive end is the restrike's start.
    Restrike(VelocityWindow),
    /// Final window of a search that found no qualifying reading.
    Release(VelocityWindow),
}

impl CueOutcome {
    fn score(self) -> Score {
        match self {
            Self::Restrike(window) => Score::RestrikeAt(window.next_cell()),
            Self::Release(_) => Score::Stroke,
        }
    }
}

/// Aligned audio and the cue that selected the continuation.
#[derive(Debug)]
pub struct GuardedRender {
    pub audio: Render,
    pub cue: CueOutcome,
}

#[derive(Clone, Copy)]
struct Guard {
    first: usize,
    past: usize,
    threshold: f64,
}

impl Guard {
    const fn new(first: usize, past: usize, threshold: f64) -> Self {
        assert!(first >= STROKE_END && first < past && past <= CELL_COUNT - STROKE_END);
        assert!(threshold.is_finite());
        Self {
            first,
            past,
            threshold,
        }
    }

    fn decide(self, window: VelocityWindow) -> Option<CueOutcome> {
        if window.mean() >= self.threshold {
            Some(CueOutcome::Restrike(window))
        } else if window.next_cell() == self.past {
            Some(CueOutcome::Release(window))
        } else {
            None
        }
    }

    fn listen(self, operator: &Operator) -> Result<CuedVoice<'_>, RenderError> {
        let mut voice = Voice::open(operator)?;
        for _ in 0..self.first {
            voice.push(Score::Stroke, &mut Budget::new(CELL_WORK))?;
        }
        let cue = loop {
            let cell = voice.push(Score::Stroke, &mut Budget::new(CELL_WORK))?;
            if let Some(cue) = self.decide(VelocityWindow::observe(cell)) {
                break cue;
            }
        };
        Ok(CuedVoice { voice, cue })
    }
}

struct CuedVoice<'o> {
    voice: Voice<'o>,
    cue: CueOutcome,
}

impl CuedVoice<'_> {
    fn finish(self) -> Result<GuardedRender, RenderError> {
        Ok(GuardedRender {
            audio: self.voice.finish(self.cue.score())?,
            cue: self.cue,
        })
    }
}

/// Render a stroke and listen from 400 ms through the cell ending at 800 ms.
///
/// The first complete cell whose signed velocity mean reaches 0.017 cues a
/// second stroke at the following cell boundary. If none qualifies, the voice
/// continues its release. The physical state and absolute scan phase continue
/// through the decision.
///
/// A cell error ends the run. A subsequent call opens a fresh voice.
pub fn render_guarded_restrike() -> Result<GuardedRender, RenderError> {
    GUARD.listen(&operator()?)?.finish()
}

#[cfg(test)]
mod tests;
