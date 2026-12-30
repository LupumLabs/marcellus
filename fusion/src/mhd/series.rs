use super::{Document, MAX_FRAMES, MAX_SERIES_BYTES, RecordError, attribute, identifier, number};
use alloc::vec::Vec;
use hce::{WorkMeter, WorkUsage};

/// A time and a checked, unescaped basename borrowed from a collection.
#[derive(Clone, Copy)]
pub struct FrameRef<'a> {
    time: f64,
    file: &'a str,
}

impl<'a> FrameRef<'a> {
    /// Physical time recorded by the producer.
    pub const fn time(self) -> f64 {
        self.time
    }

    /// A single ASCII path component. File access remains a host decision.
    pub const fn file(self) -> &'a str {
        self.file
    }
}

/// A strictly increasing, single-part PVD sequence.
pub struct Series<'a>(Vec<FrameRef<'a>>);

impl<'a> Series<'a> {
    /// Decodes the bounded collection without touching any referenced file.
    /// Charges one read word per eight bytes rounded up, one initial round,
    /// then one round and one action per entry attempted.
    ///
    /// # Errors
    ///
    /// Rejects unsupported framing, invalid time order or an unsafe basename.
    pub fn decode(bytes: &'a [u8], meter: &mut WorkMeter) -> Result<Self, RecordError> {
        let mut doc = Document::new(bytes, MAX_SERIES_BYTES, meter)?;
        doc.expect(r#"<VTKFile type="Collection" version="0.1" byte_order="LittleEndian">"#)?;
        doc.expect("<Collection>")?;
        let mut frames = Vec::<FrameRef>::new();
        loop {
            let mut line = doc.next()?;
            if line == "</Collection>" {
                break;
            }
            if frames.len() == MAX_FRAMES {
                return Err(RecordError::Frames);
            }
            meter.charge(WorkUsage {
                read_words: 0,
                rounds: 1,
                actions: 1,
            })?;
            let time = attribute(&mut line, "<DataSet timestep=\"")
                .and_then(number)
                .ok_or(RecordError::Time(doc.line))?;
            if frames.last().is_some_and(|old| time <= old.time) {
                return Err(RecordError::Time(doc.line));
            }
            let file = attribute(&mut line, " group=\"\" part=\"0\" file=\"")
                .filter(|name| name.strip_suffix(".vti").is_some_and(identifier))
                .ok_or(RecordError::File(doc.line))?;
            if line != "/>" {
                return Err(RecordError::Syntax(doc.line));
            }
            frames.try_reserve(1).map_err(|_| RecordError::Allocation)?;
            frames.push(FrameRef { time, file });
        }
        doc.finish()?;
        if frames.is_empty() {
            return Err(RecordError::Frames);
        }
        Ok(Self(frames))
    }

    /// Entries in physical time order.
    pub fn frames(&self) -> &[FrameRef<'a>] {
        &self.0
    }

    /// Nearest frame to a finite seek time. A tie selects the earlier frame.
    pub fn nearest(&self, time: f64) -> Option<FrameRef<'a>> {
        if !time.is_finite() {
            return None;
        }
        let i = self.0.partition_point(|entry| entry.time < time);
        match i {
            0 => self.0.first().copied(),
            n if n == self.0.len() => self.0.last().copied(),
            _ => {
                let (before, after) = (self.0[i - 1], self.0[i]);
                // Compare twice the offset from the midpoint without
                // overflow or a spurious tie at widely separated times.
                let mut offset = hce::ExactSum64::ZERO;
                offset
                    .add_slice(&[time, time, -before.time, -after.time])
                    .ok()?;
                Some(if offset.signum() <= 0 { before } else { after })
            }
        }
    }
}
