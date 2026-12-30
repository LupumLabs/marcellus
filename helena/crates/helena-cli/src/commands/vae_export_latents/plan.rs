use std::collections::{HashMap, HashSet};
use std::num::NonZeroU64;
use std::path::Path;

use helena::provenance::{Fingerprint, sha256_hex};
use helena::{Error, Result};
use serde::Deserialize;

pub(super) const MAX_PLAN_BYTES: u64 = 1 << 20;
const MIN_SEQUENCES: usize = 4;
const MAX_SEQUENCES: usize = 4_096;
const MAX_IDENTIFIER_BYTES: usize = 128;
const SCHEMA_VERSION: u32 = 1;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawInputPlan {
    schema_version: u32,
    sequences: Vec<RawSequencePlan>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSequencePlan {
    id: String,
    source: String,
    session: String,
    population: Population,
    audio_path: String,
    start_frame: u64,
    frames: u64,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, PartialEq)]
#[serde(rename_all = "snake_case")]
pub(super) enum Population {
    Training,
    HeldOut,
}

impl Population {
    pub(super) const fn as_str(self) -> &'static str {
        match self {
            Self::Training => "training",
            Self::HeldOut => "held_out",
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct InputPlan {
    sequences: Vec<SequencePlan>,
    frames: NonZeroU64,
    fingerprint: Fingerprint,
}

impl InputPlan {
    pub(super) fn parse(path: &Path, bytes: &[u8]) -> Result<Self> {
        if bytes.len() > MAX_PLAN_BYTES as usize {
            return Err(Error::validation(format!(
                "VAE latent export plan {} exceeds the {MAX_PLAN_BYTES} byte limit",
                path.display()
            )));
        }

        let raw: RawInputPlan = serde_json::from_slice(bytes)?;
        let fingerprint = sha256_hex(bytes).parse()?;
        Self::validate(raw, fingerprint)
    }

    fn validate(raw: RawInputPlan, fingerprint: Fingerprint) -> Result<Self> {
        if raw.schema_version != SCHEMA_VERSION {
            return Err(Error::validation(format!(
                "VAE latent export plan schema_version must be {SCHEMA_VERSION}, got {}",
                raw.schema_version
            )));
        }
        if !(MIN_SEQUENCES..=MAX_SEQUENCES).contains(&raw.sequences.len()) {
            return Err(Error::validation(format!(
                "VAE latent export plan must contain {MIN_SEQUENCES}..={MAX_SEQUENCES} sequences, got {}",
                raw.sequences.len()
            )));
        }

        let mut ids = HashSet::with_capacity(raw.sequences.len());
        let mut recording_regions = HashMap::<AudioPath, Vec<(usize, FrameRegion)>>::new();
        let mut recording_identities = HashMap::with_capacity(raw.sequences.len());
        let mut session_sources = HashMap::new();
        let mut training_sessions = HashSet::new();
        let mut held_out_sessions = HashSet::new();
        let mut held_out_sources = HashMap::<SourceId, usize>::new();
        let mut population_counts = [0usize; 2];
        let mut common_frames = None;
        let mut sequences = Vec::with_capacity(raw.sequences.len());

        for (index, raw_sequence) in raw.sequences.into_iter().enumerate() {
            let label = SequenceLabel(index);
            let id = SequenceId::new(raw_sequence.id, label)?;
            if !ids.insert(id.clone()) {
                return Err(Error::validation(format!(
                    "VAE latent export plan has duplicate sequence id {:?}",
                    id.as_str()
                )));
            }

            let source = SourceId::new(raw_sequence.source, label)?;
            let session = SessionId::new(raw_sequence.session, label)?;
            let audio_path = AudioPath::new(raw_sequence.audio_path, label)?;
            let region = FrameRegion::new(raw_sequence.start_frame, raw_sequence.frames, label)?;

            let recording_identity = RecordingIdentity {
                source: source.clone(),
                session: session.clone(),
                population: raw_sequence.population,
            };
            if let Some(existing) = recording_identities.get(&audio_path) {
                if existing != &recording_identity {
                    return Err(Error::validation(format!(
                        "VAE latent export plan {label}.audio_path is assigned to multiple source, session, or population identities"
                    )));
                }
            } else {
                recording_identities.insert(audio_path.clone(), recording_identity);
            }

            if let Some(existing) = session_sources.get(&session) {
                if existing != &source {
                    return Err(Error::validation(format!(
                        "VAE latent export plan {label}.session is assigned to multiple sources"
                    )));
                }
            } else {
                session_sources.insert(session.clone(), source.clone());
            }

            if let Some(expected) = common_frames {
                if region.frames() != expected {
                    return Err(Error::validation(format!(
                        "VAE latent export plan sequences must all contain {expected} frames; sequence[{index}] contains {}",
                        region.frames()
                    )));
                }
            } else {
                common_frames = Some(region.frames());
            }

            recording_regions
                .entry(audio_path.clone())
                .or_default()
                .push((index, region));

            match raw_sequence.population {
                Population::Training => {
                    population_counts[0] += 1;
                    training_sessions.insert(session.clone());
                }
                Population::HeldOut => {
                    population_counts[1] += 1;
                    held_out_sessions.insert(session.clone());
                    *held_out_sources.entry(source.clone()).or_default() += 1;
                }
            }

            sequences.push(SequencePlan {
                id,
                source,
                session,
                population: raw_sequence.population,
                audio_path,
                region,
            });
        }

        if population_counts.into_iter().any(|count| count < 2) {
            return Err(Error::validation(
                "VAE latent export plan needs at least two training and two held-out sequences",
            ));
        }
        if training_sessions
            .iter()
            .any(|session| held_out_sessions.contains(session))
        {
            return Err(Error::validation(
                "VAE latent export plan training and held-out sessions must be disjoint",
            ));
        }
        if held_out_sources.values().any(|&count| count < 2) {
            return Err(Error::validation(
                "VAE latent export plan needs at least two held-out sequences for every held-out source",
            ));
        }
        validate_non_overlapping_regions(recording_regions)?;

        let frames = common_frames.expect("sequence count was validated as non-empty");
        Ok(Self {
            sequences,
            frames,
            fingerprint,
        })
    }

    pub(super) fn sequences(&self) -> &[SequencePlan] {
        &self.sequences
    }

    pub(super) const fn frames(&self) -> NonZeroU64 {
        self.frames
    }

    pub(super) const fn fingerprint(&self) -> Fingerprint {
        self.fingerprint
    }
}

fn validate_non_overlapping_regions(
    mut recordings: HashMap<AudioPath, Vec<(usize, FrameRegion)>>,
) -> Result<()> {
    for (path, regions) in &mut recordings {
        regions.sort_unstable_by_key(|(_, region)| region.start_frame());
        for pair in regions.windows(2) {
            let (left_index, left) = pair[0];
            let (right_index, right) = pair[1];
            if right.start_frame() < left.end_frame() {
                return Err(Error::validation(format!(
                    "VAE latent export plan sequence[{right_index}] overlaps sequence[{left_index}] in audio {:?}",
                    path.as_str()
                )));
            }
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub(super) struct SequencePlan {
    id: SequenceId,
    source: SourceId,
    session: SessionId,
    population: Population,
    audio_path: AudioPath,
    region: FrameRegion,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RecordingIdentity {
    source: SourceId,
    session: SessionId,
    population: Population,
}

impl SequencePlan {
    pub(super) fn id(&self) -> &str {
        self.id.as_str()
    }

    pub(super) fn source(&self) -> &str {
        self.source.as_str()
    }

    pub(super) fn session(&self) -> &str {
        self.session.as_str()
    }

    pub(super) const fn population(&self) -> Population {
        self.population
    }

    pub(super) fn audio_path(&self) -> &str {
        self.audio_path.as_str()
    }

    pub(super) const fn start_frame(&self) -> u64 {
        self.region.start_frame()
    }

    pub(super) const fn frames(&self) -> NonZeroU64 {
        self.region.frames()
    }

    pub(super) const fn end_frame(&self) -> u64 {
        self.region.end_frame()
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct FrameRegion {
    start_frame: u64,
    frames: NonZeroU64,
    end_frame: u64,
}

impl FrameRegion {
    fn new(start_frame: u64, frames: u64, label: SequenceLabel) -> Result<Self> {
        let frames = NonZeroU64::new(frames).ok_or_else(|| {
            Error::validation(format!(
                "VAE latent export plan {label}.frames must be positive"
            ))
        })?;
        let end_frame = start_frame.checked_add(frames.get()).ok_or_else(|| {
            Error::validation(format!(
                "VAE latent export plan {label} frame range overflows u64"
            ))
        })?;
        Ok(Self {
            start_frame,
            frames,
            end_frame,
        })
    }

    const fn start_frame(self) -> u64 {
        self.start_frame
    }

    const fn frames(self) -> NonZeroU64 {
        self.frames
    }

    const fn end_frame(self) -> u64 {
        self.end_frame
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct SequenceId(String);

impl SequenceId {
    fn new(value: String, label: SequenceLabel) -> Result<Self> {
        validate_identifier(&value, label, "id")?;
        Ok(Self(value))
    }

    fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct SourceId(String);

impl SourceId {
    fn new(value: String, label: SequenceLabel) -> Result<Self> {
        validate_identifier(&value, label, "source")?;
        Ok(Self(value))
    }

    fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct SessionId(String);

impl SessionId {
    fn new(value: String, label: SequenceLabel) -> Result<Self> {
        validate_identifier(&value, label, "session")?;
        Ok(Self(value))
    }

    fn as_str(&self) -> &str {
        &self.0
    }
}

fn validate_identifier(value: &str, label: SequenceLabel, field: &'static str) -> Result<()> {
    let mut bytes = value.bytes();
    let valid_first = bytes
        .next()
        .is_some_and(|byte| byte.is_ascii_alphanumeric());
    let valid_rest =
        bytes.all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-'));
    if value.len() > MAX_IDENTIFIER_BYTES || !valid_first || !valid_rest {
        return Err(Error::validation(format!(
            "VAE latent export plan {label}.{field} must match [A-Za-z0-9][A-Za-z0-9._-]{{0,127}}"
        )));
    }
    Ok(())
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct AudioPath(String);

impl AudioPath {
    fn new(value: String, label: SequenceLabel) -> Result<Self> {
        let valid = !value.is_empty()
            && !value.starts_with('/')
            && !value.contains(['\\', '\0'])
            && value
                .split('/')
                .all(|component| !component.is_empty() && !matches!(component, "." | ".."));
        if !valid {
            return Err(Error::validation(format!(
                "VAE latent export plan {label}.audio_path must be a normalized relative POSIX path"
            )));
        }
        Ok(Self(value))
    }

    fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, Copy)]
struct SequenceLabel(usize);

impl std::fmt::Display for SequenceLabel {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "sequence[{}]", self.0)
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use serde_json::{Value, json};

    use super::{InputPlan, MAX_PLAN_BYTES, Population};

    fn plan_path() -> &'static Path {
        Path::new("latent-export-plan.json")
    }

    fn sequence(
        id: &str,
        source: &str,
        session: &str,
        population: &str,
        audio_path: &str,
        start_frame: u64,
    ) -> Value {
        json!({
            "id": id,
            "source": source,
            "session": session,
            "population": population,
            "audio_path": audio_path,
            "start_frame": start_frame,
            "frames": 64
        })
    }

    fn valid_plan() -> Value {
        json!({
            "schema_version": 1,
            "sequences": [
                sequence("train-0", "source-a", "session-a", "training", "audio/a.wav", 0),
                sequence("train-1", "source-b", "session-b", "training", "audio/b.wav", 64),
                sequence("held-0", "source-c", "session-c", "held_out", "audio/c-0.wav", 128),
                sequence("held-1", "source-c", "session-d", "held_out", "audio/c-1.wav", 192)
            ]
        })
    }

    fn parse(value: &Value) -> helena::Result<InputPlan> {
        InputPlan::parse(plan_path(), &serde_json::to_vec(value).unwrap())
    }

    #[test]
    fn accepts_valid_plan_as_typed_values() {
        let value = valid_plan();
        let bytes = serde_json::to_vec(&value).unwrap();
        let plan = InputPlan::parse(plan_path(), &bytes).unwrap();

        assert_eq!(plan.frames().get(), 64);
        assert_eq!(
            plan.fingerprint().to_string(),
            helena::provenance::sha256_hex(&bytes)
        );
        assert_eq!(plan.sequences().len(), 4);
        let held = &plan.sequences()[2];
        assert_eq!(held.id(), "held-0");
        assert_eq!(held.source(), "source-c");
        assert_eq!(held.session(), "session-c");
        assert_eq!(held.population(), Population::HeldOut);
        assert_eq!(held.population().as_str(), "held_out");
        assert_eq!(held.audio_path(), "audio/c-0.wav");
        assert_eq!(held.start_frame(), 128);
        assert_eq!(held.frames().get(), 64);
        assert_eq!(held.end_frame(), 192);
    }

    #[test]
    fn rejects_duplicate_and_unknown_fields() {
        let duplicate = br#"{
            "schema_version": 1,
            "schema_version": 1,
            "sequences": []
        }"#;
        let error = InputPlan::parse(plan_path(), duplicate).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("duplicate field `schema_version`")
        );

        let mut unknown = valid_plan();
        unknown["unexpected"] = json!(true);
        let error = parse(&unknown).unwrap_err();
        assert!(error.to_string().contains("unknown field `unexpected`"));
    }

    #[test]
    fn rejects_invalid_and_duplicate_identifiers() {
        for (field, value) in [
            ("id", "bad/id"),
            ("source", ""),
            ("session", "session with spaces"),
            ("id", &"a".repeat(129)),
        ] {
            let mut plan = valid_plan();
            plan["sequences"][0][field] = json!(value);
            let error = parse(&plan).unwrap_err();
            assert!(
                error.to_string().contains("must match"),
                "unexpected error for {field}={value:?}: {error}"
            );
        }

        let mut plan = valid_plan();
        plan["sequences"][1]["id"] = plan["sequences"][0]["id"].clone();
        let error = parse(&plan).unwrap_err();
        assert!(error.to_string().contains("duplicate sequence id"));
    }

    #[test]
    fn rejects_non_normalized_audio_paths() {
        for path in [
            "",
            "/audio/a.wav",
            "audio\\a.wav",
            ".",
            "..",
            "./audio.wav",
            "audio/./a.wav",
            "audio/../a.wav",
            "audio//a.wav",
            "audio/a.wav/",
            "audio/\0a.wav",
        ] {
            let mut plan = valid_plan();
            plan["sequences"][0]["audio_path"] = json!(path);
            let error = parse(&plan).unwrap_err();
            assert!(
                error.to_string().contains("normalized relative POSIX path"),
                "unexpected error for {path:?}: {error}"
            );
        }
    }

    #[test]
    fn rejects_population_session_leakage() {
        let mut plan = valid_plan();
        plan["sequences"][2]["session"] = plan["sequences"][0]["session"].clone();
        plan["sequences"][2]["source"] = plan["sequences"][0]["source"].clone();

        let error = parse(&plan).unwrap_err();
        assert!(error.to_string().contains("sessions must be disjoint"));
    }

    #[test]
    fn rejects_duplicate_audio_regions() {
        let mut plan = valid_plan();
        for field in [
            "source",
            "session",
            "population",
            "audio_path",
            "start_frame",
            "frames",
        ] {
            plan["sequences"][1][field] = plan["sequences"][0][field].clone();
        }

        let error = parse(&plan).unwrap_err();
        assert!(error.to_string().contains("overlaps sequence"));

        let mut shifted = valid_plan();
        shifted["sequences"][1]["audio_path"] = shifted["sequences"][0]["audio_path"].clone();
        shifted["sequences"][1]["source"] = shifted["sequences"][0]["source"].clone();
        shifted["sequences"][1]["session"] = shifted["sequences"][0]["session"].clone();
        shifted["sequences"][1]["start_frame"] = json!(63);
        let error = parse(&shifted).unwrap_err();
        assert!(error.to_string().contains("overlaps sequence"));
    }

    #[test]
    fn rejects_recording_and_session_identity_relabeling() {
        let mut relabeled_recording = valid_plan();
        relabeled_recording["sequences"][3]["audio_path"] =
            relabeled_recording["sequences"][2]["audio_path"].clone();
        let error = parse(&relabeled_recording).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("assigned to multiple source, session, or population identities")
        );

        let mut relabeled_session = valid_plan();
        relabeled_session["sequences"][1]["session"] =
            relabeled_session["sequences"][0]["session"].clone();
        let error = parse(&relabeled_session).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("session is assigned to multiple sources")
        );
    }

    #[test]
    fn rejects_invalid_frame_bounds() {
        let mut zero = valid_plan();
        zero["sequences"][0]["frames"] = json!(0);
        assert!(
            parse(&zero)
                .unwrap_err()
                .to_string()
                .contains("must be positive")
        );

        let mut overflow = valid_plan();
        overflow["sequences"][0]["start_frame"] = json!(u64::MAX);
        assert!(
            parse(&overflow)
                .unwrap_err()
                .to_string()
                .contains("overflows u64")
        );

        let mut mismatch = valid_plan();
        mismatch["sequences"][3]["frames"] = json!(63);
        assert!(
            parse(&mismatch)
                .unwrap_err()
                .to_string()
                .contains("must all contain 64 frames")
        );
    }

    #[test]
    fn rejects_invalid_split_cardinality() {
        let mut too_few = valid_plan();
        too_few["sequences"].as_array_mut().unwrap().pop();
        assert!(
            parse(&too_few)
                .unwrap_err()
                .to_string()
                .contains("4..=4096 sequences")
        );

        let mut one_training = valid_plan();
        one_training["sequences"][1]["population"] = json!("held_out");
        one_training["sequences"][1]["source"] = json!("source-c");
        assert!(
            parse(&one_training)
                .unwrap_err()
                .to_string()
                .contains("at least two training and two held-out")
        );

        let mut singleton_held_source = valid_plan();
        singleton_held_source["sequences"][3]["source"] = json!("source-d");
        assert!(
            parse(&singleton_held_source)
                .unwrap_err()
                .to_string()
                .contains("two held-out sequences for every held-out source")
        );
    }

    #[test]
    fn rejects_sequence_and_raw_byte_limits() {
        let template = valid_plan()["sequences"][0].clone();
        let mut sequences = Vec::with_capacity(4_097);
        for index in 0..4_097 {
            let mut sequence = template.clone();
            sequence["id"] = json!(format!("sequence-{index}"));
            sequence["audio_path"] = json!(format!("audio/{index}.wav"));
            sequence["start_frame"] = json!((index as u64) * 64);
            sequences.push(sequence);
        }
        let oversized_population = json!({"schema_version": 1, "sequences": sequences});
        assert!(
            parse(&oversized_population)
                .unwrap_err()
                .to_string()
                .contains("4..=4096 sequences")
        );

        let oversized_bytes = vec![b' '; MAX_PLAN_BYTES as usize + 1];
        let error = InputPlan::parse(plan_path(), &oversized_bytes).unwrap_err();
        assert!(error.to_string().contains("exceeds the 1048576 byte limit"));
    }
}
