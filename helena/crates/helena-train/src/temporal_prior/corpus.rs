use std::collections::{HashMap, HashSet};
use std::path::Path;

use burn::prelude::*;
use helena::{
    ChannelLayout, Continuous, Error, Fingerprint, Latent, Result, SampleRate, TimeBase,
    provenance::sha256_hex, time::require_same_clock,
};
use helena_data::audio::resampled_frame_count;
use helena_io::{AnchoredDir, IoError, lone_filename};
use helena_model::{MAX_PRIOR_LATENT_DIM, MAX_PRIOR_LOSS_INPUT_ABS, MAX_PRIOR_WORKLOAD_ELEMENTS};
use rand::Rng as _;
use rand::rngs::StdRng;
use serde::Deserialize;

const MANIFEST_SCHEMA_VERSION: u32 = 1;
const MANIFEST_FILE: &str = "latent-history-manifest.json";
const REPORT_FILE: &str = "latent-export-report.json";
const COMPLETED_FILE: &str = "completed";
const SEQUENCES_DIR: &str = "sequences";
const MAX_COMPLETION_BYTES: u64 = 1 << 10;
const MAX_MANIFEST_BYTES: u64 = 1 << 20;
const MAX_REPORT_BYTES: u64 = 8 << 20;
const MAX_LATENT_SEQUENCE_BYTES: u64 = 64 << 20;

/// Maximum number of sequence entries admitted from one exported latent directory.
pub const MAX_EXPORT_SEQUENCES: usize = 4_096;

/// Maximum total latent scalars admitted across one [`TemporalPriorCorpus`].
pub const MAX_CORPUS_ELEMENTS: usize = 64 << 20;

/// Disjoint partition role for a latent sequence.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum TemporalPriorSplit {
    Train,
    Eval,
}

impl TemporalPriorSplit {
    /// Parse the published `helena vae-export-latents` population vocabulary
    /// (`"training"` / `"held_out"`).
    fn parse_population(raw: &str) -> Result<Self> {
        match raw {
            "training" => Ok(Self::Train),
            "held_out" => Ok(Self::Eval),
            other => Err(Error::validation(format!(
                "temporal prior sequence population ({} bytes) must be 'training' or 'held_out'",
                other.len()
            ))),
        }
    }
}

const MAX_IDENTIFIER_BYTES: usize = 128;

/// Enforce the published canonical identifier grammar `[A-Za-z0-9][A-Za-z0-9._-]{0,127}`
/// so whitespace or noncanonical aliases cannot split one recording session across partitions.
fn validate_canonical_identifier(field: &'static str, value: &str) -> Result<()> {
    let mut bytes = value.bytes();
    let valid_first = bytes.next().is_some_and(|b| b.is_ascii_alphanumeric());
    let valid_rest = bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'));
    if value.len() > MAX_IDENTIFIER_BYTES || !valid_first || !valid_rest {
        return Err(Error::validation(format!(
            "temporal prior {field} ({} bytes) must match [A-Za-z0-9][A-Za-z0-9._-]{{0,127}}",
            value.len()
        )));
    }
    Ok(())
}

/// One validated continuous latent sequence bound to a recording session and split.
#[derive(Clone, Debug)]
pub struct TemporalPriorSequence {
    id: String,
    session_id: String,
    split: TemporalPriorSplit,
    latent: Latent<Continuous>,
}

impl TemporalPriorSequence {
    /// Construct a validated sequence for a temporal-prior corpus.
    pub fn new(
        id: impl Into<String>,
        session_id: impl Into<String>,
        split: TemporalPriorSplit,
        latent: Latent<Continuous>,
    ) -> Result<Self> {
        let id = id.into();
        let session_id = session_id.into();
        validate_canonical_identifier("sequence id", &id)?;
        validate_canonical_identifier("session_id", &session_id)?;
        let frames = latent.repr().frames();
        let dim = latent.repr().dim();
        if frames == 0 || dim == 0 {
            return Err(Error::validation(format!(
                "temporal prior sequence {id:?} must have positive shape, got [{frames}, {dim}]"
            )));
        }
        if dim > MAX_PRIOR_LATENT_DIM {
            return Err(Error::validation(format!(
                "temporal prior sequence {id:?} latent_dim ({dim}) exceeds maximum {MAX_PRIOR_LATENT_DIM}"
            )));
        }
        Ok(Self {
            id,
            session_id,
            split,
            latent,
        })
    }

    pub fn id(&self) -> &str {
        &self.id
    }

    pub fn session_id(&self) -> &str {
        &self.session_id
    }

    pub const fn split(&self) -> TemporalPriorSplit {
        self.split
    }

    pub fn latent(&self) -> &Latent<Continuous> {
        &self.latent
    }

    pub fn frames(&self) -> usize {
        self.latent.repr().frames()
    }

    pub fn dim(&self) -> usize {
        self.latent.repr().dim()
    }
}

/// Session-disjoint, clock-uniform continuous latent corpus for training and
/// evaluating a [`helena_model::TemporalPrior`].
#[derive(Clone, Debug)]
pub struct TemporalPriorCorpus {
    time_base: TimeBase,
    latent_dim: usize,
    codec_artifact_fingerprint: Fingerprint,
    train: Vec<TemporalPriorSequence>,
    eval: Vec<TemporalPriorSequence>,
    max_abs_latent: f32,
}

impl TemporalPriorCorpus {
    /// Build a validated corpus from in-memory session-labeled latent sequences.
    ///
    /// Enforces non-empty train and eval splits, unique sequence IDs, strict
    /// session disjointness between train and eval, identical [`TimeBase`] and
    /// `latent_dim`, bounded total element count, and finite values within
    /// `max_abs_latent` (defaulting to [`MAX_PRIOR_LOSS_INPUT_ABS`]). Callers
    /// supplying in-memory sequences remain responsible for recording-level
    /// identity and content uniqueness across sessions (which
    /// [`Self::load_from_export_dir`] enforces automatically from export reports).
    pub fn from_sequences(
        codec_artifact_fingerprint: Fingerprint,
        sequences: Vec<TemporalPriorSequence>,
        max_abs_latent: Option<f32>,
    ) -> Result<Self> {
        Self::from_sequences_with_element_limit(
            codec_artifact_fingerprint,
            sequences,
            max_abs_latent,
            MAX_CORPUS_ELEMENTS,
        )
    }

    pub(super) fn from_sequences_with_element_limit(
        codec_artifact_fingerprint: Fingerprint,
        sequences: Vec<TemporalPriorSequence>,
        max_abs_latent: Option<f32>,
        max_elements: usize,
    ) -> Result<Self> {
        let bound = validate_max_abs_latent(max_abs_latent)?;
        if sequences.is_empty() {
            return Err(Error::validation(
                "temporal prior corpus requires at least one train and one eval sequence",
            ));
        }

        let first = &sequences[0];
        let time_base = first.latent.time_base();
        let latent_dim = first.dim();
        let mut seen_ids = HashSet::with_capacity(sequences.len());
        let mut train_sessions = HashSet::new();
        let mut eval_sessions = HashSet::new();
        let mut train = Vec::new();
        let mut eval = Vec::new();
        let mut total_elements: usize = 0;
        let mut observed_max_abs: f32 = 0.0;

        for seq in sequences {
            if !seen_ids.insert(seq.id.clone()) {
                return Err(Error::validation(format!(
                    "duplicate temporal prior sequence id {:?}",
                    seq.id
                )));
            }
            require_same_clock(time_base, seq.latent.time_base())?;
            if seq.dim() != latent_dim {
                return Err(Error::shape(vec![latent_dim], vec![seq.dim()]));
            }
            let seq_elems = seq
                .frames()
                .checked_mul(seq.dim())
                .ok_or_else(|| Error::validation("temporal prior sequence size overflow"))?;
            total_elements = total_elements
                .checked_add(seq_elems)
                .filter(|&total| total <= max_elements)
                .ok_or_else(|| {
                    Error::validation(format!(
                        "temporal prior corpus exceeds element ceiling {max_elements}"
                    ))
                })?;

            let slice = seq.latent.repr().values();
            if slice.len() != seq_elems {
                return Err(Error::shape(vec![seq_elems], vec![slice.len()]));
            }
            for &value in slice {
                if !value.is_finite() {
                    return Err(Error::NonFinite {
                        context: "temporal prior corpus latent value",
                    });
                }
                let abs = value.abs();
                if abs > bound {
                    return Err(Error::validation(format!(
                        "temporal prior sequence {:?} latent magnitude {abs} exceeds bound {bound}",
                        seq.id
                    )));
                }
                if abs > observed_max_abs {
                    observed_max_abs = abs;
                }
            }

            match seq.split {
                TemporalPriorSplit::Train => {
                    train_sessions.insert(seq.session_id.clone());
                    train.push(seq);
                }
                TemporalPriorSplit::Eval => {
                    eval_sessions.insert(seq.session_id.clone());
                    eval.push(seq);
                }
            }
        }

        if train.is_empty() || eval.is_empty() {
            return Err(Error::validation(format!(
                "temporal prior corpus requires non-empty train and eval splits (got {} train, {} eval)",
                train.len(),
                eval.len()
            )));
        }
        if let Some(overlap) = train_sessions.intersection(&eval_sessions).next() {
            return Err(Error::validation(format!(
                "temporal prior train and eval splits share recording session {overlap:?}"
            )));
        }

        Ok(Self {
            time_base,
            latent_dim,
            codec_artifact_fingerprint,
            train,
            eval,
            max_abs_latent: observed_max_abs,
        })
    }

    /// Verify internal digest consistency and load a published
    /// `helena vae-export-latents` directory bound to `expected_codec_artifact`.
    ///
    /// Uses descriptor-relative, symlink-safe, bounded reads to verify the
    /// completion marker, manifest SHA-256, export report SHA-256, frozen codec
    /// artifact binding, unique sequence IDs and paths, recording custody,
    /// aggregate element ceiling, and every sequence file SHA-256 before
    /// assembling the session-disjoint corpus. The export directory carries
    /// internal digest consistency rather than an independent cryptographic
    /// signature.
    pub fn load_from_export_dir(
        dir: impl AsRef<Path>,
        expected_codec_artifact: &Fingerprint,
        max_abs_latent: Option<f32>,
    ) -> Result<Self> {
        Self::load_from_export_dir_with_limits(
            dir.as_ref(),
            expected_codec_artifact,
            max_abs_latent,
            MAX_CORPUS_ELEMENTS,
            MAX_EXPORT_SEQUENCES,
        )
    }

    pub(super) fn load_from_export_dir_with_limits(
        dir: &Path,
        expected_codec_artifact: &Fingerprint,
        max_abs_latent: Option<f32>,
        max_elements: usize,
        max_sequences: usize,
    ) -> Result<Self> {
        let _ = validate_max_abs_latent(max_abs_latent)?;
        require_anchored_filesystem_capabilities()?;
        let anchored = AnchoredDir::open(dir).map_err(dir_io_err)?;

        let completion_bytes = anchored
            .read_bounded(COMPLETED_FILE, MAX_COMPLETION_BYTES)
            .map_err(dir_io_err)?;
        let completion: CompletionRecord =
            serde_json::from_slice(&completion_bytes).map_err(|err| {
                Error::validation(format!(
                    "invalid latent export completion ({:?} at line {} col {})",
                    err.classify(),
                    err.line(),
                    err.column()
                ))
            })?;
        if completion.schema_version != MANIFEST_SCHEMA_VERSION {
            return Err(Error::validation(format!(
                "unsupported latent export completion schema {}",
                completion.schema_version
            )));
        }
        if completion.manifest != MANIFEST_FILE || completion.report != REPORT_FILE {
            return Err(Error::validation(
                "latent export completion record references unexpected manifest or report filename",
            ));
        }
        let expected_manifest_fp = parse_bare_sha256(&completion.manifest_sha256)?;
        let expected_report_fp = parse_bare_sha256(&completion.report_sha256)?;

        let report_bytes = anchored
            .read_bounded(REPORT_FILE, MAX_REPORT_BYTES)
            .map_err(dir_io_err)?;
        let actual_report_fp: Fingerprint = sha256_hex(&report_bytes).parse()?;
        if actual_report_fp != expected_report_fp {
            return Err(Error::validation(format!(
                "latent export report digest {actual_report_fp} disagrees with completion {expected_report_fp}"
            )));
        }
        let report: LatentExportReportCheck =
            serde_json::from_slice(&report_bytes).map_err(|err| {
                Error::validation(format!(
                    "invalid latent export report ({:?} at line {} col {})",
                    err.classify(),
                    err.line(),
                    err.column()
                ))
            })?;
        if report.method != "vae_continuous_latent_export_v1" {
            return Err(Error::validation(format!(
                "unexpected latent export report method ({} bytes)",
                report.method.len()
            )));
        }
        if report.region_coordinate_space != "experiment_sample_rate_frames_after_resampling" {
            return Err(Error::validation(format!(
                "unsupported latent export region_coordinate_space ({} bytes)",
                report.region_coordinate_space.len()
            )));
        }
        let target_rate = SampleRate::try_from(report.sample_rate)?;
        let expected_layout = ChannelLayout::from_channels(report.channels)?;

        let manifest_bytes = anchored
            .read_bounded(MANIFEST_FILE, MAX_MANIFEST_BYTES)
            .map_err(dir_io_err)?;
        let actual_manifest_fp: Fingerprint = sha256_hex(&manifest_bytes).parse()?;
        if actual_manifest_fp != expected_manifest_fp {
            return Err(Error::validation(format!(
                "latent export manifest digest {actual_manifest_fp} disagrees with completion {expected_manifest_fp}"
            )));
        }
        if report.manifest_fingerprint != actual_manifest_fp {
            return Err(Error::validation(format!(
                "latent export report manifest_fingerprint {} disagrees with manifest {}",
                report.manifest_fingerprint, actual_manifest_fp
            )));
        }
        let manifest: LatentHistoryManifest =
            serde_json::from_slice(&manifest_bytes).map_err(|err| {
                Error::validation(format!(
                    "invalid latent export manifest ({:?} at line {} col {})",
                    err.classify(),
                    err.line(),
                    err.column()
                ))
            })?;
        if manifest.schema_version != MANIFEST_SCHEMA_VERSION {
            return Err(Error::validation(format!(
                "unsupported latent export manifest schema {}",
                manifest.schema_version
            )));
        }
        let manifest_codec_fp = parse_bare_sha256(&manifest.codec_artifact_sha256)?;
        let manifest_evidence_fp = parse_bare_sha256(&manifest.codec_evidence_sha256)?;
        if manifest_codec_fp != *expected_codec_artifact {
            return Err(Error::validation(format!(
                "latent export codec artifact {manifest_codec_fp} does not match expected {expected_codec_artifact}"
            )));
        }
        let derived_artifact = Fingerprint::combine(&[
            report.checkpoint_metadata_fingerprint,
            report.weights_fingerprint,
        ]);
        if report.codec_artifact_fingerprint != *expected_codec_artifact
            || derived_artifact != *expected_codec_artifact
        {
            return Err(Error::validation(format!(
                "latent export report codec provenance ({}, derived {derived_artifact}) disagrees with expected {expected_codec_artifact}",
                report.codec_artifact_fingerprint
            )));
        }
        if report.codec_evidence_fingerprint != manifest_evidence_fp {
            return Err(Error::validation(format!(
                "latent export report codec_evidence_fingerprint {} disagrees with manifest {}",
                report.codec_evidence_fingerprint, manifest_evidence_fp
            )));
        }
        if report.sequences.len() != manifest.sequences.len() {
            return Err(Error::validation(format!(
                "latent export report sequence count ({}) disagrees with manifest ({})",
                report.sequences.len(),
                manifest.sequences.len()
            )));
        }
        if manifest.sequences.len() > max_sequences {
            return Err(Error::validation(format!(
                "latent export manifest has {} sequences, exceeding maximum {max_sequences}",
                manifest.sequences.len()
            )));
        }
        let expected_audio_frames = report
            .latent_frames_per_sequence
            .checked_mul(report.latent_stride as usize)
            .ok_or_else(|| Error::validation("latent export audio frame length overflow"))?;
        if expected_audio_frames == 0 || report.audio_frames_per_sequence != expected_audio_frames {
            return Err(Error::validation(format!(
                "latent export report audio_frames_per_sequence ({}) disagrees with latent_frames_per_sequence ({}) * latent_stride ({})",
                report.audio_frames_per_sequence,
                report.latent_frames_per_sequence,
                report.latent_stride
            )));
        }
        let declared_total_values = manifest
            .sequences
            .len()
            .checked_mul(report.latent_frames_per_sequence)
            .and_then(|v| v.checked_mul(report.latent_dim))
            .ok_or_else(|| Error::validation("latent export declared value count overflow"))?;
        if declared_total_values != report.total_latent_values {
            return Err(Error::validation(format!(
                "latent export report total_latent_values ({}) disagrees with sequences * latent_frames_per_sequence * latent_dim ({declared_total_values})",
                report.total_latent_values
            )));
        }
        if report.total_latent_values > max_elements {
            return Err(Error::validation(format!(
                "latent export exceeds corpus element ceiling {max_elements}"
            )));
        }
        let audio_by_path = validate_export_input_audio(
            &report.input_audio,
            target_rate,
            expected_layout.channels(),
        )?;
        let mut recording_owner: HashMap<Fingerprint, (String, String, TemporalPriorSplit)> =
            HashMap::new();
        let mut recording_regions: HashMap<Fingerprint, Vec<(u64, u64)>> = HashMap::new();
        let mut session_source: HashMap<String, String> = HashMap::new();

        let mut seen_ids = HashSet::with_capacity(manifest.sequences.len());
        let mut seen_paths = HashSet::with_capacity(manifest.sequences.len());
        let mut seen_content_fps = HashSet::with_capacity(manifest.sequences.len());
        let mut cumulative_elements: usize = 0;
        let mut sequences = Vec::with_capacity(manifest.sequences.len());

        for (entry, rep_entry) in manifest.sequences.into_iter().zip(report.sequences.iter()) {
            validate_canonical_identifier("export sequence id", &entry.id)?;
            validate_canonical_identifier("export sequence source", &entry.source)?;
            validate_canonical_identifier("export sequence session", &entry.session)?;
            let canonical_path = validate_export_sequence_path(&entry.path)?;
            if !seen_ids.insert(entry.id.clone()) {
                return Err(Error::validation(format!(
                    "duplicate sequence id {:?} in latent export manifest",
                    entry.id
                )));
            }
            if !seen_paths.insert(canonical_path) {
                return Err(Error::validation(format!(
                    "duplicate sequence path {:?} in latent export manifest",
                    entry.path
                )));
            }
            let expected_seq_fp = parse_bare_sha256(&entry.sha256)?;
            if rep_entry.id != entry.id
                || rep_entry.source != entry.source
                || rep_entry.session != entry.session
                || rep_entry.population != entry.population
                || rep_entry.path != entry.path
                || rep_entry.fingerprint != expected_seq_fp
            {
                return Err(Error::validation(format!(
                    "latent export report sequence {:?} disagrees with manifest entry",
                    entry.id
                )));
            }
            let split = TemporalPriorSplit::parse_population(&entry.population)?;
            if let Some(prev_src) = session_source.get(&entry.session) {
                if prev_src != &entry.source {
                    return Err(Error::validation(format!(
                        "export session {:?} is assigned to multiple sources ({prev_src:?} vs {:?})",
                        entry.session, entry.source
                    )));
                }
            } else {
                session_source.insert(entry.session.clone(), entry.source.clone());
            }
            let Some(&(norm_audio_fp, normalized_frames)) =
                audio_by_path.get(&rep_entry.audio_path)
            else {
                return Err(Error::validation(format!(
                    "latent export sequence {:?} references unknown audio_path",
                    entry.id
                )));
            };
            if rep_entry.frames != report.audio_frames_per_sequence as u64 {
                return Err(Error::validation(format!(
                    "latent export sequence {:?} audio frames ({}) disagrees with audio_frames_per_sequence ({})",
                    entry.id, rep_entry.frames, report.audio_frames_per_sequence
                )));
            }
            let region_end = rep_entry
                .start_frame
                .checked_add(rep_entry.frames)
                .ok_or_else(|| {
                    Error::validation(format!(
                        "latent export sequence {:?} audio region end overflows u64",
                        entry.id
                    ))
                })?;
            if region_end > normalized_frames as u64 {
                return Err(Error::validation(format!(
                    "latent export sequence {:?} region [{}..{region_end}) exceeds normalized_frames ({normalized_frames})",
                    entry.id, rep_entry.start_frame
                )));
            }
            recording_regions
                .entry(norm_audio_fp)
                .or_default()
                .push((rep_entry.start_frame, region_end));
            if let Some((prev_src, prev_sess, prev_split)) = recording_owner.get(&norm_audio_fp) {
                if prev_src != &entry.source || prev_sess != &entry.session || *prev_split != split
                {
                    return Err(Error::validation(format!(
                        "recording for sequence {:?} assigned inconsistent source/session/population",
                        entry.id
                    )));
                }
            } else {
                recording_owner.insert(
                    norm_audio_fp,
                    (entry.source.clone(), entry.session.clone(), split),
                );
            }
            let seq_bytes = anchored
                .read_bounded(&entry.path, MAX_LATENT_SEQUENCE_BYTES)
                .map_err(dir_io_err)?;
            let actual_seq_fp: Fingerprint = sha256_hex(&seq_bytes).parse()?;
            if actual_seq_fp != expected_seq_fp {
                return Err(Error::validation(format!(
                    "latent sequence {:?} digest {actual_seq_fp} disagrees with manifest {expected_seq_fp}",
                    entry.path
                )));
            }
            let ContinuousOnlyLatent::Continuous(latent) =
                serde_json::from_slice::<ContinuousOnlyLatent>(&seq_bytes).map_err(|err| {
                    Error::validation(format!(
                        "sequence {:?} must be a valid continuous latent ({:?} at line {} col {})",
                        entry.id,
                        err.classify(),
                        err.line(),
                        err.column()
                    ))
                })?;
            let seq = TemporalPriorSequence::new(entry.id, entry.session, split, latent)?;
            if seq.frames() != report.latent_frames_per_sequence {
                return Err(Error::validation(format!(
                    "latent sequence {:?} has {} frames, disagreeing with report latent_frames_per_sequence {}",
                    seq.id(),
                    seq.frames(),
                    report.latent_frames_per_sequence
                )));
            }
            if seq.dim() != report.latent_dim {
                return Err(Error::validation(format!(
                    "latent sequence {:?} has latent_dim {}, disagreeing with report latent_dim {}",
                    seq.id(),
                    seq.dim(),
                    report.latent_dim
                )));
            }
            if seq.latent().time_base().sample_rate().get() != report.sample_rate
                || seq.latent().time_base().stride().get() != report.latent_stride
            {
                return Err(Error::validation(format!(
                    "latent sequence {:?} clock ({} Hz / {}) disagrees with report ({} Hz / {})",
                    seq.id(),
                    seq.latent().time_base().sample_rate().get(),
                    seq.latent().time_base().stride().get(),
                    report.sample_rate,
                    report.latent_stride
                )));
            }
            let content_fp = canonical_latent_content_fingerprint(seq.latent())?;
            if !seen_content_fps.insert(content_fp) {
                return Err(Error::validation(format!(
                    "latent export contains duplicate canonical latent content for sequence {:?}",
                    seq.id()
                )));
            }
            let seq_elems = seq
                .frames()
                .checked_mul(seq.dim())
                .ok_or_else(|| Error::validation("temporal prior sequence size overflow"))?;
            cumulative_elements = cumulative_elements
                .checked_add(seq_elems)
                .filter(|&total| total <= max_elements)
                .ok_or_else(|| {
                    Error::validation(format!(
                        "latent export exceeds corpus element ceiling {max_elements}"
                    ))
                })?;
            sequences.push(seq);
        }

        for mut regions in recording_regions.into_values() {
            regions.sort_unstable_by_key(|&(start, end)| (start, end));
            for pair in regions.windows(2) {
                if pair[0].1 > pair[1].0 {
                    return Err(Error::validation(format!(
                        "latent export contains overlapping recording regions [{}..{}) and [{}..{})",
                        pair[0].0, pair[0].1, pair[1].0, pair[1].1
                    )));
                }
            }
        }

        if cumulative_elements != report.total_latent_values {
            return Err(Error::validation(format!(
                "latent export decoded {cumulative_elements} values, disagreeing with report total_latent_values {}",
                report.total_latent_values
            )));
        }

        Self::from_sequences_with_element_limit(
            *expected_codec_artifact,
            sequences,
            max_abs_latent,
            max_elements,
        )
    }

    pub const fn time_base(&self) -> TimeBase {
        self.time_base
    }

    pub const fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    pub const fn codec_artifact_fingerprint(&self) -> Fingerprint {
        self.codec_artifact_fingerprint
    }

    pub const fn observed_max_abs_latent(&self) -> f32 {
        self.max_abs_latent
    }

    pub fn sequences(&self, split: TemporalPriorSplit) -> &[TemporalPriorSequence] {
        match split {
            TemporalPriorSplit::Train => &self.train,
            TemporalPriorSplit::Eval => &self.eval,
        }
    }

    pub fn total_frames(&self, split: TemporalPriorSplit) -> usize {
        self.sequences(split).iter().map(|s| s.frames()).sum()
    }

    /// Count all valid sliding window start positions of length `seq_blocks * block_frames`.
    pub fn eligible_window_count(
        &self,
        split: TemporalPriorSplit,
        block_frames: usize,
        seq_blocks: usize,
    ) -> Result<u64> {
        let window_frames = checked_window_frames(block_frames, seq_blocks)?;
        let mut total: u64 = 0;
        for seq in self.sequences(split) {
            if seq.frames() >= window_frames {
                let starts = (seq.frames() - window_frames + 1) as u64;
                total = total
                    .checked_add(starts)
                    .ok_or_else(|| Error::validation("eligible window count overflow"))?;
            }
        }
        Ok(total)
    }

    /// Sample one uniform-over-start-frames batch `[batch_size, seq_blocks, block_frames, latent_dim]`.
    pub fn sample_batch(
        &self,
        split: TemporalPriorSplit,
        block_frames: usize,
        seq_blocks: usize,
        batch_size: usize,
        rng: &mut StdRng,
        device: &Device,
    ) -> Result<Tensor<4>> {
        if batch_size == 0 {
            return Err(Error::validation("batch_size must be positive"));
        }
        let window_frames = checked_window_frames(block_frames, seq_blocks)?;
        let total_batch_elems = checked_batch_elems(batch_size, window_frames, self.latent_dim)?;

        let seqs = self.sequences(split);
        let mut prefix_counts = Vec::with_capacity(seqs.len());
        let mut total_starts: u64 = 0;
        for seq in seqs {
            if seq.frames() >= window_frames {
                let starts = (seq.frames() - window_frames + 1) as u64;
                total_starts = total_starts
                    .checked_add(starts)
                    .ok_or_else(|| Error::validation("eligible window count overflow"))?;
            }
            prefix_counts.push(total_starts);
        }
        if total_starts == 0 {
            return Err(Error::validation(format!(
                "no {split:?} sequence has at least {window_frames} frames ({seq_blocks} blocks x {block_frames} frames)"
            )));
        }
        // Probe device dtype only after all host-side shape, workload, and
        // eligibility checks succeed so rejected requests never lock Burn's
        // one-time device defaults.
        require_full_precision_device_dtype(device)?;

        let window_elems = window_frames * self.latent_dim;
        let mut buf = Vec::with_capacity(total_batch_elems);
        for _ in 0..batch_size {
            let pick = rng.random_range(0..total_starts);
            let seq_idx = prefix_counts.partition_point(|&end| end <= pick);
            let base = if seq_idx == 0 {
                0
            } else {
                prefix_counts[seq_idx - 1]
            };
            let start_frame = (pick - base) as usize;
            let start_elem = start_frame * self.latent_dim;
            buf.extend_from_slice(
                &seqs[seq_idx].latent.repr().values()[start_elem..start_elem + window_elems],
            );
        }

        Ok(Tensor::from_data(
            TensorData::new(buf, [batch_size, seq_blocks, block_frames, self.latent_dim]),
            device,
        ))
    }

    /// Stream deterministic non-overlapping batches `[batch, seq_blocks, block_frames, latent_dim]`
    /// from `split` (up to `max_windows` windows total). The iterator itself retains
    /// no previous batches, constructing one batch tensor at a time.
    #[allow(clippy::too_many_arguments)]
    pub fn for_each_non_overlapping_batch<F>(
        &self,
        split: TemporalPriorSplit,
        block_frames: usize,
        seq_blocks: usize,
        batch_size: usize,
        max_windows: usize,
        device: &Device,
        mut on_batch: F,
    ) -> Result<usize>
    where
        F: FnMut(Tensor<4>) -> Result<()>,
    {
        if batch_size == 0 || max_windows == 0 {
            return Err(Error::validation(
                "batch_size and max_windows must be positive",
            ));
        }
        let window_frames = checked_window_frames(block_frames, seq_blocks)?;
        let _ = checked_batch_elems(batch_size, window_frames, self.latent_dim)?;

        let seqs = self.sequences(split);
        if !seqs.iter().any(|seq| seq.frames() >= window_frames) {
            return Err(Error::validation(format!(
                "no {split:?} sequence has at least {window_frames} frames ({seq_blocks} blocks x {block_frames} frames)"
            )));
        }
        // Probe device dtype only after all host-side checks pass so rejected
        // requests never lock Burn's one-time device defaults.
        require_full_precision_device_dtype(device)?;
        let window_elems = window_frames * self.latent_dim;
        let mut buf = Vec::with_capacity(batch_size * window_elems);
        let mut buffered_windows = 0usize;
        let mut total_windows = 0usize;

        for seq in seqs {
            let values = seq.latent.repr().values();
            let mut start = 0usize;
            while start.saturating_add(window_frames) <= seq.frames() && total_windows < max_windows
            {
                let start_elem = start * self.latent_dim;
                buf.extend_from_slice(&values[start_elem..start_elem + window_elems]);
                buffered_windows += 1;
                total_windows += 1;
                start += window_frames;

                if buffered_windows == batch_size {
                    let tensor = Tensor::from_data(
                        TensorData::new(
                            std::mem::take(&mut buf),
                            [buffered_windows, seq_blocks, block_frames, self.latent_dim],
                        ),
                        device,
                    );
                    on_batch(tensor)?;
                    buffered_windows = 0;
                    if total_windows < max_windows {
                        buf = Vec::with_capacity(batch_size * window_elems);
                    }
                }
            }
            if total_windows >= max_windows {
                break;
            }
        }

        if buffered_windows > 0 {
            let tensor = Tensor::from_data(
                TensorData::new(
                    buf,
                    [buffered_windows, seq_blocks, block_frames, self.latent_dim],
                ),
                device,
            );
            on_batch(tensor)?;
        }

        if total_windows == 0 {
            return Err(Error::validation(format!(
                "no {split:?} sequence has at least {window_frames} frames ({seq_blocks} blocks x {block_frames} frames)"
            )));
        }
        Ok(total_windows)
    }
}

/// Checked window frame count `seq_blocks * block_frames`.
///
/// Corpus slicing accepts arbitrary positive `block_frames` (bounded by
/// [`MAX_PRIOR_WORKLOAD_ELEMENTS`] on batch construction); callers feeding
/// windows to a [`helena_model::TemporalPrior`] separately enforce the model's
/// `MAX_PRIOR_BLOCK_FRAMES` limit via [`helena_model::TemporalPriorConfig::validate`].
fn checked_window_frames(block_frames: usize, seq_blocks: usize) -> Result<usize> {
    if block_frames == 0 || seq_blocks == 0 {
        return Err(Error::validation(
            "block_frames and seq_blocks must be positive",
        ));
    }
    seq_blocks
        .checked_mul(block_frames)
        .ok_or_else(|| Error::validation("temporal prior window length overflow"))
}

fn checked_batch_elems(
    batch_size: usize,
    window_frames: usize,
    latent_dim: usize,
) -> Result<usize> {
    let elems = batch_size
        .checked_mul(window_frames)
        .and_then(|v| v.checked_mul(latent_dim))
        .ok_or_else(|| Error::validation("temporal prior batch size overflow"))?;
    if elems > MAX_PRIOR_WORKLOAD_ELEMENTS {
        return Err(Error::validation(format!(
            "temporal prior batch ({elems} elements) exceeds ceiling {MAX_PRIOR_WORKLOAD_ELEMENTS}"
        )));
    }
    Ok(elems)
}

pub(super) fn require_full_precision_float_dtype(dtype: burn::tensor::DType) -> Result<()> {
    match dtype {
        burn::tensor::DType::F32 | burn::tensor::DType::F64 => Ok(()),
        other => Err(Error::validation(format!(
            "temporal prior corpus batching requires F32 or F64 device default float dtype, got {other:?}"
        ))),
    }
}

fn require_full_precision_device_dtype(device: &Device) -> Result<()> {
    require_full_precision_float_dtype(Tensor::<1>::zeros([1], device).dtype())
}

fn parse_bare_sha256(hex: &str) -> Result<Fingerprint> {
    if hex.starts_with("sha256:") || hex.len() != 64 {
        return Err(Error::validation(format!(
            "expected bare 64-hex sha256 digest ({} bytes)",
            hex.len()
        )));
    }
    format!("sha256:{hex}").parse()
}

/// Enforce exact canonical `sequences/<lone_filename>` spelling so normalized
/// aliases like `sequences/./a.json` or `sequences//a.json` cannot bypass
/// path deduplication.
fn validate_export_sequence_path(relative: &str) -> Result<String> {
    let Some(file_part) = relative.strip_prefix(&format!("{SEQUENCES_DIR}/")) else {
        return Err(Error::validation(format!(
            "latent export sequence path ({} bytes) must be canonical '{SEQUENCES_DIR}/<filename>'",
            relative.len()
        )));
    };
    if file_part.is_empty()
        || file_part.contains('/')
        || file_part.contains('\\')
        || file_part == "."
        || file_part == ".."
    {
        return Err(Error::validation(format!(
            "latent export sequence path ({} bytes) must be canonical '{SEQUENCES_DIR}/<filename>'",
            relative.len()
        )));
    }
    let validated_str = lone_filename(file_part).map_err(dir_io_err)?;
    let canonical = format!("{SEQUENCES_DIR}/{validated_str}");
    if canonical != relative {
        return Err(Error::validation(format!(
            "latent export sequence path ({} bytes) must be canonical '{SEQUENCES_DIR}/<filename>'",
            relative.len()
        )));
    }
    Ok(canonical)
}

/// Continuous-only wire envelope matching [`helena::AnyLatent::Continuous`].
/// Rejects `"tokens"` at the variant key before allocating any token-grid payload.
#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum ContinuousOnlyLatent {
    Continuous(Latent<Continuous>),
}

fn require_anchored_filesystem_capabilities() -> Result<()> {
    #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
    {
        Ok(())
    }
    #[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
    {
        Err(Error::Unsupported(
            "temporal prior export loading requires descriptor-relative directory capabilities on macOS, Linux, or Android"
                .to_owned(),
        ))
    }
}

fn dir_io_err(error: IoError) -> Error {
    match error {
        IoError::Io(io) => Error::Io(io),
        other => Error::validation(other.to_string()),
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CompletionRecord {
    schema_version: u32,
    manifest: String,
    manifest_sha256: String,
    report: String,
    report_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LatentHistoryManifest {
    schema_version: u32,
    codec_artifact_sha256: String,
    codec_evidence_sha256: String,
    sequences: Vec<LatentHistoryManifestSequence>,
}

/// Canonical content fingerprint using the exporter's LE `[frames, dim, rate, stride, values]`
/// layout, additionally normalizing `-0.0` to `+0.0` for stricter duplicate-content detection.
fn canonical_latent_content_fingerprint(latent: &Latent<Continuous>) -> Result<Fingerprint> {
    let repr = latent.repr();
    let values = repr.values();
    let byte_len = 32usize
        .checked_add(
            values
                .len()
                .checked_mul(4)
                .ok_or_else(|| Error::validation("latent content byte length overflow"))?,
        )
        .ok_or_else(|| Error::validation("latent content byte length overflow"))?;
    let mut bytes = Vec::with_capacity(byte_len);
    bytes.extend_from_slice(&(repr.frames() as u64).to_le_bytes());
    bytes.extend_from_slice(&(repr.dim() as u64).to_le_bytes());
    bytes.extend_from_slice(&(latent.time_base().sample_rate().get() as u64).to_le_bytes());
    bytes.extend_from_slice(&(latent.time_base().stride().get() as u64).to_le_bytes());
    for &v in values {
        let canonical = if v == 0.0 { 0.0_f32 } else { v };
        bytes.extend_from_slice(&canonical.to_le_bytes());
    }
    sha256_hex(&bytes).parse()
}

fn validate_max_abs_latent(max_abs_latent: Option<f32>) -> Result<f32> {
    match max_abs_latent {
        Some(b) => {
            if !b.is_finite() || b <= 0.0 || b > MAX_PRIOR_LOSS_INPUT_ABS {
                return Err(Error::validation(format!(
                    "corpus max_abs_latent must be finite in (0, {MAX_PRIOR_LOSS_INPUT_ABS}], got {b}"
                )));
            }
            Ok(b)
        }
        None => Ok(MAX_PRIOR_LOSS_INPUT_ABS),
    }
}

/// Match `vae_export_latents::plan::AudioPath` relative POSIX path grammar so
/// aliased paths like `recordings/./a.flac` or `recordings//a.flac` cannot
/// split one recording across partitions.
fn validate_export_audio_path(path: &str) -> Result<()> {
    let valid = !path.is_empty()
        && !path.starts_with('/')
        && !path.contains(['\\', '\0'])
        && path
            .split('/')
            .all(|component| !component.is_empty() && !matches!(component, "." | ".."));
    if !valid {
        return Err(Error::validation(format!(
            "latent export report audio_path ({} bytes) must be a canonical relative POSIX path",
            path.len()
        )));
    }
    Ok(())
}

fn validate_export_input_audio(
    input_audio: &[LatentExportAudioCheck],
    target_rate: SampleRate,
    expected_channels: usize,
) -> Result<HashMap<String, (Fingerprint, usize)>> {
    if input_audio.is_empty() {
        return Err(Error::validation(
            "latent export report input_audio must be non-empty",
        ));
    }
    let mut by_path = HashMap::with_capacity(input_audio.len());
    let mut seen_raw = HashSet::with_capacity(input_audio.len());
    let mut seen_norm = HashSet::with_capacity(input_audio.len());
    for rec in input_audio {
        validate_export_audio_path(&rec.path)?;
        if rec.source_channels != expected_channels {
            return Err(Error::validation(format!(
                "latent export report input_audio source_channels ({}) disagrees with report channels ({expected_channels})",
                rec.source_channels
            )));
        }
        if rec.source_frames == 0 || rec.normalized_frames == 0 {
            return Err(Error::validation(
                "latent export report input_audio source_frames and normalized_frames must be positive",
            ));
        }
        let source_rate = SampleRate::try_from(rec.source_sample_rate)?;
        let expected_norm_frames =
            resampled_frame_count(rec.source_frames, source_rate, target_rate)?;
        if rec.normalized_frames != expected_norm_frames {
            return Err(Error::validation(format!(
                "latent export report input_audio normalized_frames ({}) disagrees with resampled source_frames ({expected_norm_frames})",
                rec.normalized_frames
            )));
        }
        if !seen_raw.insert(rec.fingerprint) {
            return Err(Error::validation(format!(
                "latent export report input_audio has duplicate raw fingerprint {}",
                rec.fingerprint
            )));
        }
        if !seen_norm.insert(rec.normalized_fingerprint) {
            return Err(Error::validation(format!(
                "latent export report input_audio has duplicate normalized_fingerprint {}",
                rec.normalized_fingerprint
            )));
        }
        if by_path
            .insert(
                rec.path.clone(),
                (rec.normalized_fingerprint, rec.normalized_frames),
            )
            .is_some()
        {
            return Err(Error::validation(
                "latent export report input_audio has duplicate recording path",
            ));
        }
    }
    Ok(by_path)
}

#[derive(Deserialize)]
struct LatentExportAudioCheck {
    path: String,
    fingerprint: Fingerprint,
    normalized_fingerprint: Fingerprint,
    source_sample_rate: u32,
    source_channels: usize,
    source_frames: usize,
    normalized_frames: usize,
}

#[derive(Deserialize)]
struct LatentExportReportCheck {
    method: String,
    region_coordinate_space: String,
    checkpoint_metadata_fingerprint: Fingerprint,
    weights_fingerprint: Fingerprint,
    manifest_fingerprint: Fingerprint,
    codec_artifact_fingerprint: Fingerprint,
    codec_evidence_fingerprint: Fingerprint,
    sample_rate: u32,
    channels: usize,
    latent_stride: u32,
    audio_frames_per_sequence: usize,
    latent_frames_per_sequence: usize,
    latent_dim: usize,
    total_latent_values: usize,
    input_audio: Vec<LatentExportAudioCheck>,
    sequences: Vec<LatentExportReportSequenceCheck>,
}

#[derive(Deserialize)]
struct LatentExportReportSequenceCheck {
    id: String,
    source: String,
    session: String,
    population: String,
    audio_path: String,
    start_frame: u64,
    frames: u64,
    path: String,
    fingerprint: Fingerprint,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LatentHistoryManifestSequence {
    id: String,
    source: String,
    session: String,
    population: String,
    path: String,
    sha256: String,
}
