# helena

Core vocabulary and component contracts for **helena**, a latent
data-to-waveform audio generation platform built in Rust.

This crate is the host-side foundation shared across the workspace: it defines
the domain types that cross pipeline boundaries, the traits implemented by
swappable encoders, generators, and streaming decoders, and the conformance
laws their implementations verify. In `0.2.0`, `helena` owns its row-major
`f32` `Tensor` representation directly with zero tensor-backend, GPU, or FFT
dependencies, keeping serialization, provenance hashing, and latent caching
lightweight and backend-agnostic.

```text
source data -> SourceEncoder -> Conditioning -> LatentGenerator<K>
                                                      |
                                                 Latent<K> (on a TimeBase)
                                                      |
                                         AudioDecoder<K> / StreamingDecoder<K>
                                                      v
                                                 Pcm / PcmBlock
```

## Quick start

```rust
use helena::{SourceBatch, SourceFingerprint, Tensor};

fn main() -> Result<(), helena::Error> {
    let batch = SourceBatch::new(vec![Tensor::vector([0.5, -0.5, 0.25])]);
    let stamp = SourceFingerprint::of(&batch)?;
    assert!(stamp.to_string().starts_with("sha256:"));
    Ok(())
}
```

## What is in this crate

- **Typed pipeline data (`tensor`, `signal`, `time`, `latent`)**: host-side
  `Tensor` with checked shapes, `Pcm` and `PcmBlock` audio buffers stamped with
  nonzero `SampleRate`, exact `TimeBase` clocks, sealed `LatentKind` markers
  (`Continuous` and `Tokens`), and `Conditioning` bundles.
- **Component seams & streaming contracts (`seams`, `plan`, `stream`, `laws`)**:
  backend-agnostic `SourceEncoder`, `LatentGenerator`, `AudioDecoder`, and
  `StreamingDecoder` traits, `CausalPlan` checked against `LatencyBudget` at
  construction, and reusable conformance law harnesses.
- **Diffusion & normalization (`diffusion`, `latent_norm`)**: variance-preserving
  v-prediction levels, cosine schedules, classifier-free-guidance scheduling,
  Min-SNR weighting, and per-dimension standardization.
- **Provenance, configuration & diagnostics (`provenance`, `config`, `manifest`, `artifact`, `eval`, `stats`)**:
  typed SHA-256 fingerprints, versioned sidecar envelopes, raw-to-validated
  document boundaries, streaming statistics, and dependency-free evaluation
  helpers (with study-facing pairwise metrics behind the optional `meta-eval`
  feature).

## Backend

Model, training, and inference crates in the workspace (`helena-model`,
`helena-train`, `helena-infer`, currently unpublished) run on
[Burn](https://burn.dev) `0.22.1` (`burn-ndarray` for CPU and `burn-wgpu` on
`wgpu 30` for GPU) and convert `helena::Tensor` values at device edges.

## Formal verification

The workspace [`proofs/`](https://github.com/LupumLabs/marcellus/tree/main/helena/proofs)
directory holds 10 authored Lean 4 modules (151 theorems and lemmas) covering
scheduling, streaming, and cue invariants, plus a Charon/Aeneas-extracted
`frame_advance` proof
([`Proofs.lean`](https://github.com/LupumLabs/marcellus/blob/main/helena/proofs/frame_advance/Proofs.lean)),
complemented by workspace property tests.

## Status

Pre-1.0 (`0.2.0`): `helena` is published as the stable host-side core crate
while the sibling workspace crates (`helena-dsp`, `helena-io`, `helena-data`,
`helena-model`, `helena-train`, `helena-infer`, `helena-eval`, `helena-cli`)
remain unpublished (`publish = false`).

## License

Licensed under `AGPL-3.0-only`.
