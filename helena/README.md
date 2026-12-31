# helena

`helena` is a latent data-to-waveform audio generation platform built on Burn
`0.22.1` and `wgpu 30`. It maps structured, temporal, or multimodal source data
into continuous or tokenized audio latents and decodes them into waveforms with
causal, streaming synthesis contracts.

## Pipeline

```text
source data -> SourceEncoder -> Conditioning -> LatentGenerator<K>
                                                      |
                                                 Latent<K> (on a TimeBase)
                                                      |
                                         AudioDecoder<K> / StreamingDecoder<K>
                                                      v
                                                 Pcm / PcmBlock
```

## Workspace layout

| Crate | Publish status | Role |
| --- | --- | --- |
| `helena` | crates.io (`0.2.0`) | Host-side core vocabulary: typed `Tensor`, `Pcm`/`PcmBlock`, `TimeBase`, sealed `LatentKind` (`Continuous`/`Tokens`), `CausalPlan`/`LatencyBudget`, `SourceEncoder`/`LatentGenerator`/`AudioDecoder`/`StreamingDecoder` seams, conformance laws, diffusion schedule, provenance fingerprints, and diagnostics. Zero GPU or tensor-backend dependencies. |
| `helena-dsp` | workspace (`publish = false`) | Shared spectral vocabulary (framing, windows, DFT, spectral ladder). |
| `helena-io` | workspace (`publish = false`) | Atomic and bounded file I/O for crash-safe sidecars and checkpoints. |
| `helena-data` | workspace (`publish = false`) | Dataset ingestion, validation, audio segmentation/resampling, source encoders, and latent caching. |
| `helena-model` | workspace (`publish = false`) | Neural architectures over Burn `0.22.1` with runtime CPU (`burn-ndarray`) and GPU (`burn-wgpu`) device dispatch, causal VAE, and temporal prior backbones. |
| `helena-train` | workspace (`publish = false`) | Autodiff training loops, transactional trainers, objective catalogue, checkpoints, and run metrics. |
| `helena-infer` | workspace (`publish = false`) | Generation and streaming inference pipeline, latent manipulation, WAV export, and artifact metadata. |
| `helena-eval` | workspace (`publish = false`) | Objective evaluation metrics including MR-STFT reconstruction diagnostics. |
| `helena-cli` | workspace (`publish = false`) | Command-line interface for dataset preparation, training, generation, and evaluation. |

## Tensor backend & runtime device selection

The model, training, and inference crates use [Burn](https://burn.dev) `0.22.1`
(`burn-ndarray` for CPU and `burn-wgpu` on `wgpu 30` for GPU). The published
core crate (`helena`) owns row-major `f32` values and checked shapes directly
without depending on `burn-tensor`, while preserving the `0.1` host wire
representation:

```rust
let host = helena::Tensor::new([2, 2], [0.0, 1.0, 2.0, 3.0])?;
assert_eq!(host.shape(), &[2, 2]);
let values = host.into_values();
```

WGPU defaults to the native high-performance adapter. To select an adapter
explicitly, set `CUBECL_WGPU_DEFAULT_DEVICE` to `DiscreteGpu(n)`,
`IntegratedGpu(n)`, `VirtualGpu(n)`, `Other(n)`, or `Cpu` (zero-based within
each kind). Invalid or unavailable selectors return an error. Set the selector
and `CUBECL_WGPU_MAX_TASKS` (`1` through `1024`, default `32`) before first
use; training and inference share one registration per process and reject later
changes. Call `helena_model::metal_device()` before reporting any timing
measurement as Metal.

## Formal verification

[`proofs/`](proofs/) contains 10 authored Lean 4 modules (151 theorems and
lemmas) covering cue scheduling, loop phase, polyphase support, receipt
readiness, ring-buffer touch semantics, VAE stream sessions, and a
Charon/Aeneas-extracted `frame_advance` proof
([`proofs/frame_advance/Proofs.lean`](proofs/frame_advance/Proofs.lean)),
alongside workspace property tests (`proptest`).

## Build & test

Requires Rust `1.88+` (edition 2024) for the `helena` core crate.

```sh
cargo test --locked -p helena --all-features
cargo test --locked --workspace
cargo clippy --locked --workspace --all-targets -- -D warnings
```

## License

Licensed under `AGPL-3.0-only`. See the `LICENSE` file in the repository root.
