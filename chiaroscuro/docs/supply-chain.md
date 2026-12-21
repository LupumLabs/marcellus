# Supply-chain reviews

## Jiff 0.2.32

- Review date: 2026-07-09
- Status: approved for `scuro` temporal primitives
- Source: crates.io package `jiff` 0.2.32; upstream repository
  `https://github.com/BurntSushi/jiff`
- Archive SHA-256:
  `961d16382652bfdd8c6f68b223b26a8c93e0d475c672f414411db31c6c5c900e`
- License: Unlicense OR MIT
- Upstream MSRV: Rust 1.70; workspace MSRV: Rust 1.85

`scuro` uses `jiff::civil::Date` for Gregorian validation and `jiff::Timestamp`
for nanosecond instants, ordering, parsing, and formatting. Jiff types are private
implementation details and are not re-exported or accepted by the public API.

The dependency is pinned exactly in the manifest even though the workspace
versions `Cargo.lock`, because downstream library consumers ignore a
dependency's lockfile and temporal parsing behavior is part of the domain
invariant. Upgrades require a new review, checksum, and temporal regression run.

### Capability boundary

Default features are disabled. Only `alloc` is enabled. This excludes the
ambient system clock, system and bundled timezone databases, platform timezone
discovery, JavaScript integration, logging, and Jiff's Serde implementation.
`scuro` owns its wire formats and revalidates them before constructing Jiff
values.

### Review scope and findings

The local 0.2.32 archive checksum, normalized manifest, feature graph, date and
timestamp constructors, parser behavior, display behavior, and supported ranges
were inspected. Wrapper tests cover Gregorian validation, bounded malformed
input, canonical text and JSON round trips, UTC offset normalization, numeric
bounds, and calendar state transitions.

Jiff deliberately accepts temporal syntax beyond this domain's wire contract.
In particular, it supports offsets beyond RFC 3339 and normalizes a seconds
field of `60`. `KnowledgeTime` rejects both before invoking Jiff. It also rejects
leap-second notation and fractions finer than nanoseconds.

Jiff contains internal `unsafe` formatting code. The review did not attempt a
full unsafe-code audit; risk is contained behind exact version pinning, narrow
features, non-exposure of Jiff types, and total wrapper validation. No unsafe
code is permitted in workspace crates.

## libm 0.2.16

- Review date: 2026-07-14 (extended 2026-12-17 for `claro`)
- Status: approved for `clero` binary32/binary64 inverse hyperbolic sine and
  `claro` binary64 inverse hyperbolic sine in autoregressive state features
- Source: crates.io package `libm` 0.2.16; upstream repository
  `https://github.com/rust-lang/compiler-builtins`
- Archive SHA-256:
  `b6d2cec3eae94f9f509c767b45932f1ada8350c4bdb85af2fcab4a3c14807981`
- License: MIT
- Upstream MSRV: Rust 1.63; workspace MSRV: Rust 1.92

`clero` uses only `asinhf` and `asinh` after exact decimal scaling and explicit
binary32 or binary64 conversion, and `claro` uses `asinh` in
`extract_state_features` for trailing operating-margin and revenue-growth
compression. The dependency is pinned because transform results are model inputs
and changing the software implementation is a numeric compatibility change.
Public APIs expose only crate-owned finite representations; no dependency type
or general math surface escapes either crate.

### Capability boundary

Default features are disabled and `force-soft-floats` is enabled. The latter
overrides Cargo's additive feature unification if another downstream user
enables `arch` or unstable intrinsics for the same package version. SIMD,
assembly, runtime CPU detection, and architecture-specific implementations
therefore remain disabled. The selected functions are deterministic in-memory
computation with no allocation, I/O, clock, process, network, or randomness
capability. Burn and device backends remain outside this boundary.

### Review scope and findings

The local 0.2.16 archive checksum, normalized and original manifests, feature
graph, `asinh` and `asinhf` implementations, exponent branches, logarithm and
square-root call graph, sign handling, and special-value behavior were
inspected. The implementation documents a worst case near 1.6 ulp in part of
the domain; it is stable software behavior, not a correctly-rounded claim.
`clero` admits only finite exact-decimal inputs, rejects any non-finite result,
preserves exact nonzero state for underflow detection, applies explicit
subnormal policy, and pins representative output bit patterns.

The crate contains internal unsafe code, including unchecked indexing and bit
conversion helpers. The review did not attempt a full unsafe-code audit. Risk
is contained by exact pinning, disabled architecture paths, the two-function
private capability boundary, bounded finite inputs, and output validation.
Workspace crates remain `unsafe_code = "forbid"`.

## sha2 0.11.0

- Review date: 2026-07-09
- Status: approved for `scuro`, `clero`, and `claro` content and checkpoint identities
- Source: crates.io package `sha2` 0.11.0; upstream repository
  `https://github.com/RustCrypto/hashes`
- Archive SHA-256:
  `446ba717509524cb3f22f17ecc096f10f4822d76ab5c0b9822c5f9c284e825f4`
- License: MIT OR Apache-2.0
- Upstream and workspace MSRV: Rust 1.85

`scuro` uses the one-shot `Sha256::digest` API for source identities and the
equivalent `new`/`update`/`finalize` streaming API for bounded selected-profile
records. `clero` uses the streaming API for bounded canonical preprocessing
profile records. `claro` uses the streaming API for domain-separated
`WorldModelCheckpoint` integrity digests binding configuration, training-cutoff
provenance, and serialized weights. All three crates keep the digest
implementation, trait, and output types private; public domain types expose
fixed 32-byte values and versioned algorithm identities.

The dependency is pinned exactly because source and manifest digests are durable
domain identities. Upgrades require a new review and the fixed SHA-256 and
canonical-manifest regression vectors to pass.

### Capability boundary

Default features are disabled. This excludes allocation, OID integration, and
zeroization support that the one-shot fixed-buffer use does not need. No
assembly feature or ambient capability is exposed by the crate.

### Review scope and findings

The local 0.11.0 archive checksum, normalized and original manifests, feature
graph, one-shot and incremental digest entry points, state finalization,
backend selection, and SHA-256 known-answer behavior were inspected.
Incremental hashing is fed only canonical length-delimited records. `scuro`'s
writer cannot perform I/O; `clero` feeds validated bounded identifiers and
fixed-width policy tags directly. RustCrypto selects optimized CPU backends
internally and uses contained unsafe code in those implementations. The review
did not attempt a full cryptographic or unsafe-code audit; risk is contained by
exact pinning, the narrow API, private implementation types, FIPS and profile
compatibility vectors, and the fact that these digests provide content
identity rather than message authentication.

## serde_json 1.0.150

- Review date: 2026-07-14
- Status: approved for `scuro` canonical profile encoding and `clero` profile
  invariant tests
- Source: crates.io package `serde_json` 1.0.150; upstream repository
  `https://github.com/serde-rs/json`
- Archive SHA-256:
  `e8014e44b4736ed0538adeecded0fce2a272f22dc9578a7eb6b2d9993c74cfb9`
- License: MIT OR Apache-2.0
- Upstream MSRV: Rust 1.71; workspace MSRV: Rust 1.85

`scuro` uses only `to_writer` over already validated typed policy records. The
writer streams into a private SHA-256 state and retains no encoded policy
buffer. Profile records contain no floating-point values or maps; their struct
field order, tagged-enum representation, canonical registry order, domain tags,
and record lengths define the versioned `v1` identity encoding.

`clero` uses `serde_json` only in tests to exercise profile deserialization and
derived-identity reconstruction. Production preprocessing identity encoding is
a direct fixed-width and length-delimited SHA-256 record and does not depend on
JSON encoding.

The dependency is pinned exactly in the manifest even though the workspace
versions `Cargo.lock`, because encoder output participates in durable
`NormalizationProfileId` values and downstream library consumers resolve
dependencies independently. Upgrades require a new archive review and the fixed
selected-profile identity vector to pass or an explicit identity-format version
change.

### Capability boundary

Only the default `std` feature is enabled. Optional arbitrary-precision number,
float-roundtrip, raw-value, insertion-order map, and unbounded-depth features
are absent. The encoder receives bounded acyclic domain types and a private
in-memory digest writer; it has no filesystem, network, clock, process, or
randomness capability. Parsing remains confined to the existing bounded profile
deserialization boundary.

### Review scope and findings

The local 1.0.150 archive checksum, original and normalized manifests, feature
graph, serializer dispatch, string escaping, enum/struct sequencing, integer
formatting path, and `to_writer` error propagation were inspected. The selected
identity path serializes no user-defined maps, floats, raw fragments, or
recursive unbounded structures. Its transitive formatting crates receive only
bounded integers from validated types. A two-pass counting/hash writer makes
record boundaries explicit without policy-sized allocation, and any encoding
failure becomes a typed profile-selection error.

## fluent-uri 0.4.1

- Review date: 2026-07-09
- Status: approved for `scuro` external DTS retrieval coordinates
- Source: crates.io package `fluent-uri` 0.4.1; upstream repository
  `https://github.com/yescallop/fluent-uri-rs`
- Archive SHA-256:
  `bc74ac4d8359ae70623506d512209619e5cf8f347124910440dbc221714b328e`
- License: MIT
- Upstream MSRV: Rust 1.68; workspace MSRV: Rust 1.85

`scuro` uses only borrowed `Uri::parse` results to validate complete RFC 3986
component grammar before retaining an external resource URI. Parsed types and
errors remain private. `scuro` owns the bounded redacted error vocabulary,
retains the scheme-normalized retrieval URI as sensitive metadata, and requires
an explicit credential-free resource coordinate whose base must match the
retrieval URI. Resource queries remain available for semantic identity; scheme
and authority-host case are normalized.

The dependency is pinned exactly because URI acceptance and rejection are part
of the source-package manifest identity. Upgrades require a new review and the
malformed authority, port, IP-literal, path, percent-escape, and manifest-vector
regressions to pass.

### Capability boundary

Default features are disabled and only `alloc` is enabled. This supports pure
RFC 3986 resolution of references against captured external-resource bases;
it does not enable standard-library error integration, network address
conversion, DNS, sockets, or Serde. The crate and its core parser forbid unsafe
code.

### Review scope and findings

The local 0.4.1 archive checksum, original manifest, feature graph, URI ABNF
parser, authority and port parsing, percent-encoding validation, fragment
access, and scheme API were inspected. The parser validates syntax only; scheme
allowlists, network access, redirects, timeouts, and SSRF policy remain
capabilities of a future ingestion adapter and are intentionally absent from
the deterministic domain core.

## quick-xml 0.39.2

- Review date: 2026-07-10
- Status: approved for bounded DTS parsing in `scuro`
- Source: crates.io package `quick-xml` 0.39.2; upstream repository
  `https://github.com/tafia/quick-xml`
- Archive SHA-256:
  `958f21e8e7ceb5a1aa7fa87fab28e7c75976e0bfe7e23ff069e0a260f894067d`
- License: MIT
- Upstream MSRV: Rust 1.56; workspace MSRV: Rust 1.85

`scuro` uses the pull reader and namespace resolver over borrowed immutable
`SourceDocument` bytes. Parser types and errors remain private. The public
resolver exposes bounded source coordinates and domain errors, never raw XML
payloads or parser diagnostics.

The dependency is pinned exactly because namespace resolution, event offsets,
attribute decoding, and malformed-input behavior guard the taxonomy trust
boundary. Upgrades require a new archive review plus resolver corpus,
property, resource-limit, and source-span regressions.

### Capability boundary

Default features are disabled. Encoding conversion, Serde, asynchronous I/O,
Tokio, and HTML entity support are absent. `scuro` supplies an in-memory byte
slice and invokes no filesystem or network API. DTS discovery resolves only to
documents already present in the immutable package; DTD declarations,
`xml:base`, uncaptured references, and unsupported schema composition fail
closed.

### Review scope and findings

The local 0.39.2 archive, normalized and original manifests, feature graph,
namespace stack, event-position accounting, attribute duplicate checks,
unescape path, and error behavior were inspected. The crate forbids unsafe
code. It is a well-formedness parser rather than an XML Schema validator, so
`scuro` separately validates QName identities, schema composition, XBRL item
attributes, datatype inheritance, XLink dimensional arcs, effective-network
semantics, and every retained resource bound. Arbitrary-byte property coverage
exercises the typed failure boundary without enabling DTD entity expansion.

## num-bigint 0.4.6

- Review date: 2026-07-11 (extended 2026-12-18 for `clero` and `claro`)
- Status: approved for exact reconciliation intermediates in `scuro`, bounded
  exact rational cycle-phase/MAD arithmetic in `clero`, and bounded exact
  rational normalized-margin, financial-franchise, and capital-allocation
  arithmetic in `claro`
- Source: crates.io package `num-bigint` 0.4.6; upstream repository
  `https://github.com/rust-num/num-bigint`
- Archive SHA-256:
  `a5e44f723f1133c9deac646763579fdb3ac745e418f2a7af9cd0c431da1f20b9`
- License: MIT OR Apache-2.0
- Upstream MSRV: Rust 1.60; workspace MSRV: Rust 1.92

`scuro` uses private `BigInt` coefficients for exact interval arithmetic and
exact tax-reconciliation quotient verification while the public API continues
to expose bounded `Decimal` values. One profile has at most 131,072 terms.
Source values and weights have 96-bit coefficients and scale at most 28;
declared-accuracy exponents are capped at 128; weighting can therefore produce
scale 156 before canonical factor removal. Coefficient growth is bounded by
those input limits and the term ceiling. Profile evaluation also bounds fact
comparisons and emitted results.

`clero` uses private `BigInt` / `BigUint` exact rationals in `corporate_v2` for
trailing cycle-phase medians and median absolute deviations (at most
`MAX_CYCLE_YEARS = 64` annual observations per firm, each from bounded `Decimal`
observations) with a single final nearest-even IEEE-754 rounding to
`Binary64Scalar`, avoiding catastrophic cancellation between nearby ratios
without exposing any `num-bigint` or `num-traits` types in the public API.

The complete arithmetic graph is constrained exactly: `rust_decimal` 1.42.1,
`num-bigint` 0.4.6, `num-integer` 0.1.46, and `num-traits` 0.2.19 remain direct
manifest constraints even though the workspace versions `Cargo.lock`, because
downstream library consumers resolve dependencies independently. Accepting a
rounded product as exact would corrupt financial reconciliation. Upgrades
require a new review and the round-trip-stable inexact-product regression to
pass.

### Capability boundary

Default features are disabled. This excludes standard-library integration,
random generation, Serde, property-test adapters, and floating-point helper
paths. The allocation-only core has no filesystem, network, clock, process, or
randomness capability.

### Review scope and findings

The local 0.4.6 archive, normalized manifest, feature graph, signed coefficient
arithmetic, power construction, remainder, and division paths were inspected.
The constrained transitive archives are `num-integer` 0.1.46, checksum
`7969661fd2958a5cb096e56c8e1ad0444ac2bbcd0061bd28660485a44879858f`,
upstream MSRV Rust 1.31, and `num-traits` 0.2.19, checksum
`071dfc062690e90b734c0b2273ce72ad0ffa95f0c74596bc250dcfd960262841`,
upstream MSRV Rust 1.60. Both use MIT OR Apache-2.0 and have default features
disabled. Reconciliation canonicalizes trailing decimal factors and retains
exact coefficients through complete interval evaluation rather than narrowing
partial sums back to 96 bits.

## rust_decimal 1.42.1

- Review date: 2026-07-11
- Status: approved for reported decimal values and reconciliation inputs
- Source: crates.io package `rust_decimal` 1.42.1; upstream repository
  `https://github.com/paupino/rust-decimal`
- Archive SHA-256:
  `be2a24f50780bc85f09cc6ac299bdf1424302742d77221106859c9d8b102126a`
- License: MIT
- Upstream MSRV: Rust 1.67.1; workspace MSRV: Rust 1.85

`scuro` re-exports `Decimal` and relies on its exact source parser, signed
96-bit mantissa, scale up to 28, checked construction, and string Serde adapter.
Reconciliation immediately lifts values and weights into private exact
coefficients; it does not use `Decimal` arithmetic for interval accumulation.

The version is pinned exactly because parsing, mantissa, scale, and reported
accuracy conversion are domain semantics and public API. Upgrades require a
new archive review plus parsing, serialization, scale, interval, and
round-trip-stable product regressions.

### Capability boundary

Default features are disabled. `scuro` enables only `serde-with-str`; database,
network protocol, random, macro, arbitrary-precision JSON, floating-point,
maths, ndarray, and archival integrations remain disabled.

### Review scope and findings

The local 1.42.1 archive, normalized manifest, feature graph, exact parser,
mantissa and scale accessors, checked coefficient construction, accuracy
representation, and string serialization paths were inspected. The public
value remains bounded; larger reconciliation intermediates stay private in the
separately bounded `BigInt` layer.

## Burn 0.21.0 (`burn-core`, `burn-nn`, `burn-optim`, `burn-ndarray`, `burn-autodiff`)

- Review date: 2026-12-17
- Status: approved for backend-generic neural modules in `clero` and `claro`
  (with CPU test backends in `dev-dependencies`); `scuro` remains tensor-free
- Source: crates.io packages `burn-core` 0.21.0, `burn-nn` 0.21.0,
  `burn-optim` 0.21.0, `burn-ndarray` 0.21.0, and `burn-autodiff` 0.21.0;
  upstream repository `https://github.com/tracel-ai/burn`
- Archive SHA-256:
  - `burn-core` 0.21.0:
    `5bde1e3b8e7e39b0aa71cd5905207ceea5c3478bec47bdb64acf72dcd0d6f978`
  - `burn-nn` 0.21.0:
    `93e4acd90806fa8663610f1071f3a8992eb98637d2d0816ee3062b334f61af00`
  - `burn-optim` 0.21.0:
    `4c5ea466ae0b85bf18f7656cdc152050dc8c581057fbbe33bbed267e22600228`
  - `burn-ndarray` 0.21.0:
    `dceb9692e292782bab7ad0259e8e8f5ee80ba2b0329a78f0ba589a26a9633dd6`
  - `burn-autodiff` 0.21.0:
    `3b93a80e43bfab909399444b29ce3894ff51f7e879720bfc75b6007ae6a01c3d`
- License: MIT OR Apache-2.0
- Upstream MSRV: Rust 1.92; workspace MSRV raised from Rust 1.85 to Rust 1.92

`clero` uses `burn-core` and `burn-nn` to expose backend-generic neural modules
(`SixHeadNeuralEncoder<B: Backend>`) over cutoff-anchored, finite, explicitly
masked `LatentIntrinsicState` vectors. `claro` uses `burn-core`, `burn-nn`, and
`burn-optim` to expose backend-generic constrained transition decoders
(`NeuralTransitionDecoder<B: Backend>`, `BurnTransitionModel<B>`) and a
walk-forward causal training harness (`WalkForwardTrainer`) generic over
`B: AutodiffBackend`. Library crates remain generic over `B: Backend` /
`B: AutodiffBackend` with no concrete execution backend in production
`[dependencies]`. `burn-ndarray` and `burn-autodiff` live strictly in
`[dev-dependencies]` for deterministic CPU forward, training, and autodiff
gradient verification.

All five crates are pinned to exact `=0.21.0` versions in `Cargo.toml` alongside
the tracked workspace `Cargo.lock`, constraining this workspace's direct and
transitive resolution for reproducible builds and verification. Downstream
consumers resolve compatible transitive dependencies under their own lockfiles.

### Capability boundary

Default features are disabled on all five Burn crates; only `std` is enabled:

- `burn-core` omits `dataset`, `sqlite`, `network`, `metrics`, `remote`,
  `vision`, and GPU/FFI backends.
- `burn-nn` omits all GPU/C++ backends (`wgpu`, `cuda`, `rocm`, `tch`,
  `remote`, `router`) and `tracing`.
- `burn-optim` omits `collective`, `distributed`, `tracing`, and all GPU
  backends.
- `burn-ndarray` omits `simd`, `multi-threads`, `rayon`, and external BLAS
  libraries so test execution remains single-threaded and deterministic.
- `burn-autodiff` omits `tracing` and `distributed`.
- `scuro` has zero dependency on any Burn crate.

### Review scope and findings

The local 0.21.0 archives, checksums, licenses, manifests, feature graphs,
`Module` derive behavior, `Linear`, `LayerNorm`, `AdamW`, and `GradientsParams`
implementations, and Rust 1.92 compilation were verified against the tracked
lockfile. Burn and its underlying tensor/ndarray crates contain internal
`unsafe` code for tensor storage and numeric kernels; workspace crates continue
to enforce `unsafe_code = "forbid"`, and `clero` / `claro` confine tensor
construction to validated, finite, cutoff-coherent batches and bounded
accounting drivers.
