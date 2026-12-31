# Fusion

![Marcellus D07 First Light: Driven Hall Torus](https://lupum.io/pub/fusion-hero-ignition.gif)

*Beer-Lambert volume rendering of a driven Hall torus (`8 x 96 x 24`) computed with `max 0.2.0`, `navier 0.5.0`, and `mhd 0.3.0`, and rendered with `fusion` WGSL shaders.*

Fusion turns staggered scientific fields into bounded simplicial geometry,
Whitney cochains, and WGSL compute/render plans for [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus).
The Rust library uses `#![no_std]` with `alloc`, forbids `unsafe` code, and
carries no renderer, filesystem, clock, or scheduler dependency.

## Install

```sh
cargo add fusion@0.1.0 hce@0.1.1
```

Requires Rust 1.98 or later. API reference: [docs.rs/fusion](https://docs.rs/fusion).

> **Standalone Use & Dependencies (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `AGPL-3.0-only`):**
> Use `fusion` standalone via `cargo add fusion@0.1.0 hce@0.1.1` with no gateway or host runtime required.
> Runtime dependencies (all `MIT OR Apache-2.0`): `hce` (metered work budgets and exact `f64` sums), `affectio` (single-use affine execution plans), and `affectus` (finite simplex and cube geometry).

## Cartesian geometry

Coordinates are right-handed and indices run fastest along x. A square
splits into two triangles. A cube splits into six positively oriented
Kuhn tetrahedra. Adjacent cells induce opposite orientations on their
shared faces. A slice reuses the volume's vertex indices.

`Lattice::new` checks the vertex and tetrahedron ceilings before index
arithmetic. An `affectio::Computation` consumes its plan once. A mesh
reserves its entire `hce` work charge before allocating its index buffer.

```rust
use fusion::geom::{Axis, Lattice};
use hce::{WorkBudget, WorkMeter};

fn main() -> Result<(), fusion::geom::GeometryError> {
    let grid = Lattice::new([2, 3, 1])?;
    let mut work = WorkMeter::new(WorkBudget::new(0, 12, 48));
    let cells = grid.tetrahedra().run((), &mut work)?;
    let slice = grid.plane(Axis::Z, 1)?.triangles().run((), &mut work)?;
    assert_eq!((cells.len(), slice.len()), (36, 12));
    Ok(())
}
```

Run `cargo test --locked` with Rust 1.98 or later. The test suite checks
the oriented boundary, Euler characteristic, shared diagonals and exact
work limits on small grids.

## Staggered fields

Each field borrows three dense, x-fastest blocks in axis order. The inputs
are line integrals on positive edges and fluxes through positive faces.
The lift integrates the tensor-product field over each simplex edge or
triangle. The resulting Whitney forms use physical spacing for evaluation.

Each integral keeps an exact numerator with denominator six. Summing the
four outward fluxes gives one sixth of the cell imbalance. A closed field
therefore has zero integrated divergence on every tetrahedron, even when
large signed contributions nearly cancel.

## Periodic sheet rendering

`render::SheetStyle::draw` plans one single-sample draw of a reconstructed
64 × 64 Hall sheet. Run the plan once with an `hce::WorkMeter`. The host
binds the four arrays and uniform from `SheetDraw` at group zero, then uses
`SHEET_WGSL` to draw a full-screen triangle into an sRGB viewport at the
admitted extent. Device limits and submission remain host responsibilities.

The scalar layer colors the recorded axial field without smoothing across
cell boundaries. Its zero contour interpolates cell centers on the two
Kuhn triangles. Potential isolines use the periodic vertex values rounded
to binary32. Both overlays clip strokes to the finite level segments
in the selected triangle. Constant triangles have no unique contour.
The bidirectional line integral convolution follows signed edge increments
of the separately quantized, closed display field. An optional pair of
crosses marks fixed double Harris reference sites.

Naga checks the WGSL and binding layout in tests only. For rendered
pixel checks, serve this directory on loopback and open
`tests/webgpu/sheet.html` in a WebGPU browser. It checks clipping,
small gradients, the periodic seam and convolution direction.

## Oriented isosurfaces

`render::ShellStyle::draw` consumes a view of a `Surface` and one signed
tint per vertex. The plan accumulates each centered camera projection
exactly before narrowing to binary32. It refuses coincident uploads,
unresolved triangle winding and tint outside the portable range.
Saturation follows centroid interpolation at covered locations.

Bind the four uniform rows and use the indexed triangle list with
`SHELL_WGSL`. Use counterclockwise fronts, straight alpha in linear light,
both faces visible, no depth writes and up to four coverage samples.
The camera looks along the negative of its third basis vector. Centroid
order approximates transparency when depth intervals overlap.

Open `tests/webgpu/geometry.html` on the same loopback server to check
signed color, transmission, clipping and four-sample coverage on the device.

## Fieldlines

`FaceField::verify_closure` checks all six outward contributions per cell
with exact summation. A successful verdict lets `Tracer` evaluate the
constant Whitney vector inside each tetrahedron directly. Edge data uses
the spatially varying Whitney 1-form.

Trace in either direction with midpoint steps measured in fractions of
the shortest physical grid edge. Each plan reserves its full length.
Nulls, masked cells and exterior boundaries terminate a path. A diagonal
step cannot skip a masked neighbor.

`render::RibbonStyle::draw` traces up to 128 seeds under a single
reservation. A stationary seed contributes no geometry. An invalid seed
refuses the batch. Each path widens in the camera plane and tapers at
both ends. Only the centerline follows the mask. End-on segments emit
no triangles. A reversal retains its side labels. The host checks both
sides of each expanded segment with exact signed areas before upload.
If the corners cross or collapse, reduce the width or adjust the view
and retry.

Draw `RIBBON_WGSL` in seed order with the shell blending and sample
settings. Advance phase in cycles to move pulses along the signed steps.
The tint measures signed turn between successive steps projected
perpendicular to the chosen axis. It gives no helicity measurement.
The geometry browser check exercises taper, handedness, pulse motion
and indexed alpha blending.

## Parent-cell restriction

A constant Whitney field on each tetrahedron preserves integrated flux
but can move a planar vector out of its plane. For physical CT traces
use `StreamField::Rt0`. The affine field of each parent box preserves
each component's two normal traces and dyadic tile fluxes through 24
levels. Take axial color and current from their recorded channels.

`StreamField` has a new `Rt0` variant. Exhaustive matches must handle it.
This tracer stops before a trial or final segment reaches an affine null.
It reserves 18 flux rounds per step, including all eight candidate cells
on each segment. The existing Whitney budgets are unchanged.

`ClosedFaces::unit_energy` separates cell mean, box-affine, Kuhn Whitney
and staggered perturbation energies on a unit grid. The exact numerators
share denominator 72. Rounding follows division. Integration visits every
parent once regardless of rendering detail. These energies describe the
supplied cochain.

## Rays

`Lattice::chords` partitions a forward ray into at most four segments
per visited cell. It works directly on the implicit Kuhn mesh. Exact
crossing comparisons keep a grazing interval even when both endpoint
times round to the same binary64 value. Barycentric weights follow the
monotone chain of corners and round independently. Chord lengths use
the binary64 direction norm in lattice units.

Parallel rays on shared cell faces use the higher cell. On a shared
simplex face the first matching chain wins. Only intervals of positive
length contribute, so edge and corner crossings carry no duplicate
optical depth.

## Packet optics

`render::PacketView::new` clips unit rays to the box of sample centers
on the 32 × 16 × 16 packet grid. Reuse it for a stationary camera.
`VolumeStyle::draw` reserves one compute pass and full readback. Upload
recorded current magnitude and signed Bz from the plan. The shader
interpolates these two channels on the dual Kuhn grid. It never estimates
current by differentiating a display field.

Dispatch `volume` from `VOLUME_WGSL` in 8 × 8 tiles with the uniform,
sample pairs, brick ranges, rays and fresh output at bindings 0 through 4.
Round the number of tiles up in each dimension. At 1920 × 1080 the ray
and output buffers require 66,355,200 and 99,532,800 bytes. Check device
limits before submission and provide the exact output slice to
`VolumeDraw::finish`. Clear the output before a retry with a new plan.

Each linear density segment has an analytic Beer-Lambert depth. Adaptive
trials refine source color while leaving this depth unchanged. The GPU
uses rounded positions and crossings. Use `Lattice::chords` for exact
event ordering. A prepared draw owns the field and borrows the view
until readback. The host checks the ray's reachable planes, work counts,
coverage, per-band absorption and error allowance before releasing any
pixel. Browser checks in `tests/webgpu/volume.html` include oblique
traversal, faint adaptive emission and work exhaustion.

## Isosurfaces

Marching tetrahedra classifies an exact level vertex on the low side.
Adjacent tetrahedra reuse each cut edge and cancel opposite coincident
level faces. Winding points toward increasing values. Smooth normals use
area-weighted unit gradient directions. At exact cancellation the first
incident normal in canonical edge order breaks the tie.

The caller supplies a conforming, oriented tetrahedral mesh. Extraction
checks local geometry and the cut, then accumulates binary64 triangle
areas and signed flux terms with `hce::ExactSum64`. Positions use the original
scalar weights and round once to binary64. Unresolved cuts fail as a unit.
`SurfaceFlux::bounds` encloses the integral on these stored triangles, even
when division by a scalar span leaves a nonzero remainder. Only terminating
divisions yield an exact sixfold numerator.

## Recorded fields

`mhd::Series` reads the solver's single-part PVD index. The host resolves
each ASCII basename under a trusted recording root and bounds the read
before passing it to `mhd::Frame::decode`. The parser accepts single-piece
ImageData in the solver's ASCII and inline binary Float64 formats. The
origin is the lower corner. All samples are cell-centered.

To check the two reference experiments, set `FUSION_HALL_DIR` to the
verified directory containing `sheets1` and `packets1`, then run
`cargo test --locked --test hall -- --ignored --skip native::`.
The fixtures and checkpoints remain outside the repository.

## Periodic magnetic fields

`mhd::Sheet` and `mhd::Packet` reconstruct display cochains for the two
unit-grid experiments. A cell average cannot identify all staggered
fluxes. The sheet fixes both missing potential modes. The packet
projects out alternating line modes in axis order and keeps the harmonic
guide field separate from the periodic curl.

Both inversions check the original cell means within 2 × 10⁻¹² T. The
potential is rounded on a 2⁻²³ Wb grid before taking the display curl.
The outward binary32 fluxes therefore sum to zero in every cell. The
sheet also exposes signed edge increments for planar views, including
the repeated seam. Solver receipts require independent evidence.

## Measurements

`mhd::Ledger` checks the complete CSV for the recorded experiment. Its
`observe` method matches a run and timestamp against the frame name, grid,
axial field and scalar peaks. Authenticate all files at the host boundary.
The producer's energy ledger and paired-work flag are reports.

`Observation::flux` measures signed X-to-O sheet flux or downstream packet
flux through a 4 × 4 aperture. Adjacent pairs or tiles cancel alternating
modes. The interval includes cell rounding and the reported bound on net
flux. It says nothing about an individual face. Synchronized inclusion and
uniform cuts can be subtracted before rounding.

For packets, `mhd::PacketPins` accepts the complete `packet-anchors.csv`
reference table. Authenticate this file alongside the observations. The
63 lower-face samples per frame resolve the alternating modes that cell
means cannot distinguish. `recover` returns binary64 lower faces and an
outward error bound conditional on those samples, correctly rounded
means and the reported imbalance ceiling. `RecoveredPacket::display`
returns an exactly closed binary32 cochain and accounts for the change
in the face bound. This bound does not establish fieldline accuracy.

For comparison with native checkpoints, also set `FUSION_CT_DIR` to the
verified replay directory and run `cargo test --locked --test hall -- --ignored`.

## License

Licensed under [AGPL-3.0-only](https://github.com/LupumLabs/marcellus/blob/main/fusion/LICENSE).
Commercial dual-licensing is available; contact `licensing@lupum.io`.
The runtime dependencies `affectus`, `affectio`, and `hce` are dual-licensed
under `MIT OR Apache-2.0`.
