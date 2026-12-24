# Navier for Node.js

Rust bindings for conservative transport, Cartesian diffusion and Hodge projection,
exact polynomial certificates, and two-slab action benchmarks. The package
includes TypeScript declarations and supports named ESM imports and CommonJS
`require("navier")`. All numerical work runs in the native Node-API addon.

Version 0.3.0 covers these core simulation and certificate kernels. The
six-domain RLVR environments, graders, and trajectory audits ship in the 0.4.x
Python package and the Rust `navier-env` crate, not here.

## Install

```sh
npm install navier
```

The registry package includes native binaries for macOS arm64 and x64, Linux
arm64 and x64 with glibc 2.28 or newer, and Windows x64. It requires Node.js
20.5 or newer. Installation runs no scripts and needs no Rust compiler or
runtime npm dependencies. Other targets can build from the bundled source.

## Build from a checkout

Use Node.js 20.5 or newer, npm, and Rust 1.98 or newer.

```sh
cd ts
npm ci
npm test
```

For development, `npm run build` builds the checked release addon and TypeScript
entry point in `dist/`. From this directory, try the examples with
`node --input-type=module` on stdin.

## Transport and projection

```js
import { PeriodicTransport, Grid2, Diffusion2, Projection2 } from "navier";

const ring = new PeriodicTransport(8, 1, 0.01, 0.2);
const next = await ring.evolve([1, 0, 0, 0, 0, 0, 0, 0], 0.1);
console.log(next.reduce((a, b) => a + b)); // approximately 1

const grid = new Grid2([4, 4], [1, 1], ["periodic", "insulated"]);
const amounts = new Float64Array(grid.cells);
amounts[0] = 1;
const rates = new Diffusion2(grid, 0.05).rhs(amounts);
const projection = new Projection2(grid);
const faces = new Float64Array(grid.faceCount);
faces[0] = 1;
const result = await projection.project(faces, { signal: AbortSignal.timeout(1000) });
console.log(result.finalDivergence, result.phases);
```

Fields accept number arrays or non-shared `Float64Array` views. Calls snapshot
inputs before dispatch. Returned fields are fresh `Float64Array` instances.
Cell order is `y * nx + x`. Emit the outgoing +x then +y face per cell, wrapping
periodic seams once and omitting insulated exterior faces. Inactive axes have
`undefined` diffusion rates. The projection potential is pinned at cell zero.

Rings and grids default to 65,536 cells and grids to 131,072 faces. Use the
final options argument to adjust `maxCells` and `maxFaces`. Both operators
enforce a hard ceiling of 1,048,576 cells. Counts, degrees, shifts and budgets
are unsigned 32-bit numbers. Projection defaults to 1,000 iterations,
`2 + 2 * maxIterations` phases, divergence tolerance 1e-10 and relative energy
growth limit 1e-9. A failed solve returns no partial fields.

## Exact arithmetic

```js
import {
  HomPoly, proposeUnitSignLeaves, verifyUnitSign, certifyActionBenchmark,
} from "navier";

const factor = [1n, -3n, 3n]; // 1 - 3u + 3u² on [0, 1]
const leaves = await proposeUnitSignLeaves(factor);
const result = await verifyUnitSign("positive", factor, {
  scale: 1n, leftOrder: 0, rightOrder: 0, root: [1n], factor, leaves,
});
if (!result.ok) throw new Error(result.refusal);

const p = new HomPoly([2n, 1n]); // 2(1 - u) + u
console.log(p.mul(p).coeffs); // [4n, 4n, 1n]
console.log((await certifyActionBenchmark("forced_jump")).lower);
// { numerator: 8n, denominator: 3n }
```

Use `bigint` for exact values, including leaf indices and rational components.
Sign kernels read ascending monomials with signed 128-bit coefficients. They
check `scale * p = u^leftOrder * (1-u)^rightOrder * root² * factor`.
For weighted replay the factor is `offset + sum(weight * multiplier * square²)`.
Use plain records for leaves, square terms and certificates. The ordinary
scale and point components are unsigned 64-bit, weighted inputs signed 128-bit.
Leaf proposal defaults to depth 16 and 256 leaves, capped at 60 and 4,096.
The kernel accepts up to 33 coefficients per polynomial and 256 weighted terms.

Only accepted replay establishes a claim. A refusal returns `ok: false` with
a diagnostic. Refutations return `refuted` instead. A failed refutation proves
nothing. Use `refuteUnitSignBracket` for a sign-changing divisor with a root
strictly between rational endpoints. `HomPoly` uses homogeneous Bernstein
controls of degree at most 32 with unsigned 256-bit magnitudes and a separate
sign. Controls omit the binomial factor. The degree-12 subdivision helper
takes normalized controls and scales its outputs by 4096.

The action benchmarks are `forced_jump`, `anisotropic_corner`, `two_cell_stopping`
and `one_cell_radial`. Only the last takes options, with defaults `degree: 6`
and `quantDen: 10000n`. Each result includes exact lower and upper bounds,
their gap, the model identity, sign-check counts and logical read words.

## Execution and errors

Construction, local field operations and fixed-width polynomial operations are
synchronous. Evolution, projection, proposal, replay, refutation and certification
return promises and share Node's worker pool. At most 16 jobs can be outstanding
per loaded addon across Node workers. On `ERR_NAVIER_BUSY`, let pending work
settle before retrying. Projection and leaf proposal accept an `AbortSignal`,
check cancellation between iterations or leaves, and reject with the signal's
reason after the job stops. Other kernels run to completion.

Invalid argument types raise `TypeError`, and out-of-range counts and integer
widths raise `RangeError`. Computational failures such as exhausted projection
work reject the promise. Async argument errors also reject the promise.

## Pack a local build

```sh
rustup toolchain install 1.98.0 --component rust-docs
npm run test:pack
npm pack
```

Install this host-specific archive with `npm install /path/to/navier-0.3.0.tgz`.
The development manifest is private to prevent publishing a single-host build.

## Assemble a registry release

Run on macOS with Xcode command line tools, Git, npm, Python 3 and rustup.
Start in `ts/`. The release builds the parent Rust sources from Git HEAD and the
current bindings from this directory. Registry dependencies come from crates.io
and are pinned by checksum in `Cargo.lock`. Review the binding changes and commit
the intended sources before publishing.

```sh
rustup toolchain install 1.98.0 --component rust-docs
rustup target add --toolchain 1.98.0 aarch64-apple-darwin x86_64-apple-darwin \
  aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu x86_64-pc-windows-gnu
tools=$(mktemp -d)
python3 -m venv "$tools"
"$tools/bin/python" -m pip install cargo-zigbuild==0.24.1 ziglang==0.14.1
export PATH="$tools/bin:$("$tools/bin/python" -c 'import pathlib, ziglang; print(pathlib.Path(ziglang.__file__).parent)'):$PATH"
npm ci
npm test
npm run release
npm publish --dry-run --access public ./release/navier-0.3.0.tgz
```

The release script checks the packed files, binary architectures and source
records, then runs runtime and typing tests against an offline installation.
On each other supported platform, run `npm ci` in a clean `ts/` checkout
and `npm run test:pack -- /path/to/navier-0.3.0.tgz` with the same archive.
Publish the verified file with `npm publish --access public ./release/navier-0.3.0.tgz`.

Navier is AGPL-3.0-only. Each build includes `dist/LICENSE`, dependency notices
and the Rust standard library copyright record. The registry package also
includes `source.tar.gz` with the Rust and TypeScript sources, lockfiles and
build scripts. To rebuild locally, extract the archive in an
empty directory, enter `navier/ts` and run `npm ci && npm test`.
