# Navier (Python)

CPython bindings for `navier`, `navier-arith`, and `navier-action`: conservative
periodic transport and 2D Cartesian diffusion/projection operators, Charon/Aeneas
exact unit-interval polynomial sign replay (`unit_sign`), fixed-width 256-bit
homogeneous Bernstein kernels (`hom_poly`), and exact rational two-slab action
benchmark certification.

## Usage

Build and test locally from a source checkout with `uv`:

```sh
cd py
uv run --no-editable --reinstall-package navier --with pytest pytest
```

```python
from navier import HomPoly, PeriodicTransport, propose_unit_sign_leaves, verify_unit_sign

transport = PeriodicTransport(8, 1.0, 0.01, 0.2)
evolved = transport.evolve([1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], 0.1)
assert abs(sum(evolved) - 1.0) < 1e-12

# Polynomials use ascending monomial order: [1, 1, 2] represents 1 + u + 2*u^2 on [0, 1].
leaves = propose_unit_sign_leaves([1, 1, 2])
res = verify_unit_sign(
    "positive",
    [1, 1, 2],
    scale=1,
    left_order=0,
    right_order=0,
    root=[1],
    factor=[1, 1, 2],
    leaves=leaves,
)
assert res.ok

poly = HomPoly([2, 1])
assert poly.controls_positive() == (True, "ok")
```

## Build Distributions

Use Rust 1.98.0 (via `RUSTUP_TOOLCHAIN=1.98.0` so release wheels match the
bundled Rust 1.98.0 native runtime notices in `THIRD-PARTY-NOTICES.txt`; update
`THIRD-PARTY-NOTICES.txt` when changing the release toolchain), a standard GIL
build of CPython 3.10 or newer, and `uv`. Run from `py/`:

```sh
export RUSTUP_TOOLCHAIN=1.98.0
uv build --sdist --wheel --python 3.10 -C 'maturin.build-args=--compatibility pypi'
uv venv --python 3.10 .venv-dist
uv pip install --python .venv-dist/bin/python --no-index --find-links dist --only-binary navier navier==0.3.0
uv run --python .venv-dist/bin/python --with pytest --no-project pytest tests
uvx --from twine twine check --strict dist/*.tar.gz dist/*.whl
```

`navier` and its workspace crates are licensed under AGPL-3.0-only (see `LICENSE`).
`THIRD-PARTY-NOTICES.txt` records the upstream license notices for locked Rust
dependencies and native runtime components.

## Runtime Notes

Imports in a subinterpreter raise `ImportError`. If Navier registered its
finalization guard before CPython finalized, imports also raise `ImportError`
after restarting CPython in the same process.

`unit_sign` certificate proposal, replay, and refutation kernels execute on a
dedicated 2 MiB native worker thread while releasing the GIL, so calling them
from small-stack Python worker threads does not overflow the caller thread's
stack.
