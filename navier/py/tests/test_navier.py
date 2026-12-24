"""Tests for Navier's CPython bindings across transport, Cartesian, unit_sign, hom_poly, and action."""

import collections.abc
from fractions import Fraction
import itertools
import math
import subprocess
import sys

import pytest

import navier
from navier import (
    ActionBenchmarkResult,
    Diffusion2,
    DyadicLeaf,
    Grid2,
    HomPoly,
    PeriodicTransport,
    Projection2,
    ProjectionResult,
    UnitSignVerification,
    UnitSquareTerm,
    certify_action_benchmark,
    check_outward_dyadic_bracket,
    check_radii_polynomial_contraction,
    de_casteljau_halves_deg12,
    propose_unit_sign_leaves,
    refute_unit_sign,
    verify_unit_sign,
    verify_weighted_unit_sign,
)

# Stops a hung child; never a bound on speed.
HANG_GUARD_SECONDS = 600


def test_public_exports_match_all():
    for name in navier.__all__:
        assert hasattr(navier, name), f"missing export {name}"


def test_periodic_transport_conservation_and_validation():
    t = PeriodicTransport(8, 1.0, 0.01, 0.2)
    assert t.cells == 8
    assert t.length == 1.0
    assert t.velocity == 0.2

    initial = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
    rates = t.rhs(initial)
    assert abs(sum(rates)) < 1e-12

    evolved = t.evolve(initial, 0.1)
    assert len(evolved) == 8
    assert abs(sum(evolved) - 1.0) < 1e-12
    assert all(v >= -1e-15 for v in evolved)

    assert math.isclose(PeriodicTransport.ambipolar(1.0, 3.0), 1.5, rel_tol=1e-12)

    with pytest.raises(TypeError):
        PeriodicTransport(True, 1.0, 0.01, 0.2)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        PeriodicTransport(2, 1.0, 0.01, 0.2)
    with pytest.raises(ValueError):
        t.evolve([1.0, 0.0], 0.1)


def test_grid2_diffusion2_and_projection2():
    grid = Grid2((4, 4), (1.0, 1.0), ("periodic", "periodic"))
    assert grid.shape == (4, 4)
    assert grid.spacing == (0.25, 0.25)
    assert grid.boundaries == ("periodic", "periodic")
    assert grid.cells == 16
    assert grid.face_count == 32

    diff = Diffusion2(grid, 0.05)
    assert diff.rates[0] is not None and diff.rates[1] is not None
    amounts = [0.0] * 16
    amounts[0] = 1.0
    rates = diff.rhs(amounts)
    assert abs(sum(rates)) < 1e-12

    with pytest.raises(ValueError):
        diff.rhs([-1.0] + [0.0] * 15)

    proj = Projection2(grid)
    vel = [0.0] * grid.face_count
    vel[0] = 1.0
    initial_div = proj.divergence(vel)
    assert max(abs(x) for x in initial_div) > 0.0

    result = proj.project(vel, max_divergence=1e-10)
    assert result.final_divergence <= 1e-10
    assert result.potential[0] == 0.0
    post_div = proj.divergence(result.velocity)
    assert max(abs(x) for x in post_div) <= 1e-9

    with pytest.raises(TypeError):
        Grid2((True, 4), (1.0, 1.0))  # type: ignore[arg-type]


def test_unit_sign_subdivision_weighted_and_refutation():
    # Strictly positive polynomial 1 + u^2 on [0, 1].
    leaves = propose_unit_sign_leaves([1, 0, 1])
    assert len(leaves) >= 1
    assert isinstance(leaves[0], DyadicLeaf)

    ok_res = verify_unit_sign(
        "positive",
        [1, 0, 1],
        scale=1,
        left_order=0,
        right_order=0,
        root=[1],
        factor=[1, 0, 1],
        leaves=leaves,
    )
    assert ok_res.ok
    assert ok_res.claim == "positive"
    assert ok_res.refusal is None

    # Weighted SOS certificate for 1 - 2u + 2u^2 = (1 - u)^2 + u^2 > 0 on [0, 1].
    term = UnitSquareTerm(1, "one", [1, -1])
    term2 = UnitSquareTerm(1, "one", [0, 1])
    w_res = verify_weighted_unit_sign(
        "positive",
        [1, -2, 2],
        scale=1,
        left_order=0,
        right_order=0,
        root=[1],
        offset=0,
        terms=[term, term2],
    )
    # Offset = 0 fails strict Positive (needs positive offset or non-vanishing weighted core);
    # test exact Nonnegative acceptance and strict Positive with positive offset.
    assert not w_res.ok and w_res.refusal is not None

    w_nn = verify_weighted_unit_sign(
        "nonnegative",
        [1, -2, 2],
        scale=1,
        left_order=0,
        right_order=0,
        root=[1],
        offset=0,
        terms=[term, term2],
    )
    assert w_nn.ok

    # Refute positivity of p(u) = 1 - 2u at u = 1/2 (p(1/2) = 0).
    refuted, err = refute_unit_sign("positive", [1, -2], 1, 2)
    assert refuted and err is None

    # Booleans are rejected strictly.
    with pytest.raises(TypeError):
        verify_unit_sign(
            "positive",
            [True],  # type: ignore[list-item]
            scale=1,
            left_order=0,
            right_order=0,
            root=[1],
            factor=[1],
            leaves=[DyadicLeaf(0, 0)],
        )


def test_hom_poly_exact_256bit_and_brackets():
    # Exact 256-bit integer round-trip (near 2^256 - 1).
    big = (1 << 255) + 123456789
    p_big = HomPoly([big, -big])
    assert p_big.degree == 1
    assert p_big.coeffs == [big, -big]
    assert p_big.controls_nonneg() == (False, "sign_failed")

    with pytest.raises(OverflowError):
        HomPoly([1 << 256])

    # Degree elevation, add, multiplication, derivative, Wronskian, and equality.
    q = HomPoly([2, 1])  # 2(1 - u) + u = 2 - u > 0 on [0, 1]
    assert q.controls_positive() == (True, "ok")
    q_one = q.elevate_one()
    assert q_one.degree == 2
    assert q.equals_poly(q_one) == (True, "ok")
    q_elev = q.elevate(4)
    assert q_elev.degree == 4
    assert q.equals_poly(q_elev) == (True, "ok")

    q_comb = q.add(q_one, scale_self=2, scale_other=-1)
    assert q_comb.equals_poly(q) == (True, "ok")

    q2 = q.mul(q)
    assert q2.degree == 2
    assert q2.coeffs == [4, 4, 1]

    dq = q.deriv()
    assert dq.coeffs == [-1]

    w = q.wronskian(q)
    assert w.coeffs == [0, 0]
    assert w.equals_poly(HomPoly([0])) == (True, "ok")

    # Degree cap and 256-bit WidthLimit -> OverflowError.
    with pytest.raises(ValueError):
        q.elevate(33)
    with pytest.raises(OverflowError):
        HomPoly([(1 << 255)]).mul(HomPoly([(1 << 255)]))

    # Standalone degree-12 de Casteljau bisection on normalized Bernstein controls:
    # constant 1 (`[1]*13`) scales by 2^12 = 4096 on both halves;
    # linear `f(u) = 12 * u` (`[0, 1, ..., 12]`) maps to `[0, 2048, ..., 24576]` on `[0, 1/2]`
    # and `[24576, 26624, ..., 49152]` on `[1/2, 1]`.
    left_c, right_c = de_casteljau_halves_deg12([1] * 13)
    assert left_c == [4096] * 13
    assert right_c == [4096] * 13

    left_lin, right_lin = de_casteljau_halves_deg12(list(range(13)))
    assert left_lin == [k * 2048 for k in range(13)]
    assert right_lin == [24576 + k * 2048 for k in range(13)]

    with pytest.raises(ValueError):
        de_casteljau_halves_deg12([1] * 12)

    # Outward dyadic bracket for 1/3 at shift F = 10: floor(1024/3) = 341, ceil = 342.
    assert check_outward_dyadic_bracket(1, 3, 10, 341, 342) == (True, "ok")
    assert check_outward_dyadic_bracket(1, 3, 10, 342, 343)[0] is False
    # Negative unsigned inputs consistently raise OverflowError across unsigned converters.
    with pytest.raises(OverflowError):
        check_outward_dyadic_bracket(-1, 3, 10, 0, 1)
    with pytest.raises(OverflowError):
        check_radii_polynomial_contraction(-1, 0, 0, 1, 4)

    # Radii polynomial contraction: Y = 1/16, Z1 = 1/4, Z2 = 1/4, r = 1/4 at grid_shift = 4.
    assert check_radii_polynomial_contraction(1, 4, 4, 4, 4) == (True, "ok")


def test_action_benchmarks_exact_fractions():
    res = certify_action_benchmark("forced_jump")
    assert res.name == "forced_jump"
    assert res.lower == Fraction(8, 3)
    assert res.upper == Fraction(8, 3)
    assert res.gap == Fraction(0, 1)
    assert b"navier.action.slab-model.v1" in bytes.fromhex(res.model_id_hex)
    assert res.dual_sign_checks > 0 and res.primal_sign_checks > 0

    corner = certify_action_benchmark("anisotropic_corner")
    assert corner.lower == corner.upper and corner.gap == Fraction(0, 1)

    stop = certify_action_benchmark("two_cell_stopping")
    assert stop.lower == stop.upper and stop.gap == Fraction(0, 1)

    rad = certify_action_benchmark("one_cell_radial", degree=4, quant_den=1000)
    assert rad.lower <= rad.upper
    assert rad.gap >= Fraction(0, 1)

    with pytest.raises(ValueError):
        certify_action_benchmark("nonexistent")  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        certify_action_benchmark("forced_jump", degree=6)
    with pytest.raises(ValueError):
        certify_action_benchmark("forced_jump", quant_den=100)
    with pytest.raises(ValueError):
        certify_action_benchmark("one_cell_radial", degree=100)
    with pytest.raises(ValueError):
        certify_action_benchmark("one_cell_radial", quant_den=0)


def test_trust_boundaries_subclasses_caps_and_edge_cases():
    # 1. Malicious int subclass overriding to_bytes/bit_length must be rejected with TypeError.
    class EvilInt(int):
        def to_bytes(self, *args, **kwargs):
            return b""

        def bit_length(self):
            return 0

    evil = EvilInt(1)
    with pytest.raises(TypeError):
        HomPoly([evil])
    with pytest.raises(TypeError):
        check_outward_dyadic_bracket(evil, 1, 0, 0, 1)
    with pytest.raises(TypeError):
        DyadicLeaf(evil, 0)

    # 2. Oversized lazy sequences, mappings, sets, and infinite iterators fail cleanly.
    with pytest.raises(TypeError):
        HomPoly({0: 2, 1: 1})  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        HomPoly({1, 2})  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        HomPoly(frozenset({1, 2}))  # type: ignore[arg-type]
    from collections.abc import Mapping

    class CustomMap(Mapping):
        def __getitem__(self, key):
            return {0: 2.0, 1: 1.0}[key]

        def __iter__(self):
            return iter((0, 1))

        def __len__(self):
            return 2

    with pytest.raises(TypeError):
        HomPoly(CustomMap())  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        PeriodicTransport(8, 1.0, 0.01, 0.0).rhs({i: float(i) for i in range(8)})  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        PeriodicTransport(8, 1.0, 0.01, 0.0).rhs(set(range(8)))  # type: ignore[arg-type]
    # Ordered iterators (such as generators) remain accepted.
    assert HomPoly(v for v in (2, 1)).coeffs == [2, 1]
    with pytest.raises(ValueError):
        HomPoly(range(10**9))
    with pytest.raises(ValueError):
        HomPoly(itertools.count())
    with pytest.raises(ValueError):
        UnitSquareTerm(1, "one", range(10**9))
    with pytest.raises(ValueError):
        propose_unit_sign_leaves(range(10**9))
    with pytest.raises(ValueError):
        propose_unit_sign_leaves([1] * 34)

    # 3. PeriodicTransport hard ceiling, max_cells cap, bounded sequence check, and diagnostic.
    # Use 32-bit-safe probes above HARD_MAX_PERIODIC_CELLS (1_048_576) so ValueError is tested
    # portably on both 32-bit and 64-bit targets without hitting usize OverflowError first.
    with pytest.raises(ValueError, match="hard ceiling"):
        PeriodicTransport((1 << 20) + 1, 1e6, 0.0, 0.0)
    with pytest.raises(ValueError, match="hard ceiling"):
        PeriodicTransport((1 << 20) + 1, 1e6, 0.0, 0.0, max_cells=(1 << 20) + 1)
    with pytest.raises(ValueError, match="hard ceiling"):
        PeriodicTransport(1 << 30, 1e9, 0.0, 0.0, max_cells=1 << 30)
    with pytest.raises(OverflowError):
        PeriodicTransport(1 << 65, 1e20, 0.0, 0.0)
    # Unknown enum names do not echo unbounded caller strings back in ValueError.
    sentinel = "x" * 200
    with pytest.raises(ValueError) as exc_info:
        certify_action_benchmark(sentinel)  # type: ignore[arg-type]
    assert sentinel not in str(exc_info.value)
    with pytest.raises(ValueError) as exc_info:
        Grid2((4, 4), (1.0, 1.0), (sentinel, "periodic"))  # type: ignore[arg-type]
    assert sentinel not in str(exc_info.value)
    with pytest.raises(ValueError) as exc_info:
        refute_unit_sign(sentinel, [1, 1], 1, 2)  # type: ignore[arg-type]
    assert sentinel not in str(exc_info.value)
    with pytest.raises(ValueError) as exc_info:
        UnitSquareTerm(1, sentinel, [1])  # type: ignore[arg-type]
    assert sentinel not in str(exc_info.value)
    with pytest.raises(ValueError):
        PeriodicTransport(16, 1.0, 0.01, 0.0, max_cells=8)
    t = PeriodicTransport(8, 1.0, 0.01, 0.0)
    with pytest.raises(ValueError):
        t.rhs(range(10**9))
    diag = t.spectral_heat_diagnostic([1.0] + [0.0] * 7, 0.05)
    assert len(diag) == 8 and abs(sum(diag) - 1.0) < 1e-12

    # 3b. Bounded extractors must propagate iterator exceptions (not mask them as ValueError)
    #     and must not swallow exceptions from custom __len__.
    class RaisingAfterCap:
        def __init__(self, count: int):
            self._count = count

        def __len__(self) -> int:
            raise RuntimeError("untrusted __len__ should not be called")

        def __iter__(self):
            for _ in range(self._count):
                yield 0.0
            raise RuntimeError("iterator failure after cap")

    with pytest.raises(RuntimeError, match="iterator failure after cap"):
        t.rhs(RaisingAfterCap(9))

    class RaisingAnyAfterCap:
        def __init__(self, count: int):
            self._count = count

        def __len__(self) -> int:
            raise RuntimeError("untrusted __len__ should not be called")

        def __iter__(self):
            for _ in range(self._count):
                yield 1
            raise RuntimeError("any iterator failure after cap")

    with pytest.raises(RuntimeError, match="any iterator failure after cap"):
        HomPoly(RaisingAnyAfterCap(33))

    # Oversized negative coefficient raises OverflowError without copying huge integers.
    with pytest.raises(OverflowError):
        HomPoly([-(1 << 300)])

    # 4. Grid2/Diffusion2 insulated boundaries, documented mixed-boundary face layout,
    #    and Projection2 default budget_phases = 2 + 2 * max_iterations.
    grid_ins = Grid2((4, 1), (1.0, 1.0), boundaries=("insulated", "insulated"))
    diff_ins = Diffusion2(grid_ins, 0.1)
    rx, ry = diff_ins.rates
    assert rx is not None and rx > 0.0 and ry is None
    rates_ins = diff_ins.rhs([1.0, 0.0, 0.0, 0.0])
    assert abs(sum(rates_ins)) < 1e-12

    # Mixed-boundary 2x3 grid (x insulated, y periodic; hx = 0.5, hy = 0.5):
    #   cell 0=(0,0): idx 0 (+x: 0->1), idx 1 (+y: 0->2)
    #   cell 1=(1,0): (+x omitted),     idx 2 (+y: 1->3)
    #   cell 2=(0,1): idx 3 (+x: 2->3), idx 4 (+y: 2->4)
    #   cell 3=(1,1): (+x omitted),     idx 5 (+y: 3->5)
    #   cell 4=(0,2): idx 6 (+x: 4->5), idx 7 (+y: 4->0, periodic wrap)
    #   cell 5=(1,2): (+x omitted),     idx 8 (+y: 5->1, periodic wrap)
    grid_mixed = Grid2((2, 3), (1.0, 1.5), boundaries=("insulated", "periodic"))
    assert grid_mixed.face_count == 9
    proj_mixed = Projection2(grid_mixed)
    vel_mixed = [0.0] * 9
    vel_mixed[2] = 1.0  # cell 1 -> cell 3 (+y face, hy = 0.5)
    div_mixed = proj_mixed.divergence(vel_mixed)
    assert math.isclose(div_mixed[0], 0.0, abs_tol=1e-12)
    assert math.isclose(div_mixed[1], 2.0, abs_tol=1e-12)
    assert math.isclose(div_mixed[2], 0.0, abs_tol=1e-12)
    assert math.isclose(div_mixed[3], -2.0, abs_tol=1e-12)
    assert math.isclose(div_mixed[4], 0.0, abs_tol=1e-12)
    assert math.isclose(div_mixed[5], 0.0, abs_tol=1e-12)
    # Periodic wrap seam at index 8 (cell 5 -> cell 1, +y face):
    vel_wrap = [0.0] * 9
    vel_wrap[8] = 1.0
    div_wrap = proj_mixed.divergence(vel_wrap)
    assert math.isclose(div_wrap[5], 2.0, abs_tol=1e-12)
    assert math.isclose(div_wrap[1], -2.0, abs_tol=1e-12)
    for idx in (0, 2, 3, 4):
        assert math.isclose(div_wrap[idx], 0.0, abs_tol=1e-12)

    grid_p = Grid2((4, 4), (1.0, 1.0))
    proj = Projection2(grid_p)
    vel_nz = [0.0] * grid_p.face_count
    vel_nz[0] = 1.0
    vel_nz[5] = -0.5
    baseline = proj.project(vel_nz, max_divergence=1e-10)
    assert baseline.iterations >= 1
    # Re-run with max_iterations set to the exact required iteration count and implicit budget:
    # default budget_phases = 2 + 2 * max_iterations must suffice without raising Work error.
    tight = proj.project(vel_nz, max_divergence=1e-10, max_iterations=baseline.iterations)
    assert tight.iterations == baseline.iterations
    assert tight.phases <= 2 + 2 * baseline.iterations
    assert tight.final_divergence <= 1e-10

    # 5. unit_sign first_contact claim + refusal paths on verify_unit_sign and refute_unit_sign.
    fc_leaves = propose_unit_sign_leaves([1])
    fc = verify_unit_sign(
        "first_contact",
        [1, -1],
        scale=1,
        left_order=0,
        right_order=1,
        root=[1],
        factor=[1],
        leaves=fc_leaves,
    )
    assert fc.ok and fc.claim == "first_contact" and fc.refusal is None
    bad_ver = verify_unit_sign(
        "positive",
        [-1, 1],
        scale=1,
        left_order=0,
        right_order=0,
        root=[1],
        factor=[-1, 1],
        leaves=[DyadicLeaf(0, 0)],
    )
    assert not bad_ver.ok and bad_ver.refusal is not None
    refuted_ok, refusal_msg = refute_unit_sign("positive", [1, 1], 1, 2)
    assert not refuted_ok and refusal_msg is not None

    # 6. Opaque result types cannot be constructed directly from Python.
    for cls in (ProjectionResult, UnitSignVerification, ActionBenchmarkResult):
        with pytest.raises(TypeError):
            cls()  # type: ignore[call-arg]

    # 7. Independent acceptance boundary rejections for outward dyadic brackets (width <= 1),
    #    512-bit scaling shifts above 256, and radii-polynomial contraction (Z1 + 2*Z2*R < 1).
    assert check_outward_dyadic_bracket(1, 2, 1, 0, 2) == (False, "bracket_failed")
    assert check_outward_dyadic_bracket(1, 2, 1, 1, 1) == (True, "ok")
    assert check_outward_dyadic_bracket(1, 4, 257, 1 << 255, 1 << 255) == (True, "ok")
    assert check_outward_dyadic_bracket(1, 4, 512, 1, 1) == (False, "width_limit")
    assert check_radii_polynomial_contraction(0, 1, 0, 1, 0) == (False, "bracket_failed")

    # 8. 128-bit integer boundaries preserve -2**127 and reject oversized inputs cleanly.
    term_min = UnitSquareTerm(1, "one", [-(1 << 127)])
    assert term_min.square[0] == -(1 << 127)
    assert all(x == 0 for x in term_min.square[1:])
    with pytest.raises(OverflowError):
        UnitSquareTerm(1, "one", [-(1 << 127) - 1])
    with pytest.raises(OverflowError):
        UnitSquareTerm(1, "one", [1 << 127])
    with pytest.raises(OverflowError):
        UnitSquareTerm(1, "one", [-(1 << 10_000)])
    with pytest.raises(OverflowError):
        check_radii_polynomial_contraction(1 << 10_000, 0, 0, 1, 0)
    with pytest.raises(OverflowError):
        check_radii_polynomial_contraction(-1, 0, 0, 1, 0)

    # 9. Small-stack Python worker thread safely replays unit_sign and action certificates via
    #    the dedicated 2 MiB native worker thread without overflowing CPython's thread stack.

    small_stack_script = """
import threading
from navier import (
    UnitSquareTerm,
    certify_action_benchmark,
    propose_unit_sign_leaves,
    verify_unit_sign,
    verify_weighted_unit_sign,
)

for size in (32768, 65536, 131072):
    try:
        threading.stack_size(size)
        break
    except ValueError:
        continue

errors = []
def worker():
    try:
        leaves = propose_unit_sign_leaves([1, 0, 1])
        r1 = verify_unit_sign("positive", [1, 0, 1], scale=1, left_order=0, right_order=0, root=[1], factor=[1, 0, 1], leaves=leaves)
        assert r1.ok, r1
        t1 = UnitSquareTerm(1, "one", [1, -1])
        t2 = UnitSquareTerm(1, "one", [0, 1])
        r2 = verify_weighted_unit_sign("positive", [2, -2, 2], scale=1, left_order=0, right_order=0, root=[1], offset=1, terms=[t1, t2])
        assert r2.ok, r2
        r3 = certify_action_benchmark("forced_jump")
        assert r3.gap == 0, r3
    except BaseException as exc:
        errors.append(exc)

th = threading.Thread(target=worker)
th.start()
th.join()
assert not errors, errors
"""
    proc = subprocess.run(
        [sys.executable, "-c", small_stack_script],
        capture_output=True,
        text=True,
        timeout=HANG_GUARD_SECONDS,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr

    # 10. Custom Sequence protocol objects are accepted while byte containers are rejected.
    class CustomIntSeq(collections.abc.Sequence):
        def __init__(self, items: list[int]):
            self._items = items

        def __getitem__(self, idx):
            return self._items[idx]

        def __len__(self) -> int:
            return len(self._items)

    class CustomFloatSeq(collections.abc.Sequence):
        def __init__(self, items: list[float]):
            self._items = items

        def __getitem__(self, idx):
            return self._items[idx]

        def __len__(self) -> int:
            return len(self._items)

    def make_hom_from_seq(seq: collections.abc.Sequence[int]) -> HomPoly:
        return HomPoly(seq)

    def evolve_from_seq(seq: collections.abc.Sequence[float]) -> list[float]:
        return PeriodicTransport(4, 1.0, 0.01, 0.0).evolve(seq, 0.05)

    assert make_hom_from_seq(CustomIntSeq([2, 1])).coeffs == [2, 1]
    evolved_seq = evolve_from_seq(CustomFloatSeq([1.0, 0.0, 0.0, 0.0]))
    assert len(evolved_seq) == 4 and abs(sum(evolved_seq) - 1.0) < 1e-12

    with pytest.raises(TypeError):
        HomPoly(b"\x01\x02")
    with pytest.raises(TypeError):
        HomPoly(bytearray(b"\x01\x02"))
    with pytest.raises(TypeError):
        PeriodicTransport(4, 1.0, 0.01, 0.0).evolve(b"\x01\x02\x03\x04", 0.1)

    # 11. Deep propose_unit_sign_leaves searches respond promptly to SIGINT on the main thread
    #     via cooperative checkpoints.
    propose_interrupt_script = """
import signal
import threading
import time
from navier import propose_unit_sign_leaves

def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out

# Degree-32 positive polynomial with 6 non-dyadic double roots in (0, 1) padded by (1 + u^2)^10
# so full bisection descends to depth ~49 and takes ~1-2s of CPU time.
p = [1]
for a, b in [(3, -1), (3, -2), (5, -1), (5, -2), (5, -3), (5, -4)]:
    p = mul(p, [b, a])
    p = mul(p, [b, a])
for _ in range(10):
    p = mul(p, [1, 0, 1])
scale = ((1 << 127) - 1) // max(abs(c) for c in p)
poly = [c * scale for c in p]
poly[0] += 1

# Measure uninterrupted CPU time for the exact same polynomial on this host.
t_full_cpu = time.process_time()
full_leaves = propose_unit_sign_leaves(poly, max_depth=60, max_leaves=16384)
full_cpu = time.process_time() - t_full_cpu
assert len(full_leaves) >= 100 and full_cpu > 0.05

# Synchronize signal delivery directly with the active native polling loop without locks in the
# signal handler: polls 1 and 2 return normally (impossible to pass via the single post-join
# signal check), and poll 3 raises KeyboardInterrupt to set the cooperative stop flag.
state = {"polls": 0, "entered": False, "done": False}

def on_sigint(signum, frame):
    state["polls"] += 1
    if state["polls"] >= 3:
        signal.default_int_handler(signum, frame)

signal.signal(signal.SIGINT, on_sigint)

def factor_stream():
    for i, c in enumerate(poly):
        if i == len(poly) - 1:
            state["entered"] = True
        yield c

def drive_sigints():
    deadline = time.monotonic() + 10.0
    while not state["entered"] and not state["done"] and time.monotonic() < deadline:
        time.sleep(0.001)
    for target in (1, 2, 3):
        if state["done"]:
            return
        signal.raise_signal(signal.SIGINT)
        while state["polls"] < target and not state["done"] and time.monotonic() < deadline:
            time.sleep(0.002)

th = threading.Thread(target=drive_sigints, daemon=True)
th.start()
t_cancel_cpu = time.process_time()
try:
    propose_unit_sign_leaves(factor_stream(), max_depth=60, max_leaves=16384)
except KeyboardInterrupt:
    cancelled_cpu = time.process_time() - t_cancel_cpu
else:
    raise AssertionError("expected KeyboardInterrupt during single propose_unit_sign_leaves call")
finally:
    state["done"] = True
    th.join(timeout=5.0)

assert state["polls"] == 3, f"expected 3 synchronized polls, got {state['polls']}"
assert cancelled_cpu < full_cpu * 0.5, (
    f"worker did not exit early: cancelled_cpu={cancelled_cpu:.4f}s vs full_cpu={full_cpu:.4f}s"
)
"""
    prop_proc = subprocess.run(
        [sys.executable, "-c", propose_interrupt_script],
        capture_output=True,
        text=True,
        timeout=HANG_GUARD_SECONDS,
        check=False,
    )
    assert prop_proc.returncode == 0, prop_proc.stdout + prop_proc.stderr

    # 12. Calling Projection2.project, propose_unit_sign_leaves, and certify_action_benchmark
    #     (which constructs cached fractions.Fraction values) from a __del__ finalizer during
    #     CPython shutdown (after Py_IsInitialized() becomes 0 and sys.meta_path is cleared)
    #     must not panic or fail with ImportError even when passed iterators.
    shutdown_script = """
import navier

class ShutdownFinalizer:
    def __init__(self):
        self.grid = navier.Grid2((4, 4), (1.0, 1.0))
        self.proj = navier.Projection2(self.grid)
        self.vel = [0.0] * self.grid.face_count
        self.vel[0] = 1.0

    def __del__(self):
        res = self.proj.project(iter(self.vel))
        assert res.final_divergence < 1e-10
        leaves = navier.propose_unit_sign_leaves(iter([1, 0, 1]))
        assert len(leaves) >= 1
        cert = navier.certify_action_benchmark("forced_jump")
        assert cert.lower > 0
        print("SHUTDOWN_OK")

_holder = ShutdownFinalizer()
"""
    shut_proc = subprocess.run(
        [sys.executable, "-c", shutdown_script],
        capture_output=True,
        text=True,
        timeout=HANG_GUARD_SECONDS,
        check=False,
    )
    assert shut_proc.returncode == 0, shut_proc.stdout + shut_proc.stderr
    assert shut_proc.stderr == "", f"unexpected stderr during shutdown finalizer: {shut_proc.stderr}"
    assert shut_proc.stdout.strip() == "SHUTDOWN_OK", shut_proc.stdout

    # 13. Reentrant module load via a sys.meta_path import hook during `init_cached_types`
    #     must not deadlock on the process-wide PyOnceLock, and returned Fraction values must
    #     match the active `fractions.Fraction` class identity and round-trip through pickle.
    native_origin = str(navier._native.__file__)
    reentrant_script = """
import importlib.machinery
import importlib.util
import pickle
import sys
import types

native_origin = sys.argv[1]
assert "navier" not in sys.modules
sys.modules.pop("fractions", None)

triggered = {"count": 0}

class ReentrantHook:
    def find_spec(self, fullname, path, target=None):
        if fullname == "fractions" and triggered["count"] == 0:
            triggered["count"] += 1
            pkg = types.ModuleType("_navier_alias_pkg")
            pkg.__path__ = []
            sys.modules["_navier_alias_pkg"] = pkg
            loader = importlib.machinery.ExtensionFileLoader("_navier_alias_pkg._native", native_origin)
            alias_spec = importlib.util.spec_from_file_location("_navier_alias_pkg._native", native_origin, loader=loader)
            assert alias_spec is not None
            alias_mod = importlib.util.module_from_spec(alias_spec)
            sys.modules["_navier_alias_pkg._native"] = alias_mod
            loader.exec_module(alias_mod)
            assert alias_mod.HomPoly([2, 1]).controls_positive() == (True, "ok")
        return None

sys.meta_path.insert(0, ReentrantHook())
try:
    import navier
    assert triggered["count"] == 1, f"expected reentrant hook to fire once, got {triggered['count']}"
    assert navier.HomPoly([2, 1]).controls_positive() == (True, "ok")
    import fractions
    cert = navier.certify_action_benchmark("forced_jump")
    assert type(cert.lower) is fractions.Fraction
    assert isinstance(cert.lower, fractions.Fraction)
    assert pickle.loads(pickle.dumps(cert.lower)) == cert.lower
    assert type(cert.upper) is fractions.Fraction
    assert pickle.loads(pickle.dumps(cert.upper)) == cert.upper
finally:
    sys.meta_path = [h for h in sys.meta_path if not isinstance(h, ReentrantHook)]
print("REENTRANT_OK")
"""
    reent_proc = subprocess.run(
        [sys.executable, "-c", reentrant_script, native_origin],
        capture_output=True,
        text=True,
        timeout=HANG_GUARD_SECONDS,
        check=False,
    )
    assert reent_proc.returncode == 0, reent_proc.stdout + reent_proc.stderr
    assert reent_proc.stdout.strip() == "REENTRANT_OK", reent_proc.stdout


def test_stub_iterable_typing_for_iter_only_objects():
    """Verify `_native.pyi` annotates ordered inputs as `Iterable[...]` matching `__iter__`-only support."""
    import ast
    from collections.abc import Iterable
    from pathlib import Path

    stub_path = Path(navier.__file__).resolve().with_name("_native.pyi")
    stub_src = stub_path.read_text(encoding="utf-8")
    tree = ast.parse(stub_src)

    aliases = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            aliases[node.targets[0].id] = ast.unparse(node.value)
    assert aliases["_IntSeq"] == "Iterable[int]"
    assert aliases["_FloatSeq"] == "Iterable[float]"
    assert "leaves: Iterable[DyadicLeaf]" in stub_src
    assert "terms: Iterable[UnitSquareTerm]" in stub_src

    class OrderedFloatIterOnly:
        def __init__(self, values: list[float]):
            self._values = values

        def __iter__(self):
            return iter(self._values)

    class OrderedIntIterOnly:
        def __init__(self, values: list[int]):
            self._values = values

        def __iter__(self):
            return iter(self._values)

    float_obj = OrderedFloatIterOnly([1.0, 0.0, 0.0, 0.0])
    int_obj = OrderedIntIterOnly([2, 1])
    assert isinstance(float_obj, Iterable)
    assert isinstance(int_obj, Iterable)
    transport = PeriodicTransport(4, 1.0, 0.01, 0.2)
    assert len(transport.rhs(float_obj)) == 4
    assert HomPoly(int_obj).controls_positive() == (True, "ok")


def test_projection_stops_on_interrupt():
    # The tolerance is out of reach, so only the interrupt can end the solve. A signal counts
    # once the arguments are consumed and the caller's own frame is on top: inside the solve.
    script = """
import signal
import threading
import time
from navier import Grid2, Projection2

state = {"entered": False, "polls": 0, "stop": False}
grid = Grid2((1, 8192), (1.0, 8192.0), ("insulated", "insulated"))
projection = Projection2(grid)

def velocity():
    yield 1.0
    for _ in range(grid.face_count - 2):
        yield 0.0
    state["entered"] = True
    yield 0.0

def solve():
    projection.project(velocity(), max_divergence=1e-300, max_iterations=2_000_000_000)

def on_sigint(signum, frame):
    if state["entered"] and frame.f_code is solve.__code__:
        state["polls"] += 1
        # The first two signals must return to the solve, which must then notice the third.
        if state["polls"] == 3:
            state["stop"] = True
            raise KeyboardInterrupt

def drive():
    while not state["stop"]:
        signal.raise_signal(signal.SIGINT)
        time.sleep(0.001)

signal.signal(signal.SIGINT, on_sigint)
threading.Thread(target=drive, daemon=True).start()
try:
    solve()
except KeyboardInterrupt:
    pass
else:
    raise AssertionError("the solve ended without an interrupt")
"""
    child = subprocess.run(
        [sys.executable, "-c", script],
        capture_output=True,
        text=True,
        timeout=HANG_GUARD_SECONDS,
        check=False,
    )
    assert child.returncode == 0, child.stdout + child.stderr
