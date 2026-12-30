"""Tests for `navier.flow` against exact solutions and the solver's own refusals."""

import ast
import errno
import gc
import inspect
import math
import os
from pathlib import Path
import signal
import struct
import subprocess
import sys
import threading
import weakref

import pytest

import navier
from navier import flow as flow_module
from navier.flow import Body, Domain, Drag, Flow, Fringe, Oscillation, Scalar, Series

TAU = 2.0 * math.pi


def taylor_green(axis, x, y):
    return math.sin(x) * math.cos(y) if axis == 0 else -math.cos(x) * math.sin(y)


def rate(cells, length=TAU):
    """What the grid makes of the squared wave number of the longest wave."""
    h = length / cells
    return (2.0 - 2.0 * math.cos(TAU / cells)) / h**2


def swirl(cells=16, viscosity=0.1):
    return Flow(Domain.periodic([TAU, TAU]), [cells, cells], viscosity, velocity=taylor_green)


def test_exports_match_the_stub():
    stub = ast.parse(Path(navier.__file__).with_name("_native.pyi").read_text("utf-8"))
    classes = {node.name: node for node in stub.body if isinstance(node, ast.ClassDef)}
    for name in flow_module.__all__:
        real = getattr(flow_module, name)
        assert real.__module__ == "navier.flow"
        public = {member for member in vars(real) if not member.startswith("_")}
        stubbed = {
            node.name
            for node in classes[name].body
            if isinstance(node, ast.FunctionDef) and not node.name.startswith("_")
        }
        assert public == stubbed, name


def test_vortices_decay_as_they_should():
    for cells in (16, 32):
        flow = swirl(cells)
        start = flow.kinetic_energy
        assert math.isclose(start, 0.25 * TAU**2, rel_tol=1e-12)
        flow.run_until(1.0, cfl=0.5)
        assert flow.time == 1.0
        assert flow.max_divergence() < 1e-12
        # A wave of the same length along both axes, squared, at a viscosity of 0.1.
        left = math.exp(-2.0 * 0.1 * 2.0 * rate(cells))
        assert flow.kinetic_energy / start == pytest.approx(left, rel=1e-6)


def test_a_run_step_by_step_repeats_the_bits():
    whole, parts = swirl(), swirl()
    whole.run_until(1.0, cfl=0.7)
    reports = []
    while (report := parts.step_until(1.0, cfl=0.7)) is not None:
        reports.append(report)
    assert [report.step for report in reports] == list(range(1, parts.steps + 1))
    assert reports[-1].time == parts.time == 1.0
    for axis in (0, 1):
        assert whole.velocity(axis).tobytes() == parts.velocity(axis).tobytes()
    for before, after in zip(reports, reports[1:]):
        assert before.energy.after == after.energy.before
        assert abs(after.energy.residual) < 1e-5 * after.energy.before
    assert reports[0].scalar is None


def test_fields_have_the_order_that_numpy_expects():
    flow = Flow(
        Domain.periodic([3.0, 4.0]),
        [3, 4],
        0.1,
        velocity=lambda axis, x, y: math.sin(TAU * y / 4.0) if axis == 0 else 0.0,
    )
    field = flow.velocity(0)
    assert field.shape == (3, 4)
    assert len(field) == 12
    values = field.values()
    assert struct.unpack("12d", field.tobytes()) == tuple(values)
    # The last axis varies fastest, and the faces across axis 0 sit half way up a cell.
    row = [math.sin(TAU * (j + 0.5) / 4.0) for j in range(4)]
    assert values == pytest.approx(3 * row, abs=1e-14)
    with pytest.raises(ValueError, match="no axis 2"):
        flow.velocity(2)


def test_pressure_balances_the_vortices():
    flow = swirl(32)
    exact = [
        0.25 * (math.cos(2.0 * x) + math.cos(2.0 * y))
        for x in ((i + 0.5) * TAU / 32 for i in range(32))
        for y in ((j + 0.5) * TAU / 32 for j in range(32))
    ]
    assert flow.pressure().values() == pytest.approx(exact, abs=5e-3)
    [omega] = flow.vorticity()
    assert omega.shape == (32, 32)
    assert math.isclose(flow.enstrophy(), 0.5 * TAU**2, rel_tol=1e-2)
    assert math.isclose(flow.dissipation(), 0.2 * flow.enstrophy(), rel_tol=1e-12)


def test_a_channel_settles_to_a_parabola():
    flow = Flow(Domain.channel([1.0, 1.0]), [4, 32], 0.1, force=[0.8, 0.0])
    # The slowest wave decays by exp(-pi² nu t).
    flow.run_until(25.0, cfl=0.9)
    profile = flow.velocity(0).values()[:32]
    exact = [4.0 * y * (1.0 - y) for y in ((j + 0.5) / 32 for j in range(32))]
    # The half cell at the wall shifts all of it by h².
    assert profile == pytest.approx([u + 32.0**-2 for u in exact], abs=1e-9)
    # The wall holds back the half of the force that acts on its side.
    for side in ("lower", "upper"):
        shear = flow.wall_shear(1, side)
        assert shear == pytest.approx([-0.4, 0.0], rel=1e-6)
    assert flow.wall_shear(0, "lower") is None
    assert flow.friction_reynolds(1, "lower") == pytest.approx(math.sqrt(0.4) * 0.5 / 0.1)


def test_a_body_is_pushed_along_the_stream():
    def stream(axis, x, y):
        return (1.0, 0.0)[axis]

    flow = Flow(
        Domain.periodic([16.0, 8.0]),
        [64, 32],
        0.025,
        velocity=stream,
        drags=[
            Body(16.0, lambda x, y: math.hypot(x - 4.0, y - 4.0) - 0.5),
            Drag(Fringe(0, 13.0, 16.0, 5.0), stream),
        ],
    )
    flow.run_until(1.0, cfl=0.7)
    drag, lift = flow.drag_force(0)
    assert drag > 0.5
    assert abs(lift) < 1e-9
    assert len(flow.drag_force(1)) == 2
    with pytest.raises(IndexError, match="no drag 2: the flow has 2"):
        flow.drag_force(2)


def test_a_function_for_a_rate_does_what_a_fringe_does():
    def rate(axis, x, y):
        return 5.0 * math.sin(math.pi * (x - 1.0) / 2.0) ** 2 if 1.0 <= x < 3.0 else 0.0

    def rest(axis, x, y):
        return 0.0

    ends = []
    for strip in (rate, Fringe(0, 1.0, 3.0, 5.0)):
        flow = Flow(
            Domain.periodic([TAU, TAU]),
            [16, 16],
            0.1,
            velocity=taylor_green,
            drags=[Drag(strip, rest)],
        )
        flow.run_until(0.5, cfl=0.7)
        ends.append(flow.velocity(0).values())
    assert ends[0] == pytest.approx(ends[1], abs=1e-13)


def test_heat_measurements_keep_small_and_overflowing_plate_gaps():
    def plate(lower, upper, diffusivity, first):
        scalar = Scalar(
            diffusivity,
            lambda x, y: first if x < 0.25 and y < 0.25 else 0.0,
            held={(1, "lower"): lower, (1, "upper"): upper},
        )
        return Flow(Domain.channel([1.0, 1.0]), [4, 4], 0.0, scalar=scalar)

    tiny = math.ulp(0.0)
    weak = plate(tiny, 0.0, 1.0, tiny)
    assert weak.nusselt(1) == 3.0
    assert weak.scalar_flux(1, "lower") == 6 * tiny
    assert plate(tiny, -tiny, 1.0, tiny).nusselt(1) == 3.5
    large = sys.float_info.max
    hot = plate(-large, large, 0.125, 0.0)
    assert hot.nusselt(1) == 4.0
    assert hot.scalar_flux(1, "lower") == -large
    assert hot.scalar_flux(1, "upper") == large


def test_a_warm_floor_turns_the_layer_over():
    nu = 1.0 / math.sqrt(5000.0)
    flow = Flow(
        Domain.channel([2.0, 1.0]),
        [32, 16],
        nu,
        scalar=Scalar(
            nu,
            lambda x, y: 0.5 - y + 0.1 * math.cos(math.pi * x) * math.sin(math.pi * y),
            held={(1, "lower"): 0.5, (1, "upper"): -0.5},
            buoyancy=[0.0, 1.0],
        ),
    )
    report = flow.step(cfl=0.9)
    assert report.scalar is not None
    assert report.scalar.source == 0.0
    assert abs(report.scalar.residual) < 1e-14
    assert report.energy.buoyancy_work > 0.0
    flow.run_until(60.0, cfl=0.9)
    # Published for fine grids: 2.11.
    assert 2.0 < flow.nusselt(1) < 2.3
    assert flow.scalar_flux(1, "lower") == pytest.approx(nu * flow.nusselt(1), rel=1e-3)
    assert flow.scalar().shape == (32, 16)


def test_three_axes():
    def abc(axis, x, y, z):
        return (
            math.sin(z) + math.cos(y),
            math.sin(x) + math.cos(z),
            math.sin(y) + math.cos(x),
        )[axis]

    flow = Flow(Domain.periodic([TAU] * 3), [16] * 3, 0.1, velocity=abc)
    start = flow.kinetic_energy
    flow.run_until(0.5, cfl=0.7)
    # An eigenfunction of the curl, which convection leaves alone: it only decays.
    left = math.exp(-2.0 * 0.1 * rate(16) * 0.5)
    assert flow.kinetic_energy / start == pytest.approx(left, rel=1e-6)
    assert [field.shape for field in flow.vorticity()] == [(16, 16, 16)] * 3
    assert flow.q_criterion().shape == flow.cells == (16, 16, 16)
    with pytest.raises(ValueError, match="needs three axes"):
        swirl().q_criterion()


def test_domains():
    lid = Domain([1.0, 2.0], [((0, 0), (0, 0)), ((0, 0), (3, 0))])
    assert lid == Domain.cavity([1.0, 2.0], lid=3.0)
    assert lid != Domain.cavity([1.0, 2.0])
    assert lid.lengths == (1.0, 2.0)
    assert lid.ends == (((0.0, 0.0), (0.0, 0.0)), ((0.0, 0.0), (3.0, 0.0)))
    assert Domain.channel([1, 2, 3]).ends == ("periodic", ((0.0,) * 3,) * 2, "periodic")
    assert eval(repr(lid)) == lid
    assert swirl().domain == Domain.periodic([TAU, TAU])
    for lengths, ends, message in [
        ([1.0], ["periodic"], "two or three axes, not 1"),
        ([1.0, 1.0], ["periodic"], "1 pairs of ends for 2 axes"),
        ([1.0, 1.0], ["periodic", "open"], "either 'periodic' or two wall velocities"),
        ([1.0, 1.0], ["periodic", ((0, 0),)], "has two"),
        ([1.0, 1.0], ["periodic", ((0, 1), (0, 0))], "not finite and tangential"),
        ([1.0, -1.0], ["periodic", "periodic"], "length of axis 1"),
    ]:
        with pytest.raises(ValueError, match=message):
            Domain(lengths, ends)


@pytest.mark.parametrize(
    ("change", "error", "message"),
    [
        ({"cells": [16]}, ValueError, "1 cell counts for 2 axes"),
        ({"cells": [2, 16]}, ValueError, "at least 3"),
        ({"cells": [sys.maxsize, 3]}, ValueError, "max_cells"),
        ({"max_cells": 255}, ValueError, "max_cells cap 255"),
        ({"viscosity": -1.0}, ValueError, "viscosity"),
        ({"force": [1.0]}, ValueError, "force has 1 entries for 2 axes"),
        ({"force": [0.0, math.inf]}, ValueError, "force must be finite"),
        ({"velocity": lambda axis, x, y: math.nan}, ValueError, "initial velocity"),
        ({"velocity": lambda axis, x, y: "fast"}, TypeError, "str"),
        ({"velocity": lambda axis, x, y: True}, TypeError, "not bool"),
        ({"velocity": 1.0}, TypeError, "callable"),
        ({"drags": [1.0]}, TypeError, "a Body or a Drag"),
        ({"drags": [Body(1.0, lambda x, y: 9.0)]}, ValueError, "face"),
        ({"drags": [Body(0.0, lambda x, y: x)]}, ValueError, "rate of a body"),
        ({"scalar": Scalar(-1.0, lambda x, y: x)}, ValueError, "diffusivity"),
        (
            {"scalar": Scalar(1.0, lambda x, y: x, held={(0, "lower"): 1.0})},
            ValueError,
            "axis 0, which has none",
        ),
    ],
)
def test_refusals(change, error, message):
    setup = {"domain": Domain.periodic([TAU, TAU]), "cells": [16, 16], "viscosity": 0.1}
    with pytest.raises(error, match=message):
        Flow(**(setup | change))


def test_bad_numbers_are_refused_before_anything_is_sampled():
    def unused(*place):
        raise AssertionError("sampled")

    for bad in [math.inf, -math.inf, math.nan]:
        for refused in [
            lambda: Body(bad, unused),
            lambda: Fringe(0, bad, 1.0, 1.0),
            lambda: Fringe(0, 0.0, bad, 1.0),
            lambda: Fringe(0, 0.0, 1.0, bad),
            lambda: Scalar(bad, unused),
            lambda: Scalar(0.1, unused, held={(1, "lower"): bad}),
            lambda: Scalar(0.1, unused, buoyancy=[0.0, bad]),
            lambda: Flow(Domain.periodic([1.0, 1.0]), [4, 4], bad, velocity=unused),
            lambda: Flow(Domain.periodic([1.0, 1.0]), [4, 4], 0.1, velocity=unused, force=[0, bad]),
        ]:
            with pytest.raises(ValueError, match="finite"):
                refused()
    # So is what does not go with the domain.
    for wrong in [
        {"force": [1.0]},
        {"scalar": Scalar(0.1, unused, buoyancy=[1.0])},
        {"scalar": Scalar(0.1, unused, held={(0, "lower"): 1.0})},
    ]:
        with pytest.raises(ValueError, match="axis 0|2 axes"):
            Flow(Domain.periodic([1.0, 1.0]), [4, 4], 0.1, velocity=unused, **wrong)


def test_a_held_value_may_change_the_dictionary_it_is_in():
    class Number:
        def __float__(self):
            held.update({(axis, "lower"): 9.0 for axis in range(50)})
            return 2.0

    held = {(1, "lower"): Number(), (1, "upper"): 1.0}
    scalar = Scalar(0.1, lambda x, y: 0.0, held=held)
    flow = Flow(Domain.channel([1.0, 1.0]), [4, 4], 1.0, scalar=scalar)
    # Over the half cell between the wall and the first centre.
    assert flow.scalar_flux(1, "lower") == pytest.approx(0.1 * 2.0 * 8)
    with pytest.raises(ValueError, match="held length 51 exceeds cap 6"):
        Scalar(0.1, lambda x, y: 0.0, held=held)


def test_two_names_of_one_wall_are_refused():
    class Side(str):
        """Equal to nothing but itself."""

        __hash__ = object.__hash__

        def __eq__(self, other):
            return self is other

    held = {(1, Side("lower")): 1.0, (1, Side("lower")): math.nan}
    assert len(held) == 2
    with pytest.raises(ValueError, match="one wall of axis 1 twice"):
        Scalar(0.1, lambda x, y: 0.0, held=held)


def test_the_faces_of_all_drags_together_are_limited(tmp_path):
    everywhere = Drag(lambda axis, x, y: 1.0, lambda axis, x, y: 0.0)

    def dragged(count, **limit):
        domain = Domain.periodic([1.0, 1.0])
        return Flow(domain, [4, 4], 0.1, drags=[everywhere] * count, **limit)

    # Two components on 16 faces each.
    flow = dragged(3, max_held=96)
    for count, limit in [(1, 31), (3, 95)]:
        with pytest.raises(ValueError, match=f"more than {limit} faces"):
            dragged(count, max_held=limit)
    # The same number counts when it is loaded.
    flow.save(tmp_path / "flow")
    assert Flow.load(tmp_path / "flow", max_divergence=1.0, max_held=96).steps == 0
    with pytest.raises(ValueError, match="96 faces, more than 95"):
        Flow.load(tmp_path / "flow", max_divergence=1.0, max_held=95)


@pytest.mark.parametrize("body", [True, False])
def test_sampling_ends_at_the_first_face_too_many(body):
    calls = []

    def inside(*place):
        calls.append(place)
        return -1.0 if body else 1.0

    drag = Body(1.0, inside) if body else Drag(inside, lambda axis, x, y: 0.0)
    with pytest.raises(ValueError, match="more than 5 faces"):
        Flow(Domain.periodic([1.0, 1.0]), [64, 64], 0.1, drags=[drag], max_held=5)
    assert len(calls) == 6


def test_indices_and_limits_are_plain_integers(tmp_path):
    flow = Flow(Domain.cavity([1.0, 1.0], lid=1.0), [4, 4], 0.1)
    flow.save(tmp_path / "flow")
    for refused in [
        lambda: Flow(flow.domain, [4, 4], 0.1, max_cells=True),
        lambda: Flow(flow.domain, [4, 4], 0.1, max_held=True),
        lambda: Flow.load(tmp_path / "flow", max_divergence=1.0, max_held=True),
        lambda: Fringe(True, 0.0, 1.0, 1.0),
        lambda: flow.velocity(True),
        lambda: flow.drag_force(False),
        lambda: flow.wall_shear(True, "upper"),
        lambda: flow.friction_reynolds(True, "upper"),
        lambda: flow.scalar_flux(True, "upper"),
        lambda: flow.nusselt(True),
        lambda: flow.spectrum(max_shells=True),
    ]:
        with pytest.raises(TypeError, match="exact int"):
            refused()


@pytest.mark.parametrize(
    "hold",
    [
        lambda f: Body(1.0, f),
        lambda f: Drag(f, lambda axis, *x: 0.0),
        lambda f: Drag(lambda axis, *x: 0.0, f),
        lambda f: Drag(Fringe(0, 0.0, 1.0, 1.0), f),
        lambda f: Scalar(0.1, f),
    ],
)
def test_what_holds_a_function_can_be_collected_with_its_owner(hold):
    class Owner:
        def __init__(self):
            self.held = hold(self.function)

        def function(self, *position):
            return 0.0

    owner = weakref.ref(Owner())
    gc.collect()
    assert owner() is None


def test_a_scalar_keeps_the_buoyancy_that_it_was_given():
    push = [0.0, 3.0]
    for buoyancy in (iter(push), push):
        scalar = Scalar(0.1, lambda x, y: x, buoyancy=buoyancy)
        push[1] = 4.0
        for _ in range(2):
            flow = Flow(Domain.periodic([1.0, 1.0]), [4, 4], 1.0, scalar=scalar)
            assert flow.buoyancy == [0.0, 3.0]
        push[1] = 3.0
        with pytest.raises(ValueError, match="buoyancy has 2 entries for 3 axes"):
            Flow(Domain.periodic([1.0] * 3), [4] * 3, 1.0, scalar=scalar)


def test_a_scalar_refuses_its_function_before_it_reads_the_rest():
    read = []

    def stopped():
        read.append(True)
        raise KeyboardInterrupt
        yield

    with pytest.raises(TypeError, match="callable"):
        Scalar(0.1, 1.0, buoyancy=stopped())
    assert not read
    with pytest.raises(KeyboardInterrupt):
        Scalar(0.1, lambda x, y: 0.0, buoyancy=stopped())
    assert read


def test_an_unknown_name_is_not_repeated():
    name = "x" * 200
    flow = swirl()
    for refused in (
        lambda: Domain([1.0, 1.0], ["periodic", name]),
        lambda: Scalar(0.1, lambda x, y: 0.0, held={(0, name): 1.0}),
        lambda: flow.scalar_flux(0, name),
    ):
        with pytest.raises(ValueError, match="either") as refusal:
            refused()
        assert name not in str(refusal.value)


def test_an_exception_in_a_function_comes_out_and_ends_the_calls():
    calls = []

    def fails(axis, x, y):
        calls.append(axis)
        raise KeyError("no such place")

    for setup in (
        {"velocity": fails},
        {"drags": [Drag(fails, lambda axis, x, y: 0.0)]},
        {"drags": [Drag(lambda axis, x, y: 1.0, fails)]},
        {"drags": [Body(1.0, lambda x, y: fails(0, x, y))]},
        {"scalar": Scalar(1.0, lambda x, y: fails(0, x, y))},
    ):
        calls.clear()
        with pytest.raises(KeyError, match="no such place"):
            Flow(Domain.periodic([TAU, TAU]), [16, 16], 0.1, **setup)
        assert len(calls) == 1


def test_refused_steps_change_nothing():
    flow = swirl()
    flow.step(cfl=0.5)
    state = (flow.time, flow.steps, flow.velocity(0).tobytes())
    limit = flow.step_limit()
    for refused, error in [
        (lambda: flow.step(), TypeError),
        (lambda: flow.step(cfl=0.5, dt=0.1), TypeError),
        (lambda: flow.step(cfl=1.5), ValueError),
        (lambda: flow.step(dt=1.01 * limit), ValueError),
        (lambda: flow.step_until(0.0, cfl=0.5), ValueError),
        (lambda: flow.run_until(math.nan, cfl=0.5), ValueError),
    ]:
        with pytest.raises(error):
            refused()
        assert (flow.time, flow.steps, flow.velocity(0).tobytes()) == state


@pytest.mark.skipif(not hasattr(signal, "setitimer"), reason="needs an interval timer")
def test_an_interrupt_ends_a_long_run_between_steps():
    class Ring(Exception):
        pass

    def ring(*_):
        raise Ring

    flow = swirl(64, viscosity=1e-3)
    # Seconds of work, so that a run that no signal ends fails and does not hang.
    end = 1e3
    previous = signal.signal(signal.SIGALRM, ring)
    try:
        signal.setitimer(signal.ITIMER_REAL, 0.2)
        with pytest.raises(Ring):
            flow.run_until(end, cfl=0.5)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0.0)
        signal.signal(signal.SIGALRM, previous)
    assert flow.time < end
    # The flow is as its last step left it, and goes on.
    steps = flow.steps
    assert steps > 0
    assert flow.step(cfl=0.5).step == steps + 1


def test_other_threads_run_during_a_step_and_cannot_touch_the_flow():
    flow = swirl(128, viscosity=1e-3)
    refused = []
    done = threading.Event()

    def look():
        while not done.is_set():
            try:
                flow.time
            except RuntimeError as error:
                refused.append(str(error))
                return

    watcher = threading.Thread(target=look)
    watcher.start()
    try:
        while not refused and flow.steps < 2000:
            flow.step(cfl=0.5)
    finally:
        done.set()
        watcher.join()
    assert refused
    assert "borrowed" in refused[0]


def everything():
    """Moving walls, a drag, uniform forcing and a buoyant scalar."""
    return Flow(
        Domain.channel([2.0, 1.0], speed=0.5),
        [16, 8],
        0.01,
        velocity=lambda axis, x, y: math.sin(math.pi * x) * y * (1.0 - y),
        force=[0.1, 0.0],
        drags=[Body(5.0, lambda x, y: math.hypot(x - 0.5, y - 0.5) - 0.2)],
        scalar=Scalar(0.02, lambda x, y: y, held={(1, "upper"): 1.0}, buoyancy=[0.0, 0.5]),
    )


def test_a_checkpoint_goes_on_to_the_same_bits(tmp_path):
    flow = everything()
    flow.run_until(0.5, cfl=0.8)
    path = tmp_path / "flow.navier"
    flow.save(path)
    again = Flow.load(str(path), max_divergence=1e-9)
    for each in (flow, again):
        each.run_until(1.0, cfl=0.8)
    assert (again.time, again.steps, again.domain) == (flow.time, flow.steps, flow.domain)
    for axis in (0, 1):
        assert again.velocity(axis).tobytes() == flow.velocity(axis).tobytes()
    assert again.scalar().tobytes() == flow.scalar().tobytes()
    assert (again.diffusivity, again.buoyancy) == (0.02, [0.0, 0.5])

    small = Flow(Domain.periodic([1.0] * 3), [3, 4, 5], 0.1)
    assert (small.diffusivity, small.buoyancy) == (None, None)
    small.save(path)
    assert Flow.load(path, max_divergence=0.0).cells == (3, 4, 5)


def test_a_checkpoint_beyond_its_limits_or_damaged_is_refused(tmp_path):
    path = tmp_path / "flow.navier"
    everything().save(path)
    with pytest.raises(ValueError, match="128 cells, more than 127"):
        Flow.load(path, max_divergence=1.0, max_cells=127)
    with pytest.raises(ValueError, match="faces, more than 1"):
        Flow.load(path, max_divergence=1.0, max_held=1)
    with pytest.raises(ValueError, match="divergence"):
        Flow.load(path, max_divergence=0.0)
    with pytest.raises(TypeError):
        Flow.load(path)
    content = bytearray(path.read_bytes())
    content[-9] ^= 1
    path.write_bytes(content)
    with pytest.raises(ValueError, match="checksum"):
        Flow.load(path, max_divergence=1.0)
    path.write_bytes(b"")
    with pytest.raises(ValueError, match="too early"):
        Flow.load(path, max_divergence=1.0)
    missing = tmp_path / "missing"
    with pytest.raises(FileNotFoundError, match="missing") as refusal:
        Flow.load(missing, max_divergence=1.0)
    assert (refusal.value.errno, Path(refusal.value.filename)) == (errno.ENOENT, missing)
    assert "os error" not in str(refusal.value)
    with pytest.raises(FileNotFoundError):
        everything().save(tmp_path / "missing" / "flow")


def test_a_new_series_directory_never_reuses_an_earlier_run(tmp_path):
    directory = tmp_path / "case"
    for stem in ["../outside", "~nAv0000", ""]:
        with pytest.raises(ValueError):
            Series.in_new_directory(directory, stem)
        assert not directory.exists()
        with pytest.raises(ValueError):
            Series(tmp_path, stem)
    with pytest.raises(FileNotFoundError):
        Series.in_new_directory(directory / "nested", "run")
    series = Series.in_new_directory(directory, "run")
    series.append(everything())
    index = directory / "run.pvd"
    before = index.read_bytes()
    with pytest.raises(FileExistsError):
        Series.in_new_directory(directory, "other")
    assert index.read_bytes() == before
    assert not (directory / "other.pvd").exists()


def test_a_series_lists_its_snapshots(tmp_path):
    flow = everything()
    series = Series(tmp_path, "run")
    for end in (0.0, 0.1, 0.2):
        flow.run_until(end, cfl=0.8)
        [omega] = flow.vorticity()
        series.append(flow, {"vorticity": omega, "temperature": flow.scalar()})
    index = (tmp_path / "run.pvd").read_text("utf-8")
    names = sorted(path.name for path in tmp_path.glob("run_*.vti"))
    assert len(names) == 3
    assert all(name in index for name in names)
    first = (tmp_path / names[0]).read_bytes()
    assert b'Name="temperature"' in first and b'Name="velocity"' in first

    flow.step(cfl=0.5)
    with pytest.raises(ValueError, match="each cell"):
        series.append(flow, {"u": flow.velocity(0)})
    with pytest.raises(ValueError, match="another layout"):
        series.append(flow, {"p": swirl().pressure()})
    with pytest.raises(TypeError, match="must be a Field"):
        series.append(flow, {"p": [0.0]})
    with pytest.raises(FileExistsError, match="run.pvd"):
        Series(tmp_path, "run")
    with pytest.raises(FileNotFoundError):
        Series(tmp_path / "missing", "run")
    with pytest.raises(ValueError, match="plain file name"):
        Series(tmp_path, "../run")


def test_threads_change_no_bit():
    flows = [everything() for _ in range(3)]
    assert [flow.threads for flow in flows] == [1, 1, 1]
    flows[1].threads, flows[2].threads = 2, 1000
    # Two layers at least for each thread, of 16.
    assert [flow.threads for flow in flows] == [1, 2, 8]
    for flow in flows:
        flow.run_until(0.5, cfl=0.8)
        assert flow.velocity(0).tobytes() == flows[0].velocity(0).tobytes()
        assert flow.scalar().tobytes() == flows[0].scalar().tobytes()
    refusals = [(0, ValueError), (-1, OverflowError), (True, TypeError), (2.0, TypeError)]
    for threads, error in refusals:
        with pytest.raises(error, match="threads"):
            flows[0].threads = threads


def test_independent_flows_step_concurrently_to_identical_bits():
    reference = everything()
    reference.run_until(0.5, cfl=0.8)

    workers = [everything(), everything()]
    for flow in workers:
        flow.threads = 2
        assert flow.threads == 2

    barrier = threading.Barrier(len(workers))
    errors = []

    def run(flow):
        try:
            barrier.wait(timeout=10.0)
            flow.run_until(0.5, cfl=0.8)
        except BaseException as exc:  # pragma: no cover - surfaced below
            errors.append(exc)

    threads = [threading.Thread(target=run, args=(flow,)) for flow in workers]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join(timeout=15.0)
        assert not thread.is_alive()

    assert not errors
    for flow in workers:
        assert (flow.time, flow.steps) == (reference.time, reference.steps)
        assert flow.kinetic_energy == reference.kinetic_energy
        assert flow.drag_force(0) == reference.drag_force(0)
        flux = flow.scalar_flux(1, "upper")
        assert flux is not None and flux == reference.scalar_flux(1, "upper")
        for axis in (0, 1):
            assert flow.velocity(axis).tobytes() == reference.velocity(axis).tobytes()
        assert flow.scalar().tobytes() == reference.scalar().tobytes()
        assert flow.pressure().tobytes() == reference.pressure().tobytes()


def test_concurrent_mutation_on_one_flow_raises_without_corrupting_state():
    flow = swirl(128, viscosity=1e-3)
    refused = []
    done = threading.Event()
    lock = threading.Lock()

    def record(error):
        with lock:
            refused.append(str(error))
        done.set()

    def contend():
        toggle = False
        while not done.is_set():
            try:
                if toggle:
                    flow.threads = 2
                else:
                    flow.step(cfl=0.5)
            except RuntimeError as error:
                record(error)
                return
            toggle = not toggle

    watcher = threading.Thread(target=contend)
    watcher.start()
    try:
        for _ in range(200):
            if done.is_set():
                break
            try:
                flow.step(cfl=0.5)
            except RuntimeError as error:
                record(error)
                break
    finally:
        done.set()
        watcher.join(timeout=15.0)
    assert not watcher.is_alive()

    assert refused
    assert "borrowed" in refused[0]
    taken = flow.steps
    assert taken > 0
    twin = swirl(128, viscosity=1e-3)
    for _ in range(taken):
        twin.step(cfl=0.5)
    assert (flow.time, flow.steps) == (twin.time, twin.steps)
    for axis in (0, 1):
        assert flow.velocity(axis).tobytes() == twin.velocity(axis).tobytes()


@pytest.mark.parametrize("kind", ["velocity", "scalar"])
def test_field_snapshots_release_gil_and_block_concurrent_mutation(kind):
    flow = Flow(
        Domain.channel([1.0, 1.0]),
        [512, 256],
        0.1,
        scalar=Scalar(0.1, lambda x, y: x + y, held={(1, "lower"): 1.0}),
    )
    take = (lambda: flow.velocity(0)) if kind == "velocity" else flow.scalar
    expected = take().tobytes()
    refused = []
    done = threading.Event()
    started = threading.Event()

    def mutate():
        started.set()
        while not done.is_set():
            try:
                # Zero-arg step requires &mut Flow and raises TypeError without detaching.
                flow.step()
            except TypeError:
                pass
            except RuntimeError as error:
                refused.append(str(error))
                done.set()
                return

    watcher = threading.Thread(target=mutate)
    watcher.start()
    last = None
    try:
        assert started.wait(timeout=5.0)
        for _ in range(500):
            if done.is_set():
                break
            last = take()
    finally:
        done.set()
        watcher.join(timeout=15.0)
    assert not watcher.is_alive()

    assert refused, f"expected borrow refusal during detached {kind} snapshot"
    assert "borrowed" in refused[0]
    assert last is not None and last.tobytes() == expected
    assert take().tobytes() == expected


def test_field_snapshots_survive_flow_mutation_and_collection_with_exact_buffer_layout():
    flow = everything()
    flow.run_until(0.2, cfl=0.8)
    u0 = flow.velocity(0)
    s0 = flow.scalar()
    p0 = flow.pressure()
    before = [(f, f.tobytes(), f.values(), f.shape) for f in (u0, s0, p0)]

    flow.run_until(0.5, cfl=0.8)
    assert flow.velocity(0).tobytes() != before[0][1]
    assert flow.scalar().tobytes() != before[1][1]
    del flow
    gc.collect()

    for field, raw, values, shape in before:
        assert field.tobytes() == raw
        assert field.values() == values
        assert len(field) == math.prod(shape)
        view = memoryview(field.tobytes()).cast("d")
        assert list(view) == values
        view.release()

    # Frozen Field snapshots can be read concurrently from multiple Python threads.
    barrier = threading.Barrier(4)
    seen = []
    lock = threading.Lock()

    def reader():
        barrier.wait(timeout=10.0)
        pair = (u0.tobytes(), s0.values())
        with lock:
            seen.append(pair)

    threads = [threading.Thread(target=reader) for _ in range(4)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join(timeout=15.0)
        assert not thread.is_alive()
    assert len(seen) == 4
    assert all(raw == before[0][1] and vals == before[1][2] for raw, vals in seen)

    flow3 = Flow(
        Domain.periodic([1.0, 1.0, 1.0]),
        [4, 4, 4],
        0.1,
        velocity=lambda axis, x, y, z: math.sin(TAU * (x + y + z + axis)),
    )
    q0 = flow3.q_criterion()
    w0 = flow3.vorticity()
    q_bytes = q0.tobytes()
    del flow3
    gc.collect()
    assert q0.tobytes() == q_bytes
    assert len(w0) == 3 and all(len(field) == 64 for field in w0)


def test_checkpoint_resumed_with_different_threads_matches_single_thread_bits(tmp_path):
    cont_1 = everything()
    cont_7 = everything()
    cont_7.threads = 7
    assert cont_7.threads == 7

    split = everything()
    split.threads = 3
    assert split.threads == 3

    for flow in (cont_1, cont_7, split):
        flow.run_until(0.25, cfl=0.8)

    path = tmp_path / "threaded.navier"
    split.save(path)
    resumed = Flow.load(path, max_divergence=1e-9)
    assert resumed.threads == 1
    resumed.threads = 4
    assert resumed.threads == 4

    for flow in (cont_1, cont_7, resumed):
        flow.run_until(0.6, cfl=0.8)

    for flow in (cont_7, resumed):
        assert (flow.time, flow.steps) == (cont_1.time, cont_1.steps)
        assert flow.drag_force(0) == cont_1.drag_force(0)
        flux = flow.scalar_flux(1, "upper")
        assert flux is not None and flux == cont_1.scalar_flux(1, "upper")
        for axis in (0, 1):
            assert flow.velocity(axis).tobytes() == cont_1.velocity(axis).tobytes()
        assert flow.scalar().tobytes() == cont_1.scalar().tobytes()
        assert flow.pressure().tobytes() == cont_1.pressure().tobytes()


def test_diagnostics_and_setter_refusals_report_clear_errors():
    flow = everything()
    with pytest.raises(ValueError, match="no axis 2: the flow has 2"):
        flow.velocity(2)
    with pytest.raises(OverflowError):
        flow.velocity(-1)
    with pytest.raises(IndexError, match="no drag 1: the flow has 1"):
        flow.drag_force(1)
    with pytest.raises(ValueError, match="three axes"):
        flow.q_criterion()
    for bad_side in (
        lambda: flow.wall_shear(1, "middle"),
        lambda: flow.friction_reynolds(1, "middle"),
    ):
        with pytest.raises(ValueError, match="either"):
            bad_side()
    with pytest.raises(TypeError, match="threads"):
        flow.threads = "4"
    with pytest.raises(ValueError, match="at least 1"):
        flow.threads = 0
    with pytest.raises(ValueError):
        Flow(
            Domain.periodic([1.0, 1.0]),
            [4, 4],
            0.1,
            drags=[Drag(Fringe(5, 0.0, 1.0, 1.0), lambda a, x, y: 0.0)],
        )


def test_the_spectrum_holds_all_the_energy():
    flow = swirl(32)
    spacing, energy = flow.spectrum()
    assert spacing == pytest.approx(1.0)
    # Waves of length sqrt(2), which rounds to one.
    assert energy[1] == pytest.approx(flow.kinetic_energy, rel=1e-12)
    assert sum(energy) == pytest.approx(flow.kinetic_energy, rel=1e-12)
    with pytest.raises(ValueError, match="axis 1 has walls"):
        everything().spectrum()


def test_a_long_box_has_no_more_shells_than_asked():
    flow = Flow(Domain.periodic([6e7, 1.0]), [3, 3], 0.1)
    with pytest.raises(ValueError, match="60000001 shells, more than the max_shells cap 1048576"):
        flow.spectrum()
    # The highest wave has one period along each side, of which one is ten times as long.
    flow = Flow(Domain.periodic([10.0, 1.0]), [3, 3], 0.1)
    assert len(flow.spectrum(max_shells=11)[1]) == 11
    with pytest.raises(ValueError, match="11 shells, more than the max_shells cap 10"):
        flow.spectrum(max_shells=10)


def test_errors_about_a_series_repeat_no_long_name(tmp_path):
    flow, long = Flow(Domain.periodic([1.0, 1.0]), [4, 4], 0.1), "x" * 10_000_000
    with pytest.raises(ValueError, match="the stem takes more than 255 bytes") as raised:
        Series(tmp_path, long)
    assert len(str(raised.value)) < 100
    series = Series(tmp_path, "run")
    for value in [None, flow.pressure()]:
        with pytest.raises(ValueError, match="name of a field takes more than 255 bytes") as raised:
            series.append(flow, {long: value})
        assert len(str(raised.value)) < 100
    with pytest.raises(TypeError, match="'x' must be a Field|\"x\" must be a Field"):
        series.append(flow, {"x": None})
    # Two bytes each in a file name.
    with pytest.raises(ValueError, match="takes more than 255 bytes"):
        series.append(flow, {"\u00b2" * 128: flow.pressure()})
    series.append(flow, {"p" * 255: flow.pressure()})


def test_the_oscillation_of_a_sine():
    times = [0.01 * i for i in range(1000)]
    signal = Oscillation.of((t, 3.0 + 2.0 * math.sin(TAU * 0.7 * t)) for t in times)
    # Seven swings, of which the first starts in the middle: six rises, five periods.
    assert signal.periods == 5
    assert signal.mean == pytest.approx(3.0, abs=1e-3)
    assert signal.deviation == pytest.approx(math.sqrt(2.0), rel=1e-3)
    assert signal.frequency == pytest.approx(0.7, rel=1e-4)
    assert Oscillation.of([(t, 1.0) for t in times]) is None
    assert Oscillation.of([(t, 1e101 * (-1) ** i) for i, t in enumerate(times)]) is None

    def broken():
        yield (0.0, 1.0)
        raise RuntimeError("no more")

    with pytest.raises(RuntimeError, match="no more"):
        Oscillation.of(broken())
    with pytest.raises(TypeError):
        Oscillation.of([(0.0, "high")])


def test_a_sudden_change_cuts_the_step():
    def rate(axis, x, y):
        return 0.02 * (1.0 + math.cos(TAU * (x + y) / 512.0)) if axis == 0 else 0.0

    def stirred():
        # The drag varies along the coarse axis, and so stirs the fine one within a step.
        return Flow(
            Domain.periodic([512.0, 512.0]),
            [4, 512],
            0.0,
            velocity=lambda axis, x, y: 1.0 - axis,
            drags=[Drag(rate, lambda axis, x, y: 0.0)],
        )

    flow = stirred()
    limit = flow.step_limit()
    with pytest.raises(ValueError, match="changes too much within a step"):
        flow.step(dt=limit)
    assert flow.steps == 0
    assert flow.step(cfl=1.0).dt < limit


def test_the_readme_example_runs():
    readme = (Path(__file__).parents[1] / "README.md").read_text("utf-8")
    examples = [
        block.split("```")[0]
        for block in readme.split("```python\n")[1:]
        if "from navier.flow import" in block.split("```")[0]
    ]
    assert examples
    for example in examples:
        exec(compile(example, "README.md", "exec"), {})


def _run_guarded_python(script: str, timeout: float = 60.0) -> None:
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    proc = subprocess.run(
        [sys.executable, "-c", script],
        capture_output=True,
        text=True,
        timeout=timeout,
        env=env,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_independent_pooled_flows_step_concurrently_and_shut_down_cleanly():
    script = """
import gc
import math
import os
import subprocess
import sys
import threading
import time

from navier.flow import Body, Domain, Drag, Flow, Fringe, Scalar

TAU = 2.0 * math.pi


def native_thread_count():
    try:
        if sys.platform.startswith("linux"):
            return len(os.listdir("/proc/self/task"))
        if sys.platform == "darwin":
            out = subprocess.check_output(["ps", "-M", "-p", str(os.getpid())], text=True)
            return max(0, len(out.splitlines()) - 1)
    except (OSError, subprocess.SubprocessError):
        return None
    return None


def wait_for_thread_count(target: int, timeout: float = 5.0):
    deadline = time.monotonic() + timeout
    last = native_thread_count()
    while last is not None and last != target and time.monotonic() < deadline:
        time.sleep(0.01)
        last = native_thread_count()
    return last


def everything():
    return Flow(
        Domain.channel([4.0, 2.0]),
        [24, 12],
        0.02,
        velocity=lambda axis, x, y: (1.0 - axis) * math.sin(0.5 * math.pi * y),
        force=[0.1, 0.0],
        drags=[
            Body(20.0, lambda x, y: math.hypot(x - 1.2, y - 1.0) - 0.3),
            Drag(Fringe(0, 3.0, 4.0, 2.0), lambda axis, x, y: 1.0 - axis),
        ],
        scalar=Scalar(
            0.02,
            lambda x, y: 1.0 - 0.5 * y + 0.1 * math.sin(TAU * x / 4.0),
            held={(1, "lower"): 1.0, (1, "upper"): 0.0},
            buoyancy=[0.0, 0.2],
        ),
    )


def swirl(cells: int):
    return Flow(
        Domain.periodic([TAU, TAU]),
        [cells, cells],
        1e-3,
        velocity=lambda axis, x, y: (
            math.sin(x) * math.cos(y) if axis == 0 else -math.cos(x) * math.sin(y)
        ),
    )


def run_concurrent_and_drop(base_threads):
    configs = [True, False, True, False]
    flows = [everything() if flag else swirl(32) for flag in configs]
    for candidate in flows:
        candidate.threads = 4
        assert candidate.threads == 4

    if base_threads is not None:
        observed = native_thread_count()
        assert observed is not None and observed > base_threads, (
            f"expected live native pool workers above baseline {base_threads}, got {observed}"
        )

    barrier = threading.Barrier(len(flows))
    errors = []
    lock = threading.Lock()

    def worker(index: int):
        try:
            barrier.wait(timeout=10.0)
            candidate = flows[index]
            if configs[index]:
                candidate.run_until(0.3, cfl=0.8)
            else:
                for _ in range(12):
                    candidate.step(cfl=0.5)
        except BaseException as error:
            with lock:
                errors.append(error)

    workers = [threading.Thread(target=worker, args=(i,)) for i in range(len(flows))]
    for thread in workers:
        thread.start()
    for thread in workers:
        thread.join(timeout=30.0)
        assert not thread.is_alive()
    assert not errors, errors

    for with_scalar, candidate in zip(configs, flows):
        serial = everything() if with_scalar else swirl(32)
        if with_scalar:
            serial.run_until(0.3, cfl=0.8)
        else:
            for _ in range(12):
                serial.step(cfl=0.5)
        assert (candidate.time, candidate.steps) == (serial.time, serial.steps)
        for axis in (0, 1):
            assert candidate.velocity(axis).tobytes() == serial.velocity(axis).tobytes()
        if with_scalar:
            assert candidate.scalar().tobytes() == serial.scalar().tobytes()
            assert candidate.drag_force(0) == serial.drag_force(0)


def run_ephemeral_pools():
    for _ in range(16):
        ephemeral = everything()
        ephemeral.threads = 4
        assert ephemeral.threads == 4
        ephemeral.step(cfl=0.8)
        del ephemeral


base_threads = native_thread_count()
run_concurrent_and_drop(base_threads)
gc.collect()
if base_threads is not None:
    after_concurrent = wait_for_thread_count(base_threads)
    assert after_concurrent == base_threads, (
        f"leaked workers after concurrent pools: {after_concurrent} vs {base_threads}"
    )

run_ephemeral_pools()
gc.collect()
if base_threads is not None:
    after_ephemeral = wait_for_thread_count(base_threads)
    assert after_ephemeral == base_threads, (
        f"leaked workers after ephemeral pools: {after_ephemeral} vs {base_threads}"
    )
"""
    _run_guarded_python(script)


def test_pooled_flow_borrow_contention_and_checkpoint_reload_preserve_state(tmp_path):
    script = f"""
import gc
import math
from pathlib import Path
import threading
import time

from navier.flow import Body, Domain, Drag, Flow, Fringe, Scalar

TAU = 2.0 * math.pi


def is_borrow_error(error: RuntimeError) -> bool:
    return "borrowed" in str(error)


def swirl(cells: int):
    return Flow(
        Domain.periodic([TAU, TAU]),
        [cells, cells],
        1e-3,
        velocity=lambda axis, x, y: (
            math.sin(x) * math.cos(y) if axis == 0 else -math.cos(x) * math.sin(y)
        ),
    )


def everything():
    return Flow(
        Domain.channel([4.0, 2.0]),
        [24, 12],
        0.02,
        velocity=lambda axis, x, y: (1.0 - axis) * math.sin(0.5 * math.pi * y),
        force=[0.1, 0.0],
        drags=[
            Body(20.0, lambda x, y: math.hypot(x - 1.2, y - 1.0) - 0.3),
            Drag(Fringe(0, 3.0, 4.0, 2.0), lambda axis, x, y: 1.0 - axis),
        ],
        scalar=Scalar(
            0.02,
            lambda x, y: 1.0 - 0.5 * y + 0.1 * math.sin(TAU * x / 4.0),
            held={{(1, "lower"): 1.0, (1, "upper"): 0.0}},
            buoyancy=[0.0, 0.2],
        ),
    )


# 1. Step-versus-step mutable-borrow contention with independent step accounting.
flow_step = swirl(128)
flow_step.threads = 4
assert flow_step.threads == 4

step_refused = []
step_errors = []
step_done = threading.Event()
step_lock = threading.Lock()
completed_steps = 0


def step_contender():
    global completed_steps
    try:
        while not step_done.is_set():
            try:
                flow_step.step(cfl=0.5)
                with step_lock:
                    completed_steps += 1
            except RuntimeError as error:
                if not is_borrow_error(error):
                    raise
                with step_lock:
                    step_refused.append(str(error))
                step_done.set()
                return
    except BaseException as error:
        with step_lock:
            step_errors.append(error)
        step_done.set()


watcher = threading.Thread(target=step_contender)
watcher.start()
try:
    for _ in range(200):
        if step_done.is_set():
            break
        try:
            flow_step.step(cfl=0.5)
            with step_lock:
                completed_steps += 1
        except RuntimeError as error:
            if not is_borrow_error(error):
                raise
            with step_lock:
                step_refused.append(str(error))
            step_done.set()
            break
finally:
    step_done.set()
    watcher.join(timeout=15.0)
assert not watcher.is_alive()
assert not step_errors, step_errors
assert step_refused and is_borrow_error(RuntimeError(step_refused[0]))
assert completed_steps > 0 and flow_step.steps == completed_steps

serial = swirl(128)
for _ in range(completed_steps):
    serial.step(cfl=0.5)
assert (flow_step.time, flow_step.steps) == (serial.time, serial.steps)
for axis in (0, 1):
    assert flow_step.velocity(axis).tobytes() == serial.velocity(axis).tobytes()

# 2. Setter-versus-step contention: require borrow refusal specifically from `flow.threads = 2`
# while a pooled step holds `&mut Flow`, leaving `flow.threads == 4` and state intact.
flow_set = swirl(128)
flow_set.threads = 4
assert flow_set.threads == 4

setter_refused = []
setter_errors = []
setter_done = threading.Event()
setter_ready = threading.Event()
setter_restore = threading.Event()
setter_lock = threading.Lock()
setter_steps = 0


def setter_contender():
    try:
        if not setter_ready.wait(timeout=5.0):
            raise TimeoutError("setter_ready timed out")
        time.sleep(0.002)
        while not setter_done.is_set():
            try:
                flow_set.threads = 2
            except RuntimeError as error:
                if not is_borrow_error(error):
                    raise
                with setter_lock:
                    setter_refused.append(str(error))
                setter_done.set()
                return
            # Pause new steps while restoring 4 so main cannot starve restoration.
            setter_restore.set()
            try:
                while not setter_done.is_set():
                    try:
                        flow_set.threads = 4
                        break
                    except RuntimeError as error:
                        if not is_borrow_error(error):
                            raise
                        time.sleep(0.001)
            finally:
                setter_restore.clear()
            time.sleep(0.001)
    except BaseException as error:
        with setter_lock:
            setter_errors.append(error)
        setter_done.set()


setter_thread = threading.Thread(target=setter_contender)
setter_thread.start()
try:
    setter_ready.set()
    deadline = time.monotonic() + 20.0
    while not setter_done.is_set() and time.monotonic() < deadline:
        if setter_restore.is_set():
            time.sleep(0.001)
            continue
        try:
            flow_set.step(cfl=0.5)
            setter_steps += 1
        except RuntimeError as error:
            if not is_borrow_error(error):
                raise
            time.sleep(0.001)
finally:
    setter_done.set()
    setter_thread.join(timeout=15.0)
assert not setter_thread.is_alive()
assert not setter_errors, setter_errors
assert setter_refused and is_borrow_error(RuntimeError(setter_refused[0]))
assert flow_set.threads == 4
assert setter_steps > 0 and flow_set.steps == setter_steps

serial_set = swirl(128)
for _ in range(setter_steps):
    serial_set.step(cfl=0.5)
assert (flow_set.time, flow_set.steps) == (serial_set.time, serial_set.steps)
for axis in (0, 1):
    assert flow_set.velocity(axis).tobytes() == serial_set.velocity(axis).tobytes()

# 3. Setter-refusal during detached run_until: replay the exact sequence of completed
# intermediate endpoints on the serial reference so step cuts stay bit-identical.
flow_run = swirl(128)
flow_run.threads = 4
run_refused = []
run_errors = []
run_done = threading.Event()
run_ready = threading.Event()
run_restore = threading.Event()
run_lock = threading.Lock()


def run_setter():
    try:
        if not run_ready.wait(timeout=5.0):
            raise TimeoutError("run_ready timed out")
        time.sleep(0.005)
        while not run_done.is_set():
            try:
                flow_run.threads = 2
            except RuntimeError as error:
                if not is_borrow_error(error):
                    raise
                with run_lock:
                    run_refused.append(str(error))
                run_done.set()
                return
            run_restore.set()
            try:
                while not run_done.is_set():
                    try:
                        flow_run.threads = 4
                        break
                    except RuntimeError as error:
                        if not is_borrow_error(error):
                            raise
                        time.sleep(0.001)
            finally:
                run_restore.clear()
            time.sleep(0.002)
    except BaseException as error:
        with run_lock:
            run_errors.append(error)
        run_done.set()


run_thread = threading.Thread(target=run_setter)
run_thread.start()
completed_ends = []
next_end = 0.0
try:
    run_ready.set()
    deadline = time.monotonic() + 20.0
    while not run_done.is_set() and time.monotonic() < deadline:
        if run_restore.is_set():
            time.sleep(0.001)
            continue
        candidate_end = next_end + 0.4
        try:
            flow_run.run_until(candidate_end, cfl=0.5)
            next_end = candidate_end
            completed_ends.append(next_end)
        except RuntimeError as error:
            if not is_borrow_error(error):
                raise
            time.sleep(0.001)
finally:
    run_done.set()
    run_thread.join(timeout=15.0)
assert not run_thread.is_alive()
assert not run_errors, run_errors
assert run_refused and is_borrow_error(RuntimeError(run_refused[0]))
assert flow_run.threads == 4
assert completed_ends

serial_run = swirl(128)
for end in completed_ends:
    serial_run.run_until(end, cfl=0.5)
assert (flow_run.time, flow_run.steps) == (serial_run.time, serial_run.steps)
for axis in (0, 1):
    assert flow_run.velocity(axis).tobytes() == serial_run.velocity(axis).tobytes()

# 4. Save from an active pooled flow, reload into an independent pooled flow, and advance both.
pooled = everything()
pooled.threads = 4
pooled.run_until(0.2, cfl=0.8)
path = Path({str(tmp_path)!r}) / "active_pool.navier"
pooled.save(path)

reloaded = Flow.load(path, max_divergence=1e-9)
assert reloaded.threads == 1
reloaded.threads = 4
assert reloaded.threads == 4

for candidate in (pooled, reloaded):
    candidate.run_until(0.45, cfl=0.8)

assert (pooled.time, pooled.steps) == (reloaded.time, reloaded.steps)
for axis in (0, 1):
    assert pooled.velocity(axis).tobytes() == reloaded.velocity(axis).tobytes()
assert pooled.scalar().tobytes() == reloaded.scalar().tobytes()
assert pooled.pressure().tobytes() == reloaded.pressure().tobytes()

del candidate, flow_step, flow_set, flow_run, pooled, reloaded
gc.collect()
"""
    _run_guarded_python(script)


def test_the_documented_signature():
    shown = inspect.signature(Flow)
    assert list(shown.parameters) == [
        "domain",
        "cells",
        "viscosity",
        "velocity",
        "force",
        "body_force",
        "drags",
        "scalar",
        "max_cells",
        "max_held",
    ]


@pytest.mark.parametrize("dim", [2, 3])
def test_drag_face_inspection_matches_the_sampled_grid_and_restart(dim, tmp_path):
    cells = [4, 3, 3][:dim]
    domain = Domain.half_channel(cells)
    flow = Flow(
        domain,
        cells,
        0.1,
        drags=[
            Body(1.25, lambda *x: -1.0),
            Drag(lambda axis, *x: 2.5 if axis == 0 and x[0] == 0 else 0, lambda axis, *x: -x[1]),
        ],
    )
    assert flow.drag_count == 2
    assert flow.drag_face_count(0) == math.prod(cells) * dim - math.prod(cells) // cells[1]
    count = math.prod(cells[1:])
    assert flow.drag_face_count(1) == count
    assert flow.cell_count == math.prod(cells)
    assert flow.held_face_count == flow.drag_face_count(0) + count
    with pytest.raises(ValueError, match="max_faces"):
        flow.drag_faces(1, max_faces=count - 1)
    with pytest.raises(TypeError):
        flow.drag_faces(1, max_faces=True)
    with pytest.raises(TypeError):
        flow.drag_face_count(False)
    for read in (flow.drag_faces, flow.drag_face_count, flow.drag_force):
        with pytest.raises(IndexError):
            read(flow.drag_count)
    rows = flow.drag_faces(1, max_faces=count)
    assert rows == [
        (0, (0, j, k)[:dim], 2.5, -j - 0.5)
        for j in range(cells[1])
        for k in range(cells[2] if dim == 3 else 1)
    ]
    assert set((axis, index) for axis, index, _, _ in rows).issubset(
        (axis, index) for axis, index, _, _ in flow.drag_faces(0)
    )
    rows.clear()
    assert len(flow.drag_faces(1)) == count
    path = tmp_path / "drags"
    flow.save(path)
    loaded = Flow.load(path, max_divergence=1e-9)
    assert loaded.drag_count == flow.drag_count
    for i in range(flow.drag_count):
        assert loaded.drag_faces(i) == flow.drag_faces(i)
        assert loaded.drag_force(i) == flow.drag_force(i)


def test_drag_snapshot_requires_an_explicit_large_limit():
    flow = Flow(
        Domain.periodic([1, 1]),
        [256, 129],
        0,
        drags=[Drag(lambda *args: 1, lambda *args: 0)],
    )
    assert flow.drag_face_count(0) == 66048
    with pytest.raises(ValueError, match="max_faces"):
        flow.drag_faces(0)
    rows = flow.drag_faces(0, max_faces=66048)
    assert len(rows) == 66048
    assert rows[-1] == (1, (255, 128), 1.0, 0.0)
