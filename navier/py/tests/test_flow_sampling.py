"""Indexed physical times lend the live flow. A checkpoint keeps the clock."""

from fractions import Fraction
import math
import signal
import sys

import pytest

from navier.flow import Domain, Flow, SampleTimes


def channel():
    return Flow(Domain.channel([1, 1], speed=1), [8, 6], 0.05)


def state(flow):
    return flow.time, flow.steps, *(flow.velocity(a).tobytes() for a in (0, 1))


def test_times_are_reusable_and_round_only_once():
    times = SampleTimes(0.17, 0.1, 125)
    expected = [float(Fraction(0.17) + k * Fraction(0.1)) for k in range(1, 126)]
    assert list(times) == list(times) == expected
    assert next(iter(SampleTimes(0.0, 1.0, 2**32 - 1))) == 1.0


@pytest.mark.parametrize("step", [{"cfl": 0.6}, {"dt": 0.03125}])
def test_live_samples_match_manual_steps_and_do_no_extra_work(step):
    flow, manual = channel(), channel()
    for run in (flow, manual):
        run.run_until(0.17, **step)
    samples = flow.sample_every(0.1, count=30, **step)
    assert state(flow) == state(manual)
    assert iter(samples) is samples
    for target in SampleTimes(0.17, 0.1, 30):
        manual.run_until(target, **step)
        assert next(samples) == target == flow.time
        assert state(flow) == state(manual)
    assert list(samples) == list(samples) == []


@pytest.mark.parametrize("between", [False, True])
def test_resumed_run_keeps_future_targets(tmp_path, between):
    times = SampleTimes(0.17, 0.1, 15)
    flow = channel()
    samples = times.run(flow, dt=0.03125)
    for _ in range(5):
        next(samples)
    if between:
        flow.step_until(list(times)[5], dt=0.03125)
    del samples
    path = tmp_path / "channel.bin"
    flow.save(path)
    resumed = Flow.load(path, max_divergence=1e-9)
    remaining = times.run(resumed, dt=0.03125)
    for t in list(times)[5:]:
        flow.run_until(t, dt=0.03125)
        assert next(remaining) == t
        assert state(resumed) == state(flow)
    assert list(remaining) == list(times.run(resumed, dt=0.03125)) == []


@pytest.mark.parametrize("step", [{"cfl": 0.2}, {"dt": 0.03125}])
def test_repeated_step_boundary_restarts_match_continuous_checkpoints(tmp_path, step):
    grid = SampleTimes(0.17, 0.23, 9)
    whole, part = channel(), channel()
    continuous = grid.run(whole, **step)
    cut, reference = tmp_path / "cut.bin", tmp_path / "reference.bin"
    for i, t in enumerate(grid):
        if i % 2 == 0:
            assert part.step_until(t, **step) is not None
            assert part.time < t
        part.save(cut)
        part = Flow.load(cut, max_divergence=1e-9)
        part.threads = 3
        assert next(grid.run(part, **step)) == next(continuous) == t
        whole.save(reference)
        part.save(cut)
        assert cut.read_bytes() == reference.read_bytes()
    assert list(continuous) == list(grid.run(part, **step)) == []


def test_external_advancement_cannot_silently_skip_an_observation():
    flow = channel()
    samples = flow.sample_every(0.1, 3, cfl=0.7)
    assert next(samples) == 0.1
    flow.run_until(0.25, cfl=0.7)
    with pytest.raises(RuntimeError, match="outside"):
        next(samples)
    assert flow.time == 0.25


def test_invalid_requests_and_refused_steps_do_not_advance():
    flow = channel()
    before = state(flow)
    for bad in (-1.0, math.nan, math.inf):
        with pytest.raises(ValueError):
            SampleTimes(bad, 1, 1)
        with pytest.raises(ValueError):
            flow.sample_every(bad, 2, cfl=0.5)
    for interval, count in [(1, 0), (0, 1), (sys.float_info.max, 2)]:
        with pytest.raises(ValueError):
            flow.sample_every(interval, count, dt=0.1)
    for count in (2**32, 2**64):
        with pytest.raises(OverflowError):
            SampleTimes(0, 1, count)
        with pytest.raises(OverflowError):
            flow.sample_every(1, count, dt=0.1)
    with pytest.raises(TypeError):
        SampleTimes(0, 1, True)
    with pytest.raises(ValueError):
        SampleTimes(2**53, 1, 2)
    with pytest.raises(TypeError):
        flow.sample_every(0.1, 2)
    with pytest.raises(ValueError):
        SampleTimes(0, 1, 1).run(flow, dt=0.0)
    samples = flow.sample_every(1.0, 1, dt=100)
    for _ in range(2):
        with pytest.raises(ValueError):
            next(samples)
    assert state(flow) == before


@pytest.mark.skipif(not hasattr(signal, "setitimer"), reason="needs an interval timer")
def test_an_interrupted_target_can_be_retried():
    class Ring(Exception):
        pass

    def ring(*_):
        raise Ring

    flow = Flow(Domain.channel([1, 1], speed=1), [32, 32], 1e-3)
    samples = flow.sample_every(1, 1, dt=1 / 2048)
    previous = signal.signal(signal.SIGALRM, ring)
    try:
        for _ in range(2):
            start = flow.time
            signal.setitimer(signal.ITIMER_REAL, 0.03)
            with pytest.raises(Ring):
                next(samples)
            assert start < flow.time < 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0.0)
        signal.signal(signal.SIGALRM, previous)
    assert next(samples) == flow.time == 1
    assert flow.steps == 2048
    assert list(samples) == []
