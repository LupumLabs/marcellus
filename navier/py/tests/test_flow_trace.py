"""An in-memory measurement series owns values, never solver grids."""

import math
import sys

import pytest

from navier.flow import Domain, Flow, Oscillation, Trace


def test_time_statistics_interpolate_only_inside_the_requested_window():
    signal = Trace(4)
    for query in (signal.time_mean, signal.time_integral):
        for invalid in (0, 1, 5):
            with pytest.raises(ValueError, match="window"):
                query(last=invalid)
        with pytest.raises(TypeError):
            query(True)
        assert query(2) is None
    for pair in [(-10, -100), (0, 0), (1, 2), (4, 8)]:
        signal.record(*pair)
    assert signal.time_mean(last=3) == 4
    assert signal.time_integral(last=3) == 16
    assert signal.time_mean(2) == 5
    assert signal.time_integral(2) == 15
    signal.reset()
    assert signal.time_mean(2) is None


def test_mean_uses_the_exact_integral_and_span_even_outside_float_range():
    m = sys.float_info.max
    tiny = math.ulp(0.0)
    for t, value, integral in [(m, 0.25, m / 2), (m, m, math.inf), (tiny, -tiny, -0.0)]:
        signal = Trace(2)
        signal.record(-t, value)
        signal.record(t, value)
        assert signal.time_mean(2) == value
        assert signal.time_integral(2).hex() == integral.hex()


def test_time_weighting_removes_adaptive_step_bias_for_uniform_acceleration():
    from navier.flow import PointProbe

    flow = Flow(Domain.periodic([1, 1]), [8, 8], 0, force=[1, 0])
    probe = PointProbe(flow, [0.5, 0.5])
    speed = Trace(512)
    speed.record(flow.time, probe.sample_flow(flow).velocity[0])
    while flow.step_until(2, cfl=0.6) is not None:
        speed.record(flow.time, probe.sample_flow(flow).velocity[0])
    assert speed.time_mean(len(speed)) == pytest.approx(1, abs=1e-12)
    assert speed.time_integral(len(speed)) == pytest.approx(2, abs=1e-12)
    assert sum(u for _, u in speed) / len(speed) > 1.1


def test_trace_is_a_bounded_sequence_without_silent_eviction():
    with pytest.raises(TypeError):
        Trace(True)
    for capacity in (0, 2**24 + 1):
        with pytest.raises(ValueError):
            Trace(capacity)
    signal = Trace(capacity=2)
    assert len(signal) == 0
    assert signal.is_steady(2) is None
    signal.record(-1, 1)
    for t, value in [(-2, 2), (-1, 2), (math.inf, 2), (math.nan, 3), (1, math.nan)]:
        with pytest.raises(ValueError):
            signal.record(t, value)
    assert list(signal) == [(-1, 1)]
    assert signal.is_steady(2) is None
    signal.record(0.5, -2)
    with pytest.raises(ValueError):
        signal.record(1, 3)
    assert len(signal) == signal.capacity == 2
    assert signal[0] == (-1, 1)
    assert signal[-1] == (0.5, -2)
    assert signal[-2] == signal[0]
    assert list(reversed(signal)) == [(0.5, -2), (-1, 1)]
    for i in (-sys.maxsize - 1, -3, 2, sys.maxsize):
        with pytest.raises(IndexError):
            signal[i]
    signal.reset()
    assert list(signal) == []
    signal.record(-10, 2)
    assert list(signal) == [(-10, 2)]


def test_iterators_keep_the_original_prefix_and_never_mix_runs():
    signal = Trace(4)
    signal.record(0, 0)
    signal.record(1, 1)
    forward, backward = iter(signal), reversed(signal)
    signal.record(2, 2)
    assert list(forward) == [(0, 0), (1, 1)]
    assert next(backward) == (1, 1)
    partial = iter(signal)
    assert next(partial) == (0, 0)
    signal.reset()
    signal.record(0, 100)
    signal.record(1, 200)
    assert list(forward) == []
    for iterator in (partial, backward):
        with pytest.raises(RuntimeError, match="reset"):
            next(iterator)


def test_range_test_rejects_bad_windows_before_the_first_reading():
    signal = Trace(4)
    for last in (0, 1, 5):
        with pytest.raises(ValueError):
            signal.is_steady(last)
    for invalid in (-1, math.inf, math.nan):
        with pytest.raises(ValueError):
            signal.is_steady(2, absolute=invalid)
        with pytest.raises(ValueError):
            signal.is_steady(2, relative=invalid)
    signal.record(0, 99.5)
    signal.record(1, -4)
    signal.record(2, -3)
    assert signal.is_steady(4, relative=1) is None
    assert signal.is_steady(2, absolute=0.5, relative=0.125)
    assert not signal.is_steady(3, absolute=0.5, relative=0.125)
    assert not signal.is_steady(2, absolute=0.5, relative=math.nextafter(0.125, 0))


def test_both_width_and_tolerance_can_overflow():
    signal = Trace(2)
    largest = sys.float_info.max
    signal.record(0, -largest)
    signal.record(1, largest)
    assert not signal.is_steady(2, relative=1.75)
    assert signal.is_steady(2, absolute=largest, relative=1)


def test_lift_frequency_is_the_existing_period_measurement():
    lift = Trace(500)
    assert lift.oscillation() is None
    for i in range(lift.capacity):
        t = i / 100
        lift.record(t, math.sin(math.tau * 2 * t))
    wave = lift.oscillation()
    reference = Oscillation.of(lift)
    assert wave.frequency == reference.frequency == pytest.approx(2)
    assert wave.periods == reference.periods
    assert not lift.is_steady(100, relative=0.01)


def test_channel_energy_steadies_only_after_the_transient():
    flow = Flow(Domain.channel([2, 1]), [16, 8], 0.1, force=[0.8, 0])
    energy = Trace(40)
    for t in flow.sample_every(0.5, count=energy.capacity, cfl=0.8):
        energy.record(t, flow.kinetic_energy)
        if energy.is_steady(last=6, relative=1e-5):
            break
    assert 6 < len(energy) < energy.capacity
    assert not energy.is_steady(len(energy), relative=1e-5)
    assert flow.time == energy[-1][0]
