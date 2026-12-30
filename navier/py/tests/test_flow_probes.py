"""Physical samples, spatial covariance and temporal fluctuations."""

import gc
import math

import pytest

from navier.flow import (
    Domain,
    FieldAverager,
    Flow,
    LineProbe,
    PlanarProfile,
    PointProbe,
    ProbeSample,
    ProfileAverager,
    Scalar,
    ScalarStatistics,
)


@pytest.mark.parametrize("dim", [2, 3])
def test_equal_shapes_do_not_mean_equal_sample_positions(dim):
    lengths = [4, 6, 5][:dim]
    cells = [8, 6, 10][:dim]
    f = Flow(
        Domain.channel(lengths), cells, 0.02,
        body_force=lambda a, *x: x[a],
        scalar=Scalar(0.01, lambda *x: sum(x)),
    )
    centred = [f.cell_velocity(a) for a in range(dim)]
    fields = [f.pressure(), f.scalar(), *centred]
    for normal in range(dim):
        u = f.velocity(normal)
        force = f.body_force(normal)
        assert u.face_axis == force.face_axis == normal
        for axis, (n, size) in enumerate(zip(cells, lengths)):
            mid = [(i + 0.5) * size / n for i in range(n)]
            faces = [i * size / n for i in range(n)] if axis == normal else mid
            assert u.positions(axis) == force.positions(axis) == faces
            for field in fields:
                assert field.shape == u.shape == force.shape == tuple(cells)
                assert field.face_axis is None
                assert field.positions(axis) == mid
    for query in (u.positions, force.positions, fields[0].positions, f.cell_velocity):
        with pytest.raises(TypeError):
            query(True)
        with pytest.raises(ValueError, match="axis"):
            query(dim)
    del f
    assert u.positions(dim - 1)[0] == 0
    assert force.face_axis == dim - 1
    assert fields[-1].positions(0)[0] == 0.25


@pytest.mark.parametrize("dim", [2, 3])
def test_volume_statistics_are_immutable_instantaneous_measurements(dim):
    assert channel(dim, 1, None).scalar_statistics() is None
    flow = channel(dim, 1, -2)
    assert flow.bulk_velocity() == [1] + [0] * (dim - 1)
    before = flow.scalar_statistics()
    assert isinstance(before, ScalarStatistics)
    assert (before.mean, before.variance, before.minimum, before.maximum) == (-2, 0, -2, -2)
    with pytest.raises(AttributeError):
        before.mean = 0
    flow.set_scalar_source(lambda *x: 1)
    flow.run_until(1.5, cfl=0.5)
    after = flow.scalar_statistics()
    assert after.mean == pytest.approx(-0.5)
    assert after.minimum == after.mean == after.maximum
    assert after.variance == 0 and before.mean == -2


def test_variance_uses_unrounded_mean_even_under_a_large_offset():
    base = 2.0**53
    flow = Flow(
        Domain.periodic([1, 1]), [4, 4], 0,
        scalar=Scalar(0, lambda x, y: base if x < 0.5 else base + 2),
    )
    stats = flow.scalar_statistics()
    assert (stats.mean, stats.variance) == (base, 1)
    assert (stats.minimum, stats.maximum) == (base, base + 2)


def test_staggered_velocity_can_vanish_in_the_cell_plot():
    def alternating(a, x, y):
        return (-1.0) ** (a + int(x) + int(y))

    f = Flow(Domain.periodic([8, 6]), [8, 6], 0, velocity=alternating)
    assert f.max_divergence() == 0
    assert f.kinetic_energy == 48
    for axis in range(2):
        assert set(f.velocity(axis).values()) == {-1, 1}
        assert set(f.cell_velocity(axis).values()) == {0}


def test_cell_velocity_is_a_snapshot_for_probes_and_field_statistics():
    flow = Flow.lid_driven_cavity([8, 16], reynolds=100)
    field = FieldAverager(flow)
    centre = PointProbe(flow, [3.5 / 8, 12.5 / 16])
    first = flow.cell_velocity(0)
    for _ in flow.sample_every(0.25, 4, cfl=0.8):
        u = flow.cell_velocity(0)
        assert centre.cells(u) == centre.sample_flow(flow).velocity[0]
        field.record(u)
    assert set(first.values()) == {0}
    assert field.samples == 4
    assert max(field.mean().values()) > 0
    with pytest.raises(ValueError, match="cell-centred"):
        field.record(flow.velocity(0))


def channel(dim, speed, temperature):
    lengths = [8, 4, 3][:dim]
    heat = None if temperature is None else Scalar(0, lambda *x: temperature)
    return Flow(
        Domain.periodic(lengths),
        lengths,
        0.0,
        scalar=heat,
        velocity=lambda a, *x: speed if a == 0 else 0.0,
    )


@pytest.mark.parametrize("dim", [2, 3])
def test_point_sample_uses_physical_coordinates_and_owns_its_values(dim):
    lengths = [8, 4, 3][:dim]
    f = Flow(
        Domain.periodic(lengths),
        lengths,
        0.02,
        velocity=lambda a, x, y, *z: (2 * y, x, -x)[a],
        scalar=Scalar(0.01, lambda *x: sum(x), source=lambda *x: 2 * sum(x)),
    )
    position = [2.25, 1.75, 1.25][:dim]
    probe = PointProbe(f, iter(position))
    assert probe.position == position
    first = probe.sample_flow(f)
    assert isinstance(first, ProbeSample)
    assert first.time == 0
    assert first.velocity == pytest.approx([3.5, 2.25, -2.25][:dim])
    assert first.scalar == sum(position)
    assert probe.cells(f.scalar_source()) == 2 * sum(position)
    with pytest.raises(ValueError, match="cell-centred"):
        probe.cells(f.velocity(0))
    second = f.step(cfl=0.25)
    assert probe.sample_flow(f).time == second.time
    del f
    gc.collect()
    assert first.time == 0 and first.scalar == sum(position)
    replacement = channel(dim, -2.0, None)
    assert probe.sample_flow(replacement).scalar is None
    assert probe.sample_flow(replacement).velocity[0] == -2


@pytest.mark.parametrize("dim", [2, 3])
def test_line_probe_returns_positioned_snapshots_in_traversal_order(dim):
    lengths = [8, 4, 3][:dim]
    flow = Flow(Domain.periodic(lengths), lengths, 0.02, scalar=Scalar(0.1, lambda *p: sum(p)))
    first = [0.0] * dim
    line = LineProbe(flow, iter(first), iter(lengths), count=14)
    reverse = LineProbe(flow, lengths, first, 14)
    assert len(line) == 14
    assert line.positions() == reverse.positions()[::-1]
    assert line.positions()[0] == tuple(first)
    assert line.positions()[-1] == tuple(lengths)
    old = line.sample_flow(flow)
    flow.run_until(0.5, cfl=0.7)
    assert all(value.time == 0 for _, value in old)
    samples = line.sample_flow(flow)
    assert [p for p, _ in samples] == line.positions()
    for p, sample in samples:
        single = PointProbe(flow, p).sample_flow(flow)
        assert sample.time == single.time == 0.5
        assert sample.velocity == single.velocity
        assert sample.scalar == single.scalar
    assert line.cells(flow.scalar()) == [(p, s.scalar) for p, s in samples]
    with pytest.raises(ValueError, match="cell-centred"):
        line.cells(flow.velocity(0))
    other = channel(5 - dim, 1, 0)
    with pytest.raises(ValueError, match="layouts"):
        line.sample_flow(other)
    with pytest.raises(ValueError, match="layouts"):
        line.cells(other.pressure())


def test_line_probe_cannot_reuse_stale_wall_stencils():
    flow = Flow.lid_driven_cavity([7, 49], reynolds=100)
    line = LineProbe(flow, [0.5, 0], [0.5, 1], 11)
    assert line.sample_flow(flow)[-1][1].velocity == [1, 0]
    flow.set_wall_velocity(1, "upper", [2, 0])
    with pytest.raises(ValueError, match="layouts"):
        line.sample_flow(flow)
    with pytest.raises(ValueError, match="layouts"):
        line.cells(flow.pressure())


def test_line_probe_establishes_count_and_distinct_finite_positions():
    flow = channel(2, 1, 0)
    for n in [0, 1, 65537]:
        with pytest.raises(ValueError, match="points"):
            LineProbe(flow, [0, 0], [0, 1], n)
    with pytest.raises(TypeError):
        LineProbe(flow, [0, 0], [0, 1], True)
    with pytest.raises(TypeError):
        LineProbe(flow, [True, 0], [0, 1], 3)
    for p in [[0], [0, 1, 2], [-1, 0], [0, math.nan], [math.inf, 0]]:
        with pytest.raises(ValueError):
            LineProbe(flow, [0, 0], p, 2)
    for x in (0, math.ulp(0.0)):
        with pytest.raises(ValueError, match="coincide"):
            LineProbe(flow, [0, 0], [x, 0], 3)
    assert LineProbe(flow, [0, 0], [3 * math.ulp(0.0), 0], 3).positions()[1] == (
        2 * math.ulp(0.0), 0
    )


def test_probe_at_exact_upper_endpoint_uses_wall_speed_and_nearest_cell():
    # 49 * (1 / 49) rounds below one. The physical endpoint is still valid.
    domain = Domain.channel([8, 1], speed=3)
    flow = Flow(domain, [8, 49], 0.1, scalar=Scalar(0.1, lambda x, y: y))
    probe = PointProbe(flow, [4, 1])
    sample = probe.sample_flow(flow)
    assert sample.velocity == [3.0, 0.0]
    assert sample.scalar == pytest.approx(48.5 / 49)
    for outside in [-1e-100, math.nextafter(1, math.inf), math.nan, math.inf]:
        with pytest.raises(ValueError, match="axis 1"):
            PointProbe(flow, [4, outside])
    with pytest.raises(TypeError):
        PointProbe(flow, [False, 0.5])
    with pytest.raises(ValueError):
        PointProbe(flow, [4])
    flow.set_wall_velocity(1, "upper", [2.0, 0.0])
    with pytest.raises(ValueError, match="layouts"):
        probe.sample_flow(flow)


@pytest.mark.parametrize("dim", [2, 3])
def test_instantaneous_profile_resolves_signed_spatial_covariances(dim):
    shape = [8, 4, 3][:dim]

    def sign(x):
        return 1.0 if x < 4 else -1.0

    flow = Flow(
        Domain.periodic(shape),
        shape,
        0,
        velocity=lambda a, x, *rest: sign(x) if a == 1 else 0.0,
        scalar=Scalar(0, lambda x, y, *rest: y - 2 * sign(x)),
    )
    p = PlanarProfile(flow, 1, max_layers=4)
    normal = (0.0, 1.0, 0.0)[:dim]
    assert p.axis == 1
    assert p.positions() == [0.5, 1.5, 2.5, 3.5]
    assert p.mean_velocity() == [(0.0,) * dim] * 4
    assert p.mean_square_velocity() == [normal] * 4
    assert p.variance_velocity() == [normal] * 4
    assert p.reynolds_stress() == [normal] * 4
    assert p.mean_scalar() == p.positions()
    assert p.variance_scalar() == [4] * 4
    assert p.scalar_flux() == [-2] * 4
    a = ProfileAverager(flow, 1)
    a.record_profile(p)
    a.record_flow(flow)
    assert a.mean_variance_velocity() == [normal] * 4
    assert a.mean_reynolds_stress() == [normal] * 4
    assert a.mean_scalar_flux() == [-2] * 4
    assert a.temporal_rms_velocity() == [(0.0,) * dim] * 4
    assert a.temporal_rms_scalar() == [0.0] * 4
    saved = p.mean_scalar()
    p.sample_into(channel(dim, 0.0, None))
    assert p.mean_scalar() is None
    assert p.variance_scalar() is None and p.scalar_flux() is None
    assert saved == p.positions()


@pytest.mark.parametrize("dim", [2, 3])
def test_profile_streams_distinguish_spatial_from_temporal_statistics(dim):
    first = channel(dim, 1, 3)
    bare = channel(dim, 3, None)
    last = channel(dim, 5, 7)
    p = PlanarProfile(first, 1)
    direct = ProfileAverager(first, 1)
    replay = ProfileAverager(first, 1)
    assert direct.samples == 0 and direct.axis == 1
    assert direct.positions() == p.positions()
    assert direct.mean_scalar() is None and direct.temporal_rms_scalar() is None
    for flow in [first, bare, last]:
        direct.record_flow(flow)
        p.sample_into(flow)
        replay.record_profile(p)
    for a in [direct, replay]:
        assert a.samples == 3
        assert a.mean_velocity() == [(3.0, 0.0, 0.0)[:dim]] * 4
        assert a.mean_variance_velocity() == [(0.0,) * dim] * 4
        assert a.mean_scalar() == [5.0] * 4
        assert a.temporal_rms_scalar() == [2.0] * 4
        for row in a.temporal_rms_velocity():
            assert row == pytest.approx((math.sqrt(8 / 3), 0.0, 0.0)[:dim])
        a.reset()
        assert a.samples == 0 and a.mean_scalar_flux() is None
        assert a.temporal_rms_velocity() == [(0.0,) * dim] * 4
        a.record_flow(first)
        assert a.mean_scalar() == [3.0] * 4


@pytest.mark.parametrize("dim", [2, 3])
def test_field_statistics_are_independent_cell_snapshots(dim):
    first = channel(dim, 1, 1)
    last = channel(dim, 1, 5)
    a = FieldAverager(first)
    zeros = [0.0] * math.prod(first.cells)
    assert a.samples == 0 and a.variance().values() == zeros
    a.record(first.scalar())
    a.record(last.scalar())
    assert a.samples == 2
    mean = a.mean()
    assert mean.shape == first.cells
    assert mean.values() == [3] * len(mean)
    assert a.variance().values() == [4] * len(mean)
    assert a.rms().values() == [2] * len(mean)
    with pytest.raises(ValueError, match="cell-centred"):
        a.record(last.velocity(0))
    assert a.samples == 2
    a.reset()
    assert a.samples == 0
    assert a.rms().values() == zeros
    assert mean.values() == [3] * len(mean)


@pytest.mark.parametrize("other", [channel(3, 1, 1), Flow(Domain.channel([8, 4]), [8, 4], 0)])
def test_incompatible_inputs_leave_statistics_unchanged(other):
    f = channel(2, 2, 1)
    a = FieldAverager(f)
    a.record(f.scalar())
    p = PlanarProfile(f, 1)
    s = ProfileAverager(f, 1)
    s.record_profile(p)
    probe = PointProbe(f, [0.0, 0.0])
    for attempt in [
        lambda: p.sample_into(other),
        lambda: s.record_flow(other),
        lambda: s.record_profile(PlanarProfile(other, 1)),
        lambda: s.record_profile(PlanarProfile(f, 0)),
        lambda: probe.sample_flow(other),
        lambda: probe.cells(other.pressure()),
        lambda: a.record(other.pressure()),
    ]:
        with pytest.raises(ValueError):
            attempt()
        assert a.samples == s.samples == 1
        assert a.mean().values() == [1.0] * 32
        assert p.mean_scalar() == s.mean_scalar() == [1] * 4


@pytest.mark.parametrize("kind", [PlanarProfile, ProfileAverager])
def test_profile_limits_apply_before_allocation(kind):
    f = channel(2, 0, None)
    with pytest.raises(ValueError, match="max_layers"):
        kind(f, 0, max_layers=7)
    assert kind(f, 0, max_layers=8).axis == 0
    with pytest.raises(TypeError):
        kind(f, False)
    with pytest.raises(TypeError):
        kind(f, 1, max_layers=True)
    with pytest.raises(ValueError, match="no axis"):
        kind(f, 2)


@pytest.mark.parametrize("value", [float.fromhex("0x1.fffffffffffffp1023"), 2.0**-700])
def test_uniform_planes_and_opposite_extremes_preserve_rms(value):
    speed = min(value, 2.0**700)

    def snapshot(sign):
        return Flow(
            Domain.periodic([8 * 2.0**-210, 4 * 2.0**-210]),
            [8, 4],
            0.0,
            scalar=Scalar(0, lambda *x: sign * value),
            velocity=lambda a, *x: sign * speed if a == 0 else 0.0,
        )

    first = snapshot(1)
    second = snapshot(-1)
    sample = PlanarProfile(first, 1)
    assert sample.mean_scalar() == [value] * 4
    assert sample.variance_scalar() == [0.0] * 4
    assert sample.variance_velocity() == [(0.0, 0.0)] * 4
    planes = ProfileAverager(first, 1)
    planes.record_profile(sample)
    planes.record_flow(second)
    assert planes.mean_scalar() == [0.0] * 4
    assert planes.temporal_rms_velocity() == [(speed, 0.0)] * 4
    assert planes.temporal_rms_scalar() == [value] * 4
    fields = FieldAverager(first)
    fields.record(first.scalar())
    fields.record(second.scalar())
    assert fields.mean().values() == [0.0] * 32
    assert fields.rms().values() == [value] * 32
