"""Time-independent inputs, resampling and rejection at the CPython boundary."""

import gc
import math
import weakref

import pytest

from navier.flow import Domain, Flow, Scalar, Series


def carried(dim=2):
    return Flow(
        Domain.periodic([8.0, 4.0, 3.0][:dim]),
        [8, 4, 3][:dim],
        0.0,
        scalar=Scalar(0.0, lambda *x: 0.0, source=lambda *x: x[0]),
        body_force=lambda axis, *x: x[axis],
    )


@pytest.mark.parametrize("dim", [2, 3])
def test_sampling_order_and_detached_snapshots(dim):
    lengths = [8.0, 4.0, 3.0][:dim]
    shape = (8, 4, 3)[:dim]
    cells = math.prod(shape)
    body_calls = []
    source_calls = []

    def force(axis, *x):
        body_calls.append((axis, *x))
        return x[axis]

    def heat(*x):
        source_calls.append(x)
        return x[0]

    f = Flow(
        Domain.periodic(lengths),
        shape,
        0.1,
        force=[0.25] * dim,
        body_force=force,
        scalar=Scalar(0.1, lambda *x: 0.0, source=heat),
    )
    assert len(body_calls) == dim * cells
    assert len(source_calls) == cells
    assert source_calls[0] == (0.5,) * dim
    assert source_calls[-1] == tuple(n - 0.5 for n in shape)
    assert f.force == [0.25] * dim
    for axis in range(dim):
        start = (0.5,) * axis + (0.0,) + (0.5,) * (dim - axis - 1)
        assert body_calls[axis * cells] == (axis, *start)
        field = f.body_force(axis)
        assert field.shape == shape
        assert field.values() == [x[axis] for a, *x in body_calls if a == axis]
    body = f.body_force(0)
    source = f.scalar_source()
    assert source.shape == shape
    assert source.values() == [x[0] for x in source_calls]
    saved = (body.tobytes(), source.tobytes())
    f.set_force(1.0 for _ in shape)
    f.set_body_force(lambda axis, *x: 2.0)
    f.set_scalar_source(lambda *x: -3.0)
    assert f.force == [1.0] * dim
    assert f.body_force(0).values() == [2.0] * cells
    assert f.scalar_source().values() == [-3.0] * cells
    f.step(cfl=0.5)
    assert (len(body_calls), len(source_calls)) == (dim * cells, cells)
    for _ in range(2):
        f.clear_scalar_source()
        f.clear_body_force()
    assert f.scalar_source() is None
    assert f.body_force(0) is None
    assert f.force == [1.0] * dim
    assert f.scalar() is not None
    assert (body.tobytes(), source.tobytes()) == saved


@pytest.mark.parametrize("threads", [1, 4])
def test_spatial_and_uniform_drives_add_in_velocity_and_work(threads):
    def shear(axis, x, y):
        if axis == 1:
            return 0.0
        return 1.0 if y < 2.0 else -1.0

    flow = Flow(
        Domain.periodic([8, 4]), [8, 4], 0.0, body_force=shear, force=[0.25, 0.0]
    )
    flow.threads = threads
    dt = 0.125
    energy = flow.step(dt=dt).energy
    assert flow.velocity(0).values() == [1.25 * dt, 1.25 * dt, -0.75 * dt, -0.75 * dt] * 8
    assert flow.velocity(1).values() == [0.0] * 32
    expected = 0.5 * 16 * (1.25**2 + 0.75**2) * dt**2
    assert energy.after == energy.force_work == energy.driven_work == expected


@pytest.mark.parametrize("threads", [1, 4])
def test_all_three_stages_see_source_and_buoyancy(threads):
    f = Flow(
        Domain.periodic([8.0, 4.0]),
        [8, 4],
        0.0,
        scalar=Scalar(0.0, lambda x, y: 0.0, buoyancy=[0, 1], source=lambda x, y: -1.0),
    )
    f.threads = threads
    assert f.step_limit() == pytest.approx(math.sqrt(3 / 20))
    r = f.step(dt=0.125)
    assert r.scalar.inflow == 0
    assert r.scalar.source == r.scalar.after == -4
    assert r.scalar.residual == 0
    assert f.velocity(1).values() == [-0.125**2 / 2] * 32
    assert r.energy.buoyancy_work != 0


def test_mixed_velocity_walls_and_inward_scalar_flux():
    domain = Domain([8, 4], ["periodic", ("free_slip", [0.25, 0.0])])
    assert domain.ends == ("periodic", ("free_slip", (0.25, 0.0)))
    assert Domain(domain.lengths, domain.ends) == domain
    assert eval(repr(domain)) == domain
    calls = []
    f = Flow(
        domain,
        [8, 4],
        0.125,
        body_force=lambda a, x, y: calls.append((a, y)) or 0.0,
        scalar=Scalar(
            0.0,
            lambda x, y: 0.0,
            flux={(1, "lower"): 1.0, (1, "upper"): -2.0},
            source=lambda x, y: 0.25,
        ),
    )
    assert len(calls) == 8 * (4 + 3)
    assert all(0 < y < 4 for a, y in calls if a == 1)
    assert f.scalar_flux(1, "lower") == 1.0
    assert f.scalar_flux(1, "upper") == -2.0
    f.threads = 4
    f.set_wall_velocity(1, "upper", [0.5, 0.0])
    assert f.domain.ends[1] == ("free_slip", (0.5, 0.0))
    before = f.domain
    for side, velocity in [("lower", [1, 0]), ("upper", [0, 1]), ("upper", [math.inf, 0])]:
        with pytest.raises(ValueError):
            f.set_wall_velocity(1, side, velocity)
        assert f.domain == before
    ledger = f.step(dt=0.125).scalar
    assert (ledger.source, ledger.inflow, ledger.after) == (1.0, -1.0, 0.0)
    assert ledger.residual == 0.0
    assert f.nusselt(1) is None


def test_free_slip_tangential_flow_has_no_wall_loss():
    grid = Domain([8, 4, 3], ["periodic", ("free_slip", "free_slip"), "periodic"])
    f = Flow(grid, [8, 4, 3], 0.25, velocity=lambda a, *_: float(a == 0))
    before = f.velocity(0).tobytes()
    assert f.step(cfl=0.5).energy.dissipated == 0.0
    assert f.velocity(0).tobytes() == before
    assert f.domain.ends == grid.ends


@pytest.mark.parametrize("which", ["body_force", "scalar_source"])
@pytest.mark.parametrize("failure", [math.nan, True, LookupError("sample")])
def test_replacement_stops_at_the_first_failure_and_is_atomic(which, failure):
    f, reference = carried(), carried()
    f.threads = 4
    calls = 0

    def interrupted(*x):
        nonlocal calls
        calls += 1
        if calls != 3:
            return 4.0
        if isinstance(failure, Exception):
            raise failure
        return failure

    expected = TypeError if failure is True else ValueError
    if isinstance(failure, Exception):
        expected = LookupError
    with pytest.raises(expected) as caught:
        getattr(f, "set_" + which)(interrupted)
    if isinstance(failure, Exception):
        assert caught.value is failure
    assert calls == 3
    assert f.step_limit() == reference.step_limit()
    assert f.scalar_source().tobytes() == reference.scalar_source().tobytes()
    for a in range(2):
        assert f.body_force(a).tobytes() == reference.body_force(a).tobytes()
    f.step(cfl=0.25)
    reference.step(cfl=0.25)
    assert f.scalar().tobytes() == reference.scalar().tobytes()
    for a in range(2):
        assert f.velocity(a).tobytes() == reference.velocity(a).tobytes()


def test_recursive_mutation_in_a_callback_is_refused():
    f = carried()
    saved = f.scalar_source().tobytes()
    with pytest.raises(RuntimeError):
        f.set_scalar_source(lambda *x: f.clear_scalar_source() or 1.0)
    assert f.scalar_source().tobytes() == saved
    f.step(cfl=0.5)


def test_invalid_parameters_are_rejected_before_user_sampling():
    def unused(*x):
        pytest.fail("unexpected user callback")

    domain = Domain.periodic([1, 1])
    with pytest.raises(TypeError, match="body_force"):
        Flow(domain, [4, 4], 0.0, velocity=unused, body_force=2)
    with pytest.raises(ValueError, match="diffusivity"):
        bad = Scalar(-0.5, unused, source=unused)
        Flow(domain, [4, 4], 0.0, velocity=unused, body_force=unused, scalar=bad)
    with pytest.raises(TypeError, match="source"):
        Scalar(0.0, unused, source=2)
    with pytest.raises(ValueError, match="which has none"):
        Flow(domain, [4, 4], 0.0, velocity=unused, scalar=Scalar(0, unused, flux={(1, "lower"): 1}))
    with pytest.raises(ValueError, match="twice"):
        Scalar(0, unused, held={(1, "lower"): 0}, flux={(1, "lower"): 1})
    with pytest.raises(ValueError, match="cap 6"):
        Scalar(0, unused, flux={(i, "lower"): 1 for i in range(7)})
    with pytest.raises(ValueError, match="finite"):
        Scalar(0, unused, flux={(1, "upper"): math.nan})
    with pytest.raises(TypeError):
        Scalar(0, unused, flux={(True, "upper"): 1.0})
    with pytest.raises(ValueError, match="free_slip"):
        Domain([1, 1], ["periodic", ("free_slip", "slip")])
    f = Flow(domain, [4, 4], 0.0)
    with pytest.raises(ValueError, match="no scalar"):
        f.set_scalar_source(unused)
    with pytest.raises(ValueError, match="no axis"):
        f.body_force(2)
    with pytest.raises(TypeError):
        f.body_force(True)
    with pytest.raises(TypeError):
        f.set_force([True, 0.0])
    with pytest.raises(ValueError):
        f.set_force([0.0, math.nan])
    assert f.force == [0.0, 0.0]


def test_wall_values_can_mutate_the_original_dictionaries():
    flux = {(1, "lower"): 3.0}

    class Held:
        def __float__(self):
            flux.clear()
            return 1.0

    scalar = Scalar(0.125, lambda *x: 0.0, held={(1, "upper"): Held()}, flux=flux)
    assert not flux
    flow = Flow(Domain.channel([1, 1]), [4, 4], 0.0, scalar=scalar)
    assert flow.scalar_flux(1, "lower") == 3.0


def test_scalar_source_cycle_can_be_collected():
    class Heat:
        def __call__(self, *position):
            return 0.5

    heat = Heat()
    heat.scalar = Scalar(0, lambda *x: 0.0, source=heat)
    observe = weakref.ref(heat)
    del heat
    gc.collect()
    assert observe() is None


@pytest.mark.parametrize("dim", [2, 3])
@pytest.mark.parametrize("zero", [False, True])
def test_v1_round_trips_sampled_fields_and_resumes_in_parallel(tmp_path, dim, zero):
    path = tmp_path / "saved"
    flow = carried(dim)
    if zero:
        flow.set_body_force(lambda *args: -0.0)
        flow.set_scalar_source(lambda *args: -0.0)
    flow.step(dt=0.01)
    flow.save(path)
    original = path.read_bytes()
    loaded = Flow.load(path, max_divergence=1e-9)
    assert loaded.scalar_source().tobytes() == flow.scalar_source().tobytes()
    for axis in range(dim):
        assert loaded.body_force(axis).tobytes() == flow.body_force(axis).tobytes()
    loaded.save(path)
    assert path.read_bytes() == original
    loaded.threads = 3
    for state in (flow, loaded):
        state.run_until(0.2, cfl=0.5)
    flow.save(path)
    expected = path.read_bytes()
    loaded.save(path)
    assert path.read_bytes() == expected
    loaded.clear_scalar_source()
    loaded.clear_body_force()
    loaded.save(path)
    cleared = Flow.load(path, max_divergence=1e-9)
    assert cleared.scalar_source() is None
    assert cleared.body_force(0) is None
    assert cleared.scalar().tobytes() == flow.scalar().tobytes()


@pytest.mark.parametrize(
    "walls",
    [
        ("free_slip", "free_slip"),
        ("free_slip", (0.125, 0.0)),
        ((0.25, 0.0), "free_slip"),
    ],
)
def test_v1_keeps_mixed_walls_and_signed_fluxes(tmp_path, walls):
    path = tmp_path / "state"
    domain = Domain([2, 1], ["periodic", walls])
    scalar = Scalar(0, lambda x, y: y, flux={(1, "lower"): -0.0, (1, "upper"): -0.25})
    flow = Flow(domain, [24, 8], 0.02, scalar=scalar)
    flow.step(dt=0.01)
    flow.save(path)
    saved = path.read_bytes()
    loaded = Flow.load(path, max_divergence=1e-9)
    assert loaded.domain.ends == flow.domain.ends
    assert math.copysign(1, loaded.scalar_flux(1, "lower")) == -1
    assert loaded.scalar_flux(1, "upper") == -0.25
    loaded.save(path)
    assert path.read_bytes() == saved
    loaded.threads = 3
    for state in (loaded, flow):
        state.run_until(0.125, cfl=0.45)
    assert loaded.scalar().tobytes() == flow.scalar().tobytes()
    for axis in (0, 1):
        assert loaded.velocity(axis).tobytes() == flow.velocity(axis).tobytes()


def test_series_accepts_cell_sources_and_refuses_face_fields(tmp_path):
    f = carried()
    series = Series(tmp_path, "case")
    with pytest.raises(ValueError, match="each cell"):
        series.append(f, {"force": f.body_force(0)})
    series.append(f, {"source": f.scalar_source()})


@pytest.mark.parametrize("dim", [2, 3])
def test_scalar_wall_and_buoyancy_edits_survive_restart(dim, tmp_path):
    lengths = [2, 1, 1][:dim]
    cells = [12, 6, 4][:dim]
    channel = Domain.half_channel(lengths)
    assert channel.ends[1] == ((0.0,) * dim, "free_slip")
    assert Domain.free_slip_channel(lengths).ends[1] == ("free_slip",) * 2
    flow = Flow(channel, cells, 0.02, scalar=Scalar(0.03, lambda *x: x[1]))
    assert flow.scalar_side(1, "lower") == "insulated"
    assert flow.scalar_side(0, "upper") is None
    assert flow.scalar_side(dim, "lower") is None
    flow.set_scalar_side(1, "lower", ("held", 2))
    flow.set_scalar_side(1, "upper", ("flux", -0.0))
    flow.set_buoyancy(i + 0.5 for i in range(dim))
    path = tmp_path / "state"
    flow.save(path)
    original = path.read_bytes()
    loaded = Flow.load(path, max_divergence=1e-9)
    assert loaded.scalar_side(1, "lower") == ("held", 2.0)
    kind, rate = loaded.scalar_side(1, "upper")
    assert kind == "flux" and math.copysign(1, rate) == -1
    assert loaded.buoyancy == [i + 0.5 for i in range(dim)]
    fresh = Flow(
        channel,
        cells,
        0.02,
        scalar=Scalar(
            0.03,
            lambda *x: x[1],
            held={(1, "lower"): 2},
            flux={(1, "upper"): -0.0},
            buoyancy=loaded.buoyancy,
        ),
    )
    fresh.save(path)
    assert path.read_bytes() == original
    for run in (flow, fresh, loaded):
        run.step(cfl=0.5)
        run.set_scalar_side(1, "lower", "insulated")
        assert run.scalar_side(1, "lower") == "insulated"
        assert run.scalar_flux(1, "lower") == 0
    flow.set_buoyancy([-0.5] * dim)
    flow.set_scalar_side(1, "upper", ("flux", 0.25))
    flow.save(path)
    resumed = Flow.load(path, max_divergence=1e-9)
    resumed.threads = 3
    for run in (flow, resumed):
        run.step(cfl=0.5)
    flow.save(path)
    after = path.read_bytes()
    resumed.save(path)
    assert path.read_bytes() == after
    for run in (fresh, loaded):
        run.set_buoyancy([-0.5] * dim)
        run.set_scalar_side(1, "upper", ("flux", 0.25))
        run.step(cfl=0.5)
        assert flow.scalar().tobytes() == run.scalar().tobytes()
        for axis in range(dim):
            assert flow.velocity(axis).tobytes() == run.velocity(axis).tobytes()


def test_refused_scalar_edits_preserve_the_checkpoint(tmp_path):
    channel = Domain.channel([2, 1])
    bare = Flow(channel, [12, 6], 0.02)
    assert bare.scalar_side(1, "upper") is None
    with pytest.raises(ValueError):
        bare.set_scalar_side(1, "upper", "insulated")
    with pytest.raises(ValueError):
        bare.set_buoyancy([0, 0])
    flow = Flow(channel, [12, 6], 0.02, scalar=Scalar(0.03, lambda x, y: y))
    path = tmp_path / "state"
    flow.save(path)
    initial = path.read_bytes()
    for condition in [
        ("held", math.inf), ("flux", math.nan), ("held", True), ("flux",),
        "held", "other", ("insulated", 0), ["flux", 1], ("flux", 1, 2), None,
    ]:
        with pytest.raises((ValueError, TypeError)):
            flow.set_scalar_side(1, "upper", condition)
    for axis, side in [(0, "lower"), (2, "upper"), (1, "right"), (True, "upper")]:
        with pytest.raises((ValueError, TypeError)):
            flow.set_scalar_side(axis, side, ("flux", 1))
    for per_unit in [[0], [1, 2, 3], [1, False], [math.nan, 1]]:
        with pytest.raises((ValueError, TypeError)):
            flow.set_buoyancy(per_unit)
    flow.save(path)
    assert path.read_bytes() == initial
