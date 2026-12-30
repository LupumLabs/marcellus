"""Canonical experiments have the same state and controls as explicit setups."""

import math
from pathlib import Path
import runpy
import sys

import pytest

from navier.flow import Domain, Flow, Scalar


def assert_same(flow, manual, path):
    assert flow.domain.lengths == manual.domain.lengths
    assert flow.domain.ends == manual.domain.ends
    assert flow.cells == manual.cells
    assert flow.viscosity == manual.viscosity
    assert flow.force == manual.force
    assert flow.diffusivity == manual.diffusivity
    assert flow.buoyancy == manual.buoyancy
    assert flow.kinetic_energy == 0.0
    for t in (0, 0.125, 0.5):
        flow.run_until(t, cfl=0.8)
        manual.run_until(t, cfl=0.8)
        flow.save(path)
        expected = path.read_bytes()
        manual.save(path)
        assert path.read_bytes() == expected


@pytest.mark.parametrize("cells", [(8, 8), (15, 7)])
def test_named_flows_match_explicit_setups_and_restart_bytes(cells, tmp_path):
    path = tmp_path / "checkpoint"
    flow = Flow.lid_driven_cavity(cells, reynolds=100)
    manual = Flow(Domain.cavity([1, 1], lid=1), cells, 0.01)
    assert_same(flow, manual, path)

    flow = Flow.plane_poiseuille(cells, reynolds=250, aspect=3)
    manual = Flow(Domain.channel([3, 1]), cells, 0.004, force=[0.032, 0.0])
    assert_same(flow, manual, path)

    def temperature(x, y):
        return 0.5 - y + 0.01 * math.cos(math.pi * x) * math.sin(math.pi * y)

    flow = Flow.rayleigh_benard(cells, rayleigh=1e4, prandtl=0.71, aspect=2, perturbation=0.01)
    nu = math.sqrt(0.71 / 1e4)
    scalar = Scalar(nu / 0.71, temperature,
                    held={(1, "lower"): 0.5, (1, "upper"): -0.5}, buoyancy=[0, 1])
    manual = Flow(Domain.channel([2, 1]), cells, nu, scalar=scalar)
    assert_same(flow, manual, path)


@pytest.mark.parametrize("build,parameters", [
    (Flow.lid_driven_cavity, dict(reynolds=100)),
    (Flow.plane_poiseuille, dict(reynolds=250, aspect=3)),
    (Flow.rayleigh_benard, dict(rayleigh=1e4, prandtl=0.71, aspect=2, perturbation=0.01)),
])
def test_the_same_cell_budget_applies_to_each_case(build, parameters):
    with pytest.raises(TypeError):
        build([4, 4], *parameters.values())
    with pytest.raises(ValueError, match="max_cells"):
        build([4, 4], max_cells=15, **parameters)
    with pytest.raises(ValueError, match="max_cells"):
        build([sys.maxsize, 4], max_cells=sys.maxsize, **parameters)
    with pytest.raises(TypeError):
        build([True, 4], **parameters)
    with pytest.raises(TypeError):
        build([4, 4], max_cells=True, **parameters)
    for bad in ([4], [4, 4, 4], [0, 4]):
        with pytest.raises(ValueError):
            build(bad, **parameters)
    assert build(iter([4, 4]), max_cells=16, **parameters).cell_count == 16
    for name in parameters:
        for bad in ([math.inf, math.nan] if name == "perturbation" else [math.inf, math.nan, 0, -1]):
            with pytest.raises(ValueError):
                build([4, 4], **{**parameters, name: bad})


def test_thermal_coefficients_can_fit_when_their_ratio_does_not():
    big = 2.0**1000
    for nu in [big, 1 / big]:
        flow = Flow.rayleigh_benard([4, 4], rayleigh=1 / nu, prandtl=nu, aspect=1, perturbation=0)
        assert flow.viscosity == nu
        assert flow.diffusivity == 1.0
    tiny = math.ulp(0.0)
    with pytest.raises(ValueError, match="diffusivity"):
        Flow.rayleigh_benard([4, 4], rayleigh=tiny, prandtl=tiny, aspect=1, perturbation=0)


def test_refinement_example_measures_every_layer_after_restart():
    path = Path(__file__).parents[1] / "examples" / "channel_refinement.py"
    measure = runpy.run_path(str(path))["measure"]
    _, centre, coarse = measure(4)
    _, midpoint, fine = measure(8)
    assert abs(centre - 1) < 1e-9 and abs(midpoint - 1) < 1e-9
    assert abs(coarse - 1 / 16) < 1e-9
    assert abs(coarse / fine - 4) < 1e-7


def test_heat_can_look_steady_while_the_flow_accelerates():
    path = Path(__file__).parents[1] / "examples" / "convection_onset.py"
    measure = runpy.run_path(str(path))["measure"]
    control = measure(8, 2500, 0)
    assert control.settled and control.energy_gain is None
    assert abs(control.mean_nu - 1) < 1e-10
    for n in (8, 16):
        seeded = measure(n, 2500, 1e-6)
        assert seeded.heat_flat_at_50 and seeded.energy_gain > 10
        assert seeded.settled and seeded.time > 50 and seeded.mean_nu > 1.4
    transition = measure(8, 1600, 1e-6)
    assert not transition.settled and transition.time == 200


def test_translation_and_diffusion_can_give_similar_point_readings():
    path = Path(__file__).parents[1] / "examples" / "tracer_mixing.py"
    measure = runpy.run_path(str(path))["measure"]
    carried = list(measure(64, 0))
    mixed = list(measure(64, 0.01))
    for readings in (carried, mixed):
        assert abs(readings[0].probe - 0.5) < 0.002
        assert all(abs(s.mean - 0.5) < 1e-12 for s in readings)
        assert abs(readings[-1].remaining - readings[-1].continuum) < 0.001
    assert carried[-1].remaining > 0.999
    assert mixed[-1].remaining < 0.46


def test_lid_and_both_centreline_components():
    path = Path(__file__).parents[1] / "examples" / "cavity_centrelines.py"
    measure = runpy.run_path(str(path))["measure"]
    rows = list(measure(32))
    assert [row[0] for row in rows] == [i / 16 for i in range(17)]
    assert rows[0] == (0, 0, 0) and rows[-1] == (1, 1, 0)
    # Marchi, Suero and Araki, table 6. See tests/flow/cavity.rs.
    assert rows[4][1:] == pytest.approx((-0.1419301, 0.1792433), abs=0.01)
    assert rows[8][1:] == pytest.approx((-0.2091491, 0.0575366), abs=0.01)
    assert rows[12][1:] == pytest.approx((0.0278744, -0.2278273), abs=0.01)


def test_a_channel_coasts_only_when_its_drive_is_removed():
    path = Path(__file__).parents[1] / "examples" / "channel_shutdown.py"
    study = runpy.run_path(str(path))
    errors = []
    for ny in (4, 8, 16):
        rows = list(study["measure"](ny))
        assert [t for t, _, _ in rows] == [i / 2 for i in range(1, 7)]
        steady = 2 / 3 + 4 / (3 * ny**2)
        previous = steady
        for _, driven, coasting in rows:
            assert abs(driven - steady) < 1e-10
            assert 0 < coasting < previous
            previous = coasting
        errors.append(max(abs(u - study["continuum"](t)) for t, _, u in rows))
    assert errors[0] > 3 * errors[1] > 9 * errors[2]
    assert errors[2] < 0.006
