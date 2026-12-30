"""Branch from one completed step without replaying initial conditions."""

import pytest

from navier.flow import Domain, Drag, Flow, SampleTimes, Scalar


@pytest.mark.parametrize("dim", [2, 3])
@pytest.mark.parametrize("step", [{"dt": 0.005}, {"cfl": 0.55}])
def test_fork_preserves_state_and_clock_without_replaying_callbacks(tmp_path, dim, step):
    path = tmp_path / "run.bin"

    def checkpoint(flow):
        flow.save(path)
        return path.read_bytes()

    setup = True

    def load(axis, *x):
        assert setup
        return x[axis] - 0.5

    def source(*x):
        assert setup
        return x[0] - x[1]

    domain = Domain.half_channel([1.0] * dim)
    parent = Flow(
        domain,
        [11, 6, 5][:dim],
        0.01,
        body_force=load,
        scalar=Scalar(0.02, source, source=source),
        drags=[Drag(lambda *args: 0.125, load), Drag(lambda *args: 0.25, load)],
    )
    setup = False
    parent.threads = 3
    parent.set_scalar_side(1, "lower", ("held", 1.0))
    parent.set_scalar_side(1, "upper", ("flux", -0.0))
    parent.set_buoyancy([0, 0.25, 0][:dim])
    parent.run_until(0.075, **step)
    parent.set_wall_velocity(1, "lower", [0.125, 0, 0][:dim])
    initial = checkpoint(parent)

    branch = parent.fork()
    assert branch is not parent
    assert parent.threads == 3 and branch.threads == 1
    assert checkpoint(branch) == initial == checkpoint(parent)
    grid = SampleTimes(0, 0.05, 6)
    times = []
    for a, b in zip(grid.run(parent, **step), grid.run(branch, **step), strict=True):
        assert a == b
        times.append(a)
        assert checkpoint(parent) == checkpoint(branch)
    assert times == list(grid)[1:]

    before = checkpoint(parent)
    branch.clear_body_force()
    branch.clear_scalar_source()
    branch.set_wall_velocity(1, "lower", [-0.5, 0, 0][:dim])
    branch.set_scalar_side(1, "upper", ("held", 2.0))
    branch.step(**step)
    assert checkpoint(parent) == before != checkpoint(branch)


def test_a_branch_can_outlive_the_parent_and_change_its_force():
    def coast():
        flow = Flow.plane_poiseuille([16, 8], reynolds=10, aspect=2)
        flow.run_until(10.0, cfl=0.8)
        return flow.fork()

    branch = coast()
    velocity = branch.bulk_velocity()[0]
    branch.set_force([0.0, 0.0])
    branch.run_until(11.0, cfl=0.8)
    assert 0.0 < branch.bulk_velocity()[0] < velocity
