"""Did the dye mix or just pass the probe?

Run with `python py/examples/tracer_mixing.py` after installing Navier.
"""
from math import cos, exp, tau
from typing import NamedTuple

from navier.flow import Domain, Flow, PointProbe, Scalar


class Reading(NamedTuple):
    time: float
    probe: float
    mean: float
    remaining: float
    continuum: float


def measure(nx, kappa):
    flow = Flow(
        Domain.periodic([1, 0.25]), [nx, 4], 0,
        velocity=lambda axis, x, y: (1, 0)[axis],
        scalar=Scalar(kappa, lambda x, y: 0.5 + 0.5 * cos(tau * x)),
    )
    probe = PointProbe(flow, [0, 0.125])
    initial = flow.scalar_statistics().variance
    for time in flow.sample_every(0.25, 4, cfl=0.5):
        dye = flow.scalar_statistics()
        yield Reading(
            time, probe.sample_flow(flow).scalar, dye.mean, dye.variance / initial,
            exp(-2 * kappa * tau * tau * time),
        )


if __name__ == "__main__":
    print("nx,kappa,time,probe,mean,variance_ratio,continuum_ratio")
    for nx in (16, 32, 64):
        for kappa in (0, 0.01):
            for s in measure(nx, kappa):
                print(
                    f"{nx},{kappa:.2f},{s.time:.2f},{s.probe:.8f},{s.mean:.8f},"
                    f"{s.remaining:.8f},{s.continuum:.8f}"
                )
