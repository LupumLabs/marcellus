"""Keep a driven control as the other branch coasts between fixed walls.

Run with `python py/examples/channel_shutdown.py` after installing Navier.
"""
from math import exp, pi

from navier.flow import Flow, SampleTimes

RE = 10.0


def continuum(elapsed):
    """Mean of the diffusing parabola 4y(1-y) for elapsed times >= 0.5."""
    waves = (k * pi for k in (1, 3, 5, 7, 9))
    return sum(64 / w**4 * exp(-w * w * elapsed / RE) for w in waves)


def measure(ny):
    control = Flow.plane_poiseuille([2 * ny, ny], reynolds=RE, aspect=2)
    control.run_until(32, cfl=0.8)
    trial = control.fork()
    trial.set_force([0, 0])

    switch = control.time
    for time in SampleTimes(switch, 0.5, 6):
        control.run_until(time, cfl=0.8)
        trial.run_until(time, cfl=0.8)
        yield time - switch, control.bulk_velocity()[0], trial.bulk_velocity()[0]


if __name__ == "__main__":
    print("ny,elapsed,driven,coasting,continuum_coasting")
    for ny in (4, 8, 16):
        for elapsed, driven, coasting in measure(ny):
            print(
                f"{ny},{elapsed:.1f},{driven:.8f},{coasting:.8f},"
                f"{continuum(elapsed):.8f}"
            )
