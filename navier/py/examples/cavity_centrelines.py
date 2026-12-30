"""Velocity along both centrelines at Re = 100.

Run with `python py/examples/cavity_centrelines.py` after installing Navier.
"""
from navier.flow import Flow, LineProbe


def measure(n):
    flow = Flow.lid_driven_cavity([n, n], reynolds=100)
    flow.run_until(15, cfl=0.9)
    up = LineProbe(flow, [0.5, 0], [0.5, 1], 17).sample_flow(flow)
    across = LineProbe(flow, [0, 0.5], [1, 0.5], 17).sample_flow(flow)
    for ((_, s), u), (_, v) in zip(up, across, strict=True):
        yield s, u.velocity[0], v.velocity[1]


if __name__ == "__main__":
    print("n,s,u_vertical,v_horizontal")
    for n in (16, 32):
        for s, u, v in measure(n):
            print(f"{n},{s:.4f},{u:.8f},{v:.8f}")
