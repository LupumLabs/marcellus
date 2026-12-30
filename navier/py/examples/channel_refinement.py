"""Compare a centreline probe with a line through every channel layer.

Run with `python py/examples/channel_refinement.py` after installing Navier.
"""
from pathlib import Path
from tempfile import TemporaryDirectory

from navier.flow import Flow, LineProbe, PointProbe, SampleTimes, Trace


def measure(height):
    flow = Flow.plane_poiseuille([2 * height, height], reynolds=10, aspect=2)
    centre = PointProbe(flow, [1, 0.5])
    half = 0.5 / height
    line = LineProbe(flow, [1, half], [1, 1 - half], count=height)
    energy = Trace(36)
    times = SampleTimes(origin=0, interval=1, count=energy.capacity)
    flow.run_until(4, cfl=0.8)
    with TemporaryDirectory() as directory:
        path = Path(directory) / "channel.bin"
        flow.save(path)
        resumed = Flow.load(path, max_cells=flow.cell_count, max_held=0, max_divergence=1e-10)
        resumed.threads = 4
        for t in times.run(resumed, cfl=0.8):
            flow.run_until(t, cfl=0.8)
            energy.record(t, resumed.kinetic_energy)
            if energy.is_steady(last=4, relative=1e-9):
                break
        else:
            raise RuntimeError("The sampled energy did not settle in the measurement window")

        # The original worker and the four-worker restart hit the same times.
        flow.save(path)
        expected = path.read_bytes()
        resumed.save(path)
        if path.read_bytes() != expected:
            raise RuntimeError("Restart changed the solution")

    speed = centre.sample_flow(resumed).velocity[0]
    error = max(abs(s.velocity[0] - 4 * y * (1 - y)) for (_, y), s in line.sample_flow(resumed))
    return resumed.time, speed, error


if __name__ == "__main__":
    print("ny,stop_time,centre_speed,max_profile_error")
    for ny in (4, 8, 16):
        time, centre_speed, error = measure(ny)
        print(f"{ny},{time:.0f},{centre_speed:.12f},{error:.12f}")
