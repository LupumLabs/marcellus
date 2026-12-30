"""Can nearly conductive heat transfer hide growing rolls?

Run with `python py/examples/convection_onset.py` after installing Navier.
"""
from math import isfinite
from typing import NamedTuple

from navier.flow import Flow, Trace


class Reading(NamedTuple):
    nu_at_50: float
    heat_flat_at_50: bool
    energy_gain: float | None
    time: float
    mean_nu: float
    settled: bool


def measure(height, rayleigh, ripple):
    flow = Flow.rayleigh_benard(
        [2 * height, height], rayleigh=rayleigh, prandtl=1, aspect=2, perturbation=ripple
    )
    flow.run_until(40, cfl=0.9)
    baseline = flow.kinetic_energy
    heat = Trace(80)
    energy = Trace(80)
    early = None
    for time in flow.sample_every(2, heat.capacity, cfl=0.9):
        nu = flow.nusselt(1)
        if nu is None:
            raise RuntimeError("Expected two distinct held plates")
        heat.record(time, nu)
        energy.record(time, flow.kinetic_energy)
        heat_flat = heat.is_steady(last=5, relative=1e-6)
        if heat_flat is None:
            continue
        if time == 50:
            # The control can have only roundoff in its energy.
            gain = None
            if ripple != 0:
                if baseline == 0 or not isfinite(flow.kinetic_energy / baseline):
                    raise RuntimeError("Cannot resolve the initial roll energy")
                gain = flow.kinetic_energy / baseline
            early = (nu, heat_flat, gain)
        settled = heat_flat and energy.is_steady(last=5, absolute=1e-24, relative=1e-4)
        if settled or time == 200:
            mean_nu = heat.time_mean(last=5)
            if early is None or mean_nu is None:
                raise RuntimeError("Missing heat observations")
            return Reading(*early, time, mean_nu, settled)
    raise RuntimeError("Missing final observation")


if __name__ == "__main__":
    print("ny,rayleigh,ripple,nu_50,heat_flat_50,energy_50_over_40,stop_time,mean_nu,settled")
    for ny in (8, 16):
        for ra, ripple in [(2500, 0), (1200, 1e-6), (1600, 1e-6), (1750, 1e-6), (2500, 1e-6)]:
            r = measure(ny, ra, ripple)
            gain = "" if r.energy_gain is None else f"{r.energy_gain:.6f}"
            print(
                f"{ny},{ra},{ripple:.6f},{r.nu_at_50:.9f},{str(r.heat_flat_at_50).lower()},"
                f"{gain},{r.time:.0f},{r.mean_nu:.7f},{str(r.settled).lower()}"
            )
