"""Speed-independent cost checks: compare two workloads instead of timing one."""

from collections.abc import Callable
import time


def assert_cost_ratio_below(limit: float, small: Callable[[], None], large: Callable[[], None]) -> None:
    """Require `large` to cost less than `limit` times the CPU time of `small`."""

    def cost(work: Callable[[], None], repeats: int) -> float:
        begin = time.process_time()
        for _ in range(repeats):
            work()
        return time.process_time() - begin

    # Repeat until the smaller batch spans several ticks of a coarse CPU clock.
    repeats = 1
    while (base := cost(small, repeats)) < 0.1:
        repeats *= 2
    grown = cost(large, repeats)
    assert grown < limit * base, f"{base:.3f}s grew to {grown:.3f}s over {repeats} repeats"
