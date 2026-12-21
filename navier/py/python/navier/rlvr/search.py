"""Tree-search / Best-of-N rollout helper built on Navier environments' exact `fork()`."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
import threading
from typing import Any, Generic, Protocol, TypeVar


class ForkableEnv(Protocol):
    """Minimal protocol satisfied by all 5 Navier RLVR environments."""

    @property
    def status(self) -> str: ...
    def fork(self) -> Any: ...
    def grade(self, grader: Any = None) -> dict[str, Any]: ...


EnvT = TypeVar("EnvT", bound=ForkableEnv)


@dataclass(frozen=True)
class RolloutNode(Generic[EnvT]):
    """One verified state snapshot inside a [`ForkingRolloutTree`].

    The `env` field is an independent forked snapshot of the node's committed
    state; mutating it never affects the tree's canonical stored environments
    or subsequent expansions.
    """

    node_id: int
    parent_id: int | None
    depth: int
    env: EnvT
    last_step: dict[str, Any] | None
    reward: float
    status: str


class ForkingRolloutTree(Generic[EnvT]):
    """Thread-safe, reentrancy-safe tree-search container built on exact `env.fork()`.

    Every expansion reserves capacity under an internal lock before invoking
    `step_fn(child_env)` on a fresh fork (releasing the lock during detached
    native verification) and publishes the resulting node atomically so neither
    reentrant callbacks nor concurrent threads can exceed `max_nodes` or assign
    duplicate node IDs.
    """

    def __init__(self, root_env: EnvT, *, grader: Any = None, max_nodes: int = 4096) -> None:
        if type(max_nodes) is not int or max_nodes < 1:
            raise ValueError("max_nodes must be a positive exact int")
        self._grader = grader
        self._max_nodes = max_nodes
        self._lock = threading.Lock()
        self._reserved = 0
        canonical_root: EnvT = root_env.fork()
        root_grade = canonical_root.grade(grader)
        self._canonical_envs: list[EnvT] = [canonical_root]
        self._nodes: list[RolloutNode[EnvT]] = [
            RolloutNode(
                node_id=0,
                parent_id=None,
                depth=0,
                env=canonical_root.fork(),
                last_step=None,
                reward=float(root_grade["reward"]),
                status=canonical_root.status,
            )
        ]

    @property
    def nodes(self) -> tuple[RolloutNode[EnvT], ...]:
        """All explored nodes in insertion order."""
        with self._lock:
            return tuple(self._nodes)

    def node(self, node_id: int) -> RolloutNode[EnvT]:
        """Retrieve a node snapshot by its integer ID."""
        with self._lock:
            if type(node_id) is not int or not (0 <= node_id < len(self._nodes)):
                raise IndexError(f"invalid node_id {node_id!r}")
            return self._nodes[node_id]

    def fork_env(self, node_id: int) -> EnvT:
        """Return a fresh independent `fork()` of `node_id`'s canonical environment."""
        with self._lock:
            if type(node_id) is not int or not (0 <= node_id < len(self._canonical_envs)):
                raise IndexError(f"invalid node_id {node_id!r}")
            canonical = self._canonical_envs[node_id]
        return canonical.fork()

    def expand(
        self,
        parent_id: int,
        step_fn: Callable[[EnvT], dict[str, Any]],
    ) -> RolloutNode[EnvT]:
        """Fork `parent_id`, apply `step_fn(child_env)`, grade, and record the child node."""
        with self._lock:
            if type(parent_id) is not int or not (0 <= parent_id < len(self._canonical_envs)):
                raise IndexError(f"invalid node_id {parent_id!r}")
            if len(self._nodes) + self._reserved >= self._max_nodes:
                raise ValueError(f"tree node limit ({self._max_nodes}) reached")
            self._reserved += 1
            parent_depth = self._nodes[parent_id].depth
            parent_canonical = self._canonical_envs[parent_id]

        try:
            child_env: EnvT = parent_canonical.fork()
            step_outcome = step_fn(child_env)
            # Fork into a private canonical copy so mutating any reference retained
            # by `step_fn` cannot corrupt stored node state or future expansions.
            private_canonical: EnvT = child_env.fork()
            grade_out = private_canonical.grade(self._grader)
            snapshot_env: EnvT = private_canonical.fork()
            reward = float(grade_out["reward"])
            status = private_canonical.status
        except BaseException:
            with self._lock:
                self._reserved -= 1
            raise

        with self._lock:
            node_id = len(self._nodes)
            child = RolloutNode(
                node_id=node_id,
                parent_id=parent_id,
                depth=parent_depth + 1,
                env=snapshot_env,
                last_step=step_outcome,
                reward=reward,
                status=status,
            )
            self._canonical_envs.append(private_canonical)
            self._nodes.append(child)
            self._reserved -= 1
            return child

    def best_node(self) -> RolloutNode[EnvT]:
        """Return the highest-reward node (breaking ties by earliest insertion)."""
        with self._lock:
            return max(self._nodes, key=lambda n: n.reward)

    def lineage(self, node_id: int) -> list[RolloutNode[EnvT]]:
        """Return the path from root (`0`) down to `node_id`."""
        with self._lock:
            if type(node_id) is not int or not (0 <= node_id < len(self._nodes)):
                raise IndexError(f"invalid node_id {node_id!r}")
            path: list[RolloutNode[EnvT]] = []
            cur: int | None = node_id
            while cur is not None:
                node = self._nodes[cur]
                path.append(node)
                cur = node.parent_id
            path.reverse()
            return path
