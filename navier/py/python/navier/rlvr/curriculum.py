"""Deterministic, disjoint train/validation/test curriculum sampler across all 6 Navier RLVR domains."""

from __future__ import annotations

from collections.abc import Collection, Sequence
from dataclasses import dataclass
from typing import Any, Literal

from navier import (
    ActionTask,
    BarrierTask,
    FilmTask,
    ObservationTask,
    ResidueSignTask,
    UnitSignTask,
    generate_action_task,
    generate_barrier_task,
    generate_film_task,
    generate_observation_task,
    generate_residue_sign_task,
    generate_unit_sign_task,
    split_seed,
)
from navier.rlvr.codec import EnvironmentDomain

DatasetSplit = Literal["train", "validation", "test"]
Difficulty = Literal["easy", "medium", "hard"]

ALL_DOMAINS: tuple[EnvironmentDomain, ...] = (
    "unit_sign",
    "action",
    "film",
    "residue_sign",
    "observation",
    "barrier",
)
ALL_DIFFICULTIES: tuple[Difficulty, ...] = ("easy", "medium", "hard")

# Maximum index preserving strict injective seed separation in `navier.split_seed`.
# Legacy 5 domains span `[0, 2^60 - 1]`; `barrier` spans `[0, 2^58 - 1]`.
MAX_INJECTIVE_SPLIT_INDEX: int = (1 << 60) - 1
MAX_BARRIER_INJECTIVE_SPLIT_INDEX: int = (1 << 58) - 1

_VALID_SPLITS: frozenset[str] = frozenset(("train", "validation", "test"))
_VALID_DOMAINS: frozenset[str] = frozenset(ALL_DOMAINS)
_VALID_DIFFICULTIES: frozenset[str] = frozenset(ALL_DIFFICULTIES)

AnyTask = UnitSignTask | ActionTask | FilmTask | ResidueSignTask | ObservationTask | BarrierTask


def _max_index_for_domain(domain: EnvironmentDomain) -> int:
    return MAX_BARRIER_INJECTIVE_SPLIT_INDEX if domain == "barrier" else MAX_INJECTIVE_SPLIT_INDEX


@dataclass(frozen=True)
class TaskSpec:
    """One deterministically sampled, canonically identified RLVR task."""

    domain: EnvironmentDomain
    split: DatasetSplit
    difficulty: Difficulty
    index: int
    seed: int
    task_id_hex: str
    task: AnyTask
    metadata: dict[str, Any]


def generate_task_spec(
    domain: EnvironmentDomain,
    split: DatasetSplit,
    difficulty: Difficulty,
    index: int,
) -> TaskSpec:
    """Generate a single [`TaskSpec`] from `(domain, split, difficulty, index)`."""
    if split not in _VALID_SPLITS:
        raise ValueError(f"invalid split {split!r}")
    if domain not in _VALID_DOMAINS:
        raise ValueError(f"invalid domain {domain!r}")
    if difficulty not in _VALID_DIFFICULTIES:
        raise ValueError(f"invalid difficulty {difficulty!r}")
    max_idx = _max_index_for_domain(domain)
    if type(index) is not int or not (0 <= index <= max_idx):
        raise ValueError(f"index must be an exact int in [0, {max_idx}]")

    seed = split_seed(split, domain, index)
    if domain == "unit_sign":
        raw = generate_unit_sign_task(seed, difficulty)
    elif domain == "action":
        raw = generate_action_task(seed, difficulty)
    elif domain == "film":
        raw = generate_film_task(seed, difficulty)
    elif domain == "residue_sign":
        raw = generate_residue_sign_task(seed, difficulty)
    elif domain == "observation":
        raw = generate_observation_task(seed, difficulty)
    else:
        raw = generate_barrier_task(seed, difficulty)

    task: AnyTask = raw["task"]
    metadata = {k: v for k, v in raw.items() if k != "task"}
    return TaskSpec(
        domain=domain,
        split=split,
        difficulty=difficulty,
        index=index,
        seed=seed,
        task_id_hex=task.task_id_hex,
        task=task,
        metadata=metadata,
    )


class CurriculumSampler:
    """Deterministic round-robin sampler across Navier RLVR domains and difficulties.

    Uses [`navier.split_seed`] strictly within each domain's injective range
    (`[0, 2^60 - 1]` for the five legacy domains and `[0, 2^58 - 1]` for `barrier`)
    for disjoint seed streams, always enforces `exclude_task_ids` (regardless of
    `deduplicate`), and optionally deduplicates within-split tasks by canonical
    `task_id_hex`. If a finite-parameter `(domain, difficulty)` slot does not
    find an eligible task within `max_skip_per_sample` attempts, it is skipped
    for the current `next_task()` call and sampling deterministically advances
    to the next eligible slot; permanent exhaustion is reserved for reaching
    the domain's injective index ceiling.
    """

    def __init__(
        self,
        split: DatasetSplit = "train",
        *,
        domains: Sequence[EnvironmentDomain] = ALL_DOMAINS,
        difficulties: Sequence[Difficulty] = ("easy", "medium", "hard"),
        start_index: int = 0,
        deduplicate: bool = True,
        exclude_task_ids: Collection[str] = (),
        max_skip_per_sample: int = 256,
    ) -> None:
        if split not in _VALID_SPLITS:
            raise ValueError(f"invalid split {split!r}")
        if not domains:
            raise ValueError("domains must be non-empty")
        if not difficulties:
            raise ValueError("difficulties must be non-empty")
        for d in domains:
            if d not in _VALID_DOMAINS:
                raise ValueError(f"invalid domain {d!r}")
        for diff in difficulties:
            if diff not in _VALID_DIFFICULTIES:
                raise ValueError(f"invalid difficulty {diff!r}")
        max_start = min(_max_index_for_domain(d) for d in domains)
        if type(start_index) is not int or not (0 <= start_index <= max_start):
            raise ValueError(f"start_index must be an exact int in [0, {max_start}]")
        if type(max_skip_per_sample) is not int or max_skip_per_sample < 1:
            raise ValueError("max_skip_per_sample must be a positive exact int")

        self.split: DatasetSplit = split
        self.domains: tuple[EnvironmentDomain, ...] = tuple(domains)
        self.difficulties: tuple[Difficulty, ...] = tuple(difficulties)
        self.deduplicate: bool = deduplicate
        self.max_skip_per_sample: int = max_skip_per_sample
        self._cursor: int = 0
        self._domain_indices: dict[EnvironmentDomain, int] = {
            d: start_index for d in self.domains
        }
        self._excluded_ids: frozenset[str] = frozenset(exclude_task_ids)
        self._seen_ids: set[str] = set()
        self._exhausted_slots: set[tuple[EnvironmentDomain, Difficulty]] = set()

    @property
    def seen_task_ids(self) -> frozenset[str]:
        """Snapshot of all canonical `task_id_hex` values observed or excluded."""
        return frozenset(self._seen_ids | self._excluded_ids)

    def next_task(self) -> TaskSpec:
        """Sample the next task in deterministic round-robin order, skipping exhausted slots."""
        combo_count = len(self.domains) * len(self.difficulties)
        for _ in range(combo_count):
            slot = self._cursor % combo_count
            self._cursor += 1
            domain = self.domains[slot % len(self.domains)]
            difficulty = self.difficulties[(slot // len(self.domains)) % len(self.difficulties)]
            slot_key = (domain, difficulty)
            if slot_key in self._exhausted_slots:
                continue

            max_domain_idx = _max_index_for_domain(domain)
            hit_ceiling = False
            for _ in range(self.max_skip_per_sample):
                idx = self._domain_indices[domain]
                if idx > max_domain_idx:
                    hit_ceiling = True
                    break
                self._domain_indices[domain] = idx + 1
                spec = generate_task_spec(domain, self.split, difficulty, idx)
                if spec.task_id_hex in self._excluded_ids:
                    continue
                if self.deduplicate and spec.task_id_hex in self._seen_ids:
                    continue
                self._seen_ids.add(spec.task_id_hex)
                return spec

            if hit_ceiling:
                self._exhausted_slots.add(slot_key)

        if len(self._exhausted_slots) == combo_count:
            raise RuntimeError(
                f"injective split_seed range exhausted across all configured slots for split {self.split!r}"
            )
        raise RuntimeError(
            f"retry budget exhausted: no eligible task found across configured slots for split {self.split!r}"
        )

    def sample_batch(self, batch_size: int) -> list[TaskSpec]:
        """Sample `batch_size` deterministic tasks."""
        if type(batch_size) is not int or batch_size < 0:
            raise ValueError("batch_size must be a nonnegative exact int")
        return [self.next_task() for _ in range(batch_size)]
