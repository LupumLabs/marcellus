"""Drop-in RLVR training adapters for HuggingFace TRL (`GRPOTrainer`) and `verl`.

Zero-trust design:
- Adapters never trust precomputed rewards, task objects, or reference solutions
  passed from training dataloaders; every task is deterministically regenerated
  from canonical `(domain, split, difficulty, index)` coordinates and verified
  against its logged `task_id_hex` (and optional `seed`) before native Rust
  verification runs.
- Unsigned 64-bit `seed` values are serialized as lossless base-10 decimal
  strings so Arrow/Parquet/JSON dataset loaders never truncate or round them,
  and accepted strictly as either exact `int` or canonical decimal `str`.
- When multiple coordinate representations are passed in the same call (for
  example both flat columns and `ground_truth`/`task_coords`), every supplied
  source is validated and required to agree row-by-row.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
import json
import re
from typing import Any

from navier import ActionGapGrader, BarrierWidthGrader, BinaryVerdictGrader, WorkBudget
from navier.rlvr.codec import (
    MAX_JSON_ACTION_BYTES,
    ActionParseError,
    EnvironmentDomain,
    _parse_int_bounded,
    render_task_prompt,
)
from navier.rlvr.curriculum import DatasetSplit, Difficulty, TaskSpec, generate_task_spec
from navier.rlvr.grpo import AdvantageMode, score_group_rollouts

DEFAULT_SYSTEM_PROMPT: str = (
    "You are a formal verification and scientific computing policy solving exact "
    "Navier RLVR tasks. All numeric values must be exact integers or 'num/den' "
    "rational strings (never floating-point literals). Emit your final answer "
    "inside a single fenced ```json``` code block matching the requested schema."
)

_MAX_GROUND_TRUTH_BYTES: int = 128 * 1024
_MAX_CHAT_MESSAGES: int = 256
_MAX_CONTENT_PARTS: int = 256
_U64_MAX: int = (1 << 64) - 1
_DECIMAL_U64_RE = re.compile(r"\A(?:0|[1-9][0-9]{0,19})\Z")
_VALID_ADVANTAGE_MODES: frozenset[str] = frozenset(("grpo", "rloo", "dr_grpo"))


def _parse_optional_seed(raw_seed: Any) -> int | None:
    """Strictly parse an optional u64 seed from exact `int` or canonical decimal `str`."""
    if raw_seed is None:
        return None
    if type(raw_seed) is int:
        if not (0 <= raw_seed <= _U64_MAX):
            raise ValueError("seed must be an unsigned 64-bit integer")
        return raw_seed
    if type(raw_seed) is str:
        if not _DECIMAL_U64_RE.match(raw_seed):
            raise ValueError("seed string must be a canonical base-10 unsigned 64-bit integer")
        parsed = int(raw_seed)
        if parsed > _U64_MAX:
            raise ValueError("seed string exceeds u64 range")
        return parsed
    raise ValueError("seed must be an exact int or canonical base-10 str when provided")


def _validate_coords_fields(
    coords: Mapping[str, Any],
) -> tuple[str, str, str, int, str, int | None]:
    """Validate coordinate mapping structure and primitive types strictly (rejecting bool as int)."""
    if not isinstance(coords, Mapping):
        raise ValueError("task coordinates must be a mapping")
    for key in ("domain", "split", "difficulty", "index", "task_id_hex"):
        if key not in coords:
            raise ValueError(f"task coordinates missing required field '{key}'")

    domain = coords["domain"]
    split = coords["split"]
    difficulty = coords["difficulty"]
    index = coords["index"]
    claimed_tid = coords["task_id_hex"]
    if type(domain) is not str:
        raise ValueError("domain must be a str")
    if type(split) is not str:
        raise ValueError("split must be a str")
    if type(difficulty) is not str:
        raise ValueError("difficulty must be a str")
    if type(index) is not int:
        raise ValueError("index must be an exact int")
    if type(claimed_tid) is not str or not claimed_tid:
        raise ValueError("task_id_hex must be a non-empty str")

    claimed_seed = _parse_optional_seed(coords.get("seed"))
    return domain, split, difficulty, index, claimed_tid, claimed_seed


def _verify_spec_against_claims(
    spec: TaskSpec, claimed_tid: str, claimed_seed: int | None
) -> None:
    if spec.task_id_hex != claimed_tid:
        raise ValueError("task_id_hex mismatch against regenerated canonical task")
    if claimed_seed is not None and claimed_seed != spec.seed:
        raise ValueError("seed mismatch against regenerated split_seed")


def task_coords_dict(spec: TaskSpec) -> dict[str, Any]:
    """Return canonical zero-trust task coordinates without leaking reference witnesses.

    `seed` is encoded as a canonical base-10 decimal string so unsigned 64-bit
    seeds survive Arrow/Parquet/JSON dataset loaders without signed-int64 or
    IEEE-754 double rounding.
    """
    return {
        "domain": spec.domain,
        "split": spec.split,
        "difficulty": spec.difficulty,
        "index": spec.index,
        "seed": str(spec.seed),
        "task_id_hex": spec.task_id_hex,
    }


def resolve_task_coords(coords: Mapping[str, Any]) -> TaskSpec:
    """Independently regenerate a [`TaskSpec`] from coordinate metadata and verify
    exact canonical `task_id_hex` (and optional `seed`) agreement.
    """
    domain, split, difficulty, index, claimed_tid, claimed_seed = _validate_coords_fields(coords)
    spec = generate_task_spec(domain, split, difficulty, index)  # type: ignore[arg-type]
    _verify_spec_against_claims(spec, claimed_tid, claimed_seed)
    return spec


def build_chat_messages(
    spec: TaskSpec,
    *,
    system_prompt: str | None = None,
    interactive: bool = False,
    allow_probe: bool = True,
) -> list[dict[str, str]]:
    """Build standard OpenAI / HF TRL / `verl` chat messages for a [`TaskSpec`]."""
    sys_msg = DEFAULT_SYSTEM_PROMPT if system_prompt is None else system_prompt
    if type(sys_msg) is not str:
        raise TypeError("system_prompt must be a str or None")
    if type(interactive) is not bool:
        raise TypeError("interactive must be a bool")
    if type(allow_probe) is not bool:
        raise TypeError("allow_probe must be a bool")
    user_msg = render_task_prompt(
        spec.domain, spec.task, interactive=interactive, allow_probe=allow_probe
    )
    return [
        {"role": "system", "content": sys_msg},
        {"role": "user", "content": user_msg},
    ]


def _extract_message_content(content: Any) -> str | None:
    """Extract bounded text from a chat message `content` field without expanding oversized lists."""
    if type(content) is str:
        if len(content) > MAX_JSON_ACTION_BYTES:
            raise ActionParseError(
                "oversized",
                f"completion exceeds {MAX_JSON_ACTION_BYTES} byte cap",
            )
        try:
            encoded_len = len(content.encode("utf-8"))
        except UnicodeEncodeError as exc:
            raise ActionParseError(
                "invalid_utf8", "completion contains invalid UTF-8 surrogate"
            ) from exc
        if encoded_len > MAX_JSON_ACTION_BYTES:
            raise ActionParseError(
                "oversized",
                f"completion exceeds {MAX_JSON_ACTION_BYTES} byte cap",
            )
        return content

    if isinstance(content, list):
        if not content:
            return None
        if len(content) > _MAX_CONTENT_PARTS:
            raise ActionParseError(
                "oversized",
                f"multipart completion exceeds {_MAX_CONTENT_PARTS} parts cap",
            )
        parts: list[str] = []
        total_bytes = 0
        for part in content:
            if not (
                isinstance(part, Mapping)
                and part.get("type") == "text"
                and type(part.get("text")) is str
            ):
                return None
            text = part["text"]
            sep_bytes = 1 if parts else 0
            # len(text) is a lower bound on UTF-8 byte count; reject before encoding.
            if len(text) + sep_bytes + total_bytes > MAX_JSON_ACTION_BYTES:
                raise ActionParseError(
                    "oversized",
                    f"multipart completion exceeds {MAX_JSON_ACTION_BYTES} byte cap",
                )
            try:
                part_bytes = len(text.encode("utf-8"))
            except UnicodeEncodeError as exc:
                raise ActionParseError(
                    "invalid_utf8", "completion contains invalid UTF-8 surrogate"
                ) from exc
            total_bytes += sep_bytes + part_bytes
            if total_bytes > MAX_JSON_ACTION_BYTES:
                raise ActionParseError(
                    "oversized",
                    f"multipart completion exceeds {MAX_JSON_ACTION_BYTES} byte cap",
                )
            parts.append(text)
        return "\n".join(parts)

    return None


def _is_chat_message(obj: Any) -> bool:
    return isinstance(obj, Mapping) and "role" in obj and "content" in obj


def extract_completion_text(completion: Any) -> str | Mapping[str, Any] | list[Any]:
    """Normalize TRL/vLLM/OpenAI completion containers into a parser-ready payload.

    Supports:
    - Raw `str` completion text (bounded to `MAX_JSON_ACTION_BYTES`).
    - Conversational message list `[{'role': ..., 'content': '...'}, ...]` (uses
      the last assistant message strictly; falls back to the last message only
      when no assistant message exists).
    - Single chat message dict `{'role': 'assistant', 'content': '...'}`.
    - Direct structured action dict/list (returned as-is).

    Raises [`ActionParseError`] if text or multipart content exceeds byte/part
    limits or contains invalid UTF-8 surrogates, preventing unbounded memory
    amplification from repeated-reference multipart lists.
    """
    if type(completion) is str:
        extracted = _extract_message_content(completion)
        return extracted if extracted is not None else ""
    if isinstance(completion, Mapping):
        if _is_chat_message(completion):
            extracted = _extract_message_content(completion["content"])
            return extracted if extracted is not None else ""
        return completion
    if isinstance(completion, list):
        if not completion:
            return completion
        if _is_chat_message(completion[0]):
            if len(completion) > _MAX_CHAT_MESSAGES:
                raise ActionParseError(
                    "oversized",
                    f"chat completion exceeds {_MAX_CHAT_MESSAGES} messages cap",
                )
            if all(_is_chat_message(m) for m in completion):
                # Stop strictly at the last assistant message; never fall back to an earlier one.
                for msg in reversed(completion):
                    if msg.get("role") == "assistant":
                        extracted = _extract_message_content(msg.get("content"))
                        return extracted if extracted is not None else ""
                extracted = _extract_message_content(completion[-1].get("content"))
                return extracted if extracted is not None else ""
        return completion
    return ""


@dataclass(frozen=True)
class RewardBatchMetrics:
    """Aggregate telemetry recorded on each [`NavierRewardFunction`] call."""

    num_completions: int
    mean_reward: float
    pass_rate: float
    parse_error_rate: float
    per_domain_mean_reward: dict[str, float]
    per_domain_pass_rate: dict[str, float]
    refusal_counts: dict[str, int]


class NavierRewardFunction:
    """Drop-in reward callable for HuggingFace TRL `GRPOTrainer` (`reward_funcs=[...]`).

    Groups completions sharing the same verified task coordinates, runs GIL-free
    parallel Rust batch verification via [`score_group_rollouts`], returns exact
    `list[float]` rewards aligned 1-to-1 with `completions`, and exposes batch
    telemetry on [`last_metrics`].
    """

    __name__: str = "navier_rlvr_reward"

    def __init__(
        self,
        *,
        grader: BinaryVerdictGrader | None = None,
        action_grader: ActionGapGrader | None = None,
        barrier_grader: BarrierWidthGrader | None = None,
        budget: WorkBudget | None = None,
        advantage_mode: AdvantageMode = "grpo",
        max_workers: int | None = None,
    ) -> None:
        if advantage_mode not in _VALID_ADVANTAGE_MODES:
            raise ValueError(f"invalid advantage_mode {advantage_mode!r}")
        if max_workers is not None and (type(max_workers) is not int or max_workers < 1):
            raise ValueError("max_workers must be a positive exact int or None")
        self.grader = grader
        self.action_grader = action_grader
        self.barrier_grader = barrier_grader
        self.budget = budget
        self.advantage_mode = advantage_mode
        self.max_workers = max_workers
        self.last_metrics: RewardBatchMetrics | None = None

    def __call__(
        self,
        completions: Sequence[Any],
        *,
        prompts: Sequence[Any] | None = None,
        domain: Sequence[EnvironmentDomain] | None = None,
        split: Sequence[DatasetSplit] | None = None,
        difficulty: Sequence[Difficulty] | None = None,
        index: Sequence[int] | None = None,
        task_id_hex: Sequence[str] | None = None,
        seed: Sequence[int | str] | None = None,
        task_coords: Sequence[Mapping[str, Any]] | None = None,
        ground_truth: Sequence[Mapping[str, Any]] | None = None,
        **kwargs: Any,
    ) -> list[float]:
        """Score a flat TRL completion batch and return aligned scalar rewards."""
        del prompts, kwargs
        if isinstance(completions, (str, bytes)) or not isinstance(completions, Sequence):
            raise TypeError("completions must be a non-string Sequence")
        n = len(completions)
        if n == 0:
            self.last_metrics = RewardBatchMetrics(0, 0.0, 0.0, 0.0, {}, {}, {})
            return []

        coords_list = self._collect_and_reconcile_coords(
            n,
            domain=domain,
            split=split,
            difficulty=difficulty,
            index=index,
            task_id_hex=task_id_hex,
            seed=seed,
            task_coords=task_coords,
            ground_truth=ground_truth,
        )

        # Deduplicate Rust task regeneration by canonical `(domain, split, difficulty, index)`
        # while verifying `task_id_hex`/`seed` and extracting bounded payloads for EVERY row.
        spec_cache: dict[tuple[str, str, str, int], TaskSpec] = {}
        grouped_positions: dict[tuple[str, str, str, int], list[int]] = {}
        grouped_payloads: dict[tuple[str, str, str, int], list[str | Mapping[str, Any] | list[Any]]] = {}
        group_order: list[tuple[str, str, str, int]] = []

        rewards = [0.0] * n
        refusal_counts: Counter[str] = Counter()
        domain_rewards: dict[str, list[float]] = {}
        domain_settled: dict[str, list[int]] = {}
        total_settled = 0
        total_parse_err = 0

        for pos, (dom, spl, diff, idx, claimed_tid, claimed_seed) in enumerate(coords_list):
            key = (dom, spl, diff, idx)
            spec = spec_cache.get(key)
            if spec is None:
                spec = generate_task_spec(dom, spl, diff, idx)  # type: ignore[arg-type]
                _verify_spec_against_claims(spec, claimed_tid, claimed_seed)
                spec_cache[key] = spec
            else:
                _verify_spec_against_claims(spec, claimed_tid, claimed_seed)

            try:
                payload = extract_completion_text(completions[pos])
            except ActionParseError as exc:
                rewards[pos] = 0.0
                domain_rewards.setdefault(spec.domain, []).append(0.0)
                domain_settled.setdefault(spec.domain, []).append(0)
                total_parse_err += 1
                refusal_counts[f"parse:{exc.code}"] += 1
                continue

            if key not in grouped_positions:
                grouped_positions[key] = []
                grouped_payloads[key] = []
                group_order.append(key)
            grouped_positions[key].append(pos)
            grouped_payloads[key].append(payload)

        if group_order:
            groups = [(spec_cache[key], grouped_payloads[key]) for key in group_order]
            scored = score_group_rollouts(
                groups,
                grader=self.grader,
                action_grader=self.action_grader,
                barrier_grader=self.barrier_grader,
                budget=self.budget,
                advantage_mode=self.advantage_mode,
                max_workers=self.max_workers,
            )

            for key, group_res in zip(group_order, scored, strict=True):
                positions = grouped_positions[key]
                dom = group_res.domain
                d_rew = domain_rewards.setdefault(dom, [])
                d_set = domain_settled.setdefault(dom, [])
                for ref_k, ref_n in group_res.refusal_counts.items():
                    refusal_counts[ref_k] += ref_n
                for pos, cand in zip(positions, group_res.candidates, strict=True):
                    rewards[pos] = cand.reward
                    d_rew.append(cand.reward)
                    d_set.append(1 if cand.settled else 0)
                    if cand.settled:
                        total_settled += 1
                    if cand.parse_error is not None:
                        total_parse_err += 1

        self.last_metrics = RewardBatchMetrics(
            num_completions=n,
            mean_reward=sum(rewards) / float(n),
            pass_rate=total_settled / float(n),
            parse_error_rate=total_parse_err / float(n),
            per_domain_mean_reward={
                d: sum(vals) / float(len(vals)) for d, vals in domain_rewards.items()
            },
            per_domain_pass_rate={
                d: sum(vals) / float(len(vals)) for d, vals in domain_settled.items()
            },
            refusal_counts=dict(refusal_counts),
        )
        return rewards

    @staticmethod
    def _validate_col(name: str, col: Any, n: int) -> Sequence[Any]:
        if isinstance(col, (str, bytes)) or not isinstance(col, Sequence):
            raise TypeError(f"column '{name}' must be a non-string Sequence")
        if len(col) != n:
            raise ValueError(f"column '{name}' length ({len(col)}) != completions ({n})")
        return col

    @classmethod
    def _collect_and_reconcile_coords(
        cls,
        n: int,
        *,
        domain: Sequence[EnvironmentDomain] | None,
        split: Sequence[DatasetSplit] | None,
        difficulty: Sequence[Difficulty] | None,
        index: Sequence[int] | None,
        task_id_hex: Sequence[str] | None,
        seed: Sequence[int | str] | None,
        task_coords: Sequence[Mapping[str, Any]] | None,
        ground_truth: Sequence[Mapping[str, Any]] | None,
    ) -> list[tuple[str, str, str, int, str, int | None]]:
        """Validate ALL supplied coordinate sources and require strict row-by-row agreement."""
        mapping_sources: list[tuple[str, Sequence[Mapping[str, Any]]]] = []
        if task_coords is not None:
            mapping_sources.append(("task_coords", cls._validate_col("task_coords", task_coords, n)))
        if ground_truth is not None:
            mapping_sources.append(("ground_truth", cls._validate_col("ground_truth", ground_truth, n)))

        flat_cols: dict[str, Sequence[Any]] = {}
        for name, col in (
            ("domain", domain),
            ("split", split),
            ("difficulty", difficulty),
            ("index", index),
            ("task_id_hex", task_id_hex),
            ("seed", seed),
        ):
            if col is not None:
                flat_cols[name] = cls._validate_col(name, col, n)

        required_flat = ("domain", "split", "difficulty", "index", "task_id_hex")
        has_all_flat = all(k in flat_cols for k in required_flat)
        if not mapping_sources and not has_all_flat:
            missing = [k for k in required_flat if k not in flat_cols]
            raise ValueError(
                f"provide either task_coords/ground_truth or all coordinate columns (missing {missing})"
            )

        reconciled: list[tuple[str, str, str, int, str, int | None]] = []
        for i in range(n):
            canonical: tuple[str, str, str, int, str, int | None] | None = None

            for src_name, seq in mapping_sources:
                parsed = _validate_coords_fields(seq[i])
                if canonical is None:
                    canonical = parsed
                else:
                    if canonical[:5] != parsed[:5]:
                        raise ValueError(
                            f"conflicting task coordinates at row {i} between sources and '{src_name}'"
                        )
                    if canonical[5] is not None and parsed[5] is not None and canonical[5] != parsed[5]:
                        raise ValueError(
                            f"conflicting seed at row {i} between sources and '{src_name}'"
                        )
                    if canonical[5] is None and parsed[5] is not None:
                        canonical = (*canonical[:5], parsed[5])

            if flat_cols:
                if canonical is None:
                    # All 5 required flat columns are present.
                    flat_entry: dict[str, Any] = {
                        k: flat_cols[k][i] for k in required_flat
                    }
                    if "seed" in flat_cols:
                        flat_entry["seed"] = flat_cols["seed"][i]
                    canonical = _validate_coords_fields(flat_entry)
                else:
                    # Validate every supplied flat column strictly and require agreement with mapping sources.
                    if "domain" in flat_cols:
                        v = flat_cols["domain"][i]
                        if type(v) is not str:
                            raise ValueError("domain must be a str")
                        if v != canonical[0]:
                            raise ValueError(f"conflicting flat column 'domain' at row {i}")
                    if "split" in flat_cols:
                        v = flat_cols["split"][i]
                        if type(v) is not str:
                            raise ValueError("split must be a str")
                        if v != canonical[1]:
                            raise ValueError(f"conflicting flat column 'split' at row {i}")
                    if "difficulty" in flat_cols:
                        v = flat_cols["difficulty"][i]
                        if type(v) is not str:
                            raise ValueError("difficulty must be a str")
                        if v != canonical[2]:
                            raise ValueError(f"conflicting flat column 'difficulty' at row {i}")
                    if "index" in flat_cols:
                        v = flat_cols["index"][i]
                        if type(v) is not int:
                            raise ValueError("index must be an exact int")
                        if v != canonical[3]:
                            raise ValueError(f"conflicting flat column 'index' at row {i}")
                    if "task_id_hex" in flat_cols:
                        v = flat_cols["task_id_hex"][i]
                        if type(v) is not str or not v:
                            raise ValueError("task_id_hex must be a non-empty str")
                        if v != canonical[4]:
                            raise ValueError(f"conflicting flat column 'task_id_hex' at row {i}")
                    if "seed" in flat_cols:
                        flat_seed = _parse_optional_seed(flat_cols["seed"][i])
                        if canonical[5] is not None and flat_seed is not None and canonical[5] != flat_seed:
                            raise ValueError(f"conflicting flat column 'seed' at row {i}")
                        if canonical[5] is None and flat_seed is not None:
                            canonical = (*canonical[:5], flat_seed)

            assert canonical is not None
            reconciled.append(canonical)
        return reconciled


def _reconcile_partial_coords(
    canonical: tuple[str, str, str, int, str, int | None],
    source: Mapping[str, Any],
    source_name: str,
) -> tuple[str, str, str, int, str, int | None]:
    """Validate any coordinate keys present in `source`, require agreement with `canonical`,
    and merge an optional `seed` when present. Unrelated metadata keys are ignored.
    """
    dom, spl, diff, idx, tid, merged_seed = canonical
    if "domain" in source:
        v = source["domain"]
        if type(v) is not str:
            raise ValueError(f"{source_name}.domain must be a str")
        if v != dom:
            raise ValueError(f"conflicting '{source_name}.domain'")
    if "split" in source:
        v = source["split"]
        if type(v) is not str:
            raise ValueError(f"{source_name}.split must be a str")
        if v != spl:
            raise ValueError(f"conflicting '{source_name}.split'")
    if "difficulty" in source:
        v = source["difficulty"]
        if type(v) is not str:
            raise ValueError(f"{source_name}.difficulty must be a str")
        if v != diff:
            raise ValueError(f"conflicting '{source_name}.difficulty'")
    if "index" in source:
        v = source["index"]
        if type(v) is not int:
            raise ValueError(f"{source_name}.index must be an exact int")
        if v != idx:
            raise ValueError(f"conflicting '{source_name}.index'")
    if "task_id_hex" in source:
        v = source["task_id_hex"]
        if type(v) is not str or not v:
            raise ValueError(f"{source_name}.task_id_hex must be a non-empty str")
        if v != tid:
            raise ValueError(f"conflicting '{source_name}.task_id_hex'")
    if "seed" in source and source["seed"] is not None:
        src_seed = _parse_optional_seed(source["seed"])
        if merged_seed is not None and src_seed is not None and merged_seed != src_seed:
            raise ValueError(f"conflicting '{source_name}.seed'")
        if merged_seed is None and src_seed is not None:
            merged_seed = src_seed
    return (dom, spl, diff, idx, tid, merged_seed)


def verl_compute_score(
    data_source: str,
    solution_str: Any,
    ground_truth: Mapping[str, Any] | str,
    extra_info: Mapping[str, Any] | None = None,
    *,
    grader: BinaryVerdictGrader | None = None,
    action_grader: ActionGapGrader | None = None,
    barrier_grader: BarrierWidthGrader | None = None,
    budget: WorkBudget | None = None,
) -> dict[str, Any]:
    """Drop-in zero-trust reward scorer matching `verl`'s `compute_score` protocol.

    Regenerates the canonical task from `ground_truth` coordinates (dict or
    bounded JSON string), reconciles any coordinate claims present in
    `extra_info`, validates `data_source` domain consistency when prefixed with
    `'navier/'`, verifies `solution_str` through the native Rust kernel, and
    returns `{'score': float, ...}` with full verification telemetry. No key is
    `'reward'` and no value is `None`: `verl` keeps its own `'reward'` column and
    averages the others during validation.
    """
    if type(data_source) is not str:
        raise TypeError("data_source must be a str")
    if extra_info is not None and not isinstance(extra_info, Mapping):
        raise TypeError("extra_info must be a mapping or None")

    coords: Mapping[str, Any]
    if type(ground_truth) is str:
        try:
            raw_bytes = ground_truth.encode("utf-8")
        except UnicodeEncodeError as exc:
            raise ValueError("ground_truth JSON contains invalid UTF-8") from exc
        if len(raw_bytes) > _MAX_GROUND_TRUTH_BYTES:
            raise ValueError(f"ground_truth JSON exceeds {_MAX_GROUND_TRUTH_BYTES} bytes")
        try:
            parsed_gt = json.loads(
                ground_truth,
                parse_int=_parse_int_bounded,
                parse_constant=lambda _c: (_ for _ in ()).throw(
                    ValueError("NaN/Infinity forbidden in ground_truth")
                ),
            )
        except (json.JSONDecodeError, ActionParseError, RecursionError) as exc:
            raise ValueError(f"invalid ground_truth JSON: {exc}") from exc
        if not isinstance(parsed_gt, Mapping):
            raise ValueError("ground_truth JSON must decode to a mapping")
        coords = parsed_gt
    elif isinstance(ground_truth, Mapping):
        coords = ground_truth
    else:
        raise TypeError("ground_truth must be a mapping or JSON string")

    canonical = _validate_coords_fields(coords)
    if extra_info is not None:
        canonical = _reconcile_partial_coords(canonical, extra_info, "extra_info")
    dom, spl, diff, idx, claimed_tid, claimed_seed = canonical
    spec = generate_task_spec(dom, spl, diff, idx)  # type: ignore[arg-type]
    _verify_spec_against_claims(spec, claimed_tid, claimed_seed)
    if data_source.startswith("navier/") and data_source != f"navier/{spec.domain}":
        raise ValueError(
            f"data_source {data_source!r} disagrees with ground_truth domain {spec.domain!r}"
        )

    try:
        payload = extract_completion_text(solution_str)
    except ActionParseError as exc:
        return {
            "score": 0.0,
            "settled": False,
            "has_bracket": False,
            "work_penalty": 0.0,
            "outcome": "parse_error",
            "parse_error": exc.code,
            "refusal_kind": f"parse:{exc.code}",
            "domain": spec.domain,
            "task_id_hex": spec.task_id_hex,
        }

    group_res = score_group_rollouts(
        [(spec, [payload])],
        grader=grader,
        action_grader=action_grader,
        barrier_grader=barrier_grader,
        budget=budget,
        max_workers=1,
    )[0]
    cand = group_res.candidates[0]
    return {
        "score": cand.reward,
        "settled": cand.settled,
        "has_bracket": cand.has_bracket,
        "work_penalty": cand.work_penalty,
        "outcome": cand.outcome,
        "parse_error": cand.parse_error or "",
        "refusal_kind": cand.refusal_kind or "",
        "domain": spec.domain,
        "task_id_hex": spec.task_id_hex,
    }
