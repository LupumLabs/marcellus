"""High-level zero-dependency RLVR training and evaluation toolkit for Navier.

Combines:
- Exact-arithmetic prompt rendering and strict JSON action parsing (`codec`)
- Disjoint train/validation/test curriculum sampling with canonical ID deduplication (`curriculum`)
- GIL-free parallel GRPO / RLOO / Dr. GRPO group rollout scoring (`grpo`)
- Multi-turn interactive rollouts and zero-trust JSONL trajectory auditing (`rollout`, `audit`)
- Drop-in HuggingFace TRL and `verl` reward adapters (`adapters`)
- Strictly disjoint JSONL dataset exporters with SHA-256 manifests (`datasets`)
- Multi-domain benchmark evaluation harness and exact `pass@k` (`eval`)
- Exact `env.fork()` rollout tree search (`search`)
"""

from navier.rlvr.adapters import (
    DEFAULT_SYSTEM_PROMPT,
    NavierRewardFunction,
    RewardBatchMetrics,
    build_chat_messages,
    extract_completion_text,
    resolve_task_coords,
    task_coords_dict,
    verl_compute_score,
)
from navier.rlvr.audit import (
    MAX_AUDIT_LINE_BYTES,
    MAX_AUDIT_RECORDS,
    MAX_AUDIT_TURNS,
    AuditResult,
    audit_jsonl_file,
    audit_trajectory,
    write_trajectories_jsonl,
)
from navier.rlvr.codec import (
    MAX_INT_DIGITS,
    MAX_JSON_ACTION_BYTES,
    MAX_JSON_DEPTH,
    MAX_NORM_BYTES,
    MAX_NORM_NODES,
    MAX_PY_RATIONAL_BITS,
    ActionParseError,
    EnvironmentDomain,
    extract_json_payload,
    format_step_feedback,
    parse_action,
    parse_exact_json,
    render_task_prompt,
)
from navier.rlvr.curriculum import (
    ALL_DIFFICULTIES,
    ALL_DOMAINS,
    MAX_BARRIER_INJECTIVE_SPLIT_INDEX,
    MAX_INJECTIVE_SPLIT_INDEX,
    AnyTask,
    CurriculumSampler,
    DatasetSplit,
    Difficulty,
    TaskSpec,
    generate_task_spec,
)
from navier.rlvr.datasets import (
    MAX_EXPORT_RECORDS,
    DatasetRecordFormat,
    export_rlvr_dataset_jsonl,
    export_train_val_test_splits,
)
from navier.rlvr.eval import (
    EvalBucketMetrics,
    EvalSuiteReport,
    evaluate_policy_suite,
    pass_at_k,
)
from navier.rlvr.grpo import (
    AdvantageMode,
    CandidateResult,
    GroupScoreResult,
    compute_group_advantages,
    grade_binary_outcome,
    normalized_work_ratio,
    score_group_rollouts,
)
from navier.rlvr.rollout import (
    AnyEnv,
    EpisodeTrajectory,
    PolicyFn,
    TurnRecord,
    apply_parsed_action,
    make_env,
    run_interactive_episode,
)
from navier.rlvr.search import (
    ForkableEnv,
    ForkingRolloutTree,
    RolloutNode,
)

__all__ = [
    "ALL_DIFFICULTIES",
    "ALL_DOMAINS",
    "DEFAULT_SYSTEM_PROMPT",
    "MAX_AUDIT_LINE_BYTES",
    "MAX_AUDIT_RECORDS",
    "MAX_AUDIT_TURNS",
    "MAX_BARRIER_INJECTIVE_SPLIT_INDEX",
    "MAX_EXPORT_RECORDS",
    "MAX_INJECTIVE_SPLIT_INDEX",
    "MAX_INT_DIGITS",
    "MAX_JSON_ACTION_BYTES",
    "MAX_JSON_DEPTH",
    "MAX_NORM_BYTES",
    "MAX_NORM_NODES",
    "MAX_PY_RATIONAL_BITS",
    "ActionParseError",
    "AdvantageMode",
    "AnyEnv",
    "AnyTask",
    "AuditResult",
    "CandidateResult",
    "CurriculumSampler",
    "DatasetRecordFormat",
    "DatasetSplit",
    "Difficulty",
    "EnvironmentDomain",
    "EpisodeTrajectory",
    "EvalBucketMetrics",
    "EvalSuiteReport",
    "ForkableEnv",
    "ForkingRolloutTree",
    "GroupScoreResult",
    "NavierRewardFunction",
    "PolicyFn",
    "RewardBatchMetrics",
    "RolloutNode",
    "TaskSpec",
    "TurnRecord",
    "apply_parsed_action",
    "audit_jsonl_file",
    "audit_trajectory",
    "build_chat_messages",
    "compute_group_advantages",
    "evaluate_policy_suite",
    "export_rlvr_dataset_jsonl",
    "export_train_val_test_splits",
    "extract_completion_text",
    "extract_json_payload",
    "format_step_feedback",
    "generate_task_spec",
    "grade_binary_outcome",
    "make_env",
    "normalized_work_ratio",
    "parse_action",
    "parse_exact_json",
    "pass_at_k",
    "render_task_prompt",
    "resolve_task_coords",
    "run_interactive_episode",
    "score_group_rollouts",
    "task_coords_dict",
    "verl_compute_score",
    "write_trajectories_jsonl",
]
