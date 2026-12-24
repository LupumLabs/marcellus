from collections.abc import Iterable
from fractions import Fraction
from typing import Any, Final, Literal, NoReturn, final

UNIT_SIGN_MAX_LEAVES: Final[int]

_BoundaryKind = Literal["periodic", "insulated"]
_UnitSignClaimKind = Literal["nonnegative", "positive", "first_contact"]
_UnitBracketClaimKind = Literal["positive", "first_contact"]
_UnitMultiplierKind = Literal["one", "left", "right", "both"]
_DifficultyKind = Literal["easy", "medium", "hard"]
_DatasetSplitKind = Literal["train", "validation", "test"]
_EnvironmentDomainKind = Literal[
    "unit_sign", "action", "film", "residue_sign", "observation", "barrier"
]
_ResidueSignKind = Literal["negative", "zero", "positive"]
_EpisodeStatusKind = Literal["running", "settled", "truncated"]
_UnitSignFamilyKind = Literal[
    "positive_margin",
    "nonnegative_grazing",
    "first_contact_strict",
    "refutable_rational_dip",
    "refutable_irrational_bracket",
]
_BenchmarkKind = Literal[
    "forced_jump", "anisotropic_corner", "two_cell_stopping", "one_cell_radial"
]
_RationalInput = int | Fraction | tuple[int, int]
# Ordered numeric iterables (sequences, iterators, and custom objects implementing `__iter__`);
# runtime rejects `str`, `bytes`, `bytearray`, mappings, and sets with `TypeError`.
_IntSeq = Iterable[int]
_FloatSeq = Iterable[float]

@final
class PeriodicTransport:
    """Constant-coefficient advection/diffusion on a uniform periodic ring."""

    def __new__(
        cls,
        cells: int,
        length: float,
        diffusivity: float,
        velocity: float,
        *,
        max_cells: int | None = None,
    ) -> PeriodicTransport: ...
    @property
    def cells(self) -> int: ...
    @property
    def length(self) -> float: ...
    @property
    def velocity(self) -> float: ...
    @staticmethod
    def ambipolar(d_plus: float, d_minus: float) -> float: ...
    def rhs(self, values: _FloatSeq) -> list[float]: ...
    def evolve(self, values: _FloatSeq, dt: float) -> list[float]: ...
    def spectral_heat_diagnostic(
        self, values: _FloatSeq, dt: float
    ) -> list[float]: ...

@final
class Grid2:
    """Uniform 2D Cartesian grid ordered row-major by `cell = y * nx + x`.

    Face arrays (`face_count` entries) interleave each cell's outgoing `+x` face
    `(x, y) -> (x + 1, y)` followed by its outgoing `+y` face `(x, y) -> (x, y + 1)`.
    Periodic seams appear once on the last cell along that axis wrapping back to 0;
    insulated exterior faces are omitted. Positive velocity points in `+x` / `+y`.
    """

    def __new__(
        cls,
        shape: tuple[int, int],
        lengths: tuple[float, float],
        boundaries: tuple[_BoundaryKind, _BoundaryKind] = ("periodic", "periodic"),
        *,
        max_cells: int | None = None,
        max_faces: int | None = None,
    ) -> Grid2: ...
    @property
    def shape(self) -> tuple[int, int]: ...
    @property
    def spacing(self) -> tuple[float, float]: ...
    @property
    def boundaries(self) -> tuple[_BoundaryKind, _BoundaryKind]: ...
    @property
    def cells(self) -> int: ...
    @property
    def face_count(self) -> int: ...

@final
class Diffusion2:
    """Conservative 2D Cartesian diffusion operator at stored nonnegative rates."""

    def __new__(cls, grid: Grid2, diffusivity: float) -> Diffusion2: ...
    @property
    def grid(self) -> Grid2: ...
    @property
    def rates(self) -> tuple[float | None, float | None]: ...
    def rhs(self, amounts: _FloatSeq) -> list[float]: ...

@final
class ProjectionResult:
    """Measured result and receipt from a committed 2D Hodge projection step."""

    def __new__(cls, _opaque: NoReturn, /) -> ProjectionResult: ...
    @property
    def velocity(self) -> list[float]: ...
    @property
    def potential(self) -> list[float]: ...
    @property
    def iterations(self) -> int: ...
    @property
    def phases(self) -> int: ...
    @property
    def initial_divergence(self) -> float: ...
    @property
    def final_divergence(self) -> float: ...
    @property
    def relative_energy_change(self) -> float: ...

@final
class Projection2:
    """2D discrete divergence and pressure-projection operator on a Grid2.

    Face velocity arrays follow `Grid2`'s interleaved row-major `(+x, +y)` face layout,
    with positive values oriented from `tail` to `head` (`+x` / `+y`) and insulated
    exterior faces omitted.
    """

    def __new__(cls, grid: Grid2) -> Projection2: ...
    @property
    def grid(self) -> Grid2: ...
    def divergence(self, face_velocity: _FloatSeq) -> list[float]: ...
    def project(
        self,
        face_velocity: _FloatSeq,
        *,
        max_divergence: float = 1e-10,
        max_relative_energy_growth: float = 1e-9,
        max_iterations: int | None = None,
        budget_phases: int | None = None,
    ) -> ProjectionResult:
        """Project `face_velocity` onto discrete divergence-free space.

        Defaults `budget_phases` to `2 + 2 * max_iterations` when omitted and releases the
        GIL during Krylov arithmetic. On the main Python thread, checks Python signals
        between iterations so `KeyboardInterrupt` cancels long solves promptly (calls on
        background threads run to completion).
        """
        ...

@final
class DyadicLeaf:
    """Dyadic subinterval `[index / 2^depth, (index + 1) / 2^depth]` of `[0, 1]`."""

    def __new__(cls, depth: int, index: int) -> DyadicLeaf: ...
    @property
    def depth(self) -> int: ...
    @property
    def index(self) -> int: ...

@final
class UnitSquareTerm:
    """One weighted squared term `weight * multiplier * square(u)^2` for weighted SOS replay."""

    def __new__(
        cls,
        weight: int,
        multiplier: _UnitMultiplierKind,
        square: _IntSeq,
    ) -> UnitSquareTerm: ...
    @property
    def weight(self) -> int: ...
    @property
    def multiplier(self) -> _UnitMultiplierKind: ...
    @property
    def square(self) -> list[int]: ...

@final
class UnitSignVerification:
    """Result of replaying a `unit_sign` certificate."""

    def __new__(cls, _opaque: NoReturn, /) -> UnitSignVerification: ...
    @property
    def ok(self) -> bool: ...
    @property
    def claim(self) -> _UnitSignClaimKind: ...
    @property
    def refusal(self) -> str | None: ...

def propose_unit_sign_leaves(
    factor: _IntSeq,
    *,
    max_depth: int | None = None,
    max_leaves: int | None = None,
) -> list[DyadicLeaf]:
    """Propose dyadic subdivision leaves for `factor` in ascending monomial order `[c_0, ..., c_d]` on `[0, 1]`.

    Releases the GIL on a 2 MiB worker stack; on the main Python thread, checks signals
    cooperatively between leaves (background-thread calls run to completion).
    """
    ...

def verify_unit_sign(
    claim: _UnitSignClaimKind,
    coeffs: _IntSeq,
    *,
    scale: int,
    left_order: int,
    right_order: int,
    root: _IntSeq,
    factor: _IntSeq,
    leaves: Iterable[DyadicLeaf],
) -> UnitSignVerification:
    """Replay a dyadic Bernstein subdivision certificate; `coeffs`, `root`, and `factor` use ascending monomial order `[c_0, ..., c_d]` on `[0, 1]`.

    Runs the pinned Lean-verified kernel atomically on a 2 MiB worker stack while
    releasing the GIL, then checks pending Python signals on return.
    """
    ...

def verify_weighted_unit_sign(
    claim: _UnitSignClaimKind,
    coeffs: _IntSeq,
    *,
    scale: int,
    left_order: int,
    right_order: int,
    root: _IntSeq,
    offset: int,
    terms: Iterable[UnitSquareTerm],
) -> UnitSignVerification:
    """Replay a weighted sum-of-squares certificate; `coeffs`, `root`, and each `UnitSquareTerm.square` use ascending monomial order `[c_0, ..., c_d]` on `[0, 1]`."""
    ...

def refute_unit_sign(
    claim: _UnitSignClaimKind,
    coeffs: _IntSeq,
    numerator: int,
    denominator: int,
) -> tuple[bool, str | None]:
    """Check an exact rational counterexample `numerator / denominator in [0, 1]` against `coeffs` in ascending monomial order `[c_0, ..., c_d]`."""
    ...

@final
class HomPoly:
    """Fixed-width 256-bit homogeneous Bernstein polynomial on `[0, 1]`."""

    def __new__(cls, coeffs: _IntSeq) -> HomPoly: ...
    @property
    def degree(self) -> int: ...
    @property
    def coeffs(self) -> list[int]: ...
    def controls_nonneg(self) -> tuple[bool, str]: ...
    def controls_positive(self) -> tuple[bool, str]: ...
    def elevate_one(self) -> HomPoly: ...
    def elevate(self, target_degree: int) -> HomPoly: ...
    def add(
        self,
        other: HomPoly,
        *,
        scale_self: int | None = None,
        scale_other: int | None = None,
    ) -> HomPoly: ...
    def mul(self, other: HomPoly) -> HomPoly: ...
    def deriv(self) -> HomPoly: ...
    def wronskian(self, other: HomPoly) -> HomPoly: ...
    def equals_poly(self, other: HomPoly) -> tuple[bool, str]: ...

def de_casteljau_halves_deg12(
    controls: _IntSeq,
) -> tuple[list[int], list[int]]: ...

def check_outward_dyadic_bracket(
    num: int,
    den: int,
    shift_f: int,
    floor_a: int,
    ceil_b: int,
) -> tuple[bool, str]:
    """Check `floor_a / 2^shift_f <= num / den <= ceil_b / 2^shift_f` and `ceil_b - floor_a <= 1`."""
    ...

def check_radii_polynomial_contraction(
    y: int,
    z1: int,
    z2: int,
    r: int,
    grid_shift: int,
) -> tuple[bool, str]:
    """Check `Y + Z1 * R + Z2 * R^2 <= R` and `Z1 + 2 * Z2 * R < 1` with grid spacing `2^(-grid_shift)`, where `Y = y / 2^grid_shift`, `Z1 = z1 / 2^grid_shift`, `Z2 = z2 / 2^grid_shift`, and `R = r / 2^grid_shift` (`r > 0`, `grid_shift <= 128`)."""
    ...

@final
class ActionBenchmarkResult:
    """Certified exact rational action bracket `[lower, upper]` from `navier-action`."""

    def __new__(cls, _opaque: NoReturn, /) -> ActionBenchmarkResult: ...
    @property
    def name(self) -> _BenchmarkKind: ...
    @property
    def model_id_hex(self) -> str: ...
    @property
    def lower(self) -> Fraction: ...
    @property
    def upper(self) -> Fraction: ...
    @property
    def gap(self) -> Fraction: ...
    @property
    def dual_sign_checks(self) -> int: ...
    @property
    def primal_sign_checks(self) -> int: ...
    @property
    def dual_read_words(self) -> int:
        """Metered logical read words billed for dual verification."""
        ...
    @property
    def primal_read_words(self) -> int:
        """Metered logical read words billed for primal verification and bracket pairing."""
        ...

def certify_action_benchmark(
    name: _BenchmarkKind,
    *,
    degree: int | None = None,
    quant_den: int | None = None,
) -> ActionBenchmarkResult: ...

@final
class WorkBudget:
    """Resource ceilings enforced by an RLVR environment's monotonic work meter."""

    def __new__(
        cls,
        max_read_words: int,
        max_rounds: int,
        max_actions: int,
    ) -> WorkBudget: ...
    @staticmethod
    def unbounded() -> WorkBudget: ...
    @property
    def max_read_words(self) -> int: ...
    @property
    def max_rounds(self) -> int: ...
    @property
    def max_actions(self) -> int: ...

@final
class WorkUsage:
    """Exact logical work consumed across a step or episode."""

    def __new__(cls, _opaque: NoReturn, /) -> WorkUsage: ...
    @property
    def read_words(self) -> int: ...
    @property
    def rounds(self) -> int: ...
    @property
    def actions(self) -> int: ...

@final
class OwnerCounters:
    """Monotonic lifecycle counters maintained by an environment's owner."""

    def __new__(cls, _opaque: NoReturn, /) -> OwnerCounters: ...
    @property
    def attempted(self) -> int: ...
    @property
    def committed(self) -> int: ...
    @property
    def cancelled(self) -> int: ...
    @property
    def refused(self) -> int: ...

@final
class BinaryVerdictGrader:
    """Binary verifiable reward grader with optional bounded work-efficiency deduction."""

    def __new__(
        cls,
        *,
        settled_reward: float = 1.0,
        efficiency_fraction: float = 0.0,
    ) -> BinaryVerdictGrader: ...
    @property
    def settled_reward(self) -> float: ...
    @property
    def efficiency_fraction(self) -> float: ...

@final
class ActionGapGrader:
    """Exact monotone continuous RLVR grader for `ActionEnv` brackets."""

    def __new__(
        cls,
        *,
        bracket_reward: float = 0.4,
        gap_bonus: float = 0.6,
        gap_scale: float = 1.0,
        efficiency_fraction: float = 0.0,
    ) -> ActionGapGrader: ...

@final
class BarrierWidthGrader:
    """Exact monotone continuous RLVR grader for `BarrierEnv` release enclosures."""

    def __new__(
        cls,
        *,
        verify_reward: float = 0.25,
        tightening_bonus: float = 0.75,
        efficiency_fraction: float = 0.0,
    ) -> BarrierWidthGrader: ...
    @property
    def verify_reward(self) -> float: ...
    @property
    def tightening_bonus(self) -> float: ...
    @property
    def efficiency_fraction(self) -> float: ...

@final
class UnitSignTask:
    """Validated, canonically identified unit-interval polynomial sign RLVR task."""

    def __new__(cls, claim: _UnitSignClaimKind, coeffs: _IntSeq) -> UnitSignTask: ...
    @property
    def claim(self) -> _UnitSignClaimKind: ...
    @property
    def coeffs(self) -> list[int]: ...
    @property
    def formal_degree(self) -> int: ...
    @property
    def task_id_hex(self) -> str: ...

@final
class UnitSignEnv:
    """Interactive, forkable, work-metered RLVR environment for `unit_sign`."""

    def __new__(
        cls,
        task: UnitSignTask,
        *,
        budget: WorkBudget | None = None,
        allow_leaf_probe: bool | None = None,
    ) -> UnitSignEnv: ...
    @property
    def task(self) -> UnitSignTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def status(self) -> _EpisodeStatusKind: ...
    @property
    def budget(self) -> WorkBudget: ...
    @property
    def usage(self) -> WorkUsage: ...
    @property
    def remaining(self) -> WorkUsage: ...
    @property
    def counters(self) -> OwnerCounters: ...
    def observation(self) -> dict[str, Any]: ...
    def fork(self) -> UnitSignEnv: ...
    def submit_subdivision(
        self,
        *,
        scale: int,
        left_order: int | None = None,
        right_order: int | None = None,
        root: _IntSeq,
        factor: _IntSeq,
        leaves: Iterable[DyadicLeaf | tuple[int, int]],
    ) -> dict[str, Any]: ...
    def submit_weighted(
        self,
        *,
        scale: int,
        left_order: int | None = None,
        right_order: int | None = None,
        root: _IntSeq,
        offset: int,
        terms: Iterable[UnitSquareTerm | dict[str, Any]],
    ) -> dict[str, Any]: ...
    def submit_point_refutation(
        self,
        numerator: int,
        denominator: int,
    ) -> dict[str, Any]: ...
    def submit_bracket_refutation(
        self,
        *,
        scale: int,
        divisor: _IntSeq,
        cofactor: _IntSeq,
        low: tuple[int, int],
        high: tuple[int, int],
    ) -> dict[str, Any]: ...
    def probe_leaves(
        self,
        factor: _IntSeq,
        *,
        max_depth: int | None = None,
        max_leaves: int | None = None,
    ) -> dict[str, Any]: ...
    def grade(self, grader: BinaryVerdictGrader | None = None) -> dict[str, Any]: ...

def generate_unit_sign_task(
    seed: int,
    difficulty: _DifficultyKind | None = None,
    *,
    family: _UnitSignFamilyKind | None = None,
) -> dict[str, Any]: ...

def reference_unit_sign_action(
    seed: int,
    difficulty: _DifficultyKind | None = None,
) -> dict[str, Any]:
    """Reference solution of `generate_unit_sign_task(seed, difficulty)`, as the action `parse_action` takes.

    This is a solution, for benchmarks and tests. Never show it to a policy.
    """
    ...

def refute_unit_sign_bracket(
    claim: _UnitBracketClaimKind,
    coeffs: _IntSeq,
    *,
    scale: int,
    divisor: _IntSeq,
    cofactor: _IntSeq,
    low: tuple[int, int],
    high: tuple[int, int],
) -> dict[str, Any]: ...

def verify_unit_sign_batch(
    items: Iterable[tuple[Any, ...]],
    *,
    max_workers: int | None = None,
) -> list[dict[str, Any]]: ...

@final
class ActionTask:
    """Validated, canonically identified `navier-action` optimal-control RLVR task."""

    def __new__(cls, _opaque: NoReturn, /) -> ActionTask: ...
    @staticmethod
    def benchmark(
        name: _BenchmarkKind,
        *,
        target_gap: _RationalInput | None = None,
    ) -> ActionTask: ...
    @staticmethod
    def from_dict(
        model: dict[str, Any],
        *,
        target_gap: _RationalInput | None = None,
    ) -> ActionTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def model_id_hex(self) -> str: ...
    @property
    def target_gap(self) -> Fraction | None: ...
    def to_dict(self) -> dict[str, Any]: ...

@final
class ActionEnv:
    """Interactive, forkable, work-metered RLVR environment for `navier-action`."""

    def __new__(
        cls,
        task: ActionTask,
        *,
        budget: WorkBudget | None = None,
    ) -> ActionEnv: ...
    @property
    def task(self) -> ActionTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def model_id_hex(self) -> str: ...
    @property
    def status(self) -> _EpisodeStatusKind: ...
    @property
    def budget(self) -> WorkBudget: ...
    @property
    def usage(self) -> WorkUsage: ...
    @property
    def remaining(self) -> WorkUsage: ...
    @property
    def counters(self) -> OwnerCounters: ...
    @property
    def best_lower(self) -> Fraction | None: ...
    @property
    def best_upper(self) -> Fraction | None: ...
    @property
    def best_gap(self) -> Fraction | None: ...
    def observation(self) -> dict[str, Any]: ...
    def fork(self) -> ActionEnv: ...
    def submit_dual(self, cert: dict[str, Any]) -> dict[str, Any]: ...
    def submit_primal(self, witness: dict[str, Any]) -> dict[str, Any]: ...
    def finish(self) -> dict[str, Any]: ...
    def grade(self, grader: ActionGapGrader | None = None) -> dict[str, Any]: ...

def generate_action_task(
    seed: int,
    difficulty: _DifficultyKind | None = None,
) -> dict[str, Any]: ...

def reference_action_steps(
    seed: int,
    difficulty: _DifficultyKind | None = None,
) -> list[dict[str, Any]]:
    """Reference solution of `generate_action_task(seed, difficulty)`, as the steps `parse_action` takes.

    This is a solution, for benchmarks and tests. Never show it to a policy.
    """
    ...

def verify_dual_arc(
    task: ActionTask,
    cert: dict[str, Any],
    *,
    budget: WorkBudget | None = None,
) -> dict[str, Any]: ...

def verify_primal_path(
    task: ActionTask,
    witness: dict[str, Any],
    *,
    budget: WorkBudget | None = None,
) -> dict[str, Any]: ...

def evaluate_action_batch(
    items: Iterable[tuple[Any, ...]],
    *,
    grader: ActionGapGrader | None = None,
    max_workers: int | None = None,
) -> list[dict[str, Any]]: ...

@final
class FilmTask:
    """Validated, canonically identified `navier::film` control RLVR task."""

    def __new__(cls, _opaque: NoReturn, /) -> FilmTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def pane_dimensions(self) -> tuple[int, int]: ...
    @property
    def pane_pitch(self) -> int: ...
    @property
    def rain_seed(self) -> int: ...
    @property
    def per_tick_budget(self) -> dict[str, int]: ...
    @property
    def law(self) -> dict[str, Any]: ...
    @property
    def horizon_ticks(self) -> int: ...
    @property
    def wind_bounds(self) -> tuple[int, int]: ...
    @property
    def goal(self) -> dict[str, Any]: ...

@final
class FilmEnv:
    """Interactive, forkable, work-metered RLVR control environment for `navier::film`."""

    def __new__(
        cls,
        task: FilmTask,
        *,
        budget: WorkBudget | None = None,
        allow_probe: bool | None = None,
    ) -> FilmEnv: ...
    @property
    def task(self) -> FilmTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def status(self) -> _EpisodeStatusKind: ...
    @property
    def budget(self) -> WorkBudget: ...
    @property
    def usage(self) -> WorkUsage: ...
    @property
    def remaining(self) -> WorkUsage: ...
    @property
    def counters(self) -> OwnerCounters: ...
    def observation(self) -> dict[str, Any]: ...
    def fork(self) -> FilmEnv: ...
    def step(self, wind_drift: int) -> dict[str, Any]: ...
    def probe(self, wind_drift: int) -> dict[str, Any]: ...
    def grade(self, grader: BinaryVerdictGrader | None = None) -> dict[str, Any]: ...

def generate_film_task(
    seed: int,
    difficulty: _DifficultyKind | None = None,
) -> dict[str, Any]: ...

def evaluate_film_batch(
    items: Iterable[tuple[Any, ...]],
    *,
    max_workers: int | None = None,
) -> list[dict[str, Any]]: ...

def split_seed(
    split: _DatasetSplitKind,
    domain: _EnvironmentDomainKind,
    index: int,
) -> int: ...

@final
class ResidueSignTask:
    """Validated, canonically identified `residue_sign` CRT rational comparison task."""

    def __new__(
        cls,
        terms: Iterable[tuple[int, int]],
        candidate: tuple[int, int],
    ) -> ResidueSignTask: ...
    @property
    def terms(self) -> list[tuple[int, int]]: ...
    @property
    def candidate(self) -> tuple[int, int]: ...
    @property
    def term_count(self) -> int: ...
    @property
    def task_id_hex(self) -> str: ...

@final
class ResidueSignEnv:
    """Interactive, forkable, work-metered RLVR environment for `navier::residue_sign`."""

    def __new__(
        cls,
        task: ResidueSignTask,
        *,
        budget: WorkBudget | None = None,
    ) -> ResidueSignEnv: ...
    @property
    def task(self) -> ResidueSignTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def status(self) -> _EpisodeStatusKind: ...
    @property
    def budget(self) -> WorkBudget: ...
    @property
    def usage(self) -> WorkUsage: ...
    @property
    def remaining(self) -> WorkUsage: ...
    @property
    def counters(self) -> OwnerCounters: ...
    def observation(self) -> dict[str, Any]: ...
    def fork(self) -> ResidueSignEnv: ...
    def submit_schedule(
        self,
        *,
        claimed_sign: _ResidueSignKind,
        scale: Literal["product"] | int,
        schedule: Iterable[tuple[int, int]],
    ) -> dict[str, Any]: ...
    def grade(self, grader: BinaryVerdictGrader | None = None) -> dict[str, Any]: ...

def generate_residue_sign_task(
    seed: int,
    difficulty: _DifficultyKind | None = None,
) -> dict[str, Any]: ...

def verify_residue_sign_batch(
    items: Iterable[tuple[Any, ...]],
    *,
    max_workers: int | None = None,
) -> list[dict[str, Any]]: ...

@final
class ObservationTask:
    """Validated, canonically identified stationary Markov-chain variance task."""

    def __new__(
        cls,
        *,
        transition_denominator: int,
        masses: _IntSeq,
        edges: Iterable[tuple[int, int, int]],
        residual: _IntSeq,
        residual_denominator: int | None = None,
    ) -> ObservationTask: ...
    @property
    def transition_denominator(self) -> int: ...
    @property
    def masses(self) -> list[int]: ...
    @property
    def mass_sum(self) -> int: ...
    @property
    def edges(self) -> list[tuple[int, int, int]]: ...
    @property
    def residual(self) -> list[int]: ...
    @property
    def residual_denominator(self) -> int: ...
    @property
    def state_count(self) -> int: ...
    @property
    def task_id_hex(self) -> str: ...

@final
class ObservationEnv:
    """Interactive, forkable, work-metered RLVR environment for `navier::observation_certificates`."""

    def __new__(
        cls,
        task: ObservationTask,
        *,
        budget: WorkBudget | None = None,
    ) -> ObservationEnv: ...
    @property
    def task(self) -> ObservationTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def status(self) -> _EpisodeStatusKind: ...
    @property
    def budget(self) -> WorkBudget: ...
    @property
    def usage(self) -> WorkUsage: ...
    @property
    def remaining(self) -> WorkUsage: ...
    @property
    def counters(self) -> OwnerCounters: ...
    def observation(self) -> dict[str, Any]: ...
    def fork(self) -> ObservationEnv: ...
    def submit_certificate(
        self,
        *,
        witness_scale: int,
        primal: _IntSeq,
        dual: _IntSeq,
        entry_time: int,
        period: int,
        prefix: _IntSeq,
        trajectories: _IntSeq,
        heights: _IntSeq,
        coefficient_denominator: int,
        entry_weights: _IntSeq,
        block_weights: _IntSeq,
    ) -> dict[str, Any]: ...
    def grade(self, grader: BinaryVerdictGrader | None = None) -> dict[str, Any]: ...

def generate_observation_task(
    seed: int,
    difficulty: _DifficultyKind | None = None,
) -> dict[str, Any]: ...

def reference_observation_action(
    seed: int,
    difficulty: _DifficultyKind | None = None,
) -> dict[str, Any]:
    """Reference solution of `generate_observation_task(seed, difficulty)`, as `submit_certificate` arguments.

    This is a solution, for benchmarks and tests. Never show it to a policy.
    """
    ...

def verify_observation_batch(
    items: Iterable[tuple[Any, ...]],
    *,
    max_workers: int | None = None,
) -> list[dict[str, Any]]: ...

@final
class BarrierTask:
    """Validated, canonically identified moving-sphere PDE barrier RLVR task."""

    def __new__(
        cls,
        parameters: dict[str, Any],
        observations: Iterable[dict[str, Any]],
        horizon: _RationalInput | str,
        *,
        target_width: _RationalInput | str | None = None,
    ) -> BarrierTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def horizon(self) -> Fraction: ...
    @property
    def fallback_lower(self) -> Fraction: ...
    @property
    def fallback_upper(self) -> Fraction: ...
    @property
    def fallback_width(self) -> Fraction: ...
    @property
    def target_width(self) -> Fraction | None: ...
    @property
    def parameters(self) -> dict[str, Any]: ...
    @property
    def observations(self) -> list[dict[str, Any]]: ...
    def to_dict(self) -> dict[str, Any]: ...

@final
class BarrierEnv:
    """Interactive, forkable, work-metered RLVR environment for `navier::barrier`."""

    def __new__(
        cls,
        task: BarrierTask,
        *,
        budget: WorkBudget | None = None,
        allow_startup_probe: bool | None = None,
    ) -> BarrierEnv: ...
    @property
    def task(self) -> BarrierTask: ...
    @property
    def task_id_hex(self) -> str: ...
    @property
    def status(self) -> _EpisodeStatusKind: ...
    @property
    def budget(self) -> WorkBudget: ...
    @property
    def usage(self) -> WorkUsage: ...
    @property
    def remaining(self) -> WorkUsage: ...
    @property
    def counters(self) -> OwnerCounters: ...
    @property
    def best_interval(self) -> tuple[Fraction, Fraction] | None: ...
    @property
    def best_width(self) -> Fraction | None: ...
    def observation(self) -> dict[str, Any]: ...
    def fork(self) -> BarrierEnv: ...
    def submit_pair(
        self,
        upper_deficit: dict[str, Any],
        lower_deficit: dict[str, Any],
    ) -> dict[str, Any]: ...
    def propose_startup(
        self,
        smoothing: _RationalInput | str,
        durations: Iterable[_RationalInput | str],
    ) -> dict[str, Any]: ...
    def finish(self) -> dict[str, Any]: ...
    def grade(self, grader: BarrierWidthGrader | None = None) -> dict[str, Any]: ...

def generate_barrier_task(
    seed: int,
    difficulty: _DifficultyKind | None = None,
) -> dict[str, Any]: ...

def evaluate_barrier_batch(
    items: Iterable[tuple[Any, ...]],
    *,
    max_workers: int | None = None,
    grader: BarrierWidthGrader | None = None,
    allow_startup_probe: bool | None = None,
) -> list[dict[str, Any]]: ...
