from collections.abc import Iterable
from fractions import Fraction
from typing import Literal, NoReturn, final

_BoundaryKind = Literal["periodic", "insulated"]
_UnitSignClaimKind = Literal["nonnegative", "positive", "first_contact"]
_UnitMultiplierKind = Literal["one", "left", "right", "both"]
_BenchmarkKind = Literal[
    "forced_jump", "anisotropic_corner", "two_cell_stopping", "one_cell_radial"
]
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
