"""Exact-arithmetic prompt rendering and strict JSON action parsing for Navier RLVR.

Trust boundaries:
- Raw text payloads are capped at `MAX_JSON_ACTION_BYTES` (1 MiB) before parsing,
  with unpaired UTF-8 surrogates rejected as `ActionParseError("invalid_utf8")`.
- Fenced ```json``` block extraction runs in strict O(n) linear time without
  backtracking regular expressions.
- Floating-point literals and non-standard JSON constants (`NaN`, `Infinity`) are
  rejected unconditionally so exact algebraic/rational certificates never suffer
  silent rounding.
- Direct Python mapping/list inputs are metered against a cumulative per-candidate
  normalization budget (`MAX_NORM_BYTES`, `MAX_NORM_NODES`) so repeated-reference
  object graphs cannot amplify memory before native Rust verification.
- Integer and rational components are capped at `MAX_INT_DIGITS = 4_300` (matching
  CPython's default string-to-int limit) and exact Rust integer/rational bit widths.
"""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
import json
import re
from typing import Any, Literal

from navier import (
    ActionTask,
    BarrierTask,
    FilmTask,
    ObservationTask,
    ResidueSignTask,
    UnitSignTask,
)
from navier._native import UNIT_SIGN_MAX_LEAVES

EnvironmentDomain = Literal[
    "unit_sign", "action", "film", "residue_sign", "observation", "barrier"
]

MAX_JSON_ACTION_BYTES: int = 1_048_576
MAX_JSON_DEPTH: int = 32
MAX_INT_DIGITS: int = 4_300
MAX_PY_RATIONAL_BITS: int = 16_384
MAX_NORM_BYTES: int = 8 * 1024 * 1024
MAX_NORM_NODES: int = 600_000

_I16_MIN, _I16_MAX = -(1 << 15), (1 << 15) - 1
_U32_MAX = (1 << 32) - 1
_I64_MIN, _I64_MAX = -(1 << 63), (1 << 63) - 1
_U64_MAX = (1 << 64) - 1
_I128_MIN, _I128_MAX = -(1 << 127), (1 << 127) - 1

_RATIONAL_STR_RE = re.compile(r"^-?[0-9]+(?:/[1-9][0-9]*)?$")


class ActionParseError(ValueError):
    """Typed parse/schema error raised when an untrusted policy action is invalid."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code


class _NormBudget:
    """Cumulative per-candidate allocation and node budget for Python normalization."""

    __slots__ = ("remaining_bytes", "remaining_nodes")

    def __init__(
        self,
        max_bytes: int = MAX_NORM_BYTES,
        max_nodes: int = MAX_NORM_NODES,
    ) -> None:
        self.remaining_bytes = max_bytes
        self.remaining_nodes = max_nodes

    def charge(self, bytes_cost: int, nodes: int = 1) -> None:
        self.remaining_bytes -= bytes_cost
        self.remaining_nodes -= nodes
        if self.remaining_bytes < 0 or self.remaining_nodes < 0:
            raise ActionParseError(
                "oversized_payload",
                "action payload exceeds cumulative normalization memory/node cap",
            )


def _check_depth(value: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    stack: list[tuple[Any, int]] = [(value, 0)]
    while stack:
        current, depth = stack.pop()
        if depth > max_depth:
            raise ActionParseError("max_depth", f"JSON nesting exceeds depth {max_depth}")
        if isinstance(current, dict):
            for v in current.values():
                if isinstance(v, (dict, list)):
                    stack.append((v, depth + 1))
        elif isinstance(current, list):
            for item in current:
                if isinstance(item, (dict, list)):
                    stack.append((item, depth + 1))


def _parse_int_bounded(token: str) -> int:
    digits = token[1:] if token.startswith("-") else token
    if len(digits) > MAX_INT_DIGITS:
        raise ActionParseError(
            "int_too_large",
            f"integer literal exceeds {MAX_INT_DIGITS} digits",
        )
    try:
        return int(token)
    except ValueError as exc:
        raise ActionParseError(
            "int_too_large",
            f"integer literal exceeds CPython conversion limit: {exc}",
        ) from exc


def _reject_float(_token: str) -> Any:
    raise ActionParseError(
        "float_forbidden",
        "floating-point numbers are forbidden in exact actions; use integers or 'num/den' rationals",
    )


def _reject_constant(_token: str) -> Any:
    raise ActionParseError(
        "invalid_constant",
        "non-standard JSON constants (NaN/Infinity) are forbidden",
    )


def _scan_last_fenced_block(text: str) -> tuple[bool, str]:
    """Linear-time O(n) scanner returning `(found_recognized, body)` for the last
    fenced ```[json] ... ``` block.

    Validates opening fence headers before consuming bodies so inline code spans
    such as ```json``` in prose do not swallow a subsequent real fenced block,
    caches the current line boundary so many inline spans on one long line stay
    strictly O(n), and preserves an empty final recognized block instead of
    falling back to an earlier draft.
    """
    n = len(text)
    pos = 0
    nl_idx = -1
    found_recognized = False
    last_body = ""
    while pos < n:
        open_idx = text.find("```", pos)
        if open_idx < 0:
            break
        header_start = open_idx + 3
        if nl_idx < header_start:
            nl_idx = text.find("\n", header_start)
            if nl_idx < 0:
                break
        inline_close = text.find("```", header_start, nl_idx)
        if inline_close >= 0:
            # Inline code span on a single line (e.g. ```json``` in prose); skip it
            # while reusing the cached `nl_idx` for strict O(n) single-pass scanning.
            pos = inline_close + 3
            continue
        header = text[header_start:nl_idx].strip(" \t\r").lower()
        body_start = nl_idx + 1
        close_idx = text.find("```", body_start)
        if close_idx < 0:
            break
        if header in ("", "json"):
            found_recognized = True
            last_body = text[body_start:close_idx].strip()
        pos = close_idx + 3
    return (found_recognized, last_body)


def extract_json_payload(text: str) -> str:
    """Extract a JSON payload from raw text or the last fenced ```json``` block in O(n)."""
    if not isinstance(text, str):
        raise ActionParseError("invalid_type", "completion must be a str")
    if len(text) > MAX_JSON_ACTION_BYTES:
        raise ActionParseError(
            "oversized",
            f"completion exceeds {MAX_JSON_ACTION_BYTES} byte cap",
        )
    try:
        encoded_len = len(text.encode("utf-8"))
    except UnicodeEncodeError as exc:
        raise ActionParseError("invalid_utf8", "completion contains invalid UTF-8 surrogate") from exc
    if encoded_len > MAX_JSON_ACTION_BYTES:
        raise ActionParseError(
            "oversized",
            f"completion exceeds {MAX_JSON_ACTION_BYTES} byte cap",
        )
    stripped = text.strip()
    if not stripped:
        raise ActionParseError("empty", "completion is empty")
    if stripped[0] in "{[":
        return stripped
    found, body = _scan_last_fenced_block(stripped)
    if not found:
        raise ActionParseError("no_json_block", "no JSON object/array or fenced ```json``` block found")
    if not body:
        raise ActionParseError("empty", "last fenced JSON block is empty")
    return body


def parse_exact_json(text: str) -> Any:
    """Parse exact JSON rejecting floats, NaN/Infinity, oversized ints, and deep nesting."""
    raw = extract_json_payload(text)
    try:
        parsed = json.loads(
            raw,
            parse_int=_parse_int_bounded,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
        )
    except ActionParseError:
        raise
    except RecursionError as exc:
        raise ActionParseError("max_depth", f"JSON nesting exceeds depth {MAX_JSON_DEPTH}") from exc
    except json.JSONDecodeError as exc:
        raise ActionParseError("invalid_json", f"malformed JSON: {exc.msg}") from exc
    _check_depth(parsed)
    return parsed


def _req_exact_int(
    value: Any,
    field: str,
    lo: int = _I128_MIN,
    hi: int = _I128_MAX,
) -> int:
    if type(value) is not int:
        raise ActionParseError("invalid_field", f"{field} must be an exact int")
    if value < lo or value > hi:
        raise ActionParseError("out_of_range", f"{field} out of range [{lo}, {hi}]")
    return value


def _req_int_list(
    value: Any,
    field: str,
    max_len: int,
    budget: _NormBudget,
    lo: int = _I128_MIN,
    hi: int = _I128_MAX,
    elem_bytes: int = 16,
) -> list[int]:
    if not isinstance(value, (list, tuple)):
        raise ActionParseError("invalid_field", f"{field} must be a list of ints")
    n = len(value)
    if n > max_len:
        raise ActionParseError("oversized_field", f"{field} exceeds maximum length {max_len}")
    budget.charge(32 + n * elem_bytes, 1 + n)
    return [_req_exact_int(v, f"{field}[{i}]", lo, hi) for i, v in enumerate(value)]


def _req_pair_int(
    value: Any,
    field: str,
    budget: _NormBudget,
    lo0: int = 0,
    hi0: int = _U64_MAX,
    lo1: int = 0,
    hi1: int = _U64_MAX,
) -> tuple[int, int]:
    if not isinstance(value, (list, tuple)) or len(value) != 2:
        raise ActionParseError("invalid_field", f"{field} must be a 2-element int list/tuple")
    budget.charge(24, 1)
    return (
        _req_exact_int(value[0], f"{field}[0]", lo0, hi0),
        _req_exact_int(value[1], f"{field}[1]", lo1, hi1),
    )


def _req_str(value: Any, field: str, allowed: tuple[str, ...]) -> str:
    if type(value) is not str:
        raise ActionParseError("invalid_field", f"{field} must be an exact str")
    if value not in allowed:
        raise ActionParseError("invalid_field", f"{field} must be one of {allowed}")
    return value


def _check_rational_bits(frac: Fraction, field: str, budget: _NormBudget) -> Fraction:
    nb = frac.numerator.bit_length()
    db = frac.denominator.bit_length()
    if nb > MAX_PY_RATIONAL_BITS or db > MAX_PY_RATIONAL_BITS:
        raise ActionParseError(
            "out_of_range",
            f"{field} exceeds {MAX_PY_RATIONAL_BITS}-bit rational cap",
        )
    budget.charge(64 + ((nb + db) // 8), 1)
    return frac


def _req_rational(value: Any, field: str, budget: _NormBudget) -> Fraction:
    if type(value) is int:
        if value.bit_length() > MAX_PY_RATIONAL_BITS:
            raise ActionParseError("out_of_range", f"{field} exceeds {MAX_PY_RATIONAL_BITS}-bit cap")
        return _check_rational_bits(Fraction(value, 1), field, budget)
    if type(value) is Fraction:
        return _check_rational_bits(value, field, budget)
    if type(value) is str:
        if len(value) > MAX_INT_DIGITS * 2 + 2 or not _RATIONAL_STR_RE.match(value):
            raise ActionParseError(
                "invalid_rational",
                f"{field} string must match integer or 'num/den' with positive denominator",
            )
        if "/" in value:
            num_s, den_s = value.split("/", 1)
            return _check_rational_bits(
                Fraction(_parse_int_bounded(num_s), _parse_int_bounded(den_s)), field, budget
            )
        return _check_rational_bits(Fraction(_parse_int_bounded(value), 1), field, budget)
    if isinstance(value, (list, tuple)) and len(value) == 2:
        if type(value[0]) is not int or type(value[1]) is not int:
            raise ActionParseError("invalid_rational", f"{field} pair must contain exact ints")
        if value[1] <= 0:
            raise ActionParseError("invalid_rational", f"{field} denominator must be positive")
        if (
            value[0].bit_length() > MAX_PY_RATIONAL_BITS
            or value[1].bit_length() > MAX_PY_RATIONAL_BITS
        ):
            raise ActionParseError(
                "out_of_range",
                f"{field} exceeds {MAX_PY_RATIONAL_BITS}-bit rational cap",
            )
        return _check_rational_bits(Fraction(value[0], value[1]), field, budget)
    raise ActionParseError(
        "invalid_rational",
        f"{field} must be an exact int, 'num/den' str, Fraction, or [num, den]",
    )


def _req_dict(value: Any, field: str) -> Mapping[str, Any]:
    if not isinstance(value, Mapping):
        raise ActionParseError("invalid_schema", f"{field} must be a JSON object")
    return value


def _require_key(obj: Mapping[str, Any], key: str, ctx: str) -> Any:
    if key not in obj:
        raise ActionParseError("missing_field", f"{ctx} missing required field '{key}'")
    return obj[key]


def _normalize_sign_evidence(obj: Any, field: str, budget: _NormBudget) -> dict[str, Any]:
    budget.charge(96, 1)
    d = _req_dict(obj, field)
    kind = _req_str(_require_key(d, "kind", field), f"{field}.kind", ("subdivision", "weighted"))
    scale_lo, scale_hi = (0, _U64_MAX) if kind == "subdivision" else (_I128_MIN, _I128_MAX)
    out: dict[str, Any] = {
        "kind": kind,
        "scale": _req_exact_int(_require_key(d, "scale", field), f"{field}.scale", scale_lo, scale_hi),
        "left_order": _req_exact_int(d.get("left_order", 0), f"{field}.left_order", 0, 32),
        "right_order": _req_exact_int(d.get("right_order", 0), f"{field}.right_order", 0, 32),
        "root": _req_int_list(_require_key(d, "root", field), f"{field}.root", 33, budget),
    }
    if kind == "subdivision":
        out["factor"] = _req_int_list(_require_key(d, "factor", field), f"{field}.factor", 33, budget)
        raw_leaves = _require_key(d, "leaves", field)
        if not isinstance(raw_leaves, (list, tuple)) or len(raw_leaves) > UNIT_SIGN_MAX_LEAVES:
            raise ActionParseError(
                "invalid_field",
                f"{field}.leaves must be a list of <= {UNIT_SIGN_MAX_LEAVES} pairs",
            )
        out["leaves"] = [
            _req_pair_int(it, f"{field}.leaves[{i}]", budget, 0, _U32_MAX, 0, _U64_MAX)
            for i, it in enumerate(raw_leaves)
        ]
    else:
        out["offset"] = _req_exact_int(_require_key(d, "offset", field), f"{field}.offset")
        raw_terms = _require_key(d, "terms", field)
        if not isinstance(raw_terms, (list, tuple)) or len(raw_terms) > 256:
            raise ActionParseError("invalid_field", f"{field}.terms must be a list of <= 256 items")
        # Mirror native packed UnitSquareTerm storage (560 bytes per term).
        budget.charge(len(raw_terms) * 560, len(raw_terms))
        terms = []
        for i, item in enumerate(raw_terms):
            td = _req_dict(item, f"{field}.terms[{i}]")
            terms.append(
                {
                    "multiplier": _req_str(
                        _require_key(td, "multiplier", f"{field}.terms[{i}]"),
                        f"{field}.terms[{i}].multiplier",
                        ("one", "left", "right", "both"),
                    ),
                    "weight": _req_exact_int(
                        _require_key(td, "weight", f"{field}.terms[{i}]"),
                        f"{field}.terms[{i}].weight",
                    ),
                    "square": _req_int_list(
                        _require_key(td, "square", f"{field}.terms[{i}]"),
                        f"{field}.terms[{i}].square",
                        33,
                        budget,
                    ),
                }
            )
        out["terms"] = terms
    return out


def _normalize_poly(obj: Any, field: str, budget: _NormBudget) -> list[Fraction]:
    if not isinstance(obj, (list, tuple)) or len(obj) > 33:
        raise ActionParseError("invalid_field", f"{field} must be a polynomial list of <= 33 rationals")
    budget.charge(24 + len(obj) * 48, 1)
    return [_req_rational(c, f"{field}[{i}]", budget) for i, c in enumerate(obj)]


def _normalize_poly_pair(obj: Any, field: str, budget: _NormBudget) -> list[list[Fraction]]:
    if not isinstance(obj, (list, tuple)) or len(obj) != 2:
        raise ActionParseError("invalid_field", f"{field} must contain exactly 2 polynomials")
    budget.charge(48, 1)
    return [
        _normalize_poly(obj[0], f"{field}[0]", budget),
        _normalize_poly(obj[1], f"{field}[1]", budget),
    ]


def _normalize_dual_cert(obj: Any, field: str, budget: _NormBudget) -> dict[str, Any]:
    d = _req_dict(obj, field)
    cut = _req_exact_int(_require_key(d, "cut", field), f"{field}.cut", 0, 128)
    raw_pieces = _require_key(d, "pieces", field)
    if not isinstance(raw_pieces, (list, tuple)) or len(raw_pieces) > 128:
        raise ActionParseError("invalid_field", f"{field}.pieces must be a list of <= 128 pieces")
    budget.charge(64 + len(raw_pieces) * 512, 1 + len(raw_pieces))
    pieces = []
    for i, item in enumerate(raw_pieces):
        pd = _req_dict(item, f"{field}.pieces[{i}]")
        raw_tests = _require_key(pd, "tests", f"{field}.pieces[{i}]")
        if not isinstance(raw_tests, (list, tuple)) or len(raw_tests) > 64:
            raise ActionParseError("invalid_field", f"{field}.pieces[{i}].tests must be a list of <= 64")
        raw_rate = _require_key(pd, "rate_evidence", f"{field}.pieces[{i}]")
        if not isinstance(raw_rate, (list, tuple)) or len(raw_rate) != 2:
            raise ActionParseError("invalid_field", f"{field}.pieces[{i}].rate_evidence must have length 2")
        raw_vtx = _require_key(pd, "vertex_evidence", f"{field}.pieces[{i}]")
        if not isinstance(raw_vtx, (list, tuple)) or len(raw_vtx) > 256:
            raise ActionParseError("oversized_field", f"{field}.pieces[{i}].vertex_evidence exceeds 256")
        pieces.append(
            {
                "stop": _req_rational(
                    _require_key(pd, "stop", f"{field}.pieces[{i}]"), f"{field}.pieces[{i}].stop", budget
                ),
                "costate": _normalize_poly_pair(
                    _require_key(pd, "costate", f"{field}.pieces[{i}]"),
                    f"{field}.pieces[{i}].costate",
                    budget,
                ),
                "tests": [
                    _normalize_poly_pair(t, f"{field}.pieces[{i}].tests[{j}]", budget)
                    for j, t in enumerate(raw_tests)
                ],
                "envelope": _normalize_poly(
                    _require_key(pd, "envelope", f"{field}.pieces[{i}]"),
                    f"{field}.pieces[{i}].envelope",
                    budget,
                ),
                "rate_evidence": [
                    _normalize_sign_evidence(raw_rate[0], f"{field}.pieces[{i}].rate_evidence[0]", budget),
                    _normalize_sign_evidence(raw_rate[1], f"{field}.pieces[{i}].rate_evidence[1]", budget),
                ],
                "vertex_evidence": [
                    _normalize_sign_evidence(v, f"{field}.pieces[{i}].vertex_evidence[{j}]", budget)
                    for j, v in enumerate(raw_vtx)
                ],
            }
        )
    return {"cut": cut, "pieces": pieces}


def _normalize_primal_witness(obj: Any, field: str, budget: _NormBudget) -> dict[str, Any]:
    d = _req_dict(obj, field)
    cut = _req_exact_int(_require_key(d, "cut", field), f"{field}.cut", 0, 128)
    raw_pieces = _require_key(d, "pieces", field)
    if not isinstance(raw_pieces, (list, tuple)) or len(raw_pieces) > 128:
        raise ActionParseError("invalid_field", f"{field}.pieces must be a list of <= 128 pieces")
    budget.charge(64 + len(raw_pieces) * 512, 1 + len(raw_pieces))
    pieces = []
    # Match native `py/src/env/action_env.rs` limits: hull <= 256, mass_pos/upper <= 64.
    ev_caps = (
        ("hull_evidence", 256),
        ("mass_pos_evidence", 64),
        ("upper_evidence", 64),
    )
    for i, item in enumerate(raw_pieces):
        pd = _req_dict(item, f"{field}.pieces[{i}]")
        raw_upper = _require_key(pd, "term_upper", f"{field}.pieces[{i}]")
        if not isinstance(raw_upper, (list, tuple)) or len(raw_upper) > 64:
            raise ActionParseError("oversized_field", f"{field}.pieces[{i}].term_upper exceeds 64")
        raw_rate = _require_key(pd, "rate_evidence", f"{field}.pieces[{i}]")
        if not isinstance(raw_rate, (list, tuple)) or len(raw_rate) != 2:
            raise ActionParseError("invalid_field", f"{field}.pieces[{i}].rate_evidence must have length 2")
        ev_lists: dict[str, list[dict[str, Any]]] = {}
        for ev_key, ev_cap in ev_caps:
            raw_ev = _require_key(pd, ev_key, f"{field}.pieces[{i}]")
            if not isinstance(raw_ev, (list, tuple)) or len(raw_ev) > ev_cap:
                raise ActionParseError(
                    "oversized_field", f"{field}.pieces[{i}].{ev_key} exceeds cap {ev_cap}"
                )
            ev_lists[ev_key] = [
                _normalize_sign_evidence(v, f"{field}.pieces[{i}].{ev_key}[{j}]", budget)
                for j, v in enumerate(raw_ev)
            ]
        pieces.append(
            {
                "stop": _req_rational(
                    _require_key(pd, "stop", f"{field}.pieces[{i}]"), f"{field}.pieces[{i}].stop", budget
                ),
                "path": _normalize_poly_pair(
                    _require_key(pd, "path", f"{field}.pieces[{i}]"), f"{field}.pieces[{i}].path", budget
                ),
                "term_upper": [
                    _normalize_poly(u, f"{field}.pieces[{i}].term_upper[{j}]", budget)
                    for j, u in enumerate(raw_upper)
                ],
                "rate_evidence": [
                    _normalize_sign_evidence(raw_rate[0], f"{field}.pieces[{i}].rate_evidence[0]", budget),
                    _normalize_sign_evidence(raw_rate[1], f"{field}.pieces[{i}].rate_evidence[1]", budget),
                ],
                **ev_lists,
            }
        )
    return {"cut": cut, "pieces": pieces}


def _req_scalar(obj: Any, field: str, budget: _NormBudget) -> Fraction:
    val = _req_rational(obj, field, budget)
    if not (_I64_MIN <= val.numerator <= _I64_MAX) or not (1 <= val.denominator <= _U64_MAX):
        raise ActionParseError("out_of_range", f"{field} must fit exact i64/u64 Scalar")
    return val


def _normalize_barrier_proposal(obj: Any, field: str, budget: _NormBudget) -> dict[str, Any]:
    d = _req_dict(obj, field)
    budget.charge(128, 1)
    initial_radius = _req_scalar(
        _require_key(d, "initial_radius", field), f"{field}.initial_radius", budget
    )
    if initial_radius <= 0:
        raise ActionParseError("out_of_range", f"{field}.initial_radius must be > 0")
    raw_mesh = _require_key(d, "mesh", field)
    if not isinstance(raw_mesh, (list, tuple)) or not (2 <= len(raw_mesh) <= 33):
        raise ActionParseError("invalid_field", f"{field}.mesh must contain 2..=33 breaks")
    mesh = [_req_scalar(b, f"{field}.mesh[{i}]", budget) for i, b in enumerate(raw_mesh)]
    if mesh[0] != 0 or mesh[-1] != 1 or any(mesh[i] >= mesh[i + 1] for i in range(len(mesh) - 1)):
        raise ActionParseError(
            "invalid_field", f"{field}.mesh must strictly increase from 0 to 1"
        )
    expected_patches = len(mesh) - 1

    raw_slabs = _require_key(d, "slabs", field)
    if not isinstance(raw_slabs, (list, tuple)) or not (1 <= len(raw_slabs) <= 32):
        raise ActionParseError("invalid_field", f"{field}.slabs must contain 1..=32 slabs")
    slabs = []
    for si, slab_obj in enumerate(raw_slabs):
        sctx = f"{field}.slabs[{si}]"
        sd = _req_dict(slab_obj, sctx)
        budget.charge(64, 1)
        duration = _req_scalar(_require_key(sd, "duration", sctx), f"{sctx}.duration", budget)
        if duration <= 0:
            raise ActionParseError("out_of_range", f"{sctx}.duration must be > 0")
        end_radius = _req_scalar(_require_key(sd, "end_radius", sctx), f"{sctx}.end_radius", budget)
        if end_radius <= 0:
            raise ActionParseError("out_of_range", f"{sctx}.end_radius must be > 0")
        raw_patches = _require_key(sd, "patches", sctx)
        if not isinstance(raw_patches, (list, tuple)) or len(raw_patches) != expected_patches:
            raise ActionParseError(
                "invalid_field",
                f"{sctx}.patches must have length {expected_patches} matching mesh",
            )
        patches = []
        for pi, p_obj in enumerate(raw_patches):
            pctx = f"{sctx}.patches[{pi}]"
            if not isinstance(p_obj, (list, tuple)) or len(p_obj) != 4:
                raise ActionParseError("invalid_field", f"{pctx} must be a 4x4 matrix")
            budget.charge(256, 1)
            matrix = []
            for ri, row in enumerate(p_obj):
                if not isinstance(row, (list, tuple)) or len(row) != 4:
                    raise ActionParseError("invalid_field", f"{pctx}[{ri}] must have length 4")
                matrix.append(
                    [_req_scalar(cell, f"{pctx}[{ri}][{ci}]", budget) for ci, cell in enumerate(row)]
                )
            patches.append(matrix)
        slabs.append({"duration": duration, "end_radius": end_radius, "patches": patches})
    return {"initial_radius": initial_radius, "mesh": mesh, "slabs": slabs}


def _normalize_barrier_step(obj: Any, field: str, budget: _NormBudget) -> dict[str, Any]:
    budget.charge(64, 1)
    d = _req_dict(obj, field)
    if "kind" not in d and "upper_deficit" in d and "lower_deficit" in d:
        kind = "submit_pair"
    else:
        kind = _req_str(
            _require_key(d, "kind", field),
            f"{field}.kind",
            ("submit_pair", "propose_startup", "finish"),
        )
    if kind == "submit_pair":
        return {
            "kind": "submit_pair",
            "upper_deficit": _normalize_barrier_proposal(
                _require_key(d, "upper_deficit", field), f"{field}.upper_deficit", budget
            ),
            "lower_deficit": _normalize_barrier_proposal(
                _require_key(d, "lower_deficit", field), f"{field}.lower_deficit", budget
            ),
        }
    if kind == "propose_startup":
        smoothing = _req_scalar(_require_key(d, "smoothing", field), f"{field}.smoothing", budget)
        if smoothing <= 0:
            raise ActionParseError("out_of_range", f"{field}.smoothing must be > 0")
        raw_durs = _require_key(d, "durations", field)
        if not isinstance(raw_durs, (list, tuple)) or not (1 <= len(raw_durs) <= 32):
            raise ActionParseError("invalid_field", f"{field}.durations must contain 1..=32 scalars")
        durs = [_req_scalar(v, f"{field}.durations[{i}]", budget) for i, v in enumerate(raw_durs)]
        if any(v <= 0 for v in durs):
            raise ActionParseError("out_of_range", f"{field}.durations entries must be > 0")
        return {"kind": "propose_startup", "smoothing": smoothing, "durations": durs}
    return {"kind": "finish"}


def _normalize_action_step(obj: Any, field: str, budget: _NormBudget) -> dict[str, Any]:
    budget.charge(64, 1)
    d = _req_dict(obj, field)
    kind = _req_str(_require_key(d, "kind", field), f"{field}.kind", ("dual", "primal", "finish"))
    if kind == "dual":
        return {
            "kind": "dual",
            "certificate": _normalize_dual_cert(
                _require_key(d, "certificate", field), f"{field}.certificate", budget
            ),
        }
    if kind == "primal":
        return {
            "kind": "primal",
            "witness": _normalize_primal_witness(
                _require_key(d, "witness", field), f"{field}.witness", budget
            ),
        }
    return {"kind": "finish"}


def parse_action(
    domain: EnvironmentDomain,
    payload: str | Mapping[str, Any] | list[Any],
) -> Any:
    """Strictly parse and normalize a policy completion or dict into a native Navier action.

    Return conventions (matching native batch verifiers):
    - `unit_sign`: single normalized action `dict`
    - `action`: `list[dict]` of normalized `dual`/`primal`/`finish` steps
    - `film`: `list[int]` of `wind_drift` actions
    - `residue_sign`: `dict` with `claimed_sign`, `scale`, `schedule`
    - `observation`: `dict` with Poisson + conic block witness fields
    """
    data = parse_exact_json(payload) if isinstance(payload, str) else payload
    budget = _NormBudget()

    if domain == "unit_sign":
        d = _req_dict(data, "unit_sign_action")
        kind = _req_str(
            _require_key(d, "kind", "unit_sign_action"),
            "kind",
            ("subdivision", "weighted", "point_refutation", "bracket_refutation", "probe_leaves"),
        )
        if kind in ("subdivision", "weighted"):
            return _normalize_sign_evidence(d, "unit_sign_action", budget)
        if kind == "point_refutation":
            return {
                "kind": "point_refutation",
                "numerator": _req_exact_int(
                    _require_key(d, "numerator", "point_refutation"), "numerator", 0, _U64_MAX
                ),
                "denominator": _req_exact_int(
                    _require_key(d, "denominator", "point_refutation"), "denominator", 0, _U64_MAX
                ),
            }
        if kind == "bracket_refutation":
            return {
                "kind": "bracket_refutation",
                "scale": _req_exact_int(
                    _require_key(d, "scale", "bracket_refutation"), "scale", 0, _U64_MAX
                ),
                "divisor": _req_int_list(
                    _require_key(d, "divisor", "bracket_refutation"), "divisor", 33, budget
                ),
                "cofactor": _req_int_list(
                    _require_key(d, "cofactor", "bracket_refutation"), "cofactor", 33, budget
                ),
                "low": _req_pair_int(
                    _require_key(d, "low", "bracket_refutation"), "low", budget, 0, _U64_MAX, 0, _U64_MAX
                ),
                "high": _req_pair_int(
                    _require_key(d, "high", "bracket_refutation"), "high", budget, 0, _U64_MAX, 0, _U64_MAX
                ),
            }
        return {
            "kind": "probe_leaves",
            "factor": _req_int_list(_require_key(d, "factor", "probe_leaves"), "factor", 33, budget),
            "max_depth": _req_exact_int(d.get("max_depth", 20), "max_depth", 0, _U32_MAX),
            "max_leaves": _req_exact_int(
                d.get("max_leaves", 256), "max_leaves", 0, UNIT_SIGN_MAX_LEAVES
            ),
        }

    if domain == "action":
        if isinstance(data, Mapping) and "steps" in data:
            raw_steps = data["steps"]
        elif isinstance(data, Mapping) and "kind" in data:
            raw_steps = [data]
        elif isinstance(data, (list, tuple)):
            raw_steps = data
        else:
            raise ActionParseError(
                "invalid_schema",
                "action payload must be a step dict, {'steps': [...]}, or a list of step dicts",
            )
        if not isinstance(raw_steps, (list, tuple)) or len(raw_steps) > 256:
            raise ActionParseError("oversized_field", "action steps must be a list of <= 256 steps")
        return [_normalize_action_step(s, f"steps[{i}]", budget) for i, s in enumerate(raw_steps)]

    if domain == "film":
        if isinstance(data, Mapping):
            raw_drifts = _require_key(data, "wind_drifts", "film_action")
        elif isinstance(data, (list, tuple)):
            raw_drifts = data
        else:
            raise ActionParseError(
                "invalid_schema",
                "film payload must be a list of wind_drift ints or {'wind_drifts': [...]}",
            )
        return _req_int_list(raw_drifts, "wind_drifts", 4096, budget, _I16_MIN, _I16_MAX, elem_bytes=2)

    if domain == "residue_sign":
        d = _req_dict(data, "residue_sign_action")
        claimed_sign = _req_str(
            _require_key(d, "claimed_sign", "residue_sign_action"),
            "claimed_sign",
            ("negative", "zero", "positive"),
        )
        raw_scale = _require_key(d, "scale", "residue_sign_action")
        if type(raw_scale) is str:
            scale: str | int = _req_str(raw_scale, "scale", ("product",))
        else:
            scale = _req_exact_int(raw_scale, "scale", 1, _U64_MAX)
        raw_sched = _require_key(d, "schedule", "residue_sign_action")
        if not isinstance(raw_sched, (list, tuple)) or len(raw_sched) > 64:
            raise ActionParseError("invalid_field", "schedule must be a list of <= 64 [mod, inv] pairs")
        schedule = [
            _req_pair_int(it, f"schedule[{i}]", budget, 0, _U64_MAX, 0, _U64_MAX)
            for i, it in enumerate(raw_sched)
        ]
        return {
            "claimed_sign": claimed_sign,
            "scale": scale,
            "schedule": schedule,
        }

    if domain == "observation":
        d = _req_dict(data, "observation_action")
        return {
            "witness_scale": _req_exact_int(_require_key(d, "witness_scale", "observation"), "witness_scale"),
            "primal": _req_int_list(_require_key(d, "primal", "observation"), "primal", 128, budget),
            "dual": _req_int_list(_require_key(d, "dual", "observation"), "dual", 128, budget),
            "entry_time": _req_exact_int(_require_key(d, "entry_time", "observation"), "entry_time", 0, 128),
            "period": _req_exact_int(_require_key(d, "period", "observation"), "period", 0, 128),
            "prefix": _req_int_list(_require_key(d, "prefix", "observation"), "prefix", 16_512, budget),
            "trajectories": _req_int_list(
                _require_key(d, "trajectories", "observation"), "trajectories", 528_384, budget
            ),
            "heights": _req_int_list(_require_key(d, "heights", "observation"), "heights", 32, budget),
            "coefficient_denominator": _req_exact_int(
                _require_key(d, "coefficient_denominator", "observation"), "coefficient_denominator"
            ),
            "entry_weights": _req_int_list(
                _require_key(d, "entry_weights", "observation"), "entry_weights", 32, budget
            ),
            "block_weights": _req_int_list(
                _require_key(d, "block_weights", "observation"), "block_weights", 1024, budget
            ),
        }

    if domain == "barrier":
        if isinstance(data, Mapping) and "steps" in data:
            raw_steps = data["steps"]
        elif isinstance(data, Mapping) and (
            "kind" in data or ("upper_deficit" in data and "lower_deficit" in data)
        ):
            raw_steps = [data]
        elif isinstance(data, (list, tuple)):
            raw_steps = data
        else:
            raise ActionParseError(
                "invalid_schema",
                "barrier payload must be a step dict, pair dict, {'steps': [...]}, or list of steps",
            )
        if not isinstance(raw_steps, (list, tuple)) or len(raw_steps) > 64:
            raise ActionParseError("oversized_field", "barrier steps must be a list of <= 64 steps")
        return [_normalize_barrier_step(s, f"steps[{i}]", budget) for i, s in enumerate(raw_steps)]

    raise ActionParseError("unknown_domain", f"unknown domain {domain!r}")


def _fmt_frac(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def _fmt_pts(pts: list[tuple[Fraction, Fraction]]) -> list[list[str]]:
    return [[_fmt_frac(x), _fmt_frac(y)] for x, y in pts]


def render_task_prompt(
    domain: EnvironmentDomain,
    task: UnitSignTask | ActionTask | FilmTask | ResidueSignTask | ObservationTask | BarrierTask,
    *,
    interactive: bool = False,
    allow_probe: bool = True,
) -> str:
    """Render a deterministic, self-contained exact prompt and JSON action schema."""
    if domain == "unit_sign" and isinstance(task, UnitSignTask):
        probe_hint = (
            " You may also probe dyadic leaves first with {'kind': 'probe_leaves', "
            "'factor': [...], 'max_depth': 16, 'max_leaves': 256}."
            if interactive and allow_probe
            else ""
        )
        return (
            f"Domain: unit_sign\n"
            f"Claim: {task.claim} on u in [0, 1]\n"
            f"Ascending integer coefficients p(u) = sum c_k u^k: {task.coeffs}\n"
            f"Respond with a ```json``` object whose 'kind' is one of "
            f"'subdivision', 'weighted', 'point_refutation', or 'bracket_refutation'.{probe_hint}"
        )
    if domain == "action" and isinstance(task, ActionTask):
        model = task.to_dict()
        terms_desc = [
            {
                "s11": _fmt_frac(t["s11"]),
                "s12": _fmt_frac(t["s12"]),
                "s22": _fmt_frac(t["s22"]),
                "base": _fmt_frac(t["base"]),
                "slope": [_fmt_frac(t["slope"][0]), _fmt_frac(t["slope"][1])],
            }
            for t in model["terms"]
        ]
        target = _fmt_frac(task.target_gap) if task.target_gap is not None else "none"
        return (
            f"Domain: action (exact optimal-control duality bracket)\n"
            f"Target gap: {target}\n"
            f"Start: {[_fmt_frac(x) for x in model['start']]}, "
            f"Finish: {[_fmt_frac(x) for x in model['finish']]}\n"
            f"Contact: {_fmt_frac(model['contact'])}, Horizon: {_fmt_frac(model['horizon'])}\n"
            f"First slab vertices: {json.dumps(_fmt_pts(model['first']))}\n"
            f"Second slab vertices: {json.dumps(_fmt_pts(model['second']))}\n"
            f"Touch contact vertices: {json.dumps(_fmt_pts(model['touch']))}\n"
            f"Terms: {json.dumps(terms_desc)}\n"
            f"Respond with a ```json``` list of steps ({{'kind': 'dual'|'primal'|'finish', ...}}) "
            f"using integers or 'num/den' strings for exact rationals."
        )
    if domain == "film" and isinstance(task, FilmTask):
        interactive_hint = (
            " In interactive mode you may also submit one tick at a time via "
            "{'kind': 'step', 'wind_drift': int}"
            + (
                " or perform a speculative lookahead via {'kind': 'probe', 'wind_drift': int}."
                if allow_probe
                else "."
            )
            if interactive
            else ""
        )
        return (
            f"Domain: film (exact integer-conserved physical control)\n"
            f"Pane dimensions: {task.pane_dimensions}, Pane pitch: {task.pane_pitch}, "
            f"Horizon ticks: {task.horizon_ticks}\n"
            f"Rain seed: {task.rain_seed}\n"
            f"Allowed wind_drift bounds: {task.wind_bounds}\n"
            f"Per-tick budget: {json.dumps(task.per_tick_budget, sort_keys=True)}\n"
            f"Physical law: {json.dumps(task.law, sort_keys=True)}\n"
            f"Goal: {json.dumps(task.goal, sort_keys=True)}\n"
            f"Respond with a ```json``` object {{'wind_drifts': [int, ...]}} of exact length "
            f"{task.horizon_ticks} with every drift inside {task.wind_bounds}.{interactive_hint}"
        )
    if domain == "residue_sign" and isinstance(task, ResidueSignTask):
        terms_str = ", ".join(f"{n}/{d}" for n, d in task.terms)
        cn, cd = task.candidate
        return (
            f"Domain: residue_sign (exact CRT rational sign certification)\n"
            f"Determine the exact sign of sum(terms) - candidate:\n"
            f"Terms ({task.term_count}): [{terms_str}]\n"
            f"Candidate: {cn}/{cd}\n"
            f"Respond with a ```json``` object {{'claimed_sign': 'negative'|'zero'|'positive', "
            f"'scale': 'product'|int, 'schedule': [[modulus, cofactor_inverse], ...]}}."
        )
    if domain == "observation" and isinstance(task, ObservationTask):
        return (
            f"Domain: observation (exact stationary Markov-chain variance certification)\n"
            f"States: {task.state_count}, Transition denominator: {task.transition_denominator}\n"
            f"Stationary masses (sum={task.mass_sum}): {task.masses}\n"
            f"Edges (source, target, weight): {task.edges}\n"
            f"Residual (denominator={task.residual_denominator}): {task.residual}\n"
            f"Respond with a ```json``` object containing 'witness_scale', 'primal', 'dual', "
            f"'entry_time', 'period', 'prefix', 'trajectories', 'heights', "
            f"'coefficient_denominator', 'entry_weights', and 'block_weights'."
        )
    if domain == "barrier" and isinstance(task, BarrierTask):
        params = task.parameters
        b = params["boundary"]
        b_str = (
            "closed"
            if b["kind"] == "closed"
            else f"controlled(concentration={_fmt_frac(b['concentration'])})"
        )
        obs_desc = [
            {
                "outer_radius": _fmt_frac(o["outer_radius"]),
                "amount_lower": _fmt_frac(o["amount_lower"]),
                "amount_upper": _fmt_frac(o["amount_upper"]),
            }
            for o in task.observations
        ]
        target = _fmt_frac(task.target_width) if task.target_width is not None else "none"
        probe_hint = (
            " You may also probe an ordered startup pair via "
            "{'kind': 'propose_startup', 'smoothing': r, 'durations': [r, ...]}."
            if interactive and allow_probe
            else ""
        )
        return (
            f"Domain: barrier (exact moving-sphere PDE cumulative barrier enclosure)\n"
            f"Parameters: epsilon={_fmt_frac(params['epsilon'])}, "
            f"kappa={_fmt_frac(params['kappa'])}, "
            f"outer_radius={_fmt_frac(params['outer_radius'])}, "
            f"minimum_radius={_fmt_frac(params['minimum_radius'])}, boundary={b_str}\n"
            f"Shell observations: {json.dumps(obs_desc)}\n"
            f"Horizon: {_fmt_frac(task.horizon)}, Target width: {target}\n"
            f"Fallback release interval: [{_fmt_frac(task.fallback_lower)}, "
            f"{_fmt_frac(task.fallback_upper)}] (width {_fmt_frac(task.fallback_width)})\n"
            f"Respond with a ```json``` step or list of steps: "
            f"{{'kind': 'submit_pair', 'upper_deficit': PROPOSAL, 'lower_deficit': PROPOSAL}} "
            f"or {{'kind': 'finish'}}, where each PROPOSAL is "
            f"{{'initial_radius': r, 'mesh': [0, ..., 1], 'slabs': "
            f"[{{'duration': r, 'end_radius': r, 'patches': [M_0, ...]}}]}} "
            f"(mesh has 2..=33 strictly increasing rationals from 0 to 1; 1..=32 positive-duration "
            f"slabs summing to horizon with positive end_radius and len(patches) == len(mesh) - 1; "
            f"each patch M_p is a 4x4 matrix where M_p[i][j] multiplies local_time^i * local_space^j; "
            f"all rationals are exact integers or 'num/den' strings).{probe_hint}"
        )
    raise TypeError(f"task type {type(task).__name__} does not match domain {domain!r}")


def _feedback_json_default(value: Any) -> Any:
    if isinstance(value, Fraction):
        return _fmt_frac(value)
    if hasattr(value, "depth") and hasattr(value, "index"):
        return [value.depth, value.index]
    return str(value)


def format_step_feedback(domain: EnvironmentDomain, step_outcome: Mapping[str, Any]) -> str:
    """Format a verified environment step outcome into compact structured feedback."""
    outcome = step_outcome.get("outcome", "unknown")
    status = step_outcome.get("status", "unknown")
    refusal = step_outcome.get("refusal")
    rem = step_outcome.get("remaining")
    rem_str = (
        f"remaining(read_words={rem.read_words}, rounds={rem.rounds}, actions={rem.actions})"
        if rem is not None
        else "remaining(unknown)"
    )
    if refusal is not None:
        return (
            f"[{domain}] outcome={outcome} status={status} "
            f"refusal={json.dumps(refusal, sort_keys=True, default=_feedback_json_default)} {rem_str}"
        )
    if domain == "unit_sign" and "probe_leaves" in step_outcome:
        leaves_json = json.dumps(step_outcome["probe_leaves"], default=_feedback_json_default)
        return f"[{domain}] outcome={outcome} status={status} probe_leaves={leaves_json} {rem_str}"
    if domain == "film" and step_outcome.get("progress") == "probed":
        probe_r = step_outcome.get("receipt")
        return (
            f"[{domain}] outcome={outcome} status={status} "
            f"probe_receipt={json.dumps(probe_r, sort_keys=True, default=_feedback_json_default)} {rem_str}"
        )
    if domain == "action" and step_outcome.get("has_bracket"):
        obs = step_outcome.get("observation", {})
        gap = obs.get("absolute_gap")
        gap_s = _fmt_frac(gap) if isinstance(gap, Fraction) else str(gap)
        return f"[{domain}] outcome={outcome} status={status} gap={gap_s} {rem_str}"
    if domain == "barrier":
        probe = step_outcome.get("probe")
        if isinstance(probe, Mapping) and probe.get("kind") == "startup_pair":
            return (
                f"[{domain}] outcome={outcome} status={status} "
                f"startup_pair={json.dumps(probe, sort_keys=True, default=_feedback_json_default)} {rem_str}"
            )
        obs = step_outcome.get("observation", {})
        bw = obs.get("best_width")
        if bw is not None:
            bw_s = _fmt_frac(bw) if isinstance(bw, Fraction) else str(bw)
            fw = obs.get("fallback_width")
            fw_s = _fmt_frac(fw) if isinstance(fw, Fraction) else str(fw)
            return (
                f"[{domain}] outcome={outcome} status={status} "
                f"best_width={bw_s} fallback_width={fw_s} {rem_str}"
            )
    return f"[{domain}] outcome={outcome} status={status} {rem_str}"
