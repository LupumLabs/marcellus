#!/usr/bin/env python3
"""Bounded clip-level distribution comparisons for cap-64 diagnostics."""

from __future__ import annotations

import math
from typing import Any, NamedTuple

import numpy as np

DESCRIPTOR_DIMENSIONS = 26
MAXIMUM_WAVEFORMS = 72
MINIMUM_WAVEFORMS = 2
SCALE_FLOOR = math.sqrt(np.finfo(np.float64).eps)


class CheckedDescriptors(NamedTuple):
    values: np.ndarray
    undefined_waveforms: int


def policy_report() -> dict[str, Any]:
    return {
        "sample_unit": "authenticated_waveform",
        "descriptor_dimensions": DESCRIPTOR_DIMENSIONS,
        "standardization": "joint_median_centered_rms",
        "scale_floor": SCALE_FLOOR,
        "minimum_waveforms_per_group": MINIMUM_WAVEFORMS,
        "maximum_waveforms_per_group": MAXIMUM_WAVEFORMS,
        "distance": "active_dimension_normalized_euclidean",
        "estimator": "empirical_energy_distance_v_statistic",
        "permutation_inference": False,
    }


def checked_descriptors(
    descriptors: list[tuple[float, ...] | None],
    expected_waveforms: int,
    group: str,
) -> CheckedDescriptors:
    if (
        type(expected_waveforms) is not int
        or not MINIMUM_WAVEFORMS <= expected_waveforms <= MAXIMUM_WAVEFORMS
        or len(descriptors) != expected_waveforms
    ):
        raise ValueError(f"{group} waveform denominator mismatch")
    defined = []
    for descriptor in descriptors:
        if descriptor is None:
            continue
        if (
            not isinstance(descriptor, tuple)
            or len(descriptor) != DESCRIPTOR_DIMENSIONS
            or any(type(value) is not float for value in descriptor)
        ):
            raise ValueError(f"{group} descriptor geometry mismatch")
        values = np.asarray(descriptor, dtype=np.float64)
        if (
            not np.isfinite(values).all()
            or np.any(values < 0.0)
            or np.any(values > 1.0)
        ):
            raise ValueError(f"{group} descriptor left its bounded domain")
        defined.append(values)
    matrix = (
        np.asarray(defined, dtype=np.float64)
        if defined
        else np.empty((0, DESCRIPTOR_DIMENSIONS), dtype=np.float64)
    )
    if matrix.shape != (len(defined), DESCRIPTOR_DIMENSIONS):
        raise ValueError(f"{group} descriptor matrix has the wrong extent")
    return CheckedDescriptors(
        values=matrix,
        undefined_waveforms=expected_waveforms - len(defined),
    )


def standardized_joint(
    reference: np.ndarray, candidate: np.ndarray
) -> tuple[np.ndarray, np.ndarray, int]:
    combined = np.concatenate((reference, candidate), axis=0)
    centered = combined - np.median(combined, axis=0, keepdims=True)
    scale = np.sqrt(np.mean(np.square(centered), axis=0))
    active = scale > SCALE_FLOOR
    standardized = centered[:, active] / scale[active]
    if not np.isfinite(standardized).all():
        raise ValueError("population standardization produced non-finite values")
    split = reference.shape[0]
    return standardized[:split], standardized[split:], int(np.count_nonzero(active))


def distance_matrix(left: np.ndarray, right: np.ndarray) -> np.ndarray:
    if left.shape[1] != right.shape[1]:
        raise ValueError("population distance feature extents differ")
    if left.shape[1] == 0:
        return np.zeros((left.shape[0], right.shape[0]), dtype=np.float64)
    differences = left[:, np.newaxis, :] - right[np.newaxis, :, :]
    distances = np.sqrt(np.mean(np.square(differences), axis=2))
    if not np.isfinite(distances).all() or np.any(distances < 0.0):
        raise ValueError("population distance produced invalid values")
    return distances


def energy_distance(
    reference_descriptors: list[tuple[float, ...] | None],
    expected_reference_waveforms: int,
    candidate_descriptors: list[tuple[float, ...] | None],
    expected_candidate_waveforms: int,
) -> dict[str, Any]:
    reference = checked_descriptors(
        reference_descriptors, expected_reference_waveforms, "reference"
    )
    candidate = checked_descriptors(
        candidate_descriptors, expected_candidate_waveforms, "candidate"
    )
    report = {
        "reference_waveforms": expected_reference_waveforms,
        "reference_undefined_waveforms": reference.undefined_waveforms,
        "candidate_waveforms": expected_candidate_waveforms,
        "candidate_undefined_waveforms": candidate.undefined_waveforms,
        "descriptor_dimensions": DESCRIPTOR_DIMENSIONS,
    }
    if (
        reference.values.shape[0] < MINIMUM_WAVEFORMS
        or candidate.values.shape[0] < MINIMUM_WAVEFORMS
    ):
        return {
            **report,
            "active_dimensions": None,
            "reference_distinct_pair_distance": None,
            "candidate_distinct_pair_distance": None,
            "reference_empirical_self_distance": None,
            "candidate_empirical_self_distance": None,
            "cross_distance": None,
            "energy_distance": None,
            "distance_denominators": None,
        }

    standardized_reference, standardized_candidate, active_dimensions = (
        standardized_joint(reference.values, candidate.values)
    )
    reference_self = distance_matrix(standardized_reference, standardized_reference)
    candidate_self = distance_matrix(standardized_candidate, standardized_candidate)
    cross = distance_matrix(standardized_reference, standardized_candidate)
    reference_count = reference_self.shape[0]
    candidate_count = candidate_self.shape[0]
    reference_self_mean = float(np.mean(reference_self))
    candidate_self_mean = float(np.mean(candidate_self))
    cross_mean = float(np.mean(cross))
    value = 2.0 * cross_mean - reference_self_mean - candidate_self_mean
    tolerance = (
        256.0
        * np.finfo(np.float64).eps
        * max(1.0, reference_self_mean, candidate_self_mean, cross_mean)
    )
    if not math.isfinite(value) or value < -tolerance:
        raise ValueError("empirical energy distance left its non-negative domain")
    value = max(0.0, value)
    reference_distinct_pairs = reference_count * (reference_count - 1)
    candidate_distinct_pairs = candidate_count * (candidate_count - 1)
    return {
        **report,
        "active_dimensions": active_dimensions,
        "reference_distinct_pair_distance": float(
            np.sum(reference_self) / reference_distinct_pairs
        ),
        "candidate_distinct_pair_distance": float(
            np.sum(candidate_self) / candidate_distinct_pairs
        ),
        "reference_empirical_self_distance": reference_self_mean,
        "candidate_empirical_self_distance": candidate_self_mean,
        "cross_distance": cross_mean,
        "energy_distance": value,
        "distance_denominators": {
            "reference_ordered_self_pairs": reference_count * reference_count,
            "reference_ordered_distinct_pairs": reference_distinct_pairs,
            "candidate_ordered_self_pairs": candidate_count * candidate_count,
            "candidate_ordered_distinct_pairs": candidate_distinct_pairs,
            "cross_pairs": reference_count * candidate_count,
        },
    }
