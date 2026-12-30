#!/usr/bin/env python3
"""Invariant tests for bounded clip-level population comparisons."""

from __future__ import annotations

import importlib.util
import math
import unittest
from pathlib import Path

import numpy as np

MODULE_PATH = Path(__file__).with_name("waveform_population.py")
SPEC = importlib.util.spec_from_file_location("cap64_waveform_population", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class WaveformPopulationTests(unittest.TestCase):
    @staticmethod
    def descriptor(first: float, second: float = 0.0) -> tuple[float, ...]:
        values = np.zeros(MODULE.DESCRIPTOR_DIMENSIONS, dtype=np.float64)
        values[:2] = (first, second)
        return tuple(float(value) for value in values)

    def test_policy_pins_clip_units_bounds_and_estimator(self) -> None:
        policy = MODULE.policy_report()
        self.assertEqual(policy["sample_unit"], "authenticated_waveform")
        self.assertEqual(policy["descriptor_dimensions"], 26)
        self.assertEqual(policy["maximum_waveforms_per_group"], 72)
        self.assertEqual(policy["estimator"], "empirical_energy_distance_v_statistic")
        self.assertFalse(policy["permutation_inference"])

    def test_identical_empirical_populations_have_zero_distance(self) -> None:
        descriptors = [
            self.descriptor(0.0),
            self.descriptor(0.5),
            self.descriptor(1.0),
        ]
        report = MODULE.energy_distance(descriptors, 3, descriptors, 3)
        self.assertEqual(report["energy_distance"], 0.0)
        self.assertGreater(report["reference_distinct_pair_distance"], 0.0)
        self.assertEqual(report["active_dimensions"], 1)

        constant = [self.descriptor(0.5)] * 3
        constant_report = MODULE.energy_distance(constant, 3, constant, 3)
        self.assertEqual(constant_report["active_dimensions"], 0)
        self.assertEqual(constant_report["energy_distance"], 0.0)

    def test_distance_is_symmetric_and_permutation_invariant(self) -> None:
        reference = [self.descriptor(0.0), self.descriptor(0.25), self.descriptor(1.0)]
        candidate = [self.descriptor(0.4), self.descriptor(0.4), self.descriptor(0.4)]
        forward = MODULE.energy_distance(reference, 3, candidate, 3)
        reverse = MODULE.energy_distance(candidate, 3, reference, 3)
        permuted = MODULE.energy_distance(
            reference[::-1], 3, candidate[1:] + candidate[:1], 3
        )
        self.assertAlmostEqual(forward["energy_distance"], reverse["energy_distance"])
        self.assertAlmostEqual(forward["energy_distance"], permuted["energy_distance"])
        self.assertEqual(
            forward["reference_distinct_pair_distance"],
            reverse["candidate_distinct_pair_distance"],
        )

    def test_collapsed_candidate_has_zero_spread_and_positive_distance(self) -> None:
        reference = [self.descriptor(0.0), self.descriptor(0.5), self.descriptor(1.0)]
        candidate = [self.descriptor(0.5)] * 3
        report = MODULE.energy_distance(reference, 3, candidate, 3)
        self.assertEqual(report["candidate_distinct_pair_distance"], 0.0)
        self.assertGreater(report["reference_distinct_pair_distance"], 0.0)
        self.assertGreater(report["energy_distance"], 0.0)

    def test_undefined_and_malformed_descriptors_fail_closed(self) -> None:
        valid = self.descriptor(0.5)
        unavailable = MODULE.energy_distance([None, valid, None], 3, [valid] * 3, 3)
        self.assertIsNone(unavailable["energy_distance"])
        self.assertEqual(unavailable["reference_undefined_waveforms"], 2)

        malformed = list(valid)
        malformed[0] = math.nan
        with self.assertRaisesRegex(ValueError, "bounded domain"):
            MODULE.energy_distance([tuple(malformed), valid], 2, [valid] * 2, 2)
        wrong_type = list(valid)
        wrong_type[0] = 0
        with self.assertRaisesRegex(ValueError, "descriptor geometry mismatch"):
            MODULE.energy_distance([tuple(wrong_type), valid], 2, [valid] * 2, 2)
        with self.assertRaisesRegex(ValueError, "waveform denominator mismatch"):
            MODULE.energy_distance([valid], 2, [valid] * 2, 2)


if __name__ == "__main__":
    unittest.main()
