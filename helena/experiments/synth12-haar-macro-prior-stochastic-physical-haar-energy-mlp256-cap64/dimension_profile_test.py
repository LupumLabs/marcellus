#!/usr/bin/env python3
"""Invariant tests for split-aware waveform dimensionality analysis."""

from __future__ import annotations

import importlib.util
import hashlib
import math
import struct
import tempfile
import unittest
import wave
from pathlib import Path
from unittest import mock

import numpy as np

MODULE_PATH = Path(__file__).with_name("dimension_profile.py")
SPEC = importlib.util.spec_from_file_location("cap64_dimension_profile", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class DimensionProfileTests(unittest.TestCase):
    def test_authenticated_original_grid_has_exact_token_channel_extent(self) -> None:
        frames = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        waveform = (
            (np.arange(frames * MODULE.BASE.CHANNELS, dtype=np.int64) % 65_536)
            .astype(np.int16)
            .reshape(frames, MODULE.BASE.CHANNELS)
            .astype(np.float64)
            / 32_768.0
        )
        originals = [
            MODULE.OriginalPreview(
                source_index=index % MODULE.BASE.EXPECTED_SOURCES,
                start_frame=index * MODULE.BASE.EXCERPT_FRAMES,
                end_frame=(index + 1) * MODULE.BASE.EXCERPT_FRAMES,
                path=Path(f"original-{index}.wav"),
                sha256=f"digest-{index}",
            )
            for index in range(MODULE.BASE.EXPECTED_EXCERPTS)
        ]
        with mock.patch.object(
            MODULE.BASE,
            "checked_wav",
            side_effect=[
                np.roll(waveform, index, axis=0)
                for index in range(MODULE.BASE.EXPECTED_EXCERPTS)
            ],
        ) as checked:
            population = MODULE.original_token_matrix(
                originals, Path("previews"), "training"
            )

        self.assertEqual(
            population.matrix.shape,
            (
                MODULE.BASE.EXPECTED_EXCERPTS
                * MODULE.BASE.CHANNELS
                * MODULE.BASE.TARGET_TOKENS,
                MODULE.BASE.TOKEN_FRAMES,
            ),
        )
        self.assertEqual(population.raw_observations, 576)
        self.assertEqual(population.duplicate_observations, 0)
        np.testing.assert_array_equal(
            population.matrix[0], waveform[: MODULE.BASE.TOKEN_FRAMES, 0]
        )
        self.assertEqual(checked.call_count, MODULE.BASE.EXPECTED_EXCERPTS)

    def test_duplicate_token_channels_are_deduplicated_and_reported(self) -> None:
        frames = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        rng = np.random.default_rng(12_012)
        waveforms = [
            rng.integers(
                -32_768,
                32_768,
                size=(frames, MODULE.BASE.CHANNELS),
                dtype=np.int16,
            ).astype(np.float64)
            / 32_768.0
            for _ in range(MODULE.BASE.EXPECTED_EXCERPTS)
        ]
        waveforms[1][: MODULE.BASE.TOKEN_FRAMES, 0] = waveforms[0][
            : MODULE.BASE.TOKEN_FRAMES, 0
        ]
        originals = [
            MODULE.OriginalPreview(
                source_index=index % MODULE.BASE.EXPECTED_SOURCES,
                start_frame=index * MODULE.BASE.EXCERPT_FRAMES,
                end_frame=(index + 1) * MODULE.BASE.EXCERPT_FRAMES,
                path=Path(f"original-{index}.wav"),
                sha256=f"digest-{index}",
            )
            for index in range(MODULE.BASE.EXPECTED_EXCERPTS)
        ]

        with mock.patch.object(MODULE.BASE, "checked_wav", side_effect=waveforms):
            population = MODULE.original_token_matrix(
                originals, Path("previews"), "training"
            )

        self.assertEqual(population.raw_observations, 576)
        self.assertEqual(population.duplicate_observations, 1)
        self.assertEqual(population.matrix.shape, (575, MODULE.BASE.TOKEN_FRAMES))

    @staticmethod
    def population_report(population: str, digest_prefix: str) -> dict:
        held_out = population == "held_out"
        sources = []
        previews = []
        files = []
        for source_index in range(MODULE.BASE.EXPECTED_SOURCES):
            evaluation = [
                {
                    "start_frame": 1_000_000 + block * 300_000,
                    "end_frame": (
                        1_000_000
                        + block * 300_000
                        + MODULE.BASE.EXCERPT_FRAMES
                    ),
                }
                for block in range(MODULE.BASE.EXPECTED_BLOCKS)
            ]
            sources.append(
                {"frames": 2_000_000, "evaluation": evaluation}
            )
        for index in range(MODULE.BASE.EXPECTED_EXCERPTS):
            source_index = index % MODULE.BASE.EXPECTED_SOURCES
            block_index = index // MODULE.BASE.EXPECTED_SOURCES
            start = (
                sources[source_index]["evaluation"][block_index]["start_frame"]
                if held_out
                else block_index * 250_000
            )
            previews.append(
                {
                    "source_index": source_index,
                    "block_index": block_index,
                    "start_frame": start,
                    "end_frame": start + MODULE.BASE.EXCERPT_FRAMES,
                }
            )
            files.append(
                {
                    "original": {
                        "path": f"/evidence/{population}-{index}.wav",
                        "sha256": f"{digest_prefix}-{index}",
                    }
                }
            )
        return {
            "frame_split": {
                "embargo_frames": MODULE.BASE.EXCERPT_FRAMES,
                "sources": sources,
            },
            "previews": previews,
            "authenticated_files": files,
        }

    def authenticated_originals(self, report: dict, population: str) -> list:
        with mock.patch.object(
            MODULE.BASE,
            "authenticated_preview_files",
            return_value=iter(report["authenticated_files"]),
        ):
            return MODULE.authenticated_originals(report, population)

    def test_population_authentication_rejects_mislabeled_and_reused_evidence(
        self,
    ) -> None:
        training_report = self.population_report("training", "training")
        held_out_report = self.population_report("held_out", "held-out")
        training = self.authenticated_originals(training_report, "training")
        held_out = self.authenticated_originals(held_out_report, "held_out")
        MODULE.require_disjoint_populations(training, held_out)

        mislabeled = self.population_report("held_out", "held-out")
        mislabeled["previews"][0]["start_frame"] = 0
        mislabeled["previews"][0]["end_frame"] = MODULE.BASE.EXCERPT_FRAMES
        with self.assertRaisesRegex(ValueError, "outside its declared evaluation"):
            self.authenticated_originals(mislabeled, "held_out")

        overlong = self.population_report("held_out", "held-out")
        split_end = overlong["frame_split"]["sources"][0]["evaluation"][0][
            "end_frame"
        ]
        overlong["previews"][0]["start_frame"] += 1
        overlong["previews"][0]["end_frame"] = split_end + 1
        with self.assertRaisesRegex(ValueError, "outside its declared evaluation"):
            self.authenticated_originals(overlong, "held_out")

        relative = self.population_report("held_out", "held-out")
        relative["authenticated_files"][0]["original"]["path"] = "relative.wav"
        with self.assertRaisesRegex(ValueError, "path must be absolute"):
            self.authenticated_originals(relative, "held_out")

        embargoed = self.population_report("training", "training")
        split_start = embargoed["frame_split"]["sources"][0]["evaluation"][0][
            "start_frame"
        ]
        embargo = embargoed["frame_split"]["embargo_frames"]
        embargoed["previews"][0]["end_frame"] = split_start - embargo + 1
        embargoed["previews"][0]["start_frame"] = (
            embargoed["previews"][0]["end_frame"] - MODULE.BASE.EXCERPT_FRAMES
        )
        with self.assertRaisesRegex(ValueError, "intersects an embargoed"):
            self.authenticated_originals(embargoed, "training")

        held_out[0] = MODULE.OriginalPreview(
            source_index=held_out[0].source_index,
            start_frame=held_out[0].start_frame,
            end_frame=held_out[0].end_frame,
            path=held_out[0].path,
            sha256=training[0].sha256,
        )
        with self.assertRaisesRegex(ValueError, "reuse WAV digests"):
            MODULE.require_disjoint_populations(training, held_out)

    def test_cross_population_interval_overlap_is_rejected(self) -> None:
        left = MODULE.OriginalPreview(0, 100, 200, Path("left.wav"), "left")
        right = MODULE.OriginalPreview(0, 150, 250, Path("right.wav"), "right")
        with self.assertRaisesRegex(ValueError, "intervals overlap"):
            MODULE.require_disjoint_populations([left], [right])

    def test_within_population_interval_overlap_is_rejected(self) -> None:
        first = MODULE.OriginalPreview(0, 100, 200, Path("first.wav"), "first")
        shifted = MODULE.OriginalPreview(
            0,
            101,
            201,
            Path("shifted.wav"),
            "shifted",
        )
        held_out = MODULE.OriginalPreview(0, 300, 400, Path("held.wav"), "held")
        with self.assertRaisesRegex(ValueError, "training.*intervals overlap"):
            MODULE.require_disjoint_populations([first, shifted], [held_out])

    def test_canonical_pcm_digest_ignores_valid_riff_container_differences(
        self,
    ) -> None:
        frames = MODULE.BASE.EXCERPT_FRAMES
        pcm = (
            (np.arange(frames * MODULE.BASE.CHANNELS, dtype=np.int64) % 65_536)
            .astype("<i2")
            .tobytes()
        )
        with tempfile.TemporaryDirectory(prefix="helena-dimension-profile-") as temporary:
            root = Path(temporary)
            plain = root / "plain.wav"
            with wave.open(str(plain), "wb") as output:
                output.setparams(
                    (
                        MODULE.BASE.CHANNELS,
                        2,
                        MODULE.BASE.SAMPLE_RATE,
                        0,
                        "NONE",
                        "not compressed",
                    )
                )
                output.writeframes(pcm)

            raw = plain.read_bytes()
            data_offset = raw.index(b"data")
            junk = b"JUNK" + struct.pack("<I", 4) + b"test"
            wrapped_raw = raw[:data_offset] + junk + raw[data_offset:]
            wrapped_raw = (
                wrapped_raw[:4]
                + struct.pack("<I", len(wrapped_raw) - 8)
                + wrapped_raw[8:]
            )
            wrapped = root / "wrapped.wav"
            wrapped.write_bytes(wrapped_raw)
            self.assertNotEqual(plain.read_bytes(), wrapped.read_bytes())

            digests = []
            for path in (plain, wrapped):
                artifact_sha = f"sha256:{hashlib.sha256(path.read_bytes()).hexdigest()}"
                samples = MODULE.BASE.checked_wav(path, root, artifact_sha)
                suffix = samples[-MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES :]
                digests.append(MODULE.canonical_suffix_pcm_sha256(suffix))

        self.assertEqual(digests[0], digests[1])
        training = MODULE.OriginalTokenPopulation(
            np.eye(2),
            frozenset([digests[0]]),
            frozenset(["training-observation"]),
            2,
            0,
        )
        held_out = MODULE.OriginalTokenPopulation(
            np.eye(2),
            frozenset([digests[1]]),
            frozenset(["held-out-observation"]),
            2,
            0,
        )
        with self.assertRaisesRegex(ValueError, "reuse canonical suffix PCM"):
            MODULE.require_disjoint_suffix_pcm(training, held_out)

    def test_observation_identity_survives_channel_and_token_permutation(self) -> None:
        frames = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        pcm = (
            (np.arange(frames * MODULE.BASE.CHANNELS, dtype=np.int64) * 31 % 65_521)
            .astype(np.int16)
            .reshape(frames, MODULE.BASE.CHANNELS)
        )
        suffix = pcm.astype(np.float64) / 32_768.0
        tokens = suffix.reshape(
            MODULE.BASE.TARGET_TOKENS,
            MODULE.BASE.TOKEN_FRAMES,
            MODULE.BASE.CHANNELS,
        )
        baseline = frozenset(MODULE.token_channel_pcm_sha256(suffix))
        rearranged = []
        for label, candidate in (
            ("channel-swapped", suffix[:, ::-1]),
            (
                "token-permuted",
                tokens[::-1].reshape(frames, MODULE.BASE.CHANNELS),
            ),
        ):
            with self.subTest(label=label):
                digests = frozenset(MODULE.token_channel_pcm_sha256(candidate))
                self.assertEqual(baseline, digests)
                rearranged.append(digests)

        training = MODULE.OriginalTokenPopulation(
            np.eye(2), frozenset(["training"]), baseline, 64, 0
        )
        for digests in rearranged:
            held_out = MODULE.OriginalTokenPopulation(
                np.eye(2), frozenset(["held-out"]), digests, 64, 0
            )
            with self.assertRaisesRegex(ValueError, "reuse token-channel PCM"):
                MODULE.require_disjoint_suffix_pcm(training, held_out)

    def test_candidate_dimensions_include_n_minus_one_and_numerical_rank(self) -> None:
        self.assertEqual(
            MODULE.candidate_dimensions(9, 3),
            [1, 2, 3, 4, 8, 9],
        )
        with self.assertRaisesRegex(ValueError, "positive empirical rank"):
            MODULE.candidate_dimensions(0, 0)
        with self.assertRaisesRegex(ValueError, "exceeds empirical rank"):
            MODULE.candidate_dimensions(3, 4)

    def test_known_low_rank_training_basis_generalizes_to_held_out(self) -> None:
        basis = np.array(
            [
                [1.0, 0.0, 1.0, 0.0, 1.0, 0.0],
                [0.0, 1.0, 0.0, -1.0, 0.0, 1.0],
            ]
        )
        training_coefficients = np.array(
            [[-2.0, 1.0], [-1.0, -1.0], [0.0, 2.0], [1.0, -2.0], [2.0, 0.0]]
        )
        held_out_coefficients = np.array([[3.0, 1.5], [-3.0, -0.5]])
        offset = np.arange(6, dtype=np.float64)
        report = MODULE.dimension_profile(
            training_coefficients @ basis + offset,
            held_out_coefficients @ basis + offset,
        )

        self.assertEqual(report["maximum_empirical_rank"], 4)
        self.assertEqual(report["numerical_rank"], 2)
        rank_two = next(
            item for item in report["candidates"] if item["dimensions"] == 2
        )
        self.assertAlmostEqual(rank_two["training_explained_variance_fraction"], 1.0)
        self.assertLess(
            rank_two["held_out_structure"]["waveform"][
                "relative_centered_rms_error"
            ]["maximum"],
            1e-12,
        )
        unsupported = [
            item
            for item in report["candidates"]
            if item["dimensions"] > report["numerical_rank"]
        ]
        self.assertTrue(unsupported)
        self.assertTrue(
            all(
                not item["supported_by_training_variation"]
                and item["training_explained_variance_fraction"] is None
                and item["training_structure"] is None
                and item["held_out_structure"] is None
                for item in unsupported
            )
        )
        self.assertLess(
            rank_two["held_out_structure"]["first_difference"][
                "relative_first_difference_rms_error"
            ]["maximum"],
            1e-12,
        )

    def test_held_out_data_does_not_change_training_basis(self) -> None:
        training = np.array(
            [
                [-2.0, 0.0, 0.0],
                [-1.0, 0.0, 0.0],
                [1.0, 0.0, 0.0],
                [2.0, 0.0, 0.0],
            ]
        )
        aligned = MODULE.dimension_profile(training, np.array([[3.0, 0.0, 0.0], [-3.0, 0.0, 0.0]]))
        orthogonal = MODULE.dimension_profile(
            training,
            np.array([[0.0, 3.0, 0.0], [0.0, -3.0, 0.0]]),
        )

        self.assertEqual(aligned["singular_values"], orthogonal["singular_values"])
        self.assertEqual(
            aligned["candidates"][0]["training_structure"],
            orthogonal["candidates"][0]["training_structure"],
        )
        self.assertLess(
            aligned["candidates"][0]["held_out_structure"]["waveform"][
                "relative_centered_rms_error"
            ]["maximum"],
            1e-12,
        )
        self.assertGreater(
            orthogonal["candidates"][0]["held_out_structure"]["waveform"][
                "relative_centered_rms_error"
            ]["minimum"],
            0.9,
        )

    def test_empirical_ceiling_exposes_zero_residual_degrees_of_freedom(self) -> None:
        training = np.eye(5, dtype=np.float64)
        held_out = np.roll(training, 1, axis=1)
        report = MODULE.dimension_profile(training, held_out)
        ceiling = report["candidates"][-1]

        self.assertEqual(report["maximum_empirical_rank"], 4)
        self.assertEqual(ceiling["dimensions"], 4)
        self.assertEqual(ceiling["residual_training_degrees_of_freedom"], 0)
        self.assertTrue(ceiling["empirical_rank_saturated"])
        self.assertEqual(ceiling["empirical_rank_fraction"], 1.0)
        self.assertTrue(ceiling["supported_by_training_variation"])

    def test_degenerate_observation_denominators_remain_explicit(self) -> None:
        target = np.array([[1.0, 1.0, 1.0], [0.0, 1.0, 0.0]])
        reconstructed = np.array([[0.0, 0.0, 0.0], [0.0, 0.5, 0.0]])

        waveform = MODULE.relative_error_summary(target, reconstructed)
        first_difference = MODULE.first_difference_error_summary(target, reconstructed)
        correlation = MODULE.centered_correlation_summary(target, reconstructed)

        self.assertEqual(waveform["centered_scale_unsafe_target_observations"], 1)
        self.assertEqual(waveform["raw_scale_unsafe_target_observations"], 0)
        self.assertEqual(first_difference["unsafe_target_observations"], 1)
        self.assertEqual(correlation["undefined_observations"], 1)

    def test_held_out_constant_dimension_remains_observable(self) -> None:
        pattern = np.array([1.0, -1.0, 1.0, -1.0])
        training = np.outer(np.array([-2.0, -1.0, 1.0, 2.0]), pattern)
        held_out = np.stack((pattern + 0.5, pattern - 0.25))
        report = MODULE.dimension_profile(training, held_out)
        candidate = next(
            item for item in report["candidates"] if item["dimensions"] == 1
        )
        waveform = candidate["held_out_structure"]["waveform"]

        self.assertLess(waveform["relative_centered_rms_error"]["maximum"], 1e-12)
        self.assertGreater(waveform["relative_rms_error"]["minimum"], 0.2)
        self.assertAlmostEqual(waveform["absolute_dc_offset_error"]["minimum"], 0.25)
        self.assertAlmostEqual(waveform["absolute_dc_offset_error"]["maximum"], 0.5)

    def test_rejects_malformed_non_finite_or_variance_free_matrices(self) -> None:
        with self.assertRaisesRegex(ValueError, "at least two"):
            MODULE.dimension_profile(np.ones((1, 3)), np.ones((2, 3)))
        with self.assertRaisesRegex(ValueError, "feature extents differ"):
            MODULE.dimension_profile(np.eye(3), np.ones((2, 4)))
        non_finite = np.eye(3)
        non_finite[0, 0] = math.nan
        with self.assertRaisesRegex(ValueError, "non-finite"):
            MODULE.dimension_profile(non_finite, np.eye(3))
        with self.assertRaisesRegex(ValueError, "no centered variation"):
            MODULE.dimension_profile(np.ones((3, 3)), np.eye(3))

    def test_analysis_is_report_only(self) -> None:
        report = MODULE.dimension_profile(np.eye(4), np.roll(np.eye(4), 1, axis=1))
        self.assertNotIn("passes", report)
        self.assertTrue(all("passes" not in item for item in report["candidates"]))

    def test_report_carries_its_external_input_trust_boundary(self) -> None:
        training = MODULE.OriginalTokenPopulation(
            np.eye(4),
            frozenset(["training-suffix"]),
            frozenset(["training-row"]),
            4,
            0,
        )
        held_out = MODULE.OriginalTokenPopulation(
            np.roll(np.eye(4), 1, axis=1),
            frozenset(["held-out-suffix"]),
            frozenset(["held-out-row"]),
            4,
            0,
        )
        with (
            mock.patch.object(
                MODULE.BASE, "report_provenance", return_value={"source": "pinned"}
            ),
            mock.patch.object(
                MODULE, "authenticated_originals", side_effect=[[], []]
            ),
            mock.patch.object(
                MODULE, "original_token_matrix", side_effect=[training, held_out]
            ),
        ):
            report = MODULE.analyze({}, Path("training"), {}, Path("held-out"))

        self.assertIn(
            "authenticate both evaluator reports externally", report["input_trust"]
        )
        self.assertIn(
            "consumed original-control WAV digests", report["input_trust"]
        )
        self.assertNotIn("closed schema", report["input_trust"])
        self.assertNotIn("each report-bound WAV", report["input_trust"])
        self.assertNotIn("passes", report)


if __name__ == "__main__":
    unittest.main()
