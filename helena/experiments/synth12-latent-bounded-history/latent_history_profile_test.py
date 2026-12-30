#!/usr/bin/env python3
"""Invariant tests for the bounded continuous-latent history profile."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

import numpy as np

MODULE_PATH = Path(__file__).with_name("latent_history_profile.py")
SPEC = importlib.util.spec_from_file_location("latent_history_profile", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


def sequence(
    sequence_id: str,
    source: str,
    session: str,
    population: MODULE.Population,
    values: np.ndarray,
) -> MODULE.LatentSequence:
    return MODULE.LatentSequence(
        sequence_id,
        source,
        session,
        population,
        values.astype(np.float64),
        hashlib.sha256(values.astype("<f4").tobytes()).hexdigest(),
    )


def synthetic_dataset(predictable: bool = True) -> MODULE.LatentDataset:
    rng = np.random.default_rng(7 if predictable else 8)
    records = []
    for population, count in (
        (MODULE.Population.TRAINING, 6),
        (MODULE.Population.HELD_OUT, 6),
    ):
        for index in range(count):
            values = rng.normal(scale=0.2, size=(96, 2))
            if predictable:
                for frame in range(2, values.shape[0]):
                    values[frame] += 0.9 * values[frame - 2]
            source = f"source-{index % 3}"
            prefix = "train" if population is MODULE.Population.TRAINING else "held"
            records.append(
                sequence(
                    f"{prefix}-{index}",
                    source,
                    f"{prefix}-session-{index}",
                    population,
                    values,
                )
            )
    return MODULE.LatentDataset(
        "a" * 64,
        "b" * 64,
        "c" * 64,
        MODULE.LatentClock(48_000, 32),
        2,
        96,
        tuple(records),
    )


class LatentHistoryProfileTests(unittest.TestCase):
    def write_sidecar(
        self, root: Path, name: str, values: np.ndarray, *, token: bool = False
    ) -> tuple[str, str]:
        if token:
            payload = {
                "tokens": {
                    "repr": {"codebooks": [[0, 1, 2]]},
                    "time_base": {"rate": 48_000, "stride": 32},
                }
            }
        else:
            payload = {
                "continuous": {
                    "repr": {
                        "shape": list(values.shape),
                        "values": values.astype(np.float32).reshape(-1).tolist(),
                    },
                    "time_base": {"rate": 48_000, "stride": 32},
                }
            }
        data = json.dumps(payload, separators=(",", ":")).encode()
        path = root / name
        path.write_bytes(data)
        return name, hashlib.sha256(data).hexdigest()

    def write_manifest(
        self,
        directory: Path,
        records: list[dict[str, str]],
    ) -> Path:
        manifest = {
            "schema_version": 1,
            "codec_artifact_sha256": "a" * 64,
            "codec_evidence_sha256": "b" * 64,
            "sequences": records,
        }
        path = directory / "manifest.json"
        path.write_text(json.dumps(manifest))
        return path

    def valid_filesystem_fixture(self, directory: Path) -> tuple[Path, Path]:
        root = directory / "latents"
        root.mkdir()
        records = []
        for population, prefix in (("training", "train"), ("held_out", "held")):
            for index in range(2):
                values = np.arange(80, dtype=np.float32).reshape(40, 2)
                values = values + 100.0 * len(records)
                name, digest = self.write_sidecar(
                    root, f"{prefix}-{index}.latent.json", values
                )
                records.append(
                    {
                        "id": f"{prefix}-{index}",
                        "source": "source-0",
                        "session": f"{prefix}-session-{index}",
                        "population": population,
                        "path": name,
                        "sha256": digest,
                    }
                )
        return self.write_manifest(directory, records), root

    def test_loader_derives_common_shape_clock_and_identity(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            manifest, root = self.valid_filesystem_fixture(directory)
            nested = root / "nested"
            nested.mkdir()
            sidecar = root / "train-0.latent.json"
            sidecar.rename(nested / sidecar.name)
            parsed = json.loads(manifest.read_text())
            parsed["sequences"][0]["path"] = f"nested/{sidecar.name}"
            manifest.write_text(json.dumps(parsed))
            dataset = MODULE.load_dataset(manifest, root)

        self.assertEqual(dataset.latent_dim, 2)
        self.assertEqual(dataset.frames_per_sequence, 40)
        self.assertEqual(dataset.clock, MODULE.LatentClock(48_000, 32))
        self.assertEqual(len(dataset.sequences), 4)
        self.assertTrue(
            all(len(value.content_sha256) == 64 for value in dataset.sequences)
        )

    def test_loader_rejects_digest_drift_and_non_continuous_sidecars(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            manifest, root = self.valid_filesystem_fixture(directory)
            parsed = json.loads(manifest.read_text())
            parsed["sequences"][0]["sha256"] = "0" * 64
            manifest.write_text(json.dumps(parsed))
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                MODULE.load_dataset(manifest, root)

        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            manifest, root = self.valid_filesystem_fixture(directory)
            parsed = json.loads(manifest.read_text())
            name, digest = self.write_sidecar(
                root, "tokens.latent.json", np.empty((0, 0)), token=True
            )
            parsed["sequences"][0]["path"] = name
            parsed["sequences"][0]["sha256"] = digest
            manifest.write_text(json.dumps(parsed))
            with self.assertRaisesRegex(ValueError, "continuous latent"):
                MODULE.load_dataset(manifest, root)

    def test_sidecar_parser_rejects_ambiguous_or_coercible_json(self) -> None:
        duplicate = (
            b'{"continuous":{"repr":{"shape":[1,1],"shape":[1,1],"values":[0]},'
            b'"time_base":{"rate":48000,"stride":32}}}'
        )
        with self.assertRaisesRegex(ValueError, "duplicate JSON field"):
            MODULE.sidecar_payload(duplicate, "sequence[0]")

        coercible = (
            b'{"continuous":{"repr":{"shape":[1,1],"values":[true]},'
            b'"time_base":{"rate":48000,"stride":32}}}'
        )
        with self.assertRaisesRegex(ValueError, "finite declared shape"):
            MODULE.sidecar_payload(coercible, "sequence[0]")

    def test_loader_rejects_path_escape_and_content_reuse(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            manifest, root = self.valid_filesystem_fixture(directory)
            parsed = json.loads(manifest.read_text())
            parsed["sequences"][0]["path"] = "../escape.latent.json"
            manifest.write_text(json.dumps(parsed))
            with self.assertRaisesRegex(ValueError, "normalized and relative"):
                MODULE.load_dataset(manifest, root)

        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            manifest, root = self.valid_filesystem_fixture(directory)
            parsed = json.loads(manifest.read_text())
            parsed["sequences"][1]["path"] = parsed["sequences"][0]["path"]
            parsed["sequences"][1]["sha256"] = parsed["sequences"][0]["sha256"]
            manifest.write_text(json.dumps(parsed))
            with self.assertRaisesRegex(ValueError, "latent content is reused"):
                MODULE.load_dataset(manifest, root)

    def test_loader_rejects_symlinked_sidecar(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            manifest, root = self.valid_filesystem_fixture(directory)
            parsed = json.loads(manifest.read_text())
            target = parsed["sequences"][0]["path"]
            link = root / "linked.latent.json"
            link.symlink_to(target)
            parsed["sequences"][0]["path"] = link.name
            manifest.write_text(json.dumps(parsed))

            with self.assertRaisesRegex(ValueError, "non-symlink file"):
                MODULE.load_dataset(manifest, root)

    def test_loader_rejects_non_normalized_and_symlinked_directory_paths(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            manifest, root = self.valid_filesystem_fixture(directory)
            parsed = json.loads(manifest.read_text())
            parsed["sequences"][0]["path"] = "nested//sidecar.json"
            manifest.write_text(json.dumps(parsed))
            with self.assertRaisesRegex(ValueError, "normalized and relative"):
                MODULE.load_dataset(manifest, root)

        with tempfile.TemporaryDirectory() as raw:
            directory = Path(raw)
            manifest, root = self.valid_filesystem_fixture(directory)
            target = root / "target"
            target.mkdir()
            linked = root / "linked"
            linked.symlink_to(target, target_is_directory=True)
            parsed = json.loads(manifest.read_text())
            parsed["sequences"][0]["path"] = "linked/sidecar.json"
            manifest.write_text(json.dumps(parsed))
            with self.assertRaisesRegex(ValueError, "declared-root directories"):
                MODULE.load_dataset(manifest, root)

    def test_split_requires_session_disjointness_and_shuffle_support(self) -> None:
        dataset = synthetic_dataset()
        MODULE.validate_split(dataset.sequences)
        values = list(dataset.sequences)
        held = next(
            index
            for index, value in enumerate(values)
            if value.population is MODULE.Population.HELD_OUT
        )
        values[held] = values[held]._replace(session_id=values[0].session_id)
        with self.assertRaisesRegex(ValueError, "sessions must be disjoint"):
            MODULE.validate_split(tuple(values))

        reduced = tuple(
            value
            for value in dataset.sequences
            if not (
                value.population is MODULE.Population.HELD_OUT
                and value.source_id == "source-0"
                and value.sequence_id != "held-0"
            )
        )
        with self.assertRaisesRegex(ValueError, "each held-out source"):
            MODULE.validate_split(reduced)

    def test_history_matrix_has_zero_lookahead_and_matched_targets(self) -> None:
        values = np.arange(80, dtype=np.float64).reshape(40, 2)
        one = MODULE.history_matrix(values, 1)
        four = MODULE.history_matrix(values, 4)

        np.testing.assert_array_equal(one[0], values[31])
        np.testing.assert_array_equal(four[0], values[28:32].reshape(-1))
        self.assertEqual(one.shape[0], values.shape[0] - MODULE.MAX_HISTORY_FRAMES)
        self.assertEqual(four.shape[0], one.shape[0])
        with self.assertRaisesRegex(ValueError, "history must be one of"):
            MODULE.history_matrix(values, 3)

    def test_source_shuffle_is_a_source_preserving_derangement(self) -> None:
        held_out = tuple(
            value
            for value in synthetic_dataset().sequences
            if value.population is MODULE.Population.HELD_OUT
        )
        shuffled = MODULE.shuffled_sequence_indices(held_out)

        self.assertTrue(np.all(shuffled != np.arange(len(held_out))))
        self.assertEqual(sorted(shuffled.tolist()), list(range(len(held_out))))
        for index, other in enumerate(shuffled):
            self.assertEqual(held_out[index].source_id, held_out[other].source_id)

    def test_normalization_and_ridge_fit_do_not_depend_on_held_out_values(self) -> None:
        first = synthetic_dataset()
        training = tuple(
            value
            for value in first.sequences
            if value.population is MODULE.Population.TRAINING
        )
        normalization = MODULE.fit_normalization(training)
        train_values = MODULE.standardized(training, normalization)
        inputs = np.concatenate(
            [MODULE.history_matrix(value, 2) for value in train_values]
        )
        targets = np.concatenate(
            [value[MODULE.MAX_HISTORY_FRAMES :] for value in train_values]
        )
        weights, penalty = MODULE.fit_ridge(inputs, targets)

        changed_held_out = tuple(
            value
            if value.population is MODULE.Population.TRAINING
            else value._replace(values=value.values * 17.0 + 3.0)
            for value in first.sequences
        )
        changed = first._replace(sequences=changed_held_out)
        self.assertEqual(
            MODULE.analyze(first)["normalization"]["sha256"],
            MODULE.analyze(changed)["normalization"]["sha256"],
        )
        repeated_weights, repeated_penalty = MODULE.fit_ridge(inputs, targets)
        np.testing.assert_array_equal(weights, repeated_weights)
        self.assertEqual(penalty, repeated_penalty)

    def test_lag_expansion_is_bounded_before_materialization(self) -> None:
        dataset = synthetic_dataset()
        training = tuple(
            value
            for value in dataset.sequences
            if value.population is MODULE.Population.TRAINING
        )
        normalization = MODULE.fit_normalization(training)
        values = MODULE.standardized(training, normalization)
        previous = MODULE.MAX_HISTORY_MATRIX_ELEMENTS
        MODULE.MAX_HISTORY_MATRIX_ELEMENTS = 1
        try:
            with self.assertRaisesRegex(ValueError, "history matrix exceeds"):
                MODULE.check_history_work(values, 1, "training")
        finally:
            MODULE.MAX_HISTORY_MATRIX_ELEMENTS = previous

    def test_predictable_second_order_process_exposes_bounded_history_advantage(
        self,
    ) -> None:
        report = MODULE.analyze(synthetic_dataset())
        by_history = {value["history_frames"]: value for value in report["profiles"]}
        second_order = by_history[2]

        self.assertGreater(
            second_order["true_prefix_advantage_over_shuffled_prefix"], 0.0
        )
        self.assertGreater(
            second_order["true_prefix_advantage_over_one_frame_history"], 0.0
        )
        self.assertTrue(
            all(
                value > 0.0
                for value in second_order[
                    "source_true_prefix_advantage_over_shuffled_prefix"
                ].values()
            )
        )
        self.assertEqual(second_order["lookahead_frames"], 0)

    def test_report_is_provenance_bound_bounded_and_non_decisional(self) -> None:
        report = MODULE.analyze(synthetic_dataset())
        serialized = json.dumps(report, sort_keys=True)

        self.assertEqual(report["schema_version"], 1)
        self.assertEqual(report["method"], "latent_bounded_history_profile_v1")
        self.assertEqual(report["history_frames"], [1, 2, 4, 8, 16, 32])
        self.assertEqual(len(report["profiles"]), len(MODULE.HISTORY_FRAMES))
        self.assertEqual(report["normalization"]["fit_population"], "training")
        self.assertIn("session-disjoint", report["input_trust"])
        self.assertNotIn('"passes"', serialized)
        self.assertNotIn('"selected_history"', serialized)


if __name__ == "__main__":
    unittest.main()
