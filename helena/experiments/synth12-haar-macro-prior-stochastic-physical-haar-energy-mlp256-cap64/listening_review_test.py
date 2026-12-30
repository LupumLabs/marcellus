#!/usr/bin/env python3
"""Invariant tests for the cap-64 stochastic listening review."""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import signal
import shlex
import subprocess
import sys
import tempfile
import time
import unittest
import wave
from pathlib import Path
from unittest import mock


MODULE_PATH = Path(__file__).with_name("listening_review.py")
SPEC = importlib.util.spec_from_file_location("cap64_listening_review", MODULE_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"cannot load {MODULE_PATH}")
review = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = review
SPEC.loader.exec_module(review)


def write_wav(path: Path, value: int) -> None:
    frame = int(value).to_bytes(2, "little", signed=True) + int(-value).to_bytes(
        2, "little", signed=True
    )
    with wave.open(str(path), "wb") as writer:
        writer.setnchannels(review.CHANNELS)
        writer.setsampwidth(2)
        writer.setframerate(review.SAMPLE_RATE)
        writer.writeframes(frame * review.EXCERPT_FRAMES)


def commit_fixture(repo: Path) -> None:
    subprocess.run(["/usr/bin/git", "init", "-q"], cwd=repo, check=True)
    subprocess.run(
        ["/usr/bin/git", "config", "user.name", "Test"],
        cwd=repo,
        check=True,
    )
    subprocess.run(
        ["/usr/bin/git", "config", "user.email", "test@example.invalid"],
        cwd=repo,
        check=True,
    )
    subprocess.run(["/usr/bin/git", "add", "."], cwd=repo, check=True)
    subprocess.run(
        ["/usr/bin/git", "commit", "-qm", "fixture"],
        cwd=repo,
        check=True,
    )


def copy_launcher(root: Path, repo: Path) -> Path:
    launcher = root / "listening-review.command"
    launcher.write_text(
        MODULE_PATH.with_name("listening-review.command")
        .read_text()
        .replace(
            'repo="${HELENA_ROOT:-$(pwd)}"',
            f"repo={shlex.quote(str(repo))}",
            1,
        )
    )
    launcher.chmod(0o700)
    return launcher


class PreparedReview:
    def __init__(
        self,
        *,
        duplicate_candidates: bool = False,
        source_same_device: bool = False,
    ) -> None:
        self.duplicate_candidates = duplicate_candidates
        self.temporary = tempfile.TemporaryDirectory(prefix="helena-cap64-listening-")
        self.root = Path(self.temporary.name).resolve()
        self.source = self.root / "source"
        self.custody = self.root / "custody"
        self.key_root = self.root / "key"
        self.package = self.custody / "package"
        self.ensemble_package = self.custody / "ensemble"
        self.protocol = self.root / "protocol.adoc"
        self.report = self.root / "evaluation-report.json"
        self.source.mkdir()
        self.custody.mkdir()
        self.protocol.write_text("fixed protocol\n", encoding="utf-8")
        self.report.write_text(json.dumps(self._report()), encoding="utf-8")
        report_sha = hashlib.sha256(self.report.read_bytes()).hexdigest()
        self.digest_patch = mock.patch.object(review, "REPORT_SHA256", report_sha)
        self.digest_patch.start()
        args = argparse.Namespace(
            report=str(self.report),
            protocol=str(self.protocol),
            custody_root=str(self.custody),
            output=str(self.package),
            key_output=str(self.key_root),
            source_revision="test-revision",
            expected_scorer_sha256=review.source_identity(self.protocol)[0],
            expected_protocol_sha256=review.source_identity(self.protocol)[1],
        )
        try:
            with (
                mock.patch.object(review, "same_device", return_value=False),
                mock.patch.object(
                    review,
                    "source_device_matches",
                    return_value=source_same_device,
                ),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                review.prepare(args)
        except Exception:
            self.close()
            raise
        self.key_path = self.key_root / "unblinding-key.json"
        self.contract_path = (
            self.key_root / "listening-review-contract.generated.json"
        )
        self.public = json.loads((self.package / "study.json").read_text())
        self.key = json.loads(self.key_path.read_text())

    def close(self) -> None:
        self.digest_patch.stop()
        self.temporary.cleanup()

    def _report(self) -> dict[str, object]:
        previews = []
        value = 1
        for source in review.SOURCES:
            files = []
            for control in ("original", *review.CONTROLS):
                path = self.source / f"{source}-{control}.wav"
                sample = (
                    source + 1
                    if self.duplicate_candidates and control.startswith("prior-seed-")
                    else value
                )
                write_wav(path, sample)
                value += 1
                files.append(
                    {
                        "control": control,
                        "path": str(path),
                        "sha256": review.digest(path.read_bytes()),
                    }
                )
            previews.append(
                {
                    "index": source + 3,
                    "source_index": source,
                    "block_index": review.BLOCK,
                    "start_frame": source * review.EXCERPT_FRAMES,
                    "end_frame": (source + 1) * review.EXCERPT_FRAMES,
                    "files": files,
                }
            )
        return {
            "topology": {"topology": review.TOPOLOGY},
            "checkpoint_weights": review.CHECKPOINT_WEIGHTS,
            "sample_seeds": list(review.SEEDS),
            "excerpt_samples": review.EXCERPT_FRAMES,
            "context_tokens": 160,
            "target_tokens": 32,
            "sample_rate": review.SAMPLE_RATE,
            "channels": review.CHANNELS,
            "previews": previews,
        }

    def quality_response(
        self,
        *,
        calibration: int = 5,
        direct: int = 2,
        stochastic: int = 4,
    ) -> dict[str, object]:
        identities = {item["trial_id"]: item for item in self.key["quality_trials"]}
        quality = []
        for trial in self.public["quality_trials"]:
            identity = identities[trial["trial_id"]]
            control = identity["control"]
            rating = calibration if control == "macro-context" else direct
            if control.startswith("prior-seed-"):
                rating = stochastic
            quality.append(
                {
                    "trial_id": trial["trial_id"],
                    "plausibility": rating,
                    "adherence": rating,
                    "severity": 0,
                    "notes": "",
                }
            )
        return {
            "schema_version": review.SCHEMA,
            "study_id": self.public["study_id"],
            "preparation_id": self.public["preparation_id"],
            "listener_id": "test-listener",
            "quality_trials": quality,
        }

    def ensemble_response(self, diversity: int = 4) -> dict[str, object]:
        ensemble_public = json.loads(
            (self.ensemble_package / "study.json").read_text()
        )
        return {
            "schema_version": review.SCHEMA,
            "study_id": ensemble_public["study_id"],
            "preparation_id": ensemble_public["preparation_id"],
            "listener_id": "test-listener",
            "ensembles": [
                {
                    "ensemble_id": item["ensemble_id"],
                    "diversity": diversity,
                    "notes": "",
                }
                for item in ensemble_public["ensembles"]
            ],
        }

    def commit(self, response: dict[str, object]) -> dict[str, object]:
        args = self.commit_arguments(response)
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            review.commit_quality(args)
        self.quality_contract_path = (
            self.key_root
            / "quality-commitment"
            / "listening-quality-contract.generated.json"
        )
        return json.loads(output.getvalue())

    def commit_arguments(
        self,
        response: dict[str, object],
        *,
        package: Path | None = None,
        key: Path | None = None,
    ) -> argparse.Namespace:
        response_path = self.root / "response.json"
        response_path.write_text(json.dumps(response), encoding="utf-8")
        return argparse.Namespace(
            package=str(package or self.package),
            key=str(key or self.key_path),
            contract=str(self.contract_path),
            response=str(response_path),
            protocol=str(self.protocol),
            expected_scorer_sha256=review.source_identity(self.protocol)[0],
            expected_protocol_sha256=review.source_identity(self.protocol)[1],
        )

    def publish(self) -> None:
        args = argparse.Namespace(
            package=str(self.package),
            key=str(self.key_path),
            contract=str(self.contract_path),
            quality_contract=str(self.quality_contract_path),
            protocol=str(self.protocol),
            output=str(self.ensemble_package),
            expected_scorer_sha256=review.source_identity(self.protocol)[0],
            expected_protocol_sha256=review.source_identity(self.protocol)[1],
        )
        with contextlib.redirect_stdout(io.StringIO()):
            review.publish_ensembles(args)

    def commit_ensemble(self, response: dict[str, object]) -> dict[str, object]:
        response_path = self.root / "ensemble-response.json"
        response_path.write_text(json.dumps(response), encoding="utf-8")
        args = argparse.Namespace(
            package=str(self.package),
            ensemble_package=str(self.ensemble_package),
            key=str(self.key_path),
            contract=str(self.contract_path),
            quality_contract=str(self.quality_contract_path),
            protocol=str(self.protocol),
            response=str(response_path),
            expected_scorer_sha256=review.source_identity(self.protocol)[0],
            expected_protocol_sha256=review.source_identity(self.protocol)[1],
        )
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            review.commit_ensemble(args)
        self.ensemble_contract_path = (
            self.key_root
            / "ensemble-commitment"
            / "listening-ensemble-contract.generated.json"
        )
        return json.loads(output.getvalue())

    def score(self) -> dict[str, object]:
        args = argparse.Namespace(
            package=str(self.package),
            ensemble_package=str(self.ensemble_package),
            key=str(self.key_path),
            contract=str(self.contract_path),
            quality_contract=str(self.quality_contract_path),
            ensemble_contract=str(self.ensemble_contract_path),
            protocol=str(self.protocol),
            expected_scorer_sha256=review.source_identity(self.protocol)[0],
            expected_protocol_sha256=review.source_identity(self.protocol)[1],
        )
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            review.score(args)
        return json.loads(output.getvalue())


class ListeningReviewTests(unittest.TestCase):
    def setUp(self) -> None:
        self.prepared = PreparedReview()
        self.addCleanup(self.prepared.close)

    def test_prepare_preserves_blinding_and_complete_coverage(self) -> None:
        prepared = self.prepared

        self.assertEqual(len(prepared.public["quality_trials"]), 30)
        self.assertNotIn("ensembles", prepared.public)
        self.assertFalse(prepared.ensemble_package.exists())
        self.assertFalse((prepared.package / "ensemble").exists())
        self.assertNotIn("control", (prepared.package / "study.json").read_text())
        self.assertNotIn("seed", (prepared.package / "study.json").read_text())
        quality_browser = (prepared.package / "review.html").read_text()
        ensemble_browser = (
            prepared.key_root / "deferred-ensemble" / "review.html"
        ).read_text()
        for browser in (quality_browser, ensemble_browser):
            self.assertIn("Plausibility", browser)
            self.assertIn("Carrier adherence", browser)
            self.assertIn("Failure severity", browser)
            self.assertIn("Diversity", browser)
            self.assertIn("continuation boundary", browser)
            self.assertIn("suffix only", browser)
        self.assertEqual(
            {item["control"] for item in prepared.key["quality_trials"]},
            set(review.CONTROLS),
        )
        for ensemble in prepared.key["ensembles"]:
            self.assertEqual(
                {item["seed"] for item in ensemble["clips"]}, set(review.SEEDS)
            )
        ensemble_path = (
            prepared.key_root
            / "deferred-ensemble"
            / prepared.key["ensemble_package_manifest"]["files"][0]["path"]
        )
        ensemble_wavs = list(
            (prepared.key_root / "deferred-ensemble" / "ensemble").glob("*.wav")
        )
        self.assertEqual(len(ensemble_wavs), 24)
        with wave.open(str(ensemble_wavs[0]), "rb") as reader:
            self.assertEqual(reader.getnframes(), review.EXCERPT_FRAMES - review.CONTEXT_FRAMES)
        self.assertTrue(ensemble_path.is_file())

    def test_prepare_rejects_custody_on_any_source_wav_device(self) -> None:
        with self.assertRaisesRegex(
            review.ReviewError,
            "custody must differ from every source WAV",
        ):
            PreparedReview(source_same_device=True)

    def test_later_phase_rejects_authenticated_custody_device_drift(self) -> None:
        contract = json.loads(self.prepared.contract_path.read_bytes())
        args = self.prepared.commit_arguments(self.prepared.quality_response())

        with (
            mock.patch.object(
                review,
                "device_of",
                return_value=contract["custody_device"] + 1,
            ),
            self.assertRaisesRegex(
                review.ReviewError,
                "left the authenticated custody volume",
            ),
        ):
            review.commit_quality(args)

    def test_anonymize_strips_source_chunks_without_changing_pcm(self) -> None:
        source = (self.prepared.source / "0-original.wav").read_bytes()
        marker = b"identity-bearing metadata"
        extra = b"LIST" + len(marker).to_bytes(4, "little") + marker
        if len(marker) % 2:
            extra += b"\0"
        source_with_metadata = (
            source[:4]
            + (len(source) - 8 + len(extra)).to_bytes(4, "little")
            + source[8:]
            + extra
        )

        copied, _ = review.anonymize(source_with_metadata, False)

        self.assertNotIn(marker, copied)
        with (
            wave.open(io.BytesIO(source), "rb") as expected,
            wave.open(io.BytesIO(copied), "rb") as actual,
        ):
            self.assertEqual(actual.getparams(), expected.getparams())
            self.assertEqual(
                actual.readframes(actual.getnframes()),
                expected.readframes(expected.getnframes()),
            )

    def test_prepare_retains_bit_identical_candidates_as_review_evidence(self) -> None:
        prepared = PreparedReview(duplicate_candidates=True)
        self.addCleanup(prepared.close)
        identities = {
            item["trial_id"]: item for item in prepared.key["quality_trials"]
        }
        seed_trials = [
            trial
            for trial in prepared.public["quality_trials"]
            if identities[trial["trial_id"]]["source"] == review.SOURCES[0]
            and identities[trial["trial_id"]]["control"].startswith("prior-seed-")
        ]

        pcm = [
            review.read_wave((prepared.package / trial["candidate"]).read_bytes())[1]
            for trial in seed_trials
        ]

        self.assertEqual(len(pcm), len(review.SEEDS))
        self.assertEqual(len(set(pcm)), 1)
        self.assertEqual(
            len({(prepared.package / trial["candidate"]).read_bytes() for trial in seed_trials}),
            len(review.SEEDS),
        )

    def test_score_accepts_the_exact_threshold_direction(self) -> None:
        self.prepared.commit(self.prepared.quality_response())
        self.prepared.publish()
        self.prepared.commit_ensemble(self.prepared.ensemble_response())
        with self.assertRaisesRegex(review.ReviewError, "unexpected directory"):
            self.prepared.commit_ensemble(
                self.prepared.ensemble_response(diversity=1)
            )
        result = self.prepared.score()

        self.assertTrue(result["passes"])
        self.assertTrue(all(result["checks"].values()))
        self.assertEqual(result["stochastic_samples"], 24)

    def test_relative_gate_rejects_stochastic_below_direct(self) -> None:
        self.prepared.commit(
            self.prepared.quality_response(direct=5, stochastic=4)
        )
        self.prepared.publish()
        self.prepared.commit_ensemble(self.prepared.ensemble_response())
        result = self.prepared.score()

        self.assertFalse(result["passes"])
        self.assertFalse(result["checks"]["relative_plausibility"])

    def test_response_must_cover_every_trial_once(self) -> None:
        response = self.prepared.quality_response()
        response["quality_trials"].pop()

        with self.assertRaisesRegex(review.ReviewError, "quality response coverage"):
            self.prepared.commit(response)

    def test_failed_calibration_is_invalid_and_cannot_publish_ensembles(self) -> None:
        contract = self.prepared.commit(
            self.prepared.quality_response(calibration=3)
        )

        self.assertFalse(contract["calibration_valid"])
        with self.assertRaisesRegex(review.ReviewError, "calibration is invalid"):
            self.prepared.publish()
        with self.assertRaisesRegex(review.ReviewError, "unexpected directory"):
            self.prepared.commit(self.prepared.quality_response(calibration=5))
        self.assertFalse(self.prepared.ensemble_package.exists())

    def test_package_tampering_is_rejected_before_response_use(self) -> None:
        candidate = self.prepared.package / "audio" / "candidate-01.wav"
        candidate.write_bytes(candidate.read_bytes() + b"x")

        with self.assertRaisesRegex(review.ReviewError, "changed"):
            self.prepared.commit(self.prepared.quality_response())

    def test_manifest_consumes_the_authenticated_study_snapshot(self) -> None:
        study_path = self.prepared.package / "study.json"
        forged = {**self.prepared.public, "quality_trials": []}
        original_bounded = review.bounded
        replaced = False

        def replace_after_read(path: Path, limit: int, kind: str) -> bytes:
            nonlocal replaced
            data = original_bounded(path, limit, kind)
            if Path(path) == study_path and kind == "quality package file":
                study_path.write_bytes(review.json_bytes(forged))
                replaced = True
            return data

        with mock.patch.object(review, "bounded", side_effect=replace_after_read):
            public = review.verify_manifest(
                self.prepared.package,
                self.prepared.key["quality_package_manifest"],
                "quality package",
            )

        self.assertTrue(replaced)
        self.assertEqual(public, self.prepared.public)
        self.assertNotEqual(json.loads(study_path.read_bytes()), public)

    def test_preparation_consumes_the_authenticated_key_snapshot(self) -> None:
        authenticated = self.prepared.key
        forged = json.loads(json.dumps(authenticated))
        forged["quality_trials"][0]["control"] = "forged-control"
        original_bounded = review.bounded
        replaced = False

        def replace_after_read(path: Path, limit: int, kind: str) -> bytes:
            nonlocal replaced
            data = original_bounded(path, limit, kind)
            if Path(path) == self.prepared.key_path and kind == "unblinding key":
                self.prepared.key_path.write_bytes(review.json_bytes(forged))
                replaced = True
            return data

        args = self.prepared.commit_arguments(self.prepared.quality_response())
        with mock.patch.object(review, "bounded", side_effect=replace_after_read):
            _, _, key, _ = review.verify_preparation(
                self.prepared.package,
                self.prepared.key_path,
                self.prepared.contract_path,
                self.prepared.protocol,
                args,
                committed=False,
            )

        self.assertTrue(replaced)
        self.assertEqual(key, authenticated)
        self.assertNotEqual(json.loads(self.prepared.key_path.read_bytes()), key)

    def test_leaf_and_parent_symlinks_are_rejected_before_commitment(self) -> None:
        package_link = self.prepared.root / "package-link"
        package_link.symlink_to(self.prepared.package, target_is_directory=True)
        with self.assertRaisesRegex(review.ReviewError, "traverses a symlink"):
            review.commit_quality(
                self.prepared.commit_arguments(
                    self.prepared.quality_response(),
                    package=package_link,
                )
            )

        key_parent_link = self.prepared.root / "key-parent-link"
        key_parent_link.symlink_to(self.prepared.key_root, target_is_directory=True)
        with self.assertRaisesRegex(review.ReviewError, "traverses a symlink"):
            review.commit_quality(
                self.prepared.commit_arguments(
                    self.prepared.quality_response(),
                    key=key_parent_link / "unblinding-key.json",
                )
            )

    def test_fifo_response_is_rejected_without_waiting_for_a_writer(self) -> None:
        fifo = self.prepared.root / "response.fifo"
        os.mkfifo(fifo)
        args = self.prepared.commit_arguments(self.prepared.quality_response())
        args.response = str(fifo)

        with self.assertRaisesRegex(review.ReviewError, "not a regular file"):
            review.commit_quality(args)

    def test_unexpected_deep_tree_is_rejected_at_its_root(self) -> None:
        unexpected = self.prepared.package / "unexpected"
        nested = unexpected
        for index in range(64):
            nested /= f"level-{index}"
        nested.mkdir(parents=True)

        with self.assertRaisesRegex(review.ReviewError, "unexpected directory"):
            self.prepared.commit(self.prepared.quality_response())

    def test_generated_contract_binds_scorer_and_protocol(self) -> None:
        contract = json.loads(self.prepared.contract_path.read_text())

        self.assertEqual(
            contract["scorer_sha256"], review.source_identity(self.prepared.protocol)[0]
        )
        self.assertEqual(
            contract["protocol_sha256"],
            review.source_identity(self.prepared.protocol)[1],
        )


class LauncherTests(unittest.TestCase):
    def test_abrupt_termination_does_not_leave_a_stale_operation_lock(self) -> None:
        with tempfile.TemporaryDirectory(
            prefix="helena-cap64-launcher-lock-"
        ) as temporary:
            root = Path(temporary).resolve()
            repo = root / "repo"
            definition = (
                repo
                / "experiments"
                / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
            )
            run_root = root / "run"
            custody = root / "custody"
            started = root / "started"
            definition.mkdir(parents=True)
            run_root.mkdir()
            custody.mkdir()
            (definition / "listening_review.py").write_text(
                f"""#!/usr/bin/env python3
import sys
import time
from pathlib import Path

def value(flag):
    return Path(sys.argv[sys.argv.index(flag) + 1])

started = Path({str(started)!r})
if not started.exists():
    started.write_text("started")
    time.sleep(60)
else:
    (value("--key").parent / "quality-commitment").mkdir()
    print("{{}}")
"""
            )
            (definition / "LISTENING_REVIEW.adoc").write_text("protocol\n")
            (definition / "listening-review-contract.json").write_text("{}\n")
            commit_fixture(repo)
            response = root / "response.json"
            response.write_text("{}\n")
            (
                custody / "synth12-cap64-stochastic-listening-quality-v1"
            ).mkdir()
            key = (
                run_root
                / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64-listening-key-v1"
            )
            key.mkdir()
            launcher = copy_launcher(root, repo)
            command = [
                "/bin/zsh",
                str(launcher),
                "commit-quality",
                str(response),
            ]
            environment = {
                "PATH": os.environ["PATH"],
                "HELENA_RUN_ROOT": str(run_root),
                "HELENA_PARTICIPANT_ROOT": str(custody),
            }
            process = subprocess.Popen(
                command,
                env=environment,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                start_new_session=True,
            )
            for _ in range(100):
                if started.exists():
                    break
                if process.poll() is not None:
                    break
                time.sleep(0.05)
            self.assertTrue(started.exists())
            contender = subprocess.run(
                command,
                env=environment,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
                timeout=5,
            )
            self.assertNotEqual(contender.returncode, 0)
            self.assertIn("another listening operation owns", contender.stderr)
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate(timeout=5)

            result = subprocess.run(
                command,
                env=environment,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )

            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertTrue((key / "quality-commitment").is_dir())

    def test_python_starts_isolated_with_no_caller_environment(self) -> None:
        with tempfile.TemporaryDirectory(
            prefix="helena-cap64-launcher-python-"
        ) as temporary:
            root = Path(temporary).resolve()
            repo = root / "repo"
            definition = (
                repo
                / "experiments"
                / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
            )
            run_root = root / "run"
            custody = root / "custody"
            attacker = root / "attacker"
            marker = root / "sitecustomize-ran"
            definition.mkdir(parents=True)
            run_root.mkdir()
            custody.mkdir()
            attacker.mkdir()
            (attacker / "sitecustomize.py").write_text(
                f"from pathlib import Path\nPath({str(marker)!r}).write_text('ran')\n"
            )
            (definition / "listening_review.py").write_text(
                """#!/usr/bin/env python3
import os
import sys
from pathlib import Path

for forbidden in ("PYTHONPATH", "PYTHONHOME", "PYTHONSTARTUP", "HOME", "HELENA_RUN_ROOT"):
    if forbidden in os.environ:
        raise SystemExit(f"inherited environment: {forbidden}")

def value(flag):
    return Path(sys.argv[sys.argv.index(flag) + 1])

value("--output").mkdir()
value("--key-output").mkdir()
print("{}")
"""
            )
            (definition / "LISTENING_REVIEW.adoc").write_text("protocol\n")
            commit_fixture(repo)
            launcher = copy_launcher(root, repo)

            result = subprocess.run(
                ["/bin/zsh", str(launcher), "prepare"],
                env={
                    "PATH": os.environ["PATH"],
                    "HOME": str(root),
                    "PYTHONPATH": str(attacker),
                    "PYTHONHOME": str(attacker),
                    "PYTHONSTARTUP": str(attacker / "sitecustomize.py"),
                    "HELENA_RUN_ROOT": str(run_root),
                    "HELENA_PARTICIPANT_ROOT": str(custody),
                },
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )

            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertFalse(marker.exists())
            self.assertTrue(
                (
                    custody / "synth12-cap64-stochastic-listening-quality-v1"
                ).is_dir()
            )

    def test_ignored_contract_cannot_authorize_a_phase_transition(self) -> None:
        with tempfile.TemporaryDirectory(
            prefix="helena-cap64-launcher-contract-"
        ) as temporary:
            root = Path(temporary).resolve()
            repo = root / "repo"
            definition = (
                repo
                / "experiments"
                / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
            )
            run_root = root / "run"
            custody = root / "custody"
            marker = root / "scorer-ran"
            definition.mkdir(parents=True)
            run_root.mkdir()
            custody.mkdir()
            (definition / "listening_review.py").write_text(
                f"from pathlib import Path\nPath({str(marker)!r}).write_text('ran')\n"
            )
            (definition / "LISTENING_REVIEW.adoc").write_text("protocol\n")
            (definition / ".gitignore").write_text(
                "listening-review-contract.json\n"
            )
            commit_fixture(repo)
            (definition / "listening-review-contract.json").write_text("{}\n")
            response = root / "response.json"
            response.write_text("{}\n")
            (
                custody / "synth12-cap64-stochastic-listening-quality-v1"
            ).mkdir()
            key = (
                run_root
                / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64-listening-key-v1"
            )
            key.mkdir()
            launcher = copy_launcher(root, repo)

            result = subprocess.run(
                ["/bin/zsh", str(launcher), "commit-quality", str(response)],
                env={
                    "PATH": os.environ["PATH"],
                    "HELENA_RUN_ROOT": str(run_root),
                    "HELENA_PARTICIPANT_ROOT": str(custody),
                },
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )

            self.assertNotEqual(result.returncode, 0)
            self.assertIn(
                "listening contract must match a regular file tracked at HEAD",
                result.stderr,
            )
            self.assertFalse(marker.exists())

    def test_post_publication_identity_failure_marks_every_mutating_mode(self) -> None:
        launcher_source = MODULE_PATH.with_name("listening-review.command").read_text()
        for mode in (
            "prepare",
            "commit-quality",
            "publish-ensembles",
            "commit-ensemble",
        ):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory(
                prefix="helena-cap64-launcher-"
            ) as temporary:
                root = Path(temporary).resolve()
                repo = root / "repo"
                definition = (
                    repo
                    / "experiments"
                    / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
                )
                run_root = root / "run"
                custody = root / "custody"
                definition.mkdir(parents=True)
                run_root.mkdir()
                custody.mkdir()
                sentinel = repo / "sentinel"
                sentinel.write_text("clean\n")
                fake_scorer = f"""#!/usr/bin/env python3
import sys
from pathlib import Path

def value(flag):
    return Path(sys.argv[sys.argv.index(flag) + 1])

mode = sys.argv[1]
if mode == "prepare":
    value("--output").mkdir()
    value("--key-output").mkdir()
elif mode == "commit-quality":
    (value("--key").parent / "quality-commitment").mkdir()
elif mode == "publish-ensembles":
    value("--output").mkdir()
elif mode == "commit-ensemble":
    (value("--key").parent / "ensemble-commitment").mkdir()
else:
    raise SystemExit(2)
Path({str(sentinel)!r}).write_text("changed\\n")
print("{{}}")
"""
                (definition / "listening_review.py").write_text(fake_scorer)
                (definition / "LISTENING_REVIEW.adoc").write_text("protocol\n")
                (definition / "listening-review-contract.json").write_text("{}\n")
                (definition / "listening-quality-contract.json").write_text("{}\n")
                (definition / "listening-ensemble-contract.json").write_text("{}\n")
                response = root / "response.json"
                response.write_text("{}\n")
                quality_package = (
                    custody / "synth12-cap64-stochastic-listening-quality-v1"
                )
                ensemble_package = (
                    custody / "synth12-cap64-stochastic-listening-ensemble-v1"
                )
                key = (
                    run_root
                    / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64-listening-key-v1"
                )
                if mode != "prepare":
                    quality_package.mkdir()
                    key.mkdir()
                if mode == "publish-ensembles":
                    (key / "quality-commitment").mkdir()
                if mode == "commit-ensemble":
                    (key / "quality-commitment").mkdir()
                    ensemble_package.mkdir()
                subprocess.run(
                    ["git", "init", "-q"],
                    cwd=repo,
                    check=True,
                )
                subprocess.run(
                    ["git", "config", "user.name", "Test"],
                    cwd=repo,
                    check=True,
                )
                subprocess.run(
                    ["git", "config", "user.email", "test@example.invalid"],
                    cwd=repo,
                    check=True,
                )
                subprocess.run(["git", "add", "."], cwd=repo, check=True)
                subprocess.run(
                    ["git", "commit", "-qm", "fixture"],
                    cwd=repo,
                    check=True,
                )
                launcher = root / "listening-review.command"
                launcher.write_text(
                    launcher_source.replace(
                        'repo="${HELENA_ROOT:-$(pwd)}"',
                        f"repo={shlex.quote(str(repo))}",
                        1,
                    )
                )
                launcher.chmod(0o700)
                command = ["/bin/zsh", str(launcher), mode]
                if mode in ("commit-quality", "commit-ensemble"):
                    command.append(str(response))
                result = subprocess.run(
                    command,
                    env={
                        "PATH": os.environ["PATH"],
                        "HELENA_RUN_ROOT": str(run_root),
                        "HELENA_PARTICIPANT_ROOT": str(custody),
                    },
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                marker = {
                    "prepare": quality_package / "failed",
                    "commit-quality": key / "quality-commitment" / "failed",
                    "publish-ensembles": ensemble_package / "failed",
                    "commit-ensemble": key / "ensemble-commitment" / "failed",
                }[mode]
                self.assertTrue(marker.is_file(), result.stdout + result.stderr)
                self.assertEqual(
                    marker.read_text().strip(),
                    "source identity changed after publication",
                )

    def test_path_and_git_environment_cannot_hide_a_dirty_worktree(self) -> None:
        with tempfile.TemporaryDirectory(
            prefix="helena-cap64-launcher-status-"
        ) as temporary:
            root = Path(temporary).resolve()
            repo = root / "repo"
            definition = (
                repo
                / "experiments"
                / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
            )
            run_root = root / "run"
            custody = root / "custody"
            binary = root / "bin"
            decoy = root / "decoy"
            definition.mkdir(parents=True)
            run_root.mkdir()
            custody.mkdir()
            binary.mkdir()
            decoy.mkdir()
            (definition / "listening_review.py").write_text("print('{}')\n")
            (definition / "LISTENING_REVIEW.adoc").write_text("protocol\n")
            subprocess.run(["/usr/bin/git", "init", "-q"], cwd=repo, check=True)
            subprocess.run(
                ["/usr/bin/git", "config", "user.name", "Test"],
                cwd=repo,
                check=True,
            )
            subprocess.run(
                ["/usr/bin/git", "config", "user.email", "test@example.invalid"],
                cwd=repo,
                check=True,
            )
            subprocess.run(["/usr/bin/git", "add", "."], cwd=repo, check=True)
            subprocess.run(
                ["/usr/bin/git", "commit", "-qm", "fixture"],
                cwd=repo,
                check=True,
            )
            (definition / "LISTENING_REVIEW.adoc").write_text("dirty protocol\n")
            (decoy / "sentinel").write_text("clean\n")
            commit_fixture(decoy)
            git_wrapper = binary / "git"
            git_wrapper.write_text(
                """#!/bin/zsh
for argument in "$@"; do
  [[ "$argument" == rev-parse ]] && {
    print 0000000000000000000000000000000000000000
    exit 0
  }
  [[ "$argument" == status ]] && exit 0
done
exit 0
"""
            )
            git_wrapper.chmod(0o700)
            launcher = root / "listening-review.command"
            launcher.write_text(
                MODULE_PATH.with_name("listening-review.command")
                .read_text()
                .replace(
                    'repo="${HELENA_ROOT:-$(pwd)}"',
                    f"repo={shlex.quote(str(repo))}",
                    1,
                )
            )
            launcher.chmod(0o700)
            result = subprocess.run(
                ["/bin/zsh", str(launcher), "prepare"],
                env={
                    "PATH": f"{binary}:/usr/bin:/bin",
                    "GIT_DIR": str(decoy / ".git"),
                    "GIT_WORK_TREE": str(decoy),
                    "HELENA_RUN_ROOT": str(run_root),
                    "HELENA_PARTICIPANT_ROOT": str(custody),
                },
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(
                "refusing a listening operation from a dirty worktree",
                result.stderr,
            )
            self.assertFalse(
                (
                    custody
                    / "synth12-cap64-stochastic-listening-quality-v1"
                ).exists()
            )


if __name__ == "__main__":
    unittest.main()
