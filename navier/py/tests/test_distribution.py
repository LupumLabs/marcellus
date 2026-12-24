import ast
from email.parser import Parser
from importlib.metadata import distribution
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
from textwrap import dedent
from unittest import TestCase
import zipfile

# Stops a hung child; never a bound on speed.
HANG_GUARD_SECONDS = 3600


class DistributionTests(TestCase):
    def test_installed_wheel_targets_cpython_310_stable_abi(self):
        wheel = distribution("navier").read_text("WHEEL")
        self.assertIsNotNone(wheel)
        tags = Parser().parsestr(wheel).get_all("Tag", [])
        self.assertTrue(tags, "WHEEL must declare a compatibility tag")
        for tag in tags:
            with self.subTest(tag=tag):
                self.assertRegex(tag, r"^cp310-abi3-[\w.]+$")

    def test_installed_third_party_notice(self):
        package = distribution("navier")
        name = "THIRD-PARTY-NOTICES.txt"
        self.assertTrue(
            {"LICENSE.txt", name}.issubset(
                package.metadata.get_all("License-File", [])
            )
        )

        notices = [
            path
            for path in package.files or ()
            if path.name == name
            and path.parent.name == "licenses"
            and path.parent.parent.name.endswith(".dist-info")
        ]
        self.assertEqual(len(notices), 1)
        notice = notices[0].read_text(encoding="utf-8")
        self.assertIn("navier-env", notice)
        self.assertIn("navier-rounding", notice)
        self.assertIn("unicode-ident", notice)
        self.assertIn("unicode-normalization", notice)
        self.assertIn("UNICODE LICENSE V3", notice)
        self.assertIn("pyo3", notice)
        self.assertIn("rustfft", notice)
        self.assertIn("Amanieu d'Antras", notice)
        self.assertIn("Andrew Gallant", notice)
        self.assertIn("Jonas Schievink", notice)
        self.assertIn("UNLICENSE", notice)

    def test_installed_typing_files(self):
        package = distribution("navier")
        files = {path.as_posix(): path for path in package.files or ()}
        for name in (
            "navier/py.typed",
            "navier/_native.pyi",
            "navier/rlvr/__init__.py",
            "navier/rlvr/__main__.py",
            "navier/rlvr/adapters.py",
        ):
            with self.subTest(name=name):
                self.assertIn(name, files)
                files[name].read_text(encoding="utf-8")
        stub_src = files["navier/_native.pyi"].read_text(encoding="utf-8")
        tree = ast.parse(stub_src)
        self.assertIn("_IntSeq = Iterable[int]", stub_src)
        self.assertIn("_FloatSeq = Iterable[float]", stub_src)
        self.assertIn("bytes", stub_src)
        self.assertIn("bytearray", stub_src)
        self.assertIn("mappings", stub_src)
        self.assertIn("sets", stub_src)
        self.assertIn("leaves: Iterable[DyadicLeaf]", stub_src)
        self.assertIn("terms: Iterable[UnitSquareTerm]", stub_src)
        # Verify no narrow Sequence[...] or Iterator[...] parameter annotations remain in _native.pyi.
        for node in ast.walk(tree):
            if isinstance(node, ast.arg) and node.annotation is not None:
                ann = ast.unparse(node.annotation)
                self.assertNotIn("Sequence[", ann, f"narrow Sequence annotation on {node.arg}: {ann}")
                self.assertNotIn("Iterator[", ann, f"narrow Iterator annotation on {node.arg}: {ann}")

        # Verify every public (non-underscore) top-level symbol in _native.pyi exists at runtime.
        import navier._native as native

        declared_public = set()
        for node in tree.body:
            if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                if not node.name.startswith("_"):
                    declared_public.add(node.name)
            elif isinstance(node, ast.Assign):
                for target in node.targets:
                    if isinstance(target, ast.Name) and not target.id.startswith("_"):
                        declared_public.add(target.id)
            elif isinstance(node, ast.AnnAssign):
                if isinstance(node.target, ast.Name) and not node.target.id.startswith("_"):
                    declared_public.add(node.target.id)
        for name in sorted(declared_public):
            self.assertTrue(
                hasattr(native, name),
                f"_native.pyi declares public symbol {name!r} absent from navier._native",
            )
        runtime_public = {name for name in dir(native) if not name.startswith("_")}
        self.assertEqual(
            runtime_public - declared_public,
            set(),
            f"navier._native exports untyped public symbols: {sorted(runtime_public - declared_public)}",
        )

    def test_sdist_builds_wheel_standalone_and_smoke_tests(self):
        py_dir = Path(__file__).resolve().parents[1]
        if not (py_dir / "pyproject.toml").is_file() or not (py_dir / "Cargo.toml").is_file():
            self.skipTest("source checkout metadata unavailable for sdist verification")
        uv = shutil.which("uv")
        if uv is None:
            self.skipTest("uv CLI unavailable for sdist build verification")

        with tempfile.TemporaryDirectory(prefix="navier-sdist-check-") as tmpdir:
            tmp_path = Path(tmpdir)
            sdist_out = tmp_path / "sdist"
            isolated = tmp_path / "isolated"
            wheel_out = tmp_path / "wheel"
            unpacked = tmp_path / "unpacked"
            cargo_target = tmp_path / "cargo-target"
            for directory in (sdist_out, isolated, wheel_out, unpacked):
                directory.mkdir()

            build_env = os.environ.copy()
            build_env["CARGO_TARGET_DIR"] = str(cargo_target)

            sdist_proc = subprocess.run(
                [uv, "--no-config", "build", "--sdist", "--out-dir", str(sdist_out), str(py_dir)],
                capture_output=True,
                text=True,
                env=build_env,
                timeout=HANG_GUARD_SECONDS,
                check=False,
            )
            self.assertEqual(
                sdist_proc.returncode,
                0,
                f"sdist build failed:\n{sdist_proc.stdout}\n{sdist_proc.stderr}",
            )

            sdists = sorted(sdist_out.glob("navier-*.tar.gz"))
            self.assertEqual(len(sdists), 1, f"expected one sdist archive, found {sdists}")
            sdist_archive = sdists[0]

            with tarfile.open(sdist_archive, "r:gz") as tf:
                names = set(tf.getnames())
                roots = {name.split("/", 1)[0] for name in names if name}
                self.assertEqual(len(roots), 1, f"unexpected sdist top-level roots: {roots}")
                root = next(iter(roots))
                self.assertIn(f"{root}/pyproject.toml", names)
                self.assertIn(f"{root}/LICENSE.txt", names)
                self.assertIn(f"{root}/THIRD-PARTY-NOTICES.txt", names)
                self.assertIn(f"{root}/Cargo.toml", names, "sdist must bundle the navier manifest")
                self.assertIn(f"{root}/py/Cargo.toml", names)
                if sys.version_info >= (3, 12):
                    tf.extractall(isolated, filter="data")
                else:
                    for member in tf.getmembers():
                        member_path = Path(member.name)
                        self.assertFalse(member_path.is_absolute(), member.name)
                        self.assertNotIn("..", member_path.parts, member.name)
                        self.assertFalse(member.issym() or member.islnk(), member.name)
                    tf.extractall(isolated)

            sdist_root = isolated / root
            self.assertTrue(sdist_root.is_dir())

            # Build the wheel strictly from the extracted sdist in an isolated directory.
            wheel_proc = subprocess.run(
                [
                    uv,
                    "--no-config",
                    "build",
                    "--wheel",
                    "--python",
                    sys.executable,
                    "--out-dir",
                    str(wheel_out),
                    str(sdist_root),
                ],
                cwd=isolated,
                capture_output=True,
                text=True,
                env=build_env,
                timeout=HANG_GUARD_SECONDS,
                check=False,
            )
            self.assertEqual(
                wheel_proc.returncode,
                0,
                f"standalone wheel build from sdist failed:\n{wheel_proc.stdout}\n{wheel_proc.stderr}",
            )

            wheels = sorted(wheel_out.glob("navier-*.whl"))
            self.assertEqual(len(wheels), 1, f"expected one wheel, found {wheels}")
            with zipfile.ZipFile(wheels[0], "r") as zf:
                zf.extractall(unpacked)
            (metadata,) = unpacked.glob("navier-*.dist-info/METADATA")
            self.assertEqual(
                Parser().parsestr(metadata.read_text("utf-8")).get_payload().strip(),
                (py_dir / "README.md").read_text("utf-8").strip(),
                "the wheel must describe the Python package, not the repository",
            )

            smoke_script = dedent(
                """
                from pathlib import Path
                import sys

                unpacked_root = Path(sys.argv[1]).resolve()
                sys.path.insert(0, str(unpacked_root))

                import navier
                import navier._native as native

                assert Path(navier.__file__).resolve().is_relative_to(unpacked_root), navier.__file__
                assert Path(native.__file__).resolve().is_relative_to(unpacked_root), native.__file__

                poly = navier.HomPoly([2, 1])
                assert poly.controls_positive() == (True, "ok")

                transport = navier.PeriodicTransport(8, 1.0, 0.01, 0.2)
                evolved = transport.evolve([1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], 0.1)
                assert abs(sum(evolved) - 1.0) < 1e-12

                leaves = navier.propose_unit_sign_leaves([1, 0, 1])
                res = navier.verify_unit_sign(
                    "positive",
                    [1, 0, 1],
                    scale=1,
                    left_order=0,
                    right_order=0,
                    root=[1],
                    factor=[1, 0, 1],
                    leaves=leaves,
                )
                assert res.ok, res
                assert navier.check_radii_polynomial_contraction(1, 1, 1, 4, 4) == (True, "ok")

                # Smoke-test RLVR environments, TRL/verl adapters, and zero-trust audit in the unpacked wheel.
                from navier.rlvr import (
                    NavierRewardFunction,
                    audit_trajectory,
                    generate_task_spec,
                    run_interactive_episode,
                    task_coords_dict,
                    verl_compute_score,
                )
                from navier.rlvr.__main__ import baseline_prompt_policy

                r_spec = generate_task_spec("residue_sign", "test", "easy", 0)
                f_spec = generate_task_spec("film", "test", "easy", 0)
                b_spec = generate_task_spec("barrier", "test", "easy", 0)
                assert navier.BarrierEnv(b_spec.task).task_id_hex == b_spec.task_id_hex
                assert navier.FilmEnv(f_spec.task).fork().task_id_hex == f_spec.task_id_hex

                traj = run_interactive_episode(r_spec, baseline_prompt_policy, max_turns=2)
                assert traj.settled is True and audit_trajectory(traj).ok is True

                rf = NavierRewardFunction()
                coords = task_coords_dict(r_spec)
                win_txt = traj.turns[0].raw_action
                assert rf([win_txt], ground_truth=[coords]) == [1.0]
                v_out = verl_compute_score("navier/residue_sign", win_txt, coords)
                assert v_out["score"] == 1.0 and v_out["settled"] is True
                """
            )
            smoke_proc = subprocess.run(
                [sys.executable, "-I", "-B", "-c", smoke_script, str(unpacked)],
                cwd=tmp_path,
                capture_output=True,
                text=True,
                timeout=HANG_GUARD_SECONDS,
                check=False,
            )
            self.assertEqual(
                smoke_proc.returncode,
                0,
                f"sdist-built wheel smoke test failed:\n{smoke_proc.stdout}\n{smoke_proc.stderr}",
            )
