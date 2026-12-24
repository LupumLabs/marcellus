import importlib.util
import os
import shlex
import shutil
import subprocess
import sys
import sysconfig
import tempfile
import unittest
from pathlib import Path
from textwrap import dedent

SUBINTERP_MOD = (
    "_interpreters"
    if importlib.util.find_spec("_interpreters") is not None
    else "_xxsubinterpreters"
    if importlib.util.find_spec("_xxsubinterpreters") is not None
    else None
)

# Stops a hung child; never a bound on speed.
HANG_GUARD_SECONDS = 600


class InterpreterTests(unittest.TestCase):
    @unittest.skipUnless(
        SUBINTERP_MOD is not None,
        "requires CPython's subinterpreter test module",
    )
    def test_subinterpreter_imports_leave_main_imports_available(self):
        script = dedent(
            f"""
            from importlib import import_module, metadata
            import sys
            import {SUBINTERP_MOD} as interpreters

            distribution = metadata.distribution("navier")
            package_root = str(distribution.locate_file(""))

            rejection = '''
            from importlib import import_module
            import sys

            sys.path.insert(0, package_root)
            try:
                import_module("navier._native")
            except ImportError as error:
                if "main CPython interpreter" not in str(error):
                    raise
            else:
                raise AssertionError("native import succeeded in a subinterpreter")
            '''

            def reject_subinterpreter_import():
                if "{SUBINTERP_MOD}" == "_interpreters":
                    # Use a legacy shared-GIL subinterpreter so CPython's loader runs
                    # Navier's own main-interpreter guard rather than rejecting earlier.
                    interpreter = interpreters.create("legacy")
                else:
                    # On CPython 3.12, `_xxsubinterpreters.create()` defaults to isolated=True;
                    # request shared-GIL (`isolated=False`) when supported so Navier's guard runs.
                    try:
                        interpreter = interpreters.create(isolated=False)
                    except TypeError:
                        interpreter = interpreters.create()
                try:
                    exc = interpreters.run_string(
                        interpreter, rejection, shared={{"package_root": package_root}}
                    )
                    assert exc is None, f"subinterpreter raised unexpected error: {{exc!r}}"
                finally:
                    interpreters.destroy(interpreter)

            reject_subinterpreter_import()
            native = import_module("navier._native")
            del sys.modules["navier._native"]
            reimported = import_module("navier._native")
            assert reimported is not native
            assert reimported.HomPoly is native.HomPoly
            reject_subinterpreter_import()
            """
        )
        result = subprocess.run(
            [sys.executable, "-I", "-B", "-c", script],
            capture_output=True,
            text=True,
            timeout=HANG_GUARD_SECONDS,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    @staticmethod
    def _embedding_compile_flags():
        if sys.platform == "win32":
            return None, "POSIX CPython embedding toolchain check not supported on Windows"

        cc_var = sysconfig.get_config_var("CC") or ""
        cc_tokens = shlex.split(cc_var) if cc_var else []
        cc = (
            (shutil.which(cc_tokens[0]) if cc_tokens else None)
            or shutil.which("cc")
            or shutil.which("clang")
            or shutil.which("gcc")
        )
        include_dir = sysconfig.get_path("include")
        plat_include_dir = sysconfig.get_path("platinclude")
        libdir = sysconfig.get_config_var("LIBDIR")
        libpl = sysconfig.get_config_var("LIBPL")
        if not cc or not include_dir or not (libdir or libpl):
            return None, "CPython embedding toolchain metadata unavailable"

        is_shared = bool(sysconfig.get_config_var("Py_ENABLE_SHARED"))
        ldlibrary = sysconfig.get_config_var("LDLIBRARY") or ""
        if ldlibrary.endswith((".so", ".dylib")) or ".so." in ldlibrary:
            is_shared = True

        cflags = []
        ldflags = []

        # Prefer the matching interpreter's pythonX.Y-config --includes / --embed --ldflags.
        bin_dir = Path(sys.base_prefix) / "bin"
        py_config = None
        for name in (
            f"python{sys.version_info.major}.{sys.version_info.minor}-config",
            "python3-config",
        ):
            candidate = bin_dir / name
            if candidate.exists() and os.access(candidate, os.X_OK):
                py_config = candidate
                break

        used_py_config = False
        if py_config is not None:
            inc_proc = subprocess.run(
                [str(py_config), "--includes"],
                capture_output=True,
                text=True,
                timeout=HANG_GUARD_SECONDS,
                check=False,
            )
            ld_proc = subprocess.run(
                [str(py_config), "--embed", "--ldflags"],
                capture_output=True,
                text=True,
                timeout=HANG_GUARD_SECONDS,
                check=False,
            )
            if inc_proc.returncode == 0 and ld_proc.returncode == 0:
                cflags.extend(shlex.split(inc_proc.stdout))
                ldflags.extend(shlex.split(ld_proc.stdout))
                used_py_config = True

        if not used_py_config:
            cflags.extend(["-I", include_dir])
            if plat_include_dir and plat_include_dir != include_dir:
                cflags.extend(["-I", plat_include_dir])
            if ldlibrary:
                candidates = [
                    Path(directory) / ldlibrary for directory in (libdir, libpl) if directory
                ]
                lib_path = next((path for path in candidates if path.exists()), None)
                if lib_path is None:
                    return None, f"CPython embedding library {ldlibrary} not found in LIBDIR/LIBPL"
                ldflags.append(str(lib_path))
            else:
                ldversion = sysconfig.get_config_var("LDVERSION") or sysconfig.get_config_var(
                    "VERSION"
                )
                if not ldversion:
                    return None, "CPython embedding library name unavailable"
                ldflags.append(f"-lpython{ldversion}")
            for var in ("LIBS", "SYSLIBS"):
                val = sysconfig.get_config_var(var)
                if val:
                    ldflags.extend(shlex.split(val))

        # Standalone and distro builds may keep libpython in LIBDIR or LIBPL.
        prefix_ldflags = []
        for directory in (libdir, libpl):
            if directory and f"-L{directory}" not in prefix_ldflags:
                prefix_ldflags.append(f"-L{directory}")
        if is_shared and libdir:
            prefix_ldflags.append(f"-Wl,-rpath,{libdir}")
        elif not is_shared:
            # Static CPython hosts must export CPython symbols for extension modules.
            link_for_shared = sysconfig.get_config_var("LINKFORSHARED")
            if link_for_shared:
                prefix_ldflags.extend(shlex.split(link_for_shared))

        return (cc, cflags, prefix_ldflags + ldflags), None

    def test_reinitialized_cpython_process_rejects_native_import(self):
        toolchain, skip_reason = self._embedding_compile_flags()
        if toolchain is None:
            self.skipTest(skip_reason)
        cc, cflags, ldflags = toolchain

        from importlib import metadata

        package_root = str(metadata.distribution("navier").locate_file(""))
        probe_source = dedent(
            """
            #include <Python.h>
            int main(void) {
                PyConfig config;
                PyConfig_InitPythonConfig(&config);
                PyConfig_Clear(&config);
                return 0;
            }
            """
        )
        c_source = dedent(
            """
            #include <Python.h>
            #include <stdio.h>
            #include <stdlib.h>

            static void configure_and_init(const char *python_home, const char *pkg_root) {
                PyConfig config;
                PyConfig_InitPythonConfig(&config);
                PyStatus status = PyConfig_SetBytesString(&config, &config.home, python_home);
                if (PyStatus_Exception(status)) {
                    Py_ExitStatusException(status);
                }
                status = Py_InitializeFromConfig(&config);
                PyConfig_Clear(&config);
                if (PyStatus_Exception(status)) {
                    Py_ExitStatusException(status);
                }
                PyObject *sys_path = PySys_GetObject("path");
                PyObject *root_obj = PyUnicode_FromString(pkg_root);
                if (!sys_path || !root_obj || PyList_Insert(sys_path, 0, root_obj) != 0) {
                    PyErr_Print();
                    exit(2);
                }
                Py_DECREF(root_obj);
            }

            int main(int argc, char **argv) {
                if (argc < 3) {
                    fprintf(stderr, "usage: embed <python_home> <package_root>\\n");
                    return 2;
                }
                const char *python_home = argv[1];
                const char *pkg_root = argv[2];

                configure_and_init(python_home, pkg_root);
                PyObject *mod = PyImport_ImportModule("navier._native");
                if (!mod) {
                    PyErr_Print();
                    return 3;
                }
                Py_DECREF(mod);
                if (Py_FinalizeEx() < 0) {
                    fprintf(stderr, "Py_FinalizeEx failed\\n");
                    return 4;
                }

                configure_and_init(python_home, pkg_root);
                int rc = PyRun_SimpleString(
                    "import importlib\\n"
                    "try:\\n"
                    "    importlib.import_module('navier._native')\\n"
                    "except ImportError as exc:\\n"
                    "    assert 'after CPython finalization' in str(exc), f'unexpected ImportError: {exc}'\\n"
                    "else:\\n"
                    "    raise AssertionError('native import succeeded after Py_FinalizeEx')\\n"
                );
                if (Py_FinalizeEx() < 0) {
                    return 5;
                }
                return rc == 0 ? 0 : 6;
            }
            """
        )

        with tempfile.TemporaryDirectory() as tmpdir:
            probe_src = Path(tmpdir) / "embed_probe.c"
            probe_bin = Path(tmpdir) / "embed_probe"
            probe_src.write_text(probe_source, encoding="utf-8")
            probe_comp = subprocess.run(
                [cc, *cflags, str(probe_src), *ldflags, "-o", str(probe_bin)],
                capture_output=True,
                text=True,
                timeout=HANG_GUARD_SECONDS,
                check=False,
            )
            if probe_comp.returncode == 0:
                # Some CPython builds name a libpython path that does not exist.
                probe_comp = subprocess.run(
                    [str(probe_bin)],
                    capture_output=True,
                    text=True,
                    timeout=HANG_GUARD_SECONDS,
                    check=False,
                )
            if probe_comp.returncode != 0:
                detail = (probe_comp.stderr or probe_comp.stdout).strip().splitlines()
                summary = detail[-1] if detail else f"exit code {probe_comp.returncode}"
                self.skipTest(f"compatible CPython embedding toolchain unavailable: {summary}")

            src_path = Path(tmpdir) / "embed_restart.c"
            bin_path = Path(tmpdir) / "embed_restart"
            src_path.write_text(c_source, encoding="utf-8")
            compile_cmd = [cc, *cflags, str(src_path), *ldflags, "-o", str(bin_path)]
            comp = subprocess.run(
                compile_cmd,
                capture_output=True,
                text=True,
                timeout=HANG_GUARD_SECONDS,
                check=False,
            )
            self.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)
            env = os.environ.copy()
            env.pop("PYTHONHOME", None)
            run = subprocess.run(
                [str(bin_path), sys.base_prefix, package_root],
                capture_output=True,
                text=True,
                env=env,
                timeout=HANG_GUARD_SECONDS,
                check=False,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
