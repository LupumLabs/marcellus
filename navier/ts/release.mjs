// Assemble one registry tarball. Local npm pack remains a private, single-host build.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  copyFileSync, cpSync, lstatSync, mkdirSync, mkdtempSync, readdirSync, readFileSync,
  realpathSync, renameSync, rmSync, writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join, resolve } from "node:path";

const companion = "minerva-1a6fbccb4a0d3893bb3269114093d3d383c1e7de";
const npm = process.env.npm_execpath;
const output = resolve("release");
const temp = realpathSync(mkdtempSync(join(tmpdir(), "navier-release-")));
const source = join(temp, "source");
const repo = join(source, "navier");
const ts = join(repo, "ts");

function run(cwd, command, ...args) {
  execFileSync(command, args, { cwd, stdio: "inherit" });
}

function copy(from, to) {
  cpSync(from, to, {
    recursive: true,
    filter(path) {
      const entry = lstatSync(path);
      if (entry.isDirectory()) return true;
      if (!entry.isFile()) throw new Error(`Non-regular source input: ${path}`);
      return !path.endsWith("/.DS_Store");
    },
  });
}

// The pinned sibling can be a linked checkout with no usable Git metadata.
// Hash the exact copied files before archiving or compiling them.
function checkCompanion() {
  const root = join(source, companion);
  const hash = createHash("sha256");
  for (const path of readdirSync(root, { recursive: true }).sort()) {
    const file = join(root, path);
    if (lstatSync(file).isFile()) {
      hash.update(path).update("\0").update(createHash("sha256").update(readFileSync(file)).digest());
    }
  }
  assert.equal(hash.digest("hex"), "4fc4907cc6fa2aef18844dda9f3b8edcfd61c8e23f7bf0c6fe71887ac919a70c",
    "Minerva source differs from the release snapshot");
}

function snapshot() {
  // Exclude other staged and untracked workspace changes from the published binaries and source.
  const crates = ["navier-action", "navier-arith", "navier-core", "navier-env", "navier-rounding", "stokes"];
  const files = ["Cargo.toml", "LICENSE", "README.md", "src"];
  mkdirSync(ts, { recursive: true });
  const archive = join(temp, "workspace.tar");
  run("..", "git", "archive", "--output", archive, "HEAD", "--", ...files, "Cargo.lock", "examples", "tests",
    "proofs/Navier/Stokes3Analytic/CentreRecord.lean",
    "proofs/Navier/Stokes3Analytic/DatumRecord.lean",
    "proofs/Navier/Stokes3Analytic/N4Record.lean",
    ...crates.flatMap(name => files.map(file => `crates/${name}/${file}`)));
  run(repo, "tar", "-xf", archive);
  const bindings = execFileSync("git", ["ls-files", "-z", "--", "src", "tests"], { encoding: "utf8" });
  for (const path of ["Cargo.toml", "Cargo.lock", "README.md", "index.ts", "tsconfig.json",
                      "package.json", "package-lock.json", "build.mjs", "release.mjs",
                      ...bindings.split("\0").filter(Boolean)]) {
    copy(path, join(ts, path));
  }
  for (const name of ["minerva", "vav", "issy", "potentia", "affectus"]) {
    const paths = ["src", "Cargo.toml", "README.md", "LICENSE-APACHE", "LICENSE-MIT"];
    // Cargo validates explicit targets when testing the parent workspace.
    if (name === "vav" || name === "issy") paths.push("examples", "tests");
    if (name === "vav") paths.push("agda", "rzk");
    for (const path of paths) {
      copy(join("../..", companion, name, path), join(source, companion, name, path));
    }
  }
  checkCompanion();
  run(source, "tar", "-czf", join(temp, "source.tar.gz"), "navier", companion);
}

try {
  assert.equal(process.platform, "darwin", "The release build requires the macOS SDK");
  process.env.COPYFILE_DISABLE = "1";
  snapshot();
  // rustc uses this tool for raw-dylib imports on the Windows GNU target.
  writeFileSync(join(temp, "x86_64-w64-mingw32-dlltool"), '#!/bin/sh\nexec zig dlltool "$@"\n', { mode: 0o755 });
  process.env.PATH = `${temp}:${process.env.PATH}`;
  process.env.CARGO_TARGET_DIR = join(temp, "target");
  process.env.CARGO_ENCODED_RUSTFLAGS = [
    `--remap-path-prefix=${homedir()}=/home/build`,
    `--remap-path-prefix=${temp}=/build`,
  ].join("\x1f");
  run(ts, process.execPath, npm, "ci", "--ignore-scripts", "--no-audit", "--no-fund");
  run(ts, process.execPath, "node_modules/typescript/bin/tsc");
  run(ts, process.execPath, "build.mjs", "--pack", "--multi");

  const manifest = JSON.parse(readFileSync(join(ts, "package.json"), "utf8"));
  const binaries = JSON.parse(readFileSync(join(ts, "dist/target.json"), "utf8"));
  delete manifest.private;
  delete manifest.scripts;
  delete manifest.devDependencies;
  manifest.files = manifest.files.filter(path => path !== "dist/navier.node");
  manifest.files.push(...Object.values(binaries).map(file => `dist/${file}`), "source.tar.gz");
  manifest.os = ["darwin", "linux", "win32"];
  manifest.cpu = ["arm64", "x64"];
  writeFileSync(join(ts, "package.json"), JSON.stringify(manifest, null, 2) + "\n");
  renameSync(join(temp, "source.tar.gz"), join(ts, "source.tar.gz"));
  run(ts, process.execPath, npm, "pack", "--pack-destination", temp);
  const filename = `${manifest.name}-${manifest.version}.tgz`;
  const tarball = join(temp, filename);
  run(ts, process.execPath, "tests/pack.mjs", tarball);
  mkdirSync(output, { recursive: true });
  const staging = mkdtempSync(join(output, ".verified-"));
  try {
    copyFileSync(tarball, join(staging, filename));
    renameSync(join(staging, filename), join(output, filename));
  } finally {
    rmSync(staging, { recursive: true, force: true });
  }
  console.log(`Verified release: ${join(output, filename)}`);
} finally {
  rmSync(temp, { recursive: true, force: true });
}
