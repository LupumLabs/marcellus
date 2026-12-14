import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const dir = mkdtempSync(join(tmpdir(), "navier-consumer-"));
const npm = process.env.npm_execpath;
const run = (cwd, ...args) => execFileSync(process.execPath, args, {
  cwd, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"], timeout: 180000,
});

const targets = {
  "darwin-arm64": "darwin-arm64.node",
  "darwin-x64": "darwin-x64.node",
  "linux-arm64": "linux-arm64.node",
  "linux-x64": "linux-x64.node",
  "win32-x64": "win32-x64.node",
};

function checkBinary(target, bytes) {
  const [platform, arch] = target.split("-");
  if (platform === "darwin") {
    assert.equal(bytes.readUInt32LE(0), 0xfeedfacf, target); // Mach-O 64
    assert.equal(bytes.readUInt32LE(4), arch === "arm64" ? 0x0100000c : 0x01000007, target);
  } else if (platform === "linux") {
    assert.equal(bytes.toString("hex", 0, 6), "7f454c460201", target); // ELF64, little endian
    assert.equal(bytes.readUInt16LE(18), arch === "arm64" ? 183 : 62, target);
  } else {
    assert.equal(bytes.toString("ascii", 0, 2), "MZ", target);
    const pe = bytes.readUInt32LE(60);
    assert.equal(bytes.readUInt32LE(pe), 0x4550, target);
    assert.equal(bytes.readUInt16LE(pe + 4), 0x8664, target);
  }
}

function checkSource(archive) {
  const paths = new Set(execFileSync("tar", ["-tzf", archive], {
    encoding: "utf8", maxBuffer: 8 << 20,
  }).split(/\r?\n/));
  for (const file of ["CentreRecord", "DatumRecord", "N4Record"]) {
    const path = `navier/proofs/Navier/Stokes3Analytic/${file}.lean`;
    assert.ok(paths.has(path), path);
  }
  for (const file of ["Cargo.lock", "ts/Cargo.lock", "ts/src/lib.rs", "ts/index.ts", "ts/build.mjs"]) {
    assert.ok(paths.has("navier/" + file), file);
  }
}

try {
  const release = process.argv[2] && resolve(process.argv[2]);
  const [archive] = JSON.parse(run(".", npm, "pack", "--json", "--pack-destination", dir,
    ...(release ? [release] : [])));
  const table = release ? targets : { [`${process.platform}-${process.arch}`]: "navier.node" };
  const expected = [
    "dist/index.js", "dist/index.d.ts", "dist/target.json", "dist/LICENSE",
    "dist/THIRD-PARTY-NOTICES.txt", "dist/COPYRIGHT-library.html",
    ...Object.values(table).map(file => "dist/" + file),
    ...(release ? ["source.tar.gz"] : []),
  ];
  assert.deepEqual(archive.files.map(f => f.path).sort(), [...expected, "package.json", "README.md"].sort());
  writeFileSync(join(dir, "package.json"), JSON.stringify({ private: true }));
  run(dir, npm, "install", "--offline", "--ignore-scripts", "--no-audit", "--no-fund", "./" + archive.filename);
  const root = join(dir, "node_modules/navier");
  const dist = join(root, "dist");
  const manifest = JSON.parse(readFileSync(join(root, "package.json"), "utf8"));
  assert.deepEqual(manifest.files.sort(), expected.sort());
  assert.deepEqual(JSON.parse(readFileSync(join(dist, "target.json"), "utf8")), table);
  if (release) {
    assert.ok(!manifest.private && !manifest.scripts && !manifest.dependencies && !manifest.devDependencies);
    for (const [target, file] of Object.entries(table)) checkBinary(target, readFileSync(join(dist, file)));
    checkSource(join(root, "source.tar.gz"));
  } else {
    assert.equal(manifest.private, true);
  }
  const notices = readFileSync(join(dist, "THIRD-PARTY-NOTICES.txt"), "utf8");
  for (const name of ["neon", "rustfft", "libloading", "UNICODE LICENSE V3"]) assert.ok(notices.includes(name));
  // Git can check out the same license with CRLF on Windows.
  const licenseText = path => readFileSync(path, "utf8").replaceAll("\r\n", "\n");
  assert.equal(licenseText(join(dist, "LICENSE")), licenseText("../LICENSE"));
  run(dir, "--eval", `
    const { HomPoly } = require("navier");
    require("node:assert/strict").deepEqual(new HomPoly([2n, 1n]).deriv().coeffs, [-1n]);
  `);
  run(dir, "--input-type=module", "--eval", `
    import { PeriodicTransport, certifyActionBenchmark } from "navier";
    import assert from "node:assert/strict";
    const out = await new PeriodicTransport(3, 1, 0, 0).evolve([1, 0, 0], 1);
    assert.ok(out instanceof Float64Array);
    assert.deepEqual((await certifyActionBenchmark("forced_jump")).lower, { numerator: 8n, denominator: 3n });
  `);
  if (release) {
    const suites = ["exact.test.mjs", "simulation.test.mjs"];
    for (const name of suites) copyFileSync(join("tests", name), join(dir, name));
    run(dir, "--test", ...suites);
  }
  const consumers = ["consumer.cts", "consumer.mts"];
  for (const name of consumers) copyFileSync(join("tests", name), join(dir, name));
  run(dir, resolve("node_modules/typescript/bin/tsc"), "--strict", "--noEmit", "--target", "ES2022",
    "--module", "NodeNext", ...consumers);
  console.log(`Verified ${archive.filename} in an offline, script-free installation`);
} finally {
  rmSync(dir, { recursive: true, force: true });
}
