import { execFileSync } from "node:child_process";
import { copyFileSync, readFileSync, readdirSync, renameSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { delimiter, dirname, join } from "node:path";

const pack = process.argv.includes("--pack");
const multi = process.argv.includes("--multi");
const release = "1.98.0";
const host = `${process.platform}-${process.arch}`;
const targets = {
  "darwin-arm64": "aarch64-apple-darwin",
  "darwin-x64": "x86_64-apple-darwin",
  "linux-arm64": "aarch64-unknown-linux-gnu.2.28",
  "linux-x64": "x86_64-unknown-linux-gnu.2.28",
  "win32-x64": "x86_64-pc-windows-gnu",
};

function run(command, ...args) {
  return execFileSync(command, args, {
    encoding: "utf8", maxBuffer: 16 << 20, stdio: ["ignore", "pipe", "inherit"],
  }).trim();
}

if (pack) {
  // rustup run selects Cargo, but a non-rustup rustc can precede its proxy on PATH.
  process.env.RUSTC = run("rustup", "which", "--toolchain", release, "rustc");
  process.env.CARGO = run("rustup", "which", "--toolchain", release, "cargo");
  process.env.PATH = `${dirname(process.env.RUSTC)}${delimiter}${process.env.PATH}`;
}

function build(target, name) {
  const mac = target?.endsWith("darwin");
  const command = mac ? "rustc" : target ? "zigbuild" : "build";
  const messages = run("cargo", command, "--release", "--locked", "--message-format=json-render-diagnostics",
    "--target-dir", process.env.CARGO_TARGET_DIR || "target", ...(target ? ["--target", target] : []),
    ...(mac ? ["--lib", "--", "-C", `link-arg=-Wl,-install_name,@rpath/${name}`] : []));
  const artifact = messages.split("\n").map(line => JSON.parse(line)).find(event =>
    event.reason === "compiler-artifact" && event.target.name === "navier_node" &&
    event.target.kind.includes("cdylib"));
  const library = artifact?.filenames.find(file => /\.(dll|so|dylib)$/.test(file));
  if (!library) throw new Error(`Cargo produced no Navier addon for ${name}`);
  copyFileSync(library, "dist/navier.tmp");
  renameSync("dist/navier.tmp", join("dist", name));
  return name;
}

const binaries = multi
  ? Object.fromEntries(Object.entries(targets).map(([key, target]) => [key, build(target, `${key}.node`)]))
  : { [host]: build(undefined, "navier.node") };
createRequire(import.meta.url)(`./dist/${binaries[host]}`);
writeFileSync("dist/target.json", JSON.stringify(binaries));

if (pack) {
  copyFileSync("../LICENSE", "dist/LICENSE");
  const docs = join(run("rustc", "--print", "sysroot"), "share", "doc", "rust");
  copyFileSync(join(docs, "COPYRIGHT-library.html"), "dist/COPYRIGHT-library.html");
  const { packages } = JSON.parse(run("cargo", "metadata", "--format-version=1", "--locked"));
  const notices = [`Rust ${release} standard library: see COPYRIGHT-library.html`];
  if (multi) {
    const zig = JSON.parse(run("zig", "env"));
    notices.push(`Zig ${zig.version} MinGW runtime`, readFileSync(join(zig.lib_dir, "libc/mingw/COPYING"), "utf8"));
  }
  for (const pkg of packages) {
    if (pkg.license === "AGPL-3.0-only") continue;
    const dir = dirname(pkg.manifest_path);
    notices.push(`${pkg.name} ${pkg.version}  ${pkg.license}\n${pkg.authors.join(", ")}`);
    const files = readdirSync(dir).filter(name => /^LICENSE($|-MIT|-UNICODE)/.test(name));
    if (files.length === 0) {
      // These registry archives declare Apache-2.0 but omit the license file.
      if (!["neon", "windows-link"].includes(pkg.name)) throw new Error(`Missing license for ${pkg.name}`);
      notices.push(readFileSync(join(docs, "licenses", "Apache-2.0.txt"), "utf8"));
    }
    for (const file of files) notices.push(readFileSync(join(dir, file), "utf8"));
  }
  writeFileSync("dist/THIRD-PARTY-NOTICES.txt", notices.join("\n\n"));
}
