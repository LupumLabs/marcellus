import assert from "node:assert/strict";
import { once } from "node:events";
import test from "node:test";
import { Worker } from "node:worker_threads";
import {
  HomPoly, checkOutwardDyadicBracket, checkRadiiPolynomialContraction, deCasteljauHalvesDeg12,
  proposeUnitSignLeaves, verifyUnitSign, verifyWeightedUnitSign, refuteUnitSign,
  refuteUnitSignBracket, certifyActionBenchmark,
} from "navier";

const ok = { ok: true, status: "ok" };
const base = { scale: 1n, leftOrder: 0, rightOrder: 0, root: [1n] };

test("signed magnitude is lossless across limb boundaries, with no truncation or coercion", () => {
  for (let bit = 0n; bit <= 256n; bit++) {
    const value = (1n << bit) - 1n;
    const p = new HomPoly([value, -value]);
    assert.deepEqual(p.coeffs, [value, -value]);
    p.coeffs.fill(0n);
    assert.deepEqual(p.coeffs, [value, -value]);
  }
  for (const invalid of [1n << 256n, -(1n << 256n), 1n << 10000n]) {
    assert.throws(() => new HomPoly([invalid]), RangeError);
  }
  for (const invalid of [[1], [true], [Object(1n)], {}, new Set([1n]), Array(1)]) {
    assert.throws(() => new HomPoly(invalid), TypeError);
  }
  const huge = Array(2 ** 32 - 1);
  Object.defineProperty(huge, 0, { get() { assert.fail("read before length check"); } });
  for (const invalid of [[], Array(34).fill(0n), huge]) {
    assert.throws(() => new HomPoly(invalid), RangeError);
  }
  const err = new Error("getter failed");
  assert.throws(() => new HomPoly([1n]).mul({}), TypeError);
  assert.throws(() => new HomPoly(Object.defineProperty([1n], 0, { get() { throw err; } })), e => e === err);
});

test("Bernstein arithmetic preserves identities and distinguishes failed controls from overflow", () => {
  const p = new HomPoly([2n, 1n]);
  assert.deepEqual(p.controlsPositive(), ok);
  assert.deepEqual(new HomPoly([-1n]).controlsNonneg(), { ok: false, status: "sign_failed" });
  assert.equal(p.elevateOne().degree, 2);
  for (let degree = 1; degree <= 32; degree++) {
    const elevated = p.elevate(degree);
    assert.deepEqual(elevated.equalsPoly(p), ok);
    const difference = p.add(elevated, { scaleSelf: 2n, scaleOther: -1n });
    assert.deepEqual(difference.equalsPoly(p), ok);
  }
  assert.deepEqual(p.mul(p).coeffs, [4n, 4n, 1n]);
  assert.deepEqual(p.deriv().coeffs, [-1n]);
  assert.deepEqual(p.wronskian(p).coeffs, [0n, 0n]);
  assert.equal(p.equalsPoly(p.deriv()).status, "equality_failed");
  assert.throws(() => p.elevate(33), /invalid_degree/);
  assert.throws(() => p.mul(new HomPoly([1n << 255n])), /width_limit/);
});

test("de Casteljau normalization, wide shifts and strict contraction", () => {
  const controls = Array.from({ length: 13 }, (_, i) => BigInt(i));
  const [left, right] = deCasteljauHalvesDeg12(controls);
  assert.deepEqual(left, controls.map(i => 2048n * i));
  assert.deepEqual(right, controls.map(i => 24576n + 2048n * i));
  assert.throws(() => deCasteljauHalvesDeg12(controls.slice(1)), RangeError);
  assert.deepEqual(checkOutwardDyadicBracket(1n, 3n, 10, 341n, 342n), ok);
  assert.equal(checkOutwardDyadicBracket(1n, 2n, 1, 0n, 2n).status, "bracket_failed");
  assert.deepEqual(checkOutwardDyadicBracket(1n, 4n, 257, 1n << 255n, 1n << 255n), ok);
  assert.equal(checkOutwardDyadicBracket(1n, 4n, 512, 1n, 1n).status, "width_limit");
  assert.throws(() => checkOutwardDyadicBracket(-1n, 2n, 1, 0n, 1n), RangeError);
  assert.deepEqual(checkRadiiPolynomialContraction(1n, 4n, 4n, 4n, 4), ok);
  assert.equal(checkRadiiPolynomialContraction(0n, 1n, 0n, 1n, 0).status, "bracket_failed");
  assert.throws(() => checkRadiiPolynomialContraction(1n << 128n, 0n, 0n, 1n, 1), RangeError);
});

test("proposal is untrusted, replay snapshots ordered leaves and returns kernel refusals", async () => {
  const factor = [1n, -3n, 3n];
  await assert.rejects(proposeUnitSignLeaves(factor, { maxDepth: 0 }), /DepthCap/);
  await assert.rejects(proposeUnitSignLeaves(factor, { maxLeaves: 1 }), /LeafCap/);
  const leaves = await proposeUnitSignLeaves(factor);
  assert.deepEqual(leaves, [{ depth: 1, index: 0n }, { depth: 1, index: 1n }]);
  const cert = { ...base, factor, leaves };
  const pending = verifyUnitSign("positive", factor, cert);
  leaves.reverse();
  assert.deepEqual(await pending, { claim: "positive", ok: true, refusal: null });
  const refused = await verifyUnitSign("positive", factor, cert);
  assert.equal(refused.ok, false);
  assert.ok(refused.refusal);
  const first = await verifyUnitSign("first_contact", [1n, -1n], {
    ...base, rightOrder: 1, factor: [1n], leaves: await proposeUnitSignLeaves([1n]),
  });
  assert.equal(first.ok, true);
  const excess = await verifyUnitSign("positive", Array(34).fill(1n), cert);
  assert.match(excess.refusal, /DegreeCap/);
  await assert.rejects(verifyUnitSign("positive", factor, { ...cert, leaves: Array(4098) }), RangeError);
  await assert.rejects(verifyUnitSign("positive", factor, { ...cert, scale: 1n << 64n }), RangeError);
  await assert.rejects(proposeUnitSignLeaves(Array(34).fill(1n)), RangeError);
  await assert.rejects(proposeUnitSignLeaves([true]), TypeError);
  await assert.rejects(proposeUnitSignLeaves([1n], { maxLeaves: 0 }), RangeError);
});

test("weighted squares distinguish positive from nonnegative", async () => {
  const terms = [
    { weight: 1n, multiplier: "one", square: [1n, -1n] },
    { weight: 1n, multiplier: "one", square: [0n, 1n] },
  ];
  const cert = { ...base, offset: 0n, terms };
  const p = [1n, -2n, 2n];
  assert.equal((await verifyWeightedUnitSign("nonnegative", p, cert)).ok, true);
  assert.equal((await verifyWeightedUnitSign("positive", p, cert)).ok, false);
  assert.equal((await verifyWeightedUnitSign("positive", [2n, -2n, 2n], { ...cert, offset: 1n })).ok, true);
  await assert.rejects(verifyWeightedUnitSign("positive", p, { ...cert, terms: Array(258) }), RangeError);
  terms[0].multiplier = "unknown";
  await assert.rejects(verifyWeightedUnitSign("positive", p, cert), RangeError);
});

test("point and bracket refutations distinguish proof from absence of a witness", async () => {
  assert.equal((await refuteUnitSign("positive", [1n, -2n], 1n, 2n)).refuted, true);
  assert.equal((await refuteUnitSign("nonnegative", [1n, -2n], 1n, 2n)).refuted, false);
  assert.equal((await refuteUnitSign("positive", [-(1n << 127n)], 0n, 1n)).refuted, true);
  for (const n of [1n << 127n, -(1n << 127n) - 1n, 1n << 10000n]) {
    await assert.rejects(refuteUnitSign("positive", [n], 1n, 2n), RangeError);
  }
  await assert.rejects(refuteUnitSign("positive", [1n], -1n, 2n), RangeError);
  const divisor = [1n, 0n, -2n];
  const square = [1n, 0n, -4n, 0n, 4n];
  const bracket = {
    scale: 1n, divisor, cofactor: divisor,
    low: { numerator: 0n, denominator: 1n }, high: { numerator: 1n, denominator: 1n },
  };
  assert.equal((await refuteUnitSignBracket("positive", square, bracket)).refuted, true);
  await assert.rejects(refuteUnitSignBracket("nonnegative", square, bracket), RangeError);
});

test("action receipts carry exact rational prices, identity and metered work", async () => {
  for (const name of ["forced_jump", "anisotropic_corner", "two_cell_stopping", "one_cell_radial"]) {
    const result = await certifyActionBenchmark(name, name === "one_cell_radial" ? { degree: 4, quantDen: 1000n } : {});
    const { lower: a, upper: b, gap } = result;
    assert.equal(result.name, name);
    assert.match(Buffer.from(result.modelIdHex, "hex").toString(), /navier.action.slab-model.v1/);
    assert.ok(result.dualSignChecks > 0 && result.primalSignChecks > 0);
    assert.ok(result.dualReadWords > 0n && result.primalReadWords > 0n);
    assert.equal(typeof result.dualReadWords, "bigint");
    assert.equal(gap.numerator * a.denominator * b.denominator,
      (b.numerator * a.denominator - a.numerator * b.denominator) * gap.denominator);
    assert.ok(gap.numerator >= 0n && gap.denominator > 0n);
    if (name !== "one_cell_radial") assert.deepEqual(gap, { numerator: 0n, denominator: 1n });
    if (name === "forced_jump") assert.deepEqual(a, { numerator: 8n, denominator: 3n });
  }
  await assert.rejects(certifyActionBenchmark("forced_jump", { degree: 4 }), RangeError);
  await assert.rejects(certifyActionBenchmark("one_cell_radial", { quantDen: 0n }), RangeError);
  await assert.rejects(certifyActionBenchmark("one_cell_radial", { degree: 100 }), RangeError);
  await assert.rejects(certifyActionBenchmark("x".repeat(100000)), e => e.message.length < 100);
});

test("Node workers can concurrently load the addon, replay and exit", async () => {
  await Promise.all([1, 2].map(async () => {
    const worker = new Worker(`
      const { parentPort } = require("node:worker_threads");
      const { certifyActionBenchmark } = require("navier");
      certifyActionBenchmark("forced_jump").then(r => parentPort.postMessage(r.lower));
    `, { eval: true, resourceLimits: { stackSizeMb: 1 } });
    const exit = once(worker, "exit");
    const [lower] = await once(worker, "message");
    assert.deepEqual(lower, { numerator: 8n, denominator: 3n });
    assert.deepEqual(await exit, [0]);
  }));
});

test("128-bit inputs preserve asymmetric words and signs", async () => {
  const high = (1n << 72n) + 256n;
  for (const n of [256n, high]) {
    assert.equal((await refuteUnitSign("positive", [n, -1n], 1n, 1n)).refuted, false);
    assert.equal((await refuteUnitSign("positive", [1n, -n], 1n, 1n)).refuted, true);
  }
  assert.deepEqual(checkRadiiPolynomialContraction(1n, 0n, 0n, 256n, 8), ok);
  assert.deepEqual(checkRadiiPolynomialContraction(high, 0n, 0n, high - 1n, 80),
    { ok: false, status: "bracket_failed" });
  assert.throws(() => checkRadiiPolynomialContraction(-1n, 0n, 0n, 1n, 0), RangeError);
});

test("terminating a Node worker with outstanding work releases queue capacity", async () => {
  const worker = new Worker(`
    const { parentPort } = require("node:worker_threads");
    const { certifyActionBenchmark } = require("navier");
    certifyActionBenchmark("one_cell_radial");
    parentPort.postMessage("dispatched");
  `, { eval: true });
  await once(worker, "message");
  await worker.terminate();
  const outcomes = await Promise.all(Array.from({ length: 16 },
    () => refuteUnitSign("positive", [0n], 0n, 1n)));
  assert.ok(outcomes.every(outcome => outcome.refuted));
});
