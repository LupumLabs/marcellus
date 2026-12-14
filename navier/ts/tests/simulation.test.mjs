import assert from "node:assert/strict";
import { getEventListeners } from "node:events";
import test from "node:test";
import { Diffusion2, Grid2, PeriodicTransport, Projection2, proposeUnitSignLeaves } from "navier";

const sum = field => field.reduce((a, b) => a + b, 0);
const near = (actual, expected) => assert.ok(Math.abs(actual - expected) < 1e-12);

test("periodic fields conserve mass, including subviews and caller mutation during evolution", async () => {
  assert.equal(PeriodicTransport.ambipolar(1, 3), 1.5);
  for (const cells of [3, 4, 7, 8, 17, 64]) {
    for (const velocity of [-0.2, 0, 0.2]) {
      const ring = new PeriodicTransport(cells, 1, 0.01, velocity);
      const input = new Float64Array(cells + 2).fill(NaN).subarray(1, cells + 1);
      input.fill(0);
      input[0] = 1;
      near(sum(ring.rhs([...input])), 0);
      const evolution = ring.evolve(input, 0.1);
      const diagnostic = ring.spectralHeatDiagnostic(input, 0.1);
      input.fill(NaN);
      const out = await evolution;
      assert.ok(out instanceof Float64Array);
      assert.ok(out.every(v => v >= -1e-14));
      near(sum(out), 1);
      near(sum(await diagnostic), 1);
    }
  }
});

test("reject lossy counts, excess work, shared storage and implicit numeric coercion", async () => {
  for (const n of [true, "4", 4.1, 2, 2 ** 32 + 4, NaN, Infinity, -1]) {
    assert.throws(() => new PeriodicTransport(n, 1, 0, 0));
  }
  assert.throws(() => new PeriodicTransport(65537, 1, 0, 0), RangeError);
  assert.throws(() => new PeriodicTransport(1048577, 1, 0, 0, { maxCells: 1048577 }), RangeError);
  assert.throws(() => new Grid2([4, 4], [1, 1], undefined, { maxFaces: 31 }), RangeError);
  assert.throws(() => new Grid2([4, 4], [1, 1], undefined, { maxCells: 15 }), RangeError);
  assert.throws(() => new Grid2([4, 4.1], [1, 1]), RangeError);
  assert.throws(() => new Grid2([4, 4], [1, 1, 1]), RangeError);
  assert.throws(() => new Grid2([4, 4], [1, 1], ["wall", "periodic"]), RangeError);
  assert.throws(() => new Projection2({}), TypeError);
  const ring = new PeriodicTransport(3, 1, 0, 1);
  for (const v of [new Float32Array(3), [1, "0", 0], [true, 0, 0], Array(3),
                   new Float64Array(new SharedArrayBuffer(24))]) {
    assert.throws(() => ring.rhs(v), TypeError);
  }
  const view = new Float64Array(3);
  structuredClone(view, { transfer: [view.buffer] });
  assert.throws(() => ring.rhs(view));
  assert.throws(() => ring.rhs(Array(2 ** 32 - 1)), RangeError);
  await assert.rejects(ring.evolve([1, 2], 0), RangeError);
  await assert.rejects(ring.evolve([1, 2, NaN], 0));
  await assert.rejects(ring.evolve([1, 2, 3], -1));
});

test("mixed-grid orientation, insulated axes and conservation", () => {
  const shape = [2, 3];
  const grid = new Grid2(shape, [1, 1.5], ["insulated", "periodic"]);
  shape[0] = 100;
  assert.deepEqual(grid.shape, [2, 3]);
  assert.deepEqual(grid.spacing, [0.5, 0.5]);
  assert.throws(() => { grid.shape[0] = 5; }, TypeError);
  assert.equal(grid.cells, 6);
  assert.equal(grid.faceCount, 9);
  const projection = new Projection2(grid);
  const v = new Float64Array(9);
  v[2] = 1;
  assert.deepEqual([...projection.divergence(v)], [0, 2, 0, -2, 0, 0]);
  v.fill(0);
  v[8] = 1;
  assert.deepEqual([...projection.divergence(v)], [0, -2, 0, 0, 0, 2]);
  const line = new Grid2([4, 1], [1, 1], ["insulated", "insulated"]);
  const diff = new Diffusion2(line, 0.125);
  assert.deepEqual(diff.rates, [2, undefined]);
  assert.deepEqual([...diff.rhs([1, 0, 0, 0])], [-2, 2, 0, 0]);
  assert.throws(() => diff.rhs([-1, 0, 0, 0]), RangeError);
});

test("projection commits only a checked candidate and accounts for the exact phase budget", async () => {
  const op = new Projection2(new Grid2([4, 4], [1, 1]));
  const input = new Float64Array(op.grid.faceCount);
  input[0] = 1;
  input[5] = -0.5;
  const result = await op.project(input);
  assert.ok(result.iterations > 0 && result.phases <= 2 + 2 * result.iterations);
  assert.equal(result.potential[0], 0);
  assert.ok(result.initialDivergence > 0 && result.finalDivergence <= 1e-10);
  assert.ok(result.relativeEnergyChange <= 1e-9);
  assert.ok(op.divergence(result.velocity).every(v => Math.abs(v) <= 1e-9));
  const tight = await op.project(input, { maxIterations: result.iterations });
  assert.deepEqual(tight, result);
  await assert.rejects(op.project(input, { budgetPhases: result.phases - 1 }), /work allowance/);
  await assert.rejects(op.project(input, { maxIterations: 2 ** 31 }), /budgetPhases/);
  await assert.rejects(op.project(input, { maxDivergence: -1 }), RangeError);
  await assert.rejects(op.project(input, { budgetPhase: 0 }), TypeError);
  assert.equal(input[0], 1);
});

test("abort before dispatch and between solver iterations, then reuse the operator", async () => {
  const op = new Projection2(new Grid2([1, 8192], [1, 8192], ["insulated", "insulated"]));
  const input = new Float64Array(op.grid.faceCount);
  input[0] = 1;
  const controller = new AbortController();
  const { signal } = controller;
  const reason = new Error("cancel solve");
  const pending = op.project(input, { signal, maxIterations: 500000, maxDivergence: 1e-15 });
  setImmediate(() => controller.abort(reason));
  await assert.rejects(pending, e => e === reason);
  assert.equal(getEventListeners(signal, "abort").length, 0);
  await assert.rejects(op.project(input, { signal }), e => e === reason);
  await assert.rejects(proposeUnitSignLeaves([1n], { signal }), e => e === reason);
  const fresh = new AbortController();
  assert.equal((await op.project(input.fill(0), { signal: fresh.signal })).iterations, 0);
  assert.equal(getEventListeners(fresh.signal, "abort").length, 0);
});

test("backpressure bounds outstanding snapshots and releases permits after errors", async () => {
  const ring = new PeriodicTransport(3, 1, 0, 0);
  const jobs = Array.from({ length: 16 }, () => ring.evolve([1, 0, 0], -1));
  const field = Object.defineProperty([1, 0, 0], 0, { get() { assert.fail("copied while busy"); } });
  jobs.push(ring.evolve(field, 1));
  const results = await Promise.allSettled(jobs);
  assert.equal(results.at(-1).reason.code, "ERR_NAVIER_BUSY");
  near(sum(await ring.evolve([1, 0, 0], 1)), 1);
});

test("prototype getters enforce budgets, cancellation and cell limits", async () => {
  class Limits {
    get maxCells() { return 3; }
    get budgetPhases() { return 0; }
  }
  class Cancelled {
    get signal() { return AbortSignal.abort(); }
  }
  const limits = new Limits();
  assert.throws(() => new PeriodicTransport(4, 1, 0, 0, limits), RangeError);
  const op = new Projection2(new Grid2([4, 4], [1, 1]));
  const input = new Float64Array(op.grid.faceCount);
  await assert.rejects(op.project(input, limits), /work allowance/);
  await assert.rejects(op.project(input, new Cancelled()), { name: "AbortError" });
  await assert.rejects(proposeUnitSignLeaves([1n], new Cancelled()), { name: "AbortError" });
});

test("cancelling a dispatched deep bisection cleans up its listener", async () => {
  // 1 + 2^120 (3u - 1)^2 (1 + u^30) needs deep subdivision near u = 1/3.
  const factor = Array(33).fill(0n);
  for (const i of [0, 30]) factor.splice(i, 3, 1n << 120n, -6n << 120n, 9n << 120n);
  factor[0]++;
  const controller = new AbortController();
  const { signal } = controller;
  const job = proposeUnitSignLeaves(factor, { maxDepth: 60, signal });
  setImmediate(() => controller.abort());
  await assert.rejects(job, { name: "AbortError" });
  assert.equal(getEventListeners(signal, "abort").length, 0);
});
