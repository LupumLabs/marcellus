import {
  Grid2, Projection2, HomPoly, verifyUnitSign, proposeUnitSignLeaves,
  certifyActionBenchmark, refuteUnitSignBracket, type Rational,
} from "navier";

const grid = new Grid2([3, 4], [1, 1]);
const result = await new Projection2(grid).project(new Float64Array(grid.faceCount), {
  signal: new AbortController().signal,
});
const velocity: Float64Array = result.velocity;
const factor = [1n, 0n, 1n] as const;
const proof = await verifyUnitSign("positive", factor, {
  scale: 1n, leftOrder: 0, rightOrder: 0, root: [1n], factor,
  leaves: await proposeUnitSignLeaves(factor),
});
if (!proof.ok) proof.refusal.toLowerCase();
const price: Rational = (await certifyActionBenchmark("one_cell_radial", { quantDen: 1000n })).lower;
const scaled: bigint = price.numerator * 2n;
new HomPoly(factor).elevate(4).deriv().controlsNonneg();

// @ts-expect-error Exact coefficients require bigint.
new HomPoly([1]);
// @ts-expect-error A root does not refute nonnegativity.
refuteUnitSignBracket("nonnegative", factor, { scale: 1n, divisor: factor, cofactor: [1n], low: price, high: price });
// @ts-expect-error Only the radial producer accepts degree.
certifyActionBenchmark("forced_jump", { degree: 4 });
// @ts-expect-error Grid metadata alone is not a grid.
new Projection2({ ...grid });
