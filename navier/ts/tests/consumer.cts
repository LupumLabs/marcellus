import navier = require("navier");

const op = new navier.PeriodicTransport(4, 1, 0.01, -0.2);
const evolved: Promise<Float64Array> = op.evolve([1, 0, 0, 0], 0.1);
const check: navier.HomCheck = new navier.HomPoly([1n]).controlsPositive();
if (check.ok) {
  const status: "ok" = check.status;
}
