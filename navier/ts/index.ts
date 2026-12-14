import { addAbortListener } from "node:events";

const binaries: Record<string, string> = require("./target.json");
const platform = `${process.platform}-${process.arch}`;
if (!Object.hasOwn(binaries, platform)) {
  throw new Error(`Navier has no binary for ${platform}. Available builds: ${Object.keys(binaries).join(", ")}`);
}
const native = require(`./${binaries[platform]}`);

export type Field = Float64Array | readonly number[];
export type Boundary = "periodic" | "insulated";
type Pair<T> = readonly [T, T];

function options<T extends object>(value: T, keys: readonly (keyof T)[]): T {
  if (typeof value !== "object" || value === null || Array.isArray(value)) {
    throw new TypeError("expected an options object");
  }
  if (Object.keys(value).some(key => !keys.includes(key as keyof T))) {
    throw new TypeError(`expected only these options: ${keys.join(", ")}`);
  }
  return value;
}

// Settle after the native job finishes, even when cancellation wins the race.
async function cancellable<T>(signal: AbortSignal | undefined, start: (token: unknown) => Promise<T>): Promise<T> {
  signal?.throwIfAborted();
  const token = native.stopToken();
  const listener = signal && addAbortListener(signal, () => native.cancel(token));
  try {
    return await start(token);
  } finally {
    listener?.[Symbol.dispose]();
    signal?.throwIfAborted();
  }
}

export class PeriodicTransport {
  readonly #ring: unknown;

  constructor(readonly cells: number, readonly length: number, diffusivity: number,
              readonly velocity: number, limits: { maxCells?: number } = {}) {
    const { maxCells = 65536 } = options(limits, ["maxCells"]);
    this.#ring = native.ring(cells, length, diffusivity, velocity, maxCells);
    Object.freeze(this);
  }

  static ambipolar(dPlus: number, dMinus: number): number {
    return native.ambipolar(dPlus, dMinus);
  }

  rhs(values: Field): Float64Array {
    return native.rhs(this.#ring, values);
  }

  async evolve(values: Field, dt: number): Promise<Float64Array> {
    return native.evolve(this.#ring, values, dt, false);
  }

  /** Fourier-collocation heat evolution for comparison only. */
  async spectralHeatDiagnostic(values: Field, dt: number): Promise<Float64Array> {
    return native.evolve(this.#ring, values, dt, true);
  }
}

let gridHandle: (grid: Grid2) => unknown;

/** Row-major cells. Emit each cell's +x then +y face, omitting insulated exterior faces. */
export class Grid2 {
  readonly #handle: unknown;
  static { gridHandle = grid => grid.#handle; }

  readonly shape: Pair<number>;
  readonly spacing: Pair<number>;
  readonly boundaries: Pair<Boundary>;
  readonly cells: number;
  readonly faceCount: number;

  constructor(shape: Pair<number>, lengths: Pair<number>,
              boundaries: Pair<Boundary> = ["periodic", "periodic"],
              limits: { maxCells?: number; maxFaces?: number } = {}) {
    const { maxCells = 65536, maxFaces = 131072 } = options(limits, ["maxCells", "maxFaces"]);
    const grid = native.grid(shape, lengths, boundaries, maxCells, maxFaces);
    this.#handle = grid.handle;
    this.shape = Object.freeze(grid.shape);
    this.spacing = Object.freeze(grid.spacing);
    this.boundaries = Object.freeze(grid.boundaries);
    this.cells = grid.cells;
    this.faceCount = grid.faceCount;
    Object.freeze(this);
  }
}

export class Diffusion2 {
  readonly #op: unknown;
  readonly rates: Pair<number | undefined>;

  constructor(readonly grid: Grid2, diffusivity: number) {
    this.#op = native.diffusion(gridHandle(grid), diffusivity);
    this.rates = Object.freeze(native.rates(this.#op));
    Object.freeze(this);
  }

  rhs(amounts: Field): Float64Array {
    return native.diffusionRhs(this.#op, amounts);
  }
}

export interface ProjectionOptions {
  maxDivergence?: number;
  maxRelativeEnergyGrowth?: number;
  maxIterations?: number;
  /** Defaults to 2 + 2 * maxIterations, checked as u32. */
  budgetPhases?: number;
  signal?: AbortSignal;
}

export interface ProjectionResult {
  readonly velocity: Float64Array;
  readonly potential: Float64Array;
  readonly iterations: number;
  readonly phases: number;
  readonly initialDivergence: number;
  readonly finalDivergence: number;
  readonly relativeEnergyChange: number;
}

export class Projection2 {
  readonly #op: unknown;

  constructor(readonly grid: Grid2) {
    this.#op = native.projection(gridHandle(grid));
    Object.freeze(this);
  }

  divergence(faceVelocity: Field): Float64Array {
    return native.divergence(this.#op, faceVelocity);
  }

  async project(faceVelocity: Field, limits: ProjectionOptions = {}): Promise<ProjectionResult> {
    const { maxDivergence = 1e-10, maxRelativeEnergyGrowth = 1e-9, maxIterations = 1000,
            budgetPhases, signal } = options(limits, [
      "maxDivergence", "maxRelativeEnergyGrowth", "maxIterations", "budgetPhases", "signal",
    ]);
    return cancellable(signal, token => native.project(this.#op, faceVelocity, maxDivergence,
      maxRelativeEnergyGrowth, maxIterations, budgetPhases, token));
  }
}

export type HomCheck =
  | { ok: true; status: "ok" }
  | { ok: false; status: "invalid_degree" | "invalid_word" | "invalid_scale" | "width_limit"
      | "sign_failed" | "equality_failed" | "bracket_failed" };

type Coefficients = readonly bigint[];

// Only native arithmetic can supply an already validated polynomial.
class Product {
  constructor(readonly handle: unknown) {}
}

/** Sum of coeffs[k] * u^k * (1-u)^(degree-k), without binomial factors. */
export class HomPoly {
  readonly #poly: unknown;

  constructor(coeffs: Coefficients);
  /** @internal */
  constructor(product: Product);
  constructor(coeffs: Coefficients | Product) {
    this.#poly = coeffs instanceof Product ? coeffs.handle : native.homPoly(coeffs);
  }

  static #from(handle: unknown): HomPoly {
    return new HomPoly(new Product(handle));
  }

  get degree(): number { return native.degree(this.#poly); }
  get coeffs(): bigint[] { return native.coeffs(this.#poly); }

  controlsNonneg(): HomCheck { return native.controlsNonneg(this.#poly); }
  controlsPositive(): HomCheck { return native.controlsPositive(this.#poly); }
  elevateOne(): HomPoly { return HomPoly.#from(native.elevateOne(this.#poly)); }
  elevate(targetDegree: number): HomPoly { return HomPoly.#from(native.elevate(this.#poly, targetDegree)); }

  add(other: HomPoly, scales: { scaleSelf?: bigint; scaleOther?: bigint } = {}): HomPoly {
    const { scaleSelf = 1n, scaleOther = 1n } = options(scales, ["scaleSelf", "scaleOther"]);
    return HomPoly.#from(native.add(this.#poly, other.#poly, scaleSelf, scaleOther));
  }

  mul(other: HomPoly): HomPoly { return HomPoly.#from(native.mul(this.#poly, other.#poly)); }
  deriv(): HomPoly { return HomPoly.#from(native.deriv(this.#poly)); }
  wronskian(other: HomPoly): HomPoly { return HomPoly.#from(native.wronskian(this.#poly, other.#poly)); }
  equalsPoly(other: HomPoly): HomCheck { return native.equalsPoly(this.#poly, other.#poly); }
}

/** Split normalized controls at 1/2 and scale both halves by 4096. */
export function deCasteljauHalvesDeg12(controls: Coefficients): Pair<bigint[]> {
  return native.deCasteljauHalvesDeg12(controls);
}

export function checkOutwardDyadicBracket(num: bigint, den: bigint, shift: number,
                                         floor: bigint, ceil: bigint): HomCheck {
  return native.checkOutwardDyadicBracket(num, den, shift, floor, ceil);
}

export function checkRadiiPolynomialContraction(y: bigint, z1: bigint, z2: bigint,
                                               r: bigint, gridShift: number): HomCheck {
  return native.checkRadiiPolynomialContraction(y, z1, z2, r, gridShift);
}

export type UnitSignClaim = "nonnegative" | "positive" | "first_contact";
export interface DyadicLeaf {
  depth: number;
  index: bigint;
}

export interface UnitSquareTerm {
  weight: bigint;
  multiplier: "one" | "left" | "right" | "both";
  square: Coefficients;
}

interface Identity {
  scale: bigint;
  leftOrder: number;
  rightOrder: number;
  root: Coefficients;
}

export interface UnitSignCertificate extends Identity {
  factor: Coefficients;
  leaves: readonly DyadicLeaf[];
}

export interface UnitWeightedCertificate extends Identity {
  offset: bigint;
  terms: readonly UnitSquareTerm[];
}

export type UnitSignVerification = { claim: UnitSignClaim } & (
  | { ok: true; refusal: null }
  | { ok: false; refusal: string }
);
export type UnitSignRefutation = { claim: UnitSignClaim } & (
  | { refuted: true; refusal: null }
  | { refuted: false; refusal: string }
);

/** Produce candidate leaves. Only replay establishes the claim. */
export async function proposeUnitSignLeaves(factor: Coefficients,
    limits: { maxDepth?: number; maxLeaves?: number; signal?: AbortSignal } = {}): Promise<DyadicLeaf[]> {
  const { maxDepth = 16, maxLeaves = 256, signal } = options(limits, ["maxDepth", "maxLeaves", "signal"]);
  return cancellable(signal, token => native.propose(factor, maxDepth, maxLeaves, token));
}

export async function verifyUnitSign(claim: UnitSignClaim, coeffs: Coefficients,
                                      certificate: UnitSignCertificate): Promise<UnitSignVerification> {
  const { scale, leftOrder, rightOrder, root, factor, leaves } = certificate;
  return native.verify(claim, coeffs, scale, leftOrder, rightOrder, root, factor, leaves);
}

export async function verifyWeightedUnitSign(claim: UnitSignClaim, coeffs: Coefficients,
    certificate: UnitWeightedCertificate): Promise<UnitSignVerification> {
  const { scale, leftOrder, rightOrder, root, offset, terms } = certificate;
  return native.weighted(claim, coeffs, scale, leftOrder, rightOrder, root, offset, terms);
}

export async function refuteUnitSign(claim: UnitSignClaim, coeffs: Coefficients,
    numerator: bigint, denominator: bigint): Promise<UnitSignRefutation> {
  return native.refute(claim, coeffs, numerator, denominator);
}

export interface Rational {
  numerator: bigint;
  denominator: bigint;
}

export interface UnitSignBracket {
  scale: bigint;
  divisor: Coefficients;
  cofactor: Coefficients;
  low: Rational;
  high: Rational;
}

export async function refuteUnitSignBracket(claim: Exclude<UnitSignClaim, "nonnegative">,
    coeffs: Coefficients, bracket: UnitSignBracket): Promise<UnitSignRefutation> {
  const { scale, divisor, cofactor, low, high } = bracket;
  return native.refuteBracket(claim, coeffs, scale, divisor, cofactor, low, high);
}

export type Benchmark = "forced_jump" | "anisotropic_corner" | "two_cell_stopping" | "one_cell_radial";
export interface ActionBenchmarkResult {
  readonly name: Benchmark;
  readonly modelIdHex: string;
  readonly lower: Rational;
  readonly upper: Rational;
  readonly gap: Rational;
  readonly dualSignChecks: number;
  readonly primalSignChecks: number;
  readonly dualReadWords: bigint;
  readonly primalReadWords: bigint;
}

interface RadialOptions { degree?: number; quantDen?: bigint }

export function certifyActionBenchmark(name: Benchmark): Promise<ActionBenchmarkResult>;
export function certifyActionBenchmark(name: "one_cell_radial", config: RadialOptions): Promise<ActionBenchmarkResult>;
export async function certifyActionBenchmark(name: Benchmark, config: RadialOptions = {}): Promise<ActionBenchmarkResult> {
  const { degree, quantDen } = options(config, ["degree", "quantDen"]);
  return native.certifyActionBenchmark(name, degree, quantDen);
}
