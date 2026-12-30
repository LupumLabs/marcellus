# Maxima campaign

Started 20 December 2026 from `0956be11` on `dev`. This ledger concerns two negative
sites in a common plane with the positive sites. M counts nondegenerate maxima in the
plane. A bound on M is one part of the proposed crest bound.

## Baseline and ownership

The index initially contained only the Diophantine interpolation change. It is reserved
to its author. Round three was untracked. The inherited directories Apart, Cells, Pole,
Probe and Side and the design files in Offplane/Side are reserved. No live writer to
these paths was identified. In particular, the earlier T1 thread was idle and reported
inspection only. Preserve the reports verbatim. Retire the temporary interfaces only
after checking the replacements, retaining the originals outside the library.

New work has disjoint owners. Paths below are relative to Maxima unless prefixed by
Offplane. Only the coordinator integrates and commits. A reviewer reads the target and
records a separate verdict. A successful build alone does not confer review status.

| Owner | Writes | Independent review duty |
| --- | --- | --- |
| Sweep | Side sweep integrals, Pole/Ridge* | Reduction, cycles, defects, D5 |
| Reduction | Reduction/, rest of Duality/ | Corner, Cells and coordinate sweep |
| Corner | Corner/, Cells/ | Wall, differentiation, T1, Duality |
| Coordinator | Campaign, other Side and Pole, Apart, D4–D6 | Sweep, B, C, ridge |

In Duality, D4–D6 reserve Perturb*, Converse* and Many* to the coordinator.
Each independent reviewer owns the corresponding review file until handoff.
[Checks](Checks.md) contains the separate, reproducible Lean tests linking inquiries.

## Ledger

Stages are open, numerical, paper, Lean conditional and Lean proved. Review and library
gate are separate. A refutation concerns only the stated target. Axioms permitted in
closed proofs are propext, Classical.choice and Quot.sound.

| ID | Target | Stage | Review | Gate |
| --- | --- | --- | --- | --- |
| A1 | Charge chart and uniqueness from support | Lean proved | reviewed | 45e2edaa |
| A2 | Single-source inequality and pairings | Lean proved | reviewed | 45e2edaa |
| A3 | Unit and wall in space | Lean proved | reviewed | 45e2edaa, 973e7106 |
| A3b | Wall certificate and Hessian graph | Lean proved | reviewed | 973e7106 |
| A4 | Gaussian, half-line, mixture and plane | Lean proved | reviewed | 973e7106 |
| A5 | Spatial sweep, two derivatives and cloud | Lean proved | reviewed | 973e7106 |
| A6 | Support and T1 in the library | Lean proved | reviewed | 973e7106 |
| B0 | Strict local maximum and Hessian criteria | Lean proved | reviewed | 4311ef5e |
| B1 | Exact predicates, axis exclusion and side signs | Lean proved | reviewed | scratch |
| B2 | Count identities and Flow P7 | Lean conditional | reviewed | scratch |
| B3 | T1 in P7 and the cases m = 0, 1 | Lean proved | reviewed | scratch |
| C1 | Refute the unrestricted cubic corner conjecture | Lean proved | reviewed | scratch |
| C1b | Ellipse and search diagnosis | Lean proved, numerical | ellipse reviewed | scratch |
| C2 | Opposite maxima in the cubic model | Lean proved | reviewed | scratch |
| C3 | Exact physical cubic jets | Lean proved | reviewed | scratch |
| D1 | Two-point jets and exclusion from sign certificates | Lean conditional | reviewed | scratch |
| D1b | Annihilation and exact reflected rank | Lean proved | reviewed | scratch |
| D2 | Equidistant marked sources | Lean proved | reviewed | scratch |
| D2b | Opposite observations on the bisector | Lean proved | reviewed | scratch |
| D3 | Inversion and radial equivalence | Lean proved | reviewed | scratch |
| D3a | Exclude opposite corners of a rectangle | Lean proved | reviewed | scratch |
| D3b | General source positivity and rank | open | pending | scratch |
| D4 | Simultaneous dominance perturbation | Lean proved | reviewed | scratch |
| D5 | S1 iff round pairs with m ≤ 8 are excluded | Lean proved | reviewed | scratch |
| D6 | Compress witnesses for S2 | open | pending | scratch |
| E1 | Five cycles equivalent to three levels | Lean proved | reviewed | scratch |
| E2 | Actual strict defect and cycle inequalities | Lean proved | reviewed | scratch |
| E2b | Feasibility for a geometric unit source | Lean proved | reviewed | scratch |
| E3 | Pole ridge calculus and charge intervals | Lean proved | reviewed | scratch |
| E3b | Refute single-branch and fresh nonoverlap | Lean proved | reviewed | scratch |
| E3c | Consecutive overlapping arcs | open | pending | scratch |
| F1 | Geometric uniqueness on an upper section | Lean proved | reviewed | scratch |
| F2 | Osculating contact, cell uniqueness | Lean proved | reviewed | scratch |
| F3 | Monotonicity and convexity in a sweep | Lean proved | reviewed | scratch |
| F4 | Count contacts in a sweep | open | pending | scratch |
| S1 | Exclude opposite-side maxima | open | pending | scratch |
| S2 | At most one plus the same-side source count | open | pending | scratch |
| M | At most m planar maxima | open | pending | scratch |

## Dependencies

Arrows point from inputs to the goal. A dotted arrow is a research direction with
missing mathematics. The two sign conjectures together suffice for P7 without T1.

```mermaid
graph TD
  Place --> Charge --> Crest
  Support --> Charge
  Support --> Crest
  Charge --> Unit
  Place --> Wall
  Kernel --> Loewner --> Source
  Source --> Certificate
  Wall --> Certificate
  Unit --> Certificate
  Line --> Mix --> Plane
  Gauss --> Plane
  Plane --> Point
  Wall --> Point
  Unit --> Point
  Point --> Push --> Cloud
  Certificate --> Count
  Cloud --> Count
  Crest --> Count
  Count --> T1
  B1 --> B2
  T1 --> B3
  B1 --> B3
  S1 --> B2
  S2 --> B2
  B2 --> M
  Cubic --> C1
  Cubic --> C2
  Cubic --> C3
  C3 -.-> D1
  D1 --> D1b
  D1 --> D2
  D1 --> D2b
  D1 --> D3
  D3 --> D3a
  D1b -.-> D3b
  D3b -.-> S1
  D4 --> Dominance
  Dominance <--> S1
  D3 --> D5
  D5 --> RoundEight
  RoundEight <--> S1
  D5 --> D6
  D6 -.-> S2
  Count --> E2
  E1 --> E2
  E2 --> E2b
  E2 -.-> S2
  E3 --> E3b
  E3b -.-> E3c
  E3 -.-> S2
  F1 --> F2
  F1 --> F3
  F2 -.-> F4
  F3 -.-> F4
  F4 -.-> M
```

`Count` in the initial tree is an assembly against seventeen stub modules, with
fourteen direct design axioms in the printed closure of the final result. No such
dependency is accepted for completed work. The numerical evidence and preparatory
proofs of rounds one and two are indexed in the parent README.

## Integration log

* `411abd90` records the incoming state, owners and first obligations.
* `8110456` preserves the historical Side design and its three numerical programs.
  All three compile with warnings as errors. The design describes the original stub tree.
* The real A1, A2, Unit, Wall and A4 modules have proved 122 of the 141 stub statements.
  A1, A2 and Unit together passed the transitive audit on 226 declarations. The
  chart derivative needs the pairing from Support. The additional normalization
  `kernel_mass` is independent of the 141.
* B2 retains the positive-axis correction. Its global consequences are conditional
  on S1 and S2. The one-sided specialization separately takes T1.
* C1 uses a genuine local maximum and a nondegenerate Hessian. The example with
  t = 5/4 already works at strictly positive weighted trace. No physical
  realization of the pair of maxima follows from C1.
* `cc588dd2` records the coordinate sweep report and the first proof milestones.
* `28c2de26` closes B1 and the P7 implication, including both equivalences to
  local maximality with nondegeneracy and the finiteness theorem. See ReductionReview.
* `a964228c` preserves Probe and its numerical records. `82bc5505` closes C1 and
  the ellipse test, and documents the search correction separately. The eight
  surviving logs describe 12,000 trials, 9,000 cubic.
* `45e2edaa` passed the library gate for the chart, kernel, source and unit.
  The gate used the real output paths of the mounted review directory.
* The other 46 proposed claims have now been proved, giving 141 of 141.
  The type fingerprints from the two Lean environments matched for every claim,
  36 definitions, the Loewner structure and its constructor. The definition-body
  fingerprints matched too. The original untracked interfaces and assembly are
  preserved in `$TMPDIR/max.RIE4pzhm/incoming/Offplane/Side` with matching
  checksums. The real library has no stub imports. All 404 constants in the
  eighteen Side modules passed the transitive axiom audit, including all six
  endpoints of Count. ProofImpact built twenty affected modules up through the
  PolyMax aggregate. See SideReview, PushReview and SweepReview.
* The C2 paper argument uses the endpoint trapezoid formula for a cubic gradient.
  Independent exact checks at nine radius ratios and five angle parameters verify
  the three cleared polynomial tables by interpolation. The weaker conjecture
  of no opposite pair remains distinct from C1.
* For E3b, Sides and SidesCheck X2(b) both give two maxima on one ridge branch
  at charge 0.000042 in gadB_far. This is numerical evidence against the
  unrestricted nonoverlap claim. The total of two maxima is compatible with S2.

* `8fcdc619` records review of the last T1 modules. `973e7106` passed the
  second library gate. The complete Max and JordanPick build passed 13,263 jobs.
  [T1 completion](reports/T1.txt) lists the final hypotheses and checks.
* `033be838` applies the gated result to B3. The implications for arbitrary
  configurations in B2 remain conditional.
* `b6f06f36` proves C2 by exact polynomial inequalities. The theorem does not
  require the model to arise from physical sites.
* `a2161d0d` proves E1 with a formula for optimal common slack. It preserves
  the original Chain proof and both initial searches.
* `09a540a4` gives D1, its necessary constraints, the conditional S1 implication
  and D2. `278caf1` proves rank seven for reflected points, so exactly three
  independent tests survive there.
* `7760ff2` gives C3. Any prescribed jet of the stated cubic form is realizable
  through order three, up to an additive constant, precisely under the weighted
  trace and zero-trace compatibility conditions. The proposed family passes exactly
  for t > 1. See [Physical](../Corner/reports/Physical.txt) for the normalization.

* `9e7119dc` records the first set of reviewed scratch theorems. `4311ef5e`
  passed the gate for the general local tests. `fdffa521` makes Corner reuse them.
* `25ccde9a` proves E3, including cardinal equality with the set of active arcs.
  `1d835415` proves E2 and E2b. An explicit geometric source and three candidates
  satisfy all five strict cycle inequalities. This refutes the obstruction by
  those inequalities alone. No three simultaneous maxima have been produced.
* `f6f6766c` proves D2b with arbitrary positive and negative heights.
  `39b493e0` gives the radial criterion in D3, still an open positivity problem.
* `dbf3f798` and `6008150c` prove F1 and F2. The section is restricted to the
  strictly upper half-space. The cell inequality uses H + tr(H) I.
* `c5b24066` proves D4 by adding two simultaneous small poles. D5 separately
  shows that absence of a certificate permits exact finite synthesis of any pair
  of jets. For two gradients zero and both Hessians −I, both marks are compulsory
  among at most ten sites. No limit or perturbation is needed for this implication.
* `7e0e0e01` gives D5 and [its independent review](reports/ConverseReview.txt).
  S1, the universal certificate problem, the universal radial test and exclusion
  of opposite round pairs for 2 ≤ m ≤ 8 are equivalent. Each remains open.
* `f9d46195` proves F3 on an interval of intercepts admitting upper maxima,
  with a strict conclusion if a positive site is off the axis. It also proves the
  quantitative rim inequality. The treatment of missing intercepts is one-sided.
* `e9e735ff` refutes E3b with two maxima and one near positive site.
  [The review](reports/RidgeOverlapReview.txt) independently reconstructs the exact
  weights and the interval enclosure. Two active fresh arcs are not a violation of S2.
* `f3c23c94` proves D3a using a positive semidefinite angular multiplier.
  The two marks form one diagonal of a rectangle, the observations the other.
  The general positivity criterion has not been verified for arbitrary pairs.
