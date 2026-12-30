# Maxima: M ≤ m for coplanar sites

Fifteenth session, 19 December 2026. Sites in a plane: a = (−1, 0) carries −α and b = (1, 0)
carries −β with α, β > 0, and m positive charges q_k sit at p_k = (ξ_k, η_k). f is the potential
on the plane, H± are the open half-planes of the line ab, and M counts the nondegenerate local
maxima of f, the in-plane crests. The conjecture is M ≤ m. With the coplanar counting identity of
`../Census/` it is half of the crest bound c ≤ 2m − 1.

## Round one

Two scouts and three provers, each followed by an adversarial verifier with its own programs.
Nothing was proved in Lean beyond the two files named below. Everything else is Lean `Float`
evidence or Paper.

| Directory | Agent, verifier | Angle |
| --- | --- | --- |
| `Search/` | `max.WlR6PDap`, `max.lXX9Hzzk` | counterexamples; one and three negative charges |
| `Lobes/` | `max.Nkf0KpTI`, `max.dnofoxjV` | invariants: separatrices, peak graph, lobes of K |
| `Flow/` | `max.JVwtkogh`, `max.pjQNtprT` | side identity, gradient form, (U), (S1), (S2) |
| `Sheets/` | `max.QMxaxmiE`, `max.9oZCM9Ay` | sheets of the charge map, edge form E1 |
| `Analysis/` | `max.ivxhYXmf`, `max.ppAZeYjO` | moment identity, far side, T1, (GK) |

The agent and verifier names are the external scratch directories
`/Volumes/helio-clytie/scratch/max/tmp/max.*` where the work ran; the reports cite paths there.
Each subdirectory has a `README.md` that maps every claim of its two reports to a program, its
records and its command.

Lean:

- `Flow/Cap.lean`: `eq_of_isLocalMaxOn_of_strictConcaveOn`. If `P` is strictly concave on a set
  `S` and `c` is a continuous linear form, two local maxima on `S` of `u ↦ P u − c u` coincide.
- `Sheets/Stmt.lean`: `edge_form` (the algebra of the edge form E1, given the three Euler
  relations of a function homogeneous of degree −1/2) and `triangle_form_pos` (the quadratic
  form E3 (x − y)² + E1 y² + E2 x² is positive definite exactly when E1 E2 + E2 E3 + E3 E1 > 0
  and E2 + E3 > 0). Two open statements are `def`s of type `Prop`: `ElevatedConcave` and
  `GradInjOnOfStrictConcave`.

What the five reports and their verifiers found, in short:

- No configuration with two negative charges had M > m. With one negative charge M = 0. With
  three or more negative charges the bound fails: a regular k-gon of charges −1 around a central
  charge k(1 + ε) has M = k with m = 1, for k = 3 to 6.
- Refuted: an injective separatrix map, at most m components of the crest region, and several
  convexity and unimodality claims. Each subdirectory's `README.md` lists them.
- Conjectures with Float support, for one-sided configurations (every positive site on one side
  of ab): T1, at most one maximum; (U), the crest region is convex in u = (1/r_a, 1/r_b); and
  (GK), each crest dominates f with its own charges on the whole crest region. (U) implies (GK)
  and (GK) implies T1. For all configurations: (S1), all maxima lie on one side of ab, and (S2),
  M± ≤ m± + 1, where M± counts the maxima and m± the positive sites in H±. (S1) and (S2)
  together would give M ≤ m (claim P7 of `Flow/reports/Flow.txt`, Paper).

## Round two

Four Fable provers, an Opus hunter and an Opus Lean agent, each followed by an adversarial checker.

| Directory | Agent, checker | Angle |
| --- | --- | --- |
| `Support/` | `max.XqJaaw2x`, `max.JT447p3q` | T1 by the sweep and a single-source certificate |
| `Convex/` | `max.6uwah8D8`, `max.7QrDMqtq` | (U) refuted; closed forms of K in cotangents |
| `Rim/` | `max.NIYItRdl`, `max.oLBHV4sy` | `turns` of `Rim.injOn` refuted; chord concavity |
| `Sides/` | `max.uQiZQVNJ`, `max.D2371qPZ` | (S2) reduced to the pole family |
| `Hunt/` | `max.uSr7SBPg`, `max.mK7iMSxv` | stress tests of (S1), (S2), T1 and (GK) |
| `Bridge/` | `max.EqVEivMQ`, `max.DM8sVN6I` | Lean bridge from the library's crests to (GK) |

Lean:

- `Support/Core.lean`: Theorem A (`source_certificate`), the Loewner kernels and their positivity,
  the pairings `A1_pairing`, `A2_pairing`, and `gk_abstract`, which is (GK) for finitely many
  sources on the wall through ab. `Support/Wall.lean`: the derivative formulas of one wall source.
- `Convex/CexU.lean`, `Convex/CexField.lean`, `Convex/FieldDeriv.lean`: exact certificates that K
  is not convex in u, for one charge and for the uniform field. `Convex/Ident.lean`: the identities
  behind the closed forms.
- `Rim/ChordInj.lean`: if P is concave along the u-chords between points of K, the charge map is
  injective on K. `Rim/RimLines.lean`: `Rim.injOn_of_lines`, `Rim.injOn` with `turns` replaced by
  one normal per image point (it keeps a copy of `Offplane/Three/Rim.lean`, whose private lemmas
  it needs).
- `Sides/PoleKernel.lean`: the algebraic kernels of the pole family.
- `Bridge/Chart.lean`: the chart u, the charge map by Cramer's rule, the region K through
  `crest_iff`, Lemma A, and `one_sided`, which is T1 under the hypothesis `support`, (GK) on K.

What the six reports and their checkers found, in short:

- T1 is proved on paper, and the checker found all 14 claims valid: if every positive charge lies
  strictly below the wall through ab (one-sided), then for all x₁, x₂ in H+ the defect
  P(x₁) + ⟨F(x₁), u(x₂) − u(x₁)⟩ − P(x₂) is at least a pairing of explicit kernels with the edge
  weights of −Hess_u P at x₁ and x₂. So (GK) holds where Hess_u P ≤ 0 at both points, the charge map
  is injective there, and f has at most one local maximum in H+ for all α, β. The sweep onto the
  wall and the differentiation under its integral are not in Lean. The pointwise inequality fails
  when positive charges lie on both sides.
- Refuted: (U), already for one charge; the hypothesis `turns` of `Rim.injOn` for m = 3.
- Open: (S2), reduced to the depth of the max-arcs of the pole family with T1 as base case; (S1),
  whose closest near miss heads to a degenerate corner where β/α → 0.

## Round three and the Lean campaign

The preceding sections describe the evidence available in earlier rounds. See the
[theorem ledger](Campaign/README.md) for current statements, statuses, dependencies,
commit references and independent reviews. The general bound M ≤ m remains open.

| Inquiry | Where to start |
| --- | --- |
| [Side](Side/README.md) | Inherited design and checks for T1 |
| [Probe](Probe/README.md) | Inherited pole and cubic searches, including their original report |
| Apart | Original searches for opposite maxima and two-point tests |
| Cells | Two-sided sections, the inherited report and the geometric proof |
| [Reduction](Reduction/README.md) | Exact statements, axis cases, P7 and the use of T1 |
| [Corner](Corner/README.md) | Correction of C1, opposite-pair theorem and physical jets |
| [Duality](Duality/README.md) | Paired jets, source inequalities and rank |
| [Pole](Pole/README.md) | Near-source defects, directed cycles and ridge arcs |

[Offplane.Side.Count](../../Offplane/Side/Count.lean) now proves T1 in the library.
Its dependencies include both the Gaussian sweep and differentiation under the integral.
The preliminary interfaces mentioned in the Side design have all been discharged.
Read [T1 completion](Campaign/reports/T1.txt) for the conditions and checks.
The independent reviews in [Campaign/reports](Campaign/reports) are separate from the
historical reports. An exact counterexample to a proposed method refutes only the test
formalized in that file.
