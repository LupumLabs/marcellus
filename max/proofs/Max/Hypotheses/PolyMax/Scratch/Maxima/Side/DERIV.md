# Side: derivations for the Lean authors

Every formula that a file of `Offplane/Side/` needs, with its signs and constants. Lean names in
backticks are in the namespace `Max.Hypotheses.PolyMax.Offplane.Side` unless a prefix says
otherwise; the exact statements are in `Offplane/Side/Stub/` and in `DESIGN.md`. The Mathlib and
library lemmas named here were looked up in the pinned sources; their exact binders may differ
slightly from the way they are quoted.

Sections: 1 setting and signs; 2 the frame, the wall and Stewart (`Wall`); 3 the unit charge
and the charge map by the rule of Cramer (`Unit`); 4 a unit charge at a point of the wall
(`Certificate`); 5 the sweep in coordinates (`Sweep/Gauss`, `Sweep/Mix`, `Sweep/Line`,
`Sweep/Plane`) and its transport to space (`Sweep/Point`); 6 differentiating twice under the
integral (`Sweep/Push`); 7 the sweep of the configuration (`Cloud`); 8 the region, the graph
form and the assembly (`Count`); 9 what was tested numerically.

## 1. Setting, notation, signs

`Space = EuclideanSpace ℝ (Fin 3)` with the real inner product ⟪·, ·⟫. Sites `p : Fin n → Space`,
charges `q : Fin n → ℝ`. The hypotheses of every statement that has "the frame" are

    hv : ‖v‖ = 1                 level : ∀ j, ⟪v, p j⟫ = b       kl : p k ≠ p l
    hve : ⟪v, e⟫ = 0             perp : ⟪e, p l - p k⟫ = 0        e0 : e ≠ 0

Write d = p l - p k and δ = ‖d‖ / 2. From `level`, ⟪v, d⟫ = 0, so d, e, v are mutually
orthogonal, d ≠ 0, e ≠ 0, ‖v‖ = 1. The lengths ‖d‖ and ‖e‖ are arbitrary and every formula
below carries them. The paper normalises ‖d‖ = 2 and ‖e‖ = 1 (a = (-1, 0, 0), b = (1, 0, 0)).

Library signs (`Electrostatics/Kelvin.lean`, `Electrostatics/Coulomb.lean`,
`PolyMax/Challenge/Statement.lean`):

    potential q p x = ∑ j, q j / dist x (p j)
    weight p q x j  = q j / dist x (p j) ^ 3
    field p q x     = ∑ j, weight p q x j • (x - p j)

so the field is minus the gradient of the potential: `fderiv_kelvin_potential` gives
`fderiv ℝ (potential q p) x ξ = -⟪field p q x, ξ⟫` at a point that is no site. An equilibrium
is a point that is no site where the field vanishes (`Challenge.mem_iff`).

Coordinates (`Place`):

    place p k l e z = (1/2) • (p k + p l) + (z.1 / 2) • d + z.2 • e      z : ℝ × ℝ
    wall p k l v σ  = (1/2) • (p k + p l) + (σ.1 / 2) • d + σ.2 • v      σ : ℝ × ℝ

Site k is `place (-1, 0) = wall (-1, 0)` and site l is `place (1, 0) = wall (1, 0)`. The plane
of the sites is the range of `place`, the wall Σ is the range of `wall`: the plane through the
line of sites k, l that contains the normal v. `upperHalf = {z | 0 < z.2}` is the paper's H+.

For x = place z write A = x - p k, B = x - p l, r_k = ‖A‖ = dist x (p k), r_l = ‖B‖. Then

    A = ((z.1 + 1) / 2) • d + z.2 • e                     (place_sub_left)
    B = ((z.1 - 1) / 2) • d + z.2 • e                     (place_sub_right)
    r_k² = ((z.1 + 1) / 2)² ‖d‖² + z.2² ‖e‖²              (norm_combo_sq)
    r_l² = ((z.1 - 1) / 2)² ‖d‖² + z.2² ‖e‖²
    ⟪A, B⟫ = ((z.1² - 1) / 4) ‖d‖² + z.2² ‖e‖²            (inner_combo)
    ‖A‖² ‖B‖² - ⟪A, B⟫² = z.2² ‖d‖² ‖e‖²                  (gram_place; > 0 on upperHalf: gram_pos)
    ⟪v, A⟫ = ⟪v, B⟫ = 0                                   (place_level, level)

The side of a point y of space is the sign of ⟪e, y - p k⟫. It vanishes exactly on Σ, and
|⟪e, y - p k⟫| / ‖e‖ is the distance from y to Σ. For y = place z + t • v it is z.2 ‖e‖²
(`lift_side`).

Dictionary with the paper (REPORT.txt of `max.XqJaaw2x`, now `../Support/reports/Support.txt`):

| Paper | Lean |
| --- | --- |
| a, b, H+ | `p k`, `p l`, `place '' upperHalf` |
| u = (1/r_a, 1/r_b) | `chart p k l e z = gauge p k l (place z)` |
| P, the positive potential | `pot p q k l e z = potential (charges q k l 0) p (place z)` |
| F = grad_u P, the charge map | `charge p q k l e z = chargeAt p q k l (place z)` |
| K | `region p q k l e` |
| D(x₁ → x₂) | `pot z + dot (charge z) (chart z' - chart z) - pot z'` |
| Pois(p, w) dA(w) | `poisson p k l e v s σ` dσ (the area element δ dσ is inside `poisson`) |
| λ(w) · y(x), the atoms c_i | `atoms p k l x σ` |
| ρ | `ratio p k l x x'` |
| W_ij of one wall source | `edge p k l v x σ i j` |
| W_ij of P | `link p q k l e v x i j` |
| A¹, A² | `baseKernel`, `tipKernel` |
| Theorem A | `source_certificate` |

The Lean sums `∑ i, ∑ j` run over the nine ordered pairs of `Fin 3`, so a graph form
`∑ i, ∑ j, W i j * (d i - d j) ^ 2` is twice the sum over the three edges. That is why the
statements carry the factors 1/2 and 3/2 where the paper has 1 and 3.

## 2. The frame, the wall and Stewart (file `Wall`)

### 2.1 Differences and distances

Unfolding `place` and `wall`:

    place z + t • v - wall σ = ((z.1 - σ.1) / 2) • d + z.2 • e + (t - σ.2) • v      (lift_sub_wall)
    (place z + t • v) - (place z₀ + t₀ • v)
        = ((z.1 - z₀.1) / 2) • d + (z.2 - z₀.2) • e + (t - t₀) • v

Since d, e, v are mutually orthogonal and ‖v‖ = 1,

    ‖α • d + β • e + γ • v‖² = α² ‖d‖² + β² ‖e‖² + γ²

(prove this once as a private lemma from `norm_combo_sq perp` and one `norm_add_sq_real`; the
cross term is ⟪α • d + β • e, γ • v⟫ = 0 by `level` and `hve`). With `dist_eq_norm` this gives

    dist (place z + t • v) (wall σ)² = ((z.1 - σ.1)/2)² ‖d‖² + z.2² ‖e‖² + (t - σ.2)²
                                                                          (dist_lift_wall_sq)
    dist (place z) (wall σ)² = ((z.1 - σ.1)/2)² ‖d‖² + z.2² ‖e‖² + σ.2²   (dist_place_wall_sq)
    dist (place z + t • v) (place z₀ + t₀ • v)²
        = ((z.1 - z₀.1)/2)² ‖d‖² + (z.2 - z₀.2)² ‖e‖² + (t - t₀)²         (dist_lift_sq)

So (δ σ.1, σ.2) is an isometric coordinate on the wall and the area element of the wall is
δ dσ. This δ is the first factor of `poisson`.

### 2.2 `lift_surj`, `lift_side`, `height_le_dist`, `ne_wall`

`lift_surj`: for x in space put t = ⟪v, x⟫ - b. Then ⟪v, x - t • v⟫ = b because ‖v‖ = 1, and
`place_surj` gives z with place z = x - t • v.

`lift_side`: ⟪e, place z + t • v - p k⟫ = ⟪e, ((z.1 + 1)/2) • d + z.2 • e + t • v⟫ = z.2 ‖e‖².

`height_le_dist`: wall σ - p k = ((σ.1 + 1)/2) • d + σ.2 • v is orthogonal to e, so
⟪e, y - p k⟫ = ⟪e, y - wall σ⟫ ≤ ‖e‖ dist y (wall σ) (`real_inner_le_norm`). Divide by ‖e‖; for
e = 0 the left side is 0 / 0 = 0. `ne_wall`: if y = wall σ then ⟪e, y - p k⟫ = 0.

### 2.3 Stewart

Put λ_k = (1 - σ.1)/2, λ_l = (1 + σ.1)/2, λ₀ = (σ.1² - 1) ‖d‖²/4 + σ.2². Then λ_k + λ_l = 1 and
wall σ = λ_k p k + λ_l p l + σ.2 v. The atoms of the point wall σ at a point x are

    atoms p k l x σ = ![λ_k dist x (p k)², λ_l dist x (p l)², λ₀]

`stewart`: for x = place z the three atoms sum to dist x (wall σ)². Proof:

    λ_k r_k² + λ_l r_l² = z.2² ‖e‖² + (‖d‖²/4) [λ_k (z.1 + 1)² + λ_l (z.1 - 1)²]
    λ_k (z.1 + 1)² + λ_l (z.1 - 1)² = z.1² + 1 - 2 σ.1 z.1
    (‖d‖²/4)(z.1² + 1 - 2 σ.1 z.1) + λ₀ = (‖d‖²/4)(z.1 - σ.1)² + σ.2²

and the total is `dist_place_wall_sq`. In Lean: `Fin.sum_univ_three`, `simp [atoms]`, rewrite
`dist_eq_norm`, `place_sub_left`, `place_sub_right`, `norm_combo_sq perp`, the right side by
`dist_place_wall_sq`, then `ring`.

An atom can be negative: λ_k < 0 for σ.1 > 1, λ_l < 0 for σ.1 < -1, and λ₀ < 0 inside the disc
(σ.1 ‖d‖/2)² + σ.2² < ‖d‖²/4 of the wall. Only the sum is positive. This is why
`source_certificate` takes atoms of any sign.

### 2.4 The wall chart

In the chart u = (u_k, u_l) = (1/r_k, 1/r_l), Stewart reads

    dist x (wall σ)² = λ_k u_k⁻² + λ_l u_l⁻² + λ₀ =: L_σ(u)

so the potential at x of a unit charge at wall σ is the function φ_σ(u) = L_σ(u)^(-1/2) of the
chart (`phi` of `../Support/Wall.lean` with la = λ_k, lb = λ_l, lc = λ₀), and the atoms are
c = (λ_k u_k⁻², λ_l u_l⁻², λ₀). The Lean files never invert the chart: every statement is at a
point x = place z, and section 3.3 says how the derivatives of φ_σ in u are read off at x.

### 2.5 Ratios

`ratio p k l x x' = ![r_k / r_k', r_l / r_l', 1]`, that is (u_k'/u_k, u_l'/u_l, 1), with
r' the distances from x'. For z, z' in `upperHalf` the entries are positive (`ratio_pos`, from
`place_ne_marked`) and

    atoms x σ i * (ratio x x' i)⁻¹ ^ 2 = atoms x' σ i                     (atoms_ratio)

because λ_k r_k² (r_k'/r_k)² = λ_k r_k'², and the third atom does not depend on x. Only
r_k, r_l ≠ 0 is used, so `atoms_ratio` asks z in `upperHalf` and takes any z' (for r_k' = 0
both sides vanish with the convention x / 0 = 0). Hence with c = atoms x σ and ρ = ratio x x':
∑ c_i = D², ∑ c_i ρ_i⁻² = D'², where D = dist x (wall σ) and D' = dist x' (wall σ).

### 2.6 The edge weights along the wall

`edge p k l v x σ i j = c_i c_j / D⁵`. For x = place z with z in `upperHalf`, D > 0 for every
σ (`ne_wall` with `place_side`: ⟪e, x - p k⟫ = z.2 ‖e‖² ≠ 0), the atoms are polynomials in σ
and D is continuous in σ (`wall_continuous`), which is `edge_continuous`. This uses hve, perp,
e0 and hz only: the statement has neither ‖v‖ = 1 nor the plane of the sites.

`edge_bound`. Put N = 1 + σ.1² + σ.2² ≥ 1 and h = z.2 ‖e‖ > 0.

* Lower bound of D². From σ.1² ≤ 2 (σ.1 - z.1)² + 2 z.1²: for
  κ = min (‖d‖²/8) (min (h² / (1 + 2 z.1²)) 1) > 0,
  κ (1 + σ.1²) ≤ κ (1 + 2 z.1²) + 2 κ (σ.1 - z.1)² ≤ h² + (‖d‖²/4)(σ.1 - z.1)², and κ σ.2² ≤ σ.2².
  So D² ≥ κ N. Hence D⁴ ≥ κ² N² and D ≥ √κ.
* Upper bound of the atoms. (1 + |σ.1|)/2 ≤ N and (σ.1² + 1) ‖d‖²/4 + σ.2² ≤ (‖d‖²/4 + 1) N, so
  |c_i| ≤ M N with M = max (max r_k² r_l²) (‖d‖²/4 + 1).
* Hence |edge| = |c_i| |c_j| / (D⁴ D) ≤ M² N² / (κ² N² √κ) = M² / (κ² √κ).

(The decay |edge| = O(N^(-1/2)) is not needed, only the bound.)

## 3. The unit charge (file `Unit`)

### 3.1 Potential, field and second derivative

    newton s x = 1 / dist x s
    push s x ξ = ⟪x - s, ξ⟫ / dist x s ^ 3
    bend s x ξ = 3 ⟪x - s, ξ⟫² / dist x s ^ 5 - ‖ξ‖² / dist x s ^ 3

`push s x ξ` is the component along ξ of the field (x - s)/|x - s|³ of a unit charge at s, and
it is minus the derivative of `newton s` at x along ξ. `bend s x ξ` is the second derivative
of `newton s` at x along ξ. Along the line y(τ) = x + τ ξ, with r = |y - s|:

    d/dτ ⟪y - s, ξ⟫ = ‖ξ‖²          d/dτ r = ⟪y - s, ξ⟫ / r
    d/dτ (1/r) = -⟪y - s, ξ⟫ / r³ = -push s y ξ                           (newton_hasDerivAt)
    d/dτ (⟪y - s, ξ⟫ / r³) = ‖ξ‖²/r³ - 3 ⟪y - s, ξ⟫²/r⁵ = -bend s y ξ     (push_hasDerivAt)

Lean. `newton_hasDerivAt`: compose `inv_hasFDerivAt h` (file `Charge`: the derivative of
`fun t => 1 / dist t a` at y ≠ a is `-innerSL ℝ ((1 / dist y a ^ 3) • (y - a))`) with the line
τ ↦ x + τ • ξ, whose derivative is ξ; the value is -(1/r³) ⟪y - s, ξ⟫. `push_hasDerivAt`: write
push s y ξ = ⟪y - s, ξ⟫ * (newton s y) ^ 3, use the product rule with `newton_hasDerivAt` and
the derivative ⟪ξ, ξ⟫ = ‖ξ‖² of τ ↦ ⟪x + τ • ξ - s, ξ⟫, and close with `field_simp; ring`.

Bounds, for x ≠ s: |⟪x - s, ξ⟫| ≤ r ‖ξ‖ (`abs_real_inner_le_norm`), so

    |push s x ξ| ≤ ‖ξ‖ / r²                                               (abs_push_le)
    |bend s x ξ| ≤ 3 ‖ξ‖²/r³ + ‖ξ‖²/r³ = 4 ‖ξ‖² / r³                      (abs_bend_le)

### 3.2 Sums over the sites

    potential Q p x = ∑ j, Q j * newton (p j) x                           (potential_eq_sum)
    ⟪field p Q x, ξ⟫ = ∑ j, Q j * push (p j) x ξ                          (field_inner)
    iteratedFDeriv ℝ 2 (potential Q p) x ![ξ, ξ] = ∑ j, Q j * bend (p j) x ξ   (hessian_eq_sum)

The last one, at a point that is no site, is `Offplane.hessian_self` (file
`Offplane/Lone/Form.lean`): the second derivative is
3 ∑ Q_j ⟪x - p_j, ξ⟫²/r_j⁵ - (∑ Q_j/r_j³) ‖ξ‖².

### 3.3 The charge map by the rule of Cramer: no inverse of the chart

Let x be a point of the plane with ‖A‖² ‖B‖² - ⟪A, B⟫² ≠ 0 and let g be a function near x. Its
gradient in the chart at x is the pair F with dg = F.1 du_k + F.2 du_l on the plane at x.
Since du_k[ξ] = -⟪A, ξ⟫/r_k³ and du_l[ξ] = -⟪B, ξ⟫/r_l³, for g = newton s (dg[ξ] = -⟪E, ξ⟫
with E = (x - s)/|x - s|³) this says: the projection of E on the plane is
(F.1/r_k³) A + (F.2/r_l³) B. Pairing with A and B and solving the Gram system,

    F.1 / r_k³ = (⟪E, A⟫ ‖B‖² - ⟪E, B⟫ ⟪A, B⟫) / (‖A‖² ‖B‖² - ⟪A, B⟫²) = cramerA E A B
    F.2 / r_l³ = (⟪E, B⟫ ‖A‖² - ⟪E, A⟫ ⟪A, B⟫) / (‖A‖² ‖B‖² - ⟪A, B⟫²) = cramerB E A B

This is the definition

    balance p k l s x = (cramerA E A B * r_k³, cramerB E A B * r_l³)
    E = (1 / dist x s ^ 3) • (x - s)

and `balance_eq` rewrites it with ⟪E, A⟫ = push s x A, ⟪E, B⟫ = push s x B. The library's
`chargeAt p q k l x` is the same formula with E replaced by `field p (charges q k l 0) x`, and
`cramerA`, `cramerB` are linear in their first argument, so

    chargeAt p q k l x = ∑ j, charges q k l 0 j • balance p k l (p j) x     (chargeAt_eq_sum)

The formulas use E only through ⟪E, A⟫ and ⟪E, B⟫, so they make sense for s off the plane, and
they are total (0 when the Gram determinant vanishes), so the identities of this section have
no hypothesis.

The defect and the second derivative of the balanced potential of a unit charge:

    defect p k l s x x' = newton s x + dot (balance s x) (gauge x' - gauge x) - newton s x'
    curve p k l s x ξ   = bend s x ξ - (balance s x).1 * bend (p k) x ξ
                                     - (balance s x).2 * bend (p l) x ξ

`defect` is the gap at u(x') between the tangent plane at u(x) of "newton s in the chart" and
the function. `curve` is the second derivative at x along ξ of the potential of three charges:
1 at s, -(balance s x).1 at p k, -(balance s x).2 at p l. It is the Hessian in the chart
pulled back to x: if g = G ∘ u near x and c = grad G (u(x)), then the function
g - c.1 u_k - c.2 u_l has at x the second derivative D²G(u(x))[Du ξ, Du ξ], because the terms
with D²u cancel against c. For the whole configuration this is the library's `hessian_eq`
(J^T DF = H), which only `Crest` uses. The files of the sweep need only the two definitions
and their sums:

    pot z + dot (charge z) (chart z' - chart z) - pot z'
        = ∑ j, charges q k l 0 j * defect p k l (p j) (place z) (place z')       (defect_sum)
    iteratedFDeriv ℝ 2 (potential (charges q k l (chargeAt p q k l x)) p) x ![ξ, ξ]
        = ∑ j, charges q k l 0 j * curve p k l (p j) x ξ                         (curve_sum)

`defect_sum` is `potential_eq_sum`, `chargeAt_eq_sum` and linearity of `dot` in its first
argument. `curve_sum` (k ≠ l, x no site) is `hessian_eq_sum` with
charges q k l c j = charges q k l 0 j - c.1 [j = k] - c.2 [j = l] and `chargeAt_eq_sum`. Proofs
of the eight identities of this file that compile against the stubs are in `DESIGN.md`.

This replaces the derivative lemmas of `../Support/Wall.lean` (`hasDerivAt_phi_a`,
`hasDerivAt_phi_b`, `hasDerivAt_phi_ab`, `hasDerivAt_phi_aa`, `W_ab`, `W_ac`,
`defect_formula`): they differentiate φ_σ in u, and the library defines F by Cramer at the
point and H by the second derivative in space. Only their algebra (`W_ab_alg`, `W_ac_alg`,
`euler_alg`) is used, in section 4.

## 4. A unit charge at a point of the wall (file `Certificate`)

Fix z in `upperHalf`, x = place z, ω = wall σ, D = dist x ω > 0, and the atoms
c = (c_k, c_l, c₀) = (λ_k r_k², λ_l r_l², λ₀) with c_k + c_l + c₀ = D² (`stewart`).

### 4.1 The key vector identity

    x - ω = λ_k • A + λ_l • B - σ.2 • v

(x - ω = x - λ_k p k - λ_l p l - σ.2 v and λ_k + λ_l = 1). With ⟪v, A⟫ = ⟪v, B⟫ = 0:

    ⟪x - ω, A⟫ = λ_k ‖A‖² + λ_l ⟪A, B⟫        ⟪x - ω, B⟫ = λ_k ⟪A, B⟫ + λ_l ‖B‖²
    ⟪x - ω, ξ⟫ = λ_k ⟪A, ξ⟫ + λ_l ⟪B, ξ⟫      for ⟪v, ξ⟫ = 0

### 4.2 The gradient in the chart: `balance_wall`

With E = (x - ω)/D³: the numerator of cramerA E A B is
(1/D³) [(λ_k ‖A‖² + λ_l ⟪A, B⟫) ‖B‖² - (λ_k ⟪A, B⟫ + λ_l ‖B‖²) ⟪A, B⟫] = (λ_k/D³) Gram, so
cramerA E A B = λ_k/D³ and likewise cramerB E A B = λ_l/D³ (`gram_pos`). Hence

    balance p k l ω x = (λ_k r_k³ / D³, λ_l r_l³ / D³)

In the chart this is ∂φ_σ/∂u_k = λ_k u_k⁻³ L^(-3/2) (`hasDerivAt_phi_a`), read at the point.
The length of v plays no role (D stays `dist x (wall σ)` on both sides), so `balance_wall`
has no hypothesis ‖v‖ = 1; ⟪v, A⟫ = ⟪v, B⟫ = 0 comes from `place_level`.

### 4.3 The relation of Euler and the defect: `defect_wall`

    newton ω x - dot (balance ω x) (gauge x) = 1/D - (c_k + c_l)/D³ = c₀/D³

by Stewart (φ - u · grad φ = λ₀ L^(-3/2), `euler_alg`), and
dot (balance ω x) (gauge x') = λ_k r_k³/(D³ r_k') + λ_l r_l³/(D³ r_l') = (c_k ρ_k + c_l ρ_l)/D³.
So, with ρ = ratio x x' and ρ₀ = 1,

    defect p k l ω x x' = (c_k ρ_k + c_l ρ_l + c₀ ρ₀)/D³ - 1/D'

The statement asks z in `upperHalf` and takes any z': r_k', r_l' and D' enter only through
1/r_k', 1/r_l', 1/D' and no cancellation involves them.

Lean: rewrite `balance_wall`, unfold `defect`, `newton`, `gauge`, `dot`, `ratio`, `atoms`,
`Fin.sum_univ_three`, keep Stewart as an equation hD : c_k + c_l + c₀ = D². Do not clear the
denominators r_k', r_l', D' (nothing says they are nonzero): write 1/D = D²/D³, replace that
D² by hD, then `field_simp` with D, r_k, r_l ≠ 0 and `ring`. The scalar identity was compiled
in this form:

    example {D D' rk rl rk' rl' lk ll l0 : ℝ} (hD : D ≠ 0) (hk : rk ≠ 0) (hl : rl ≠ 0)
        (st : lk * rk ^ 2 + ll * rl ^ 2 + l0 = D ^ 2) :
        1 / D + (lk * rk ^ 3 / D ^ 3 * (1 / rk' - 1 / rk) +
            ll * rl ^ 3 / D ^ 3 * (1 / rl' - 1 / rl)) - 1 / D' =
          (lk * rk ^ 2 * (rk / rk') + ll * rl ^ 2 * (rl / rl') + l0 * 1) / D ^ 3 - 1 / D' := by
      have e : 1 / D = D ^ 2 / D ^ 3 := by field_simp
      rw [e, ← st]
      field_simp
      ring

### 4.4 The certificate of one point of the wall: `wall_certificate`

Apply `source_certificate` with ι = Fin 3, ρ = ratio x x' (positive by `ratio_pos`),
c = atoms x σ, h1 : 0 < ∑ c = D², h2 : 0 < ∑ c_i ρ_i⁻² = D'² (2.5). Its conclusion is

    (1/2) (∑∑ c_i c_j baseKernel ρ_i ρ_j) / √(∑ c)⁵
      + (1/2) (∑∑ c_i c_j (ρ_i⁻² ρ_j⁻² tipKernel ρ_i ρ_j)) / √(∑ c ρ⁻²)⁵
      ≤ (∑ c_i ρ_i) / √(∑ c)³ - 1 / √(∑ c ρ⁻²)

Here √(D²) = D and √(D'²) = D' (`Real.sqrt_sq dist_nonneg`), and
c_i ρ_i⁻² c_j ρ_j⁻² = c_i' c_j' with c' = atoms x' σ (`atoms_ratio`). So the left side is
(1/2) ∑∑ edge x σ i j baseKernel ρ_i ρ_j + (1/2) ∑∑ edge x' σ i j tipKernel ρ_i ρ_j (move the
division into the sums with `Finset.sum_div`) and the right side is `defect_wall`.

### 4.5 The Hessian in the chart and the edge weights: `wall_curve`

For ⟪v, ξ⟫ = 0 put t = tilt p k l x ξ = (⟪A, ξ⟫/r_k², ⟪B, ξ⟫/r_l², 0). By 4.1,
⟪x - ω, ξ⟫ = c_k t_k + c_l t_l. Then

    bend ω x ξ = 3 (c_k t_k + c_l t_l)²/D⁵ - ‖ξ‖²/D³
    (balance ω x).1 * bend (p k) x ξ = (λ_k r_k³/D³)(3 ⟪A, ξ⟫²/r_k⁵ - ‖ξ‖²/r_k³)
                                     = (3 c_k t_k² - λ_k ‖ξ‖²)/D³
    (balance ω x).2 * bend (p l) x ξ = (3 c_l t_l² - λ_l ‖ξ‖²)/D³

The terms in ‖ξ‖² cancel because λ_k + λ_l = 1. With D² = ∑ c_i and t₀ = 0:

    curve p k l ω x ξ = (3/D⁵) [(∑ c_i t_i)² - (∑ c_i)(∑ c_i t_i²)]
                      = -(3/2) ∑ i, ∑ j, (c_i c_j / D⁵) (t_i - t_j)²

by the identity of Lagrange ∑∑ c_i c_j (t_i - t_j)² = 2 [(∑ c)(∑ c t²) - (∑ c t)²]. This is
the statement, with `edge x σ i j = c_i c_j / D⁵`.

The same in the chart, for comparison with the paper and with `../Support/Wall.lean`:
∂_k φ = λ_k u_k⁻³ L^(-3/2), ∂_k ∂_k φ = -3 λ_k u_k⁻⁴ L^(-3/2) + 3 λ_k² u_k⁻⁶ L^(-5/2),
∂_k ∂_l φ = 3 λ_k λ_l u_k⁻³ u_l⁻³ L^(-5/2), so for η = (η_k, η_l) and s = (η_k/u_k, η_l/u_l, 0)

    D²φ_σ(u)[η, η] = 3 L^(-5/2) [(c_k s_k + c_l s_l)² - L (c_k s_k² + c_l s_l²)]
                   = -(3/2) ∑ i, ∑ j, W_ij (s_i - s_j)²,     W_ij = c_i c_j L^(-5/2)

and for η = Du ξ = (-⟪A, ξ⟫/r_k³, -⟪B, ξ⟫/r_l³) one has s = -t. These W_ij are the paper's
"edge weights of -Hess_u φ / 3" (its sum is over the three edges). The Lean proof is the
algebra above and takes no derivative in u.

Lean: unfold `curve`, rewrite `balance_wall`, unfold `bend`, `tilt`, `edge`, `atoms`,
`Fin.sum_univ_three`; name a = ⟪A, ξ⟫, b = ⟪B, ξ⟫; rewrite ⟪x - ω, ξ⟫ by 4.1 and hξ; rewrite
`dist x (p k) = ‖A‖`; keep hD : λ_k r_k² + λ_l r_l² + λ₀ = D²; `field_simp`, then
`linear_combination` of hD (the identity is polynomial once D² is eliminated; if `field_simp`
leaves D⁵ and D³, write D⁵ = D³ D² and D³ = D D² first).

### 4.6 `tilt_surj`

Given d : Fin 3 → ℝ, put g₁ = (d 0 - d 2) r_k², g₂ = (d 1 - d 2) r_l² and

    ξ = α • A + β • B,   α = (g₁ ‖B‖² - g₂ ⟪A, B⟫)/Gram,   β = (g₂ ‖A‖² - g₁ ⟪A, B⟫)/Gram

Then ⟪A, ξ⟫ = α ‖A‖² + β ⟪A, B⟫ = g₁ and ⟪B, ξ⟫ = g₂ (Gram ≠ 0 by `gram_pos`), ⟪v, ξ⟫ = 0, and
tilt x ξ = (d 0 - d 2, d 1 - d 2, 0), whose differences are those of d
(`fin_cases i <;> fin_cases j`). So ξ ↦ tilt x ξ, up to constants, is onto: on the plane it is
a linear bijection onto triples modulo constants, because A, B are a basis of the plane.

## 5. The sweep in coordinates

The statement (`Sweep.kernel_integral`): for δ, c, h > 0 and a, b in ℝ², with
R_a(w) = (δ w.1 - a.1)² + (w.2 - a.2)², R_b(w) = (δ w.1 - b.1)² + (w.2 - b.2)² and
A = (a.1 - b.1)² + (a.2 - b.2)²,

    ∫ w : ℝ × ℝ, (δ c / (2π)) (R_a(w) + c²)^(-3/2) (R_b(w) + h²)^(-1/2) = (A + (c + h)²)^(-1/2)

In the isometric coordinate y = (δ w.1, w.2) of a plane, dy = δ dw and
c / (2π (|y - a|² + c²)^(3/2)) is the kernel of Poisson of the half-space at height c over a.
The identity says that the harmonic function "inverse distance to the point at depth h under
b" is the integral of Poisson of its values on the plane. The proof below is route (a) of the
task, Gaussian subordination, in the variable m = t/s instead of λ = s/(s + t) (5.3 gives the
dictionary). All integrands are nonnegative, so the exchanges are Tonelli in `ℝ≥0∞`.

### 5.1 Two integrals of exponentials (file `Sweep/Gauss`)

For r > 0:

    ∫ s in Ioi 0, √s exp(-(s r)) = Γ(3/2) r^(-3/2) = √π / (2 (√r)³)       (sqrt_mul_exp_integral)
    ∫ t in Ioi 0, exp(-(t r)) / √t = Γ(1/2) r^(-1/2) = √π / √r            (exp_div_sqrt_integral)

Mathlib: `Real.integral_rpow_mul_exp_neg_mul_Ioi (ha : 0 < a) (hr : 0 < r) :
∫ t in Ioi 0, t ^ (a - 1) * exp (-(r * t)) = (1 / r) ^ a * Real.Gamma a` with a = 3/2 and
a = 1/2; `Real.Gamma_one_half_eq : Real.Gamma (1 / 2) = √π`; Γ(3/2) = (1/2) Γ(1/2) by
`Real.Gamma_add_one`. On `Ioi 0` (use `setIntegral_congr_fun measurableSet_Ioi`):
√s = s ^ (1/2 : ℝ) (`Real.sqrt_eq_rpow`), 1/√t = t ^ (-(1/2) : ℝ) (`Real.rpow_neg`).
Integrability: `integrableOn_rpow_mul_exp_neg_mul_rpow (hs : -1 < s) (hp : 1 ≤ p) (hb : 0 < b) :
IntegrableOn (fun x => x ^ s * exp (-b * x ^ p)) (Ioi 0)` with p = 1.

Consequently, for ρ² > 0:

    (ρ²)^(-3/2) = (2/√π) ∫ s in Ioi 0, √s exp(-(s ρ²))
    (ρ²)^(-1/2) = (1/√π) ∫ t in Ioi 0, exp(-(t ρ²)) / √t

### 5.2 The Gaussian over the plane (file `Sweep/Gauss`)

In one variable, for s > 0 and t ≥ 0, with m = (s a + t b)/(s + t):

    s (y - a)² + t (y - b)² = (s + t)(y - m)² + (s t/(s + t)) (a - b)²
    ∫ w : ℝ, exp(-(s (δ w - a)² + t (δ w - b)²)) = exp(-(s t/(s + t)) (a - b)²) (1/δ) √(π/(s + t))

because (s + t)(δ w - m)² = (s + t) δ² (w - m/δ)² and
∫ exp(-κ (w - w₀)²) dw = √(π/κ) (`integral_gaussian κ`, and translation by
`MeasureTheory.integral_sub_right_eq_self`), with κ = (s + t) δ², √(π/κ) = √(π/(s + t))/δ.
The integrand of `gauss_integral` is the product of such a function of w.1 (with δ) and such a
function of w.2 (with δ = 1), so by `integral_prod_mul` (the volume of ℝ × ℝ is the product:
`MeasureTheory.Measure.volume_eq_prod`)

    ∫ w : ℝ × ℝ, exp(-(s R_a(w) + t R_b(w))) = (π / (δ (s + t))) exp(-(s t/(s + t)) A)

Integrability is `Integrable.mul_prod` of two integrable Gaussians
(`integrable_exp_neg_mul_sq`, translated). The case t = 0 is allowed and is used in 5.5.

### 5.3 The mix (file `Sweep/Mix`)

    M = ∫ s in Ioi 0, ∫ t in Ioi 0, (√s/√t)/(s + t) exp(-(s c² + t h² + (s t/(s + t)) A))

For fixed s > 0 substitute t = s m (dt = s dm):

    (√s/√(s m))/(s (1 + m)) s = 1/(√m (1 + m))
    s c² + s m h² + (s · s m/(s (1 + m))) A = s E(m),    E(m) = c² + m h² + (m/(1 + m)) A ≥ c² > 0

Exchange the integrals and use ∫ s in Ioi 0, exp(-(s E)) = 1/E:

    M = ∫ m in Ioi 0, 1/(√m (1 + m) E(m)) = ∫ m in Ioi 0, 1/(√m ((1 + m)(c² + m h²) + m A))

which is `root_integral`, so M = π / (c √(A + (h + c)²)).

Dictionary with the task's form: m = (1 - λ)/λ gives dm = -dλ/λ², √m = √((1 - λ)/λ) and
(1 + m)(c² + m h²) + m A = Q(λ)/λ² with Q = λ(1 - λ) A + (1 - λ) h² + λ c², so
M = ∫₀¹ λ^(1/2) (1 - λ)^(-1/2) / Q(λ) dλ, and (c/π) M = 1/√(A + (h + c)²) is the identity the
task states.

Lean, everything in `ℝ≥0∞` (`mix_lintegral` is stated with `∫⁻` and `ENNReal.ofReal`):

* the scaling at fixed s > 0: `lintegral_image_eq_lintegral_abs_deriv_mul (hs : MeasurableSet s)
  (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hf : InjOn f s) (g : ℝ → ℝ≥0∞) :
  ∫⁻ x in f '' s, g x = ∫⁻ x in s, ENNReal.ofReal |f' x| * g (f x)` with f m = s * m on
  `Ioi 0`, whose image is `Ioi 0`;
* the exchange: `lintegral_lintegral_swap` (the integrand is a measurable function of the
  pair);
* `integral_exp_mul_Ioi (ha : a < 0) (c : ℝ) : ∫ x in Ioi c, exp (a * x) = -exp (a * c) / a`
  with a = -E(m), and `integrableOn_exp_mul_Ioi`, turned into a lower integral by
  `ofReal_integral_eq_lintegral_ofReal`;
* `lintegral_const_mul` for the factor that does not depend on s;
* at the end `ofReal_integral_eq_lintegral_ofReal` with `root_integrableOn` and
  `root_integral`.

### 5.4 The integral on the line (file `Sweep/Line`)

Put Q(μ) = h² μ⁴ + (A + h² + c²) μ² + c².

`root_integral` from `quartic_integral`: m = μ². `integral_comp_rpow_Ioi (g : ℝ → E)
(hp : p ≠ 0) : ∫ x in Ioi 0, (|p| * x ^ (p - 1)) • g (x ^ p) = ∫ y in Ioi 0, g y` with p = 2
and g m = 1/(√m ((1 + m)(c² + m h²) + m A)): for μ > 0, 2 μ g(μ²) = 2/Q(μ), because
(1 + μ²)(c² + μ² h²) + μ² A = Q(μ) and √(μ²) = μ. Integrability moves the same way by
`integrableOn_Ioi_comp_rpow_iff`.

`quartic_integral`. Put

    D = √(A + (h + c)²) > 0,   E = √(A + (h - c)²) ≥ 0,   a = (D - E)/(2h),   b = (D + E)/(2h)

Then D² - E² = 4 h c and D² + E² = 2 (A + h² + c²), so 0 < a ≤ b, a b = c/h,
a² + b² = (A + h² + c²)/h², and

    Q(μ) = h² (μ² + a²)(μ² + b²)

Case E > 0 (then b² - a² = D E/h²):

    2/Q(μ) = (2/(D E)) [1/(μ² + a²) - 1/(μ² + b²)]
    Φ(μ) = (2/(D E)) [arctan(μ/a)/a - arctan(μ/b)/b],    Φ' = 2/Q,    Φ(0) = 0
    lim Φ at +∞ = (2/(D E)) (π/2) (1/a - 1/b) = (π/(D E)) (b - a)/(a b) = (π/(D E)) (E/h)(h/c)
                = π/(c D)

(d/dμ arctan(μ/a) = a/(μ² + a²), so d/dμ [arctan(μ/a)/a] = 1/(μ² + a²).)

Case E = 0, that is A = 0 and h = c: D = 2h, a = b = 1, Q(μ) = h² (μ² + 1)²,

    Φ(μ) = (1/h²) [μ/(μ² + 1) + arctan μ],    Φ' = 2/(h² (μ² + 1)²),    Φ(0) = 0
    lim Φ at +∞ = π/(2 h²) = π/(c D)

Mathlib: `integral_Ioi_of_hasDerivAt_of_nonneg' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
(g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x) (hg : Tendsto g atTop (𝓝 l)) : ∫ x in Ioi a, g' x = l - g a`
and `integrableOn_Ioi_deriv_of_nonneg'` for `quartic_integrableOn`; `Real.hasDerivAt_arctan`;
`Real.tendsto_arctan_atTop` (to `𝓝[<] (π / 2)`, weaken with `nhdsWithin_le_nhds`).

The task's check "true at A = B = 0" is the case A = 0, h → 0 of π/(c D) = π/(c (h + c)).

### 5.5 The kernel integral (file `Sweep/Plane`)

For each w, with ρ_a² = R_a(w) + c² > 0 and ρ_b² = R_b(w) + h² > 0, by 5.1 and
`lintegral_lintegral_mul`:

    (ρ_a²)^(-3/2) (ρ_b²)^(-1/2)
      = (2/π) ∫ s in Ioi 0, ∫ t in Ioi 0, (√s/√t) exp(-(s (R_a(w) + c²) + t (R_b(w) + h²)))

Integrate in w and exchange with s and t (Tonelli), then use 5.2 and 5.3:

    ∫ w, (ρ_a²)^(-3/2) (ρ_b²)^(-1/2)
      = (2/π) ∫ s, ∫ t, (√s/√t) exp(-(s c² + t h²)) ∫ w, exp(-(s R_a(w) + t R_b(w)))
      = (2/π)(π/δ) ∫ s, ∫ t, (√s/√t)/(s + t) exp(-(s c² + t h² + (s t/(s + t)) A))
      = (2/δ) π/(c √(A + (c + h)²))

Multiply by δ c/(2π): the value is 1/√(A + (c + h)²). The constants:
(δ c/(2π)) (2/π) (π/δ) (π/(c D)) = 1/D.

`kernel_integrable`, by the same method with one factor and 5.2 at t = 0:

    ∫ w, (R_a(w) + c²)^(-3/2) = (2/√π) ∫ s, √s exp(-(s c²)) (π/(δ s))
                              = (2 √π/δ) ∫ s, exp(-(s c²))/√s = (2 √π/δ)(√π/c) = 2π/(δ c)

(so the density of Poisson has mass 1). Any other proof of integrability will do, for
instance comparison with `integrable_rpow_neg_one_add_norm_sq`.

Lean: compute `∫⁻ w, ENNReal.ofReal (f w)` for the nonnegative f and get integrability and the
value from it: `hasFiniteIntegral_iff_ofReal` (with `0 ≤ᵐ f`) and
`integral_eq_lintegral_of_nonneg_ae`. The pointwise step is
`ENNReal.ofReal ((ρ²)^(-3/2)) = ENNReal.ofReal (2/√π) * ∫⁻ s in Ioi 0,
ENNReal.ofReal (√s exp(-(s ρ²)))`, from `sqrt_mul_exp_integral`, `sqrt_mul_exp_integrableOn` and
`ofReal_integral_eq_lintegral_ofReal`. The exchanges are `lintegral_lintegral_swap` (twice);
the inner integral in w is `gauss_integral` with `gauss_integrable`; the last step is
`mix_lintegral`. In the statements the powers are written `Real.sqrt (...) ^ 3` and
`Real.sqrt (...)`.

### 5.6 Transport to space: `poisson` and `swept_newton` (file `Sweep/Point`)

    poisson p k l e v s σ = ‖d‖/2 * (-⟪e, s - p k⟫/‖e‖) / (2 π dist s (wall σ) ^ 3)

Let ⟪e, s - p k⟫ < 0 and 0 < ⟪e, x - p k⟫. By `lift_surj`, s = place z₀ + t₀ • v and
x = place z + t • v. By `lift_side`, ⟪e, s - p k⟫ = z₀.2 ‖e‖² and ⟪e, x - p k⟫ = z.2 ‖e‖², so
z₀.2 < 0 < z.2. Put

    δ = ‖d‖/2 > 0,   c = -z₀.2 ‖e‖ = -⟪e, s - p k⟫/‖e‖ > 0,   h = z.2 ‖e‖ > 0
    a = (δ z₀.1, t₀),   b = (δ z.1, t)

By `dist_lift_wall_sq` (δ² = ‖d‖²/4):

    dist s (wall σ)² = (δ σ.1 - a.1)² + (σ.2 - a.2)² + c² = R_a(σ) + c²
    dist x (wall σ)² = (δ σ.1 - b.1)² + (σ.2 - b.2)² + h² = R_b(σ) + h²

so, with dist = √(dist²),

    poisson s σ = (δ c/(2π)) / √(R_a(σ) + c²)³,    newton (wall σ) x = 1/√(R_b(σ) + h²)

and `kernel_integral` gives ∫ σ, poisson s σ * newton (wall σ) x = 1/√(A + (c + h)²) with

    A + (c + h)² = δ² (z₀.1 - z.1)² + (t₀ - t)² + (z.2 - z₀.2)² ‖e‖² = dist x s²

by `dist_lift_sq`. This is `swept_newton`. `poisson_integrable` is `kernel_integrable` times
the constant δ c/(2π). `poisson_nonneg` is a quotient of nonnegative numbers.
`poisson_continuous` holds because dist s (wall σ) ≠ 0 (`ne_wall`). `poisson_mul_integrable`
is `Integrable.bdd_mul` with the continuous bounded g. `newton_integrable` is
`poisson_mul_integrable` with g σ = newton (wall σ) x, which is continuous and at most
1/(⟪e, x - p k⟫/‖e‖) by `height_le_dist`.

The points s and x are points of space: neither needs to lie in the plane of the sites.

## 6. Differentiating twice under the integral (file `Sweep/Push`)

Fix s below and x above as in 5.6, a direction ξ, and h = ⟪e, x - p k⟫/‖e‖ > 0. Take the
neighbourhood `Metric.ball (0 : ℝ) r` with r = h/(2 (‖ξ‖ + 1)). For |τ| < r and y = x + τ • ξ:

    ⟪e, y - p k⟫/‖e‖ = h + τ ⟪e, ξ⟫/‖e‖ ≥ h - |τ| ‖ξ‖ > h/2

so 0 < ⟪e, y - p k⟫ and dist y (wall σ) ≥ h/2 for every σ (`height_le_dist`). By 3.1:

    |push (wall σ) y ξ| ≤ ‖ξ‖/(h/2)² = 4 ‖ξ‖/h²
    |bend (wall σ) y ξ| ≤ 4 ‖ξ‖²/(h/2)³ = 32 ‖ξ‖²/h³

`swept_push`. Use `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (its conclusion is
`Integrable (F' x₀) μ ∧ HasDerivAt (fun n => ∫ a, F n a ∂μ) (∫ a, F' x₀ a ∂μ) x₀`) with x₀ = 0,

    F τ σ     = poisson s σ * newton (wall σ) (x + τ • ξ)
    F' τ σ    = poisson s σ * (-push (wall σ) (x + τ • ξ) ξ)       (newton_hasDerivAt, ne_wall)
    bound σ   = poisson s σ * (4 ‖ξ‖/h²)                            (poisson_integrable)

Each F τ is continuous in σ, hence strongly measurable, and F 0 is integrable
(`newton_integrable`). By `swept_newton` at the points y, ∫ σ, F τ σ = newton s (x + τ • ξ)
for |τ| < r, and the derivative at 0 of the right side is -push s x ξ (`newton_hasDerivAt`;
x ≠ s because they are on different sides). Uniqueness of the derivative
(`HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.unique`) gives
∫ σ, poisson s σ * (-push (wall σ) x ξ) = -push s x ξ, which is `swept_push`, and the first
part of the conclusion gives `push_integrable` (or use `poisson_mul_integrable`).

`swept_bend`: the same once more with

    F τ σ     = poisson s σ * push (wall σ) (x + τ • ξ) ξ
    F' τ σ    = poisson s σ * (-bend (wall σ) (x + τ • ξ) ξ)       (push_hasDerivAt)
    bound σ   = poisson s σ * (32 ‖ξ‖²/h³)

using `swept_push` at the points y and `push_hasDerivAt` for the right side.

Only derivatives along one line are taken, so no Fréchet derivative under the integral is
needed, and the statements hold for every ξ of space.

## 7. The sweep of the configuration (file `Cloud`)

    cloud p q k l e v σ = ∑ j, charges q k l 0 j * poisson p k l e v (p j) σ

`cloud_nonneg`: the term of j = k or j = l is 0 (the charge is -0), and for the other j the
charge is positive and `poisson_nonneg` applies (`below`).

Let z, z' be in `upperHalf`, x = place z, x' = place z'. Then 0 < ⟪e, x - p k⟫ (`place_side`),
and for j other than k, l, ⟪e, p j - p k⟫ < 0 (`below`), so the statements of `Sweep/Point`
and `Sweep/Push` apply with s = p j and the points x, x'. It is convenient to prove first,
for any point s of space with ⟪e, s - p k⟫ < 0 (these two lemmas are not in the stub; they
are the sweep "for points of space strictly below the wall"):

    ∫ σ, poisson s σ * defect p k l (wall σ) x x' = defect p k l s x x'
    ∫ σ, poisson s σ * curve p k l (wall σ) x ξ = curve p k l s x ξ

with the integrability of both integrands. Proof: by `balance_eq`, for every source ω,

    (balance ω x).1 = (push ω x A ‖B‖² - push ω x B ⟪A, B⟫)/Gram * r_k³

and likewise for the second entry, with coefficients that do not depend on ω. So
`defect p k l ω x x'` is a fixed linear combination of newton ω x, push ω x A, push ω x B and
newton ω x', and `curve p k l ω x ξ` is a fixed linear combination of bend ω x ξ, push ω x A
and push ω x B (the numbers bend (p k) x ξ and bend (p l) x ξ do not depend on ω). Integrate
term by term with `swept_newton`, `swept_push`, `swept_bend` and their integrability
(`integral_add`, `integral_sub`, `integral_const_mul`, `integral_mul_const`) and read the same
combination back at ω = s.

`swept_defect`: multiply by charges q k l 0 j, sum over j (`integral_finsetSum`,
`integrable_finsetSum`; the terms of j = k, l are zero), and conclude with `defect_sum`. The
hypothesis `pos` is not needed.

`swept_curve`: the same with `curve_sum`, which needs k ≠ l (`index_ne kl`) and that x is no
site: x ≠ p k, p l by `place_ne_marked`, and x ≠ p j for the other j because
⟪e, p j - p k⟫ < 0 < ⟪e, x - p k⟫. The statement is for every direction ξ of space.

`swept_edge`: `cloud σ * edge x σ i j` is a finite sum of `poisson (p j) σ * edge x σ i j`
times constants, each integrable by `poisson_mul_integrable` with `edge_continuous` and
`edge_bound`.

## 8. The region, the graph form and the assembly (file `Count`)

The edge weights of the configuration at a point x:

    link p q k l e v x i j = ∫ σ, cloud σ * edge p k l v x σ i j

`certificate` (Theorem 1 of the paper). For z, z' in `upperHalf`, multiply `wall_certificate`
by `cloud σ ≥ 0` and integrate (`integral_mono`): the right side integrates to
pot z + dot (charge z) (chart z' - chart z) - pot z' (`swept_defect`), and the left side to
(1/2) ∑∑ link x i j baseKernel ρ_i ρ_j + (1/2) ∑∑ link x' i j tipKernel ρ_i ρ_j (`swept_edge`;
the kernels at the ratios do not depend on σ).

The region and the graph form (`link_form_nonneg`). Let z be in the region and x = place z.
By `Offplane.crest_iff`, membership says that the second derivative at x of the potential f_z
of the charges `charges q k l (charge z)` is negative on every nonzero vector orthogonal to v.
For ξ orthogonal to v, by `swept_curve` and `wall_curve`,

    D²f_z(x)[ξ, ξ] = ∫ σ, cloud σ * curve p k l (wall σ) x ξ
                   = -(3/2) ∑ i, ∑ j, link x i j * (tilt x ξ i - tilt x ξ j)²

Given d : Fin 3 → ℝ, `tilt_surj` gives ξ orthogonal to v whose tilt has the differences of d.
If ξ = 0 the left side is 0, otherwise it is negative. So ∑∑ link x i j (d i - d j)² ≥ 0 for
every d. (Conversely the form is positive on the triples that are not constant exactly on the
region; only the stated direction is used.) In the chart: the form of -D²P(u)/3 on
s = (η_k/u_k, η_l/u_l, 0) has the edge weights link.

`support` ((GK), Theorem 2). For z, z' in the region, `baseKernel_pairing` and
`tipKernel_pairing` with the two nonnegative graph forms make the left side of `certificate`
nonnegative, and by `potential_charges`

    pot z + dot (charge z) (chart z' - chart z) - pot z'
      = potential (charges q k l (charge z)) p (place z)
          - potential (charges q k l (charge z)) p (place z')

`one_sided` (T1): `crest_of_support` (the port of `Chart.one_sided`, Lemma A and the reduction
to the upper half-plane) with `support`. `crest_any` takes charges q with q k ≤ 0 and q l ≤ 0
and uses q = charges q k l (-q k, -q l). `crest_encard` is the same with
`Set.encard_le_one_iff_subsingleton`.

`Count.lean` is proved against the stubs; nothing in this section is left to do.

## 9. What was tested numerically

`README.md` lists the programs and their output. In short: every identity and inequality of
sections 2 to 5 and 7, 8 was sampled in a generic frame (‖d‖ ≠ 2, ‖e‖ ≠ 1, the sweep with s
and x off the plane) by `WallCheck.lean`, `Quadrature.lean` and `SweepCheck.lean`. The
statements of the ported files (`Support`, `Place`, `Charge`, `Crest`, `Kernel`, `Loewner`,
`Source`) were checked in Lean against the proved sources, and eight identities of `Unit`
were proved in Lean against the stubs.
