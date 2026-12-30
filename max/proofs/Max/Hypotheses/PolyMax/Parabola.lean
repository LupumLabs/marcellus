import Max.Hypotheses.PolyMax.Parabola.Arc
import Max.Hypotheses.PolyMax.Parabola.Arm
import Max.Hypotheses.PolyMax.Parabola.Dual
import Max.Hypotheses.PolyMax.Parabola.Five
import Max.Hypotheses.PolyMax.Parabola.Fold.Count
import Max.Hypotheses.PolyMax.Parabola.Four
import Max.Hypotheses.PolyMax.Parabola.Hessian
import Max.Hypotheses.PolyMax.Parabola.Rolle
import Max.Hypotheses.PolyMax.Parabola.Sign
import Max.Hypotheses.PolyMax.Parabola.Singular
import Max.Hypotheses.PolyMax.Parabola.Speed

/-! # Equilibria of signed charges on the standard parabola

For sites (t,t²,0), the third coordinate of the field off the plane
forces zero total inverse-cube weight. The remaining equations give
the first and second moments. `Parabola.count` transfers any restriction
on the squared-distance quartic to an exact count of spatial equilibria.

`Parabola.phase` bounds the class with any one prescribed real phase.
`Parabola.shared` bounds the exceptional class where the quartic and
Cauchy numerator have a common upper root. `Parabola.degenerate` excludes
that entire class under the Hessian hypothesis of the challenge.
Neither restriction holds automatically at general equilibria.

`Parabola.folded_bound` counts the isolated equilibria with X = 0, Z ≠ 0.
It uses the distinct values of t² and includes cancellation at every such value.

`Parabola.third` is the moment left free off the plane. `Parabola.level_bound`
counts the equilibria at each of its values by sign changes. `Parabola.outside_empty`
needs three sign changes for any equilibrium off the plane, and `Parabola.third_sign`
fixes the sign of the free moment at exactly three. `Parabola.resonance` evaluates
the Cauchy sum of charge over distance to it at every root of the quartic.
`Parabola.potential_eq` identifies the potential with the fourth moment.

`Parabola.hessian_iff_drift` restates the Hessian hypothesis as regularity of the
three rows on quartics without cubic term. `Parabola.hessian_iff_hankel` reduces it
to a Hankel determinant of charge over the fifth power of distance.
`Parabola.crossing` puts each regular equilibrium on an arc of the three rows,
parametrized by the free moment, where the cubic coefficient crosses zero at
nonzero speed. `Parabola.Singular.degenerate` is an equilibrium off the plane of
five nonzero charges, with three sign changes, where the Hessian hypothesis fails.

`Parabola.turns` are the quartics with the three rows and without shared root
that have a tangent direction of unit drift of the free moment and zero cubic
coefficient. For n+1 nonzero charges at increasing parameters
`Parabola.nondegenerate_bound` gives at most 2 (n+1)^5 nondegenerate equilibria
off the plane plus twice the number of turns. `Parabola.outside_bound` counts
all equilibria off the plane in the same way when the charges have at most four
sign changes, where `Parabola.free_of_changes` excludes shared roots. The number
of turns is not bounded here.

`Parabola.nonpos_bound` counts one class with no term for the turns. Take n+1
nonzero charges at increasing parameters with exactly three sign changes, at
least one pair of consecutive charges of the same sign, and ε times the charge
positive at every such pair. Then the equilibria off the plane at which ε times
the potential is at most zero number at most 2 (1 + (n+1) n^2), with no
regularity assumed. Let all charges but two have the sign of ε, the two others be
not consecutive and exactly one of them be the first or the last charge. Then
`Parabola.sign_pattern` gives the three sign changes and the sign of ε at every
pair of consecutive charges of the same sign. It does not give such a pair, and
with four charges there is none. `Parabola.pattern_bound` is the count for five or
more such charges. The equilibria at which ε times the potential is positive are
not counted.

`Parabola.above_bound` and `Parabola.below_bound` count all equilibria off the
plane in two cases, under the hypotheses of `Parabola.nonpos_bound`: at most
2 (1 + (n+1) n^2), with no regularity assumed. In the first case ε times the
first charge is positive and the sum of all parameters is at least the sum of
the upper parameters of the pairs of consecutive charges of the same sign. In
the second ε times the first charge is negative and the sum of all parameters
is at most the sum of the lower parameters of these pairs. In both cases ε
times the potential is negative at every equilibrium off the plane
(`Parabola.potential_above`, `Parabola.potential_below`). The inequality of
the first case holds when no parameter is negative, that of the second when
none is positive. `Parabola.right_pattern` and `Parabola.left_pattern` are the
counts for five or more charges at such parameters, with ε times the charge
negative at the outermost charge and at one more that is neither next to it
nor the innermost, and positive at all others.

`Parabola.speed_hankel` gives the derivative of the cubic coefficient along a
curve of quartics with the three rows, parametrized by the free moment, at the
quartic of a point off the plane: -2/3 times the ratio of the Hankel determinants
of sizes three and four of charge over the fifth power of distance. At an
equilibrium off the plane without shared root, `Parabola.turn_iff_hankel` makes
the quartic a turn exactly when the determinant of size three vanishes. When the
quartic also has four distinct complex roots, `Parabola.quintic_pos` makes the
determinant of size four positive and `Parabola.hankel_residue` writes the one
of size three as its product with the sum of 1/(Q'(u) S(u)) over the roots,
where S is the Cauchy transform of charge over the cube of distance.

With four nonzero charges at distinct parameters the solutions of the three rows
lie in one pencil with the nodal quartic. `Parabola.four_bound` gives at most two
equilibria off the plane when the parameters do not sum to zero.
`Parabola.four_degenerate` shows that every such equilibrium is degenerate when
they do. `Parabola.four_regular` combines them under the Hessian hypothesis.

With five the solutions of the three rows form a one-parameter family, and
`Parabola.cubic_nodes` writes the cubic coefficient through the node values.
`Parabola.five_bound` gives at most eight equilibria off the plane for nonzero
charges at distinct parameters, with no regularity assumption.

With at least five nonzero charges at distinct parameters `Parabola.physical_dual`
writes the weights of a physical quartic as the nodal weights times the values of
a dual polynomial of degree at most n - 4, which forces the node values of the
quartic. `Parabola.outside_dual` bounds the equilibria off the plane by twice the
number of polynomials in `Parabola.dual`. Membership there is necessary for a
physical quartic and is not claimed to be sufficient. With six charges the dual
polynomials have degree at most two. Their number is not bounded here.
`Parabola.physical_iff` is the exact form for pairs: a monic quartic without
cubic term, positive on ℝ and of positive height, is physical exactly when its
weights are the nodal weights times the values of a polynomial of degree at
most n - 4.
-/
