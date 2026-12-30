import Max.Hypotheses.PolyMax.Projective.Level.Cut
import Max.Hypotheses.PolyMax.Projective.Level.Dual
import Max.Hypotheses.PolyMax.Projective.Level.Energy
import Max.Hypotheses.PolyMax.Projective.Level.Hankel
import Max.Hypotheses.PolyMax.Projective.Level.Local
import Max.Hypotheses.PolyMax.Projective.Level.Position
import Max.Hypotheses.PolyMax.Projective.Level.Resonance
import Max.Hypotheses.PolyMax.Projective.Level.Roots
import Max.Hypotheses.PolyMax.Projective.Level.Rolle
import Max.Hypotheses.PolyMax.Projective.Level.Shared
import Max.Hypotheses.PolyMax.Projective.Level.Sign
import Max.Hypotheses.PolyMax.Projective.Level.Transfer
import Max.Hypotheses.PolyMax.Projective.Level.Value

/-! # Levels of the first missing moment row

Drop the last row of a full system for a positive monic polynomial of
degree 2a+2. `Level.level` prescribes its value s. `level_zero` is the
full system.

`resonance` evaluates the frozen Cauchy sum at every complex root to s.
`resonance_affine` gives the affine dependence on the root with two rows missing.
`transfer_mem` inverts about a pole left of the nodes. The level becomes a
full system with one more node, which carries -s.
`bound` counts each level by the adjacent sign changes of the coefficients.
`bound_of_nonpos` saves the extra change when s and the last coefficient
do not have the same sign.

`transport` differentiates every real phase off the nodes along a tangent
direction. The result is Q(v)^(α-1) times the drift of the missing row.
`regular` makes the 2a+2 rows independent to first order without a shared root.
`arc` parametrizes all nearby levels by s, with tangent velocity.
`energy_hasDerivAt` computes the gradient of the energy as 1-α times the rows.
`energy_level` reduces it on a level to (1-α)s in the top coefficient.

`cut` treats any number k of rows on k+2 nodes, with degree below the number
of nodes. A nonzero linear condition on the node values then leaves at most
k+1 solutions. It is the case of polynomial rows of `PowerKernel.cut`.
`vanish` is the interpolation step behind it, and `eq_of_proportional`
recovers a polynomial from proportional node values.

`weights_poly` writes weights that kill the first k powers at n distinct
nodes as the nodal weights times the values of a polynomial of degree less
than n - k. Off the nodes `cauchy_nodes` identifies such a polynomial with
the Cauchy transform of the weights times the nodal polynomial.
`coeff_nodes` reads each coefficient of a polynomial of degree less than n
from its node values.

`free_of_changes` excludes shared roots when the coefficients have at most
2a+2 sign changes. `floor` bounds the node values of every polynomial with
the first 2a+1 rows from below by a multiple of its size, so the missing row
is bounded (`top_bounded`) and small at large size (`top_small`). A `Branch`
is a continuous family of polynomials of the levels without shared root,
parametrized by the missing row. `through`, `Branch.unique` and
`Branch.velocity` give existence, uniqueness and the tangent velocity.
`reach_mem` puts the supremum of the right ends of the branches from one
polynomial among the endings, which `ending_encard` counts. A `Turn` has a
tangent direction of unit drift whose coefficient of degree 2a+1 vanishes,
and `Branch.turn` finds one between two points of a branch with the same
coefficient. `turn_bound` counts the polynomials with the first 2a+1 rows,
without shared root and with a prescribed coefficient of degree 2a+1, by a
polynomial in the number of nodes plus the number of turns. The turns are
not counted.

`speed` gives the derivative of the coefficient of degree 2a+1 along a curve
of levels at a polynomial with distinct complex roots: -1/α times the real
part of `residue`, the sum of 1/(Q'(u) S(u)) over the roots u, where S is the
Cauchy transform of the weights. `speed_gram` gives it with no condition on
the roots as -1/α times the ratio of the Hankel determinants `gram` of sizes
2a+1 and 2a+2. For a nonzero exponent, by `turn_iff_gram` a polynomial with the first 2a+1 rows
and without shared root is a turn exactly when the smaller determinant
vanishes. `next` differentiates the row of degree 2a+2 along the curve.
With at most 2a+1 sign changes `zero_between`, `gap_exists` and `gap_unique`
put the real zeros of S off the nodes one in each gap between consecutive
coefficients of the same sign, and with at most 2a+2 sign changes
`gap_strictMono` moves each of them monotonically along the curve. With
exactly 2a+1 sign changes `next_roots` writes the row of degree 2a+2 through
these zeros, and `energy_speed` gives a sign to the energy plus α times the
square of the missing row times the top coefficient of the tangent direction
when there is such a gap and the coefficients at these gaps have one sign. So the energy has that
sign at every turn. `top_count` bounds the polynomials with a prescribed
coefficient of degree 2a+1 by 2a+2 when there are 2a+3 nodes. None of these
counts the turns.

`nonpos_bound` counts one sign of the energy with no term for the turns. Take
strictly increasing nodes, nonzero coefficients with exactly 2a+1 sign changes,
an exponent α at least one, a gap between consecutive coefficients of the same
sign, and ε times the coefficient positive at every such gap. By `energy_curve`
the energy E has derivative (1-α) s A' along a curve of levels, with A the
coefficient of degree 2a+1. Along a branch over an interval, `scaled_mono` makes
the first coefficient times ε |s|^(1/α-1) E monotone in s, and
`scaled_strictMono` strictly monotone when α > 1. So the parameters of the
branch with ε E ≤ 0 form an interval (`nonpos_ordConnected`), on which ε A is
strictly increasing (`coeff_strictMono`). The polynomials with the first 2a+1
rows, a prescribed coefficient of degree 2a+1 and ε E ≤ 0 then number at most
1 + (n+1) n^(a+1) for n+1 nodes. Those with ε E > 0 are not counted.

For strictly increasing nodes and nonzero coefficients with exactly 2a+1 sign
changes, `energy_factor` writes the energy at a polynomial with the first 2a+1
rows as the missing row times a sum of three terms: A, the sum of the nodes,
and minus the sum of one point strictly inside each gap between consecutive
coefficients of the same sign. Let there be such a gap. Then the energy has the
sign opposite to the first coefficient when A plus the sum of the nodes is at
least the sum of the upper nodes of these gaps (`energy_above`), and the sign
of the first coefficient when it is at most the sum of the lower nodes
(`energy_below`). Under the hypotheses of `nonpos_bound`, `above_bound` counts
all polynomials with the first 2a+1 rows and a coefficient A of the first kind
when ε times the first coefficient is positive, and `below_bound` those with a
coefficient A of the second kind when ε times the first coefficient is
negative: at most 1 + (n+1) n^(a+1) in both cases.
-/
