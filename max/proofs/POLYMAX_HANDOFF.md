# Polynomial Maxwell

A handoff letter to Alp • 16 December 2026

## Where I would put the next month

Alp,

I would spend it on **how often one region of tiny field can split**. There is a concrete reason to try. On the integer family attaining the unrestricted real maximum, a [finite precision argument](../docs/maxwell-resolution.typ) reduces the count to a tree with at most 500n² + 4n + 25 refinement steps along each path. Long stretches with one child cost nothing. What we need is a bound on the branching that actually occurs.

Here is why I think this is worth the trouble. We have a uniform estimate on paper for how many regions of tiny field can contain zeros. We also have a way, under geometric margins, to find a fixed short list of places at which two derivative directions can disappear, and a separate short list of critical potential levels where a count can fail. They describe different features of **the same roots**. We can now demand that a hypothetical exponential example pass all three tests simultaneously. The joint test in this letter is my synthesis of the arguments. It has no separate Lean proof.

**General Polynomial Maxwell remains open in this checkout.** So does a uniform subexponential bound, even for the everywhere regular configurations in the proposed challenge. We know how to get below that threshold on substantial families. The strongest unrestricted upper estimate we have checked in Lean still has a factor of two for every site. There is no evidence here of a physical family with exponentially many equilibria.

I would keep the algebraic work alive. It tells us exactly what cancellation a successful proof must obtain, and the quartic problem gives us a small setting in which to demand an actual bound before generalizing. I would stop optimizing an all-sign count unless the improvement also changes what one physical signing can do.

I have asked the three researchers to close their notebooks. All have done so. I have included their strongest conclusions, assumptions and failure cases, along with what I would ask each to test next. Nobody is continuing an unattended search.

### How to read the evidence

**Lean** means a local theorem with the hypotheses at the linked declaration. **Paper** means a mathematical argument in a manuscript, even when reviewed and typeset. **Proposal** means a target or inference for the next investigation. The [challenge ledger](POLYMAX_CHALLENGE.md) and [module guide](POLYMAX.md) are the short routes into the code.

## The contract to carry into Palomar

Use [Challenge.Statement](Max/Hypotheses/PolyMax/Challenge/Statement.lean) by itself. Its proposition is called `Max.Hypotheses.PolyMax.Challenge.PolynomialBound`. Here is the requested statement, with the line breaks adjusted. This is the goal for a challenge, without a claimed proof.

```lean
theorem maxwell_conjecture.variants.polynomial_bound :
    ∃ C d : ℕ, ∀ (n : ℕ), 0 < n →
      ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
        Function.Injective a → (∀ j, q j ≠ 0) →
        (∀ x ∈ equilibria q a,
          HasNondegenerateHessianAt (potential q a) x) →
        (equilibria q a).encard ≤ (C * n ^ d : ℕ)
```

For distinct sites pᵢ in three real dimensions let rᵢ be the distance from x to pᵢ. Throughout the letter the potential V and the field F are evaluated away from the sites.

    V(x) = Σ qᵢ / rᵢ
    F(x) = −∇V(x) = Σ qᵢ (x − pᵢ) / rᵢ³

The strengths are arbitrary nonzero reals, with either sign. The hypothesis concerns **every equilibrium** of this one potential. In any nonzero direction v there must be a w with nonzero second derivative on (v,w). The [differential bridge](Max/Hypotheses/PolyMax/Challenge/Differential.lean) identifies this with invertibility of the field derivative at the zero. The sign change of the derivative does not affect invertibility.

The constants must precede the input. Preserve the argument order, the exclusion of the sites and the extended cardinality. A bound that counts only regular points of a mixed locus requires a transfer. A bound expressed through the natural cardinality of a possibly infinite set risks being empty. The [internal formulation](Max/Hypotheses/PolyMax/Basic.lean) tests every finite selection of isolated points. Isolation is relative to the entire equilibrium set.

I compared against the supplied [Left to Solve statement](https://lefttosolve.com/p/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound) and the [pinned Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f/FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean). The local definitions support a definitional comparison. Keep an eventual Palomar wrapper thin, with the actual upstream definitions in scope. No change to an external problem or submission is implied.

## What the count actually measures

Write M(n) for the largest number of isolated physical equilibria on n distinct sites. Singular isolated roots count once. Write P for the count on the physical sheet of a particular regular input. The [maximum theorem](Max/Hypotheses/PolyMax/Challenge/Maximum.lean) and the [count transfer](Max/Hypotheses/PolyMax/Challenge/Bound.lean) identify the target with a uniform polynomial bound on M, with the same proposed budget at each positive n.

**Lean.** For n ≥ 3 the [realization](Max/Hypotheses/PolyMax/Realization.lean), [degree](Max/Hypotheses/PolyMax/Challenge/Degree.lean) and [concentration](Max/Hypotheses/PolyMax/Challenge/Concentration.lean) results give the following inequalities. Use the smaller upper bound.

    (n − 3)³ ≤ 96 M(n) + 16n
    16 M(n) ≤ 2ⁿ (n − 1) (9(n − 1)(n − 2) + 16)
    M(n) ≤ 12 · 2ⁿ n² (⌊√n⌋ + 1) (6⌊log₂ n⌋ + 12)

Every polynomial upper bound must therefore have degree at least three. The last estimate saves a factor of order √n / log n asymptotically over the preceding one. Its constants mean that the improvement appears late.

### A scale check

At 96 sites a [checked construction](Max/Hypotheses/PolyMax/Realization/Bounds.lean) gives at least 9,200. The [parity law](Max/Hypotheses/PolyMax/Challenge/Parity.lean) forces M(96) to be odd, hence at least 9,201. The smaller displayed upper bound there is about **3.78 × 10³⁴**. That spread is a measure of the weakness of the estimate. It tells us very little about the actual maximum.

I would use three different milestones. Beating base two uniformly means an upper bound exp((log 2 − δ)n) for a fixed δ > 0 and all large n. Subexponential means, for **every** ε > 0, at most exp(εn) beyond a threshold independent of the input. Polynomial means one pair C,d. A fixed base such as √2 misses the second milestone. A bound exp(√n) clears the second and misses the third.

Those quantifiers should go on every experiment and proof plan. A rate depending on the hidden condition number of the worst input does not give a uniform asymptotic result.

## Which reductions have earned their keep

### The difficult transfer is already available

**Lean.** [One-site regularization](Max/Hypotheses/PolyMax/OneSite.lean) handles the isolated singular roots that a direct inverse function theorem would miss. Move one prescribed active site. A leading harmonic term, a transverse disk and [winding](Max/Hypotheses/PolyMax/Splitting/Winding.lean) give access to roots under opposite motions. [Selection](Max/Hypotheses/PolyMax/Splitting/Selection.lean) compares the two signs across a finite selection. One sign preserves at least the total. Generic regularity then gives a configuration with every equilibrium regular. A particular old root can disappear. The invariant is the aggregate count in the prescribed open neighborhood.

[Integer transfer](Max/Hypotheses/PolyMax/Challenge/Lattice.lean) uses persistence of regular zeros to reach rational data and then clears scales. The roots themselves remain real. A rational certificate verifies distinct witnesses in boxes, with no fixed precision. [Attainment](Max/Hypotheses/PolyMax/Challenge/Sheets/Record.lean) goes much further. One can realize the maximum on a general integer array, attain the full simple complex count, and separate bounded additive combinations of the strengths for a prescribed finite coefficient range.

There is also a [height cutoff](Max/Hypotheses/PolyMax/Challenge/Height.lean). An integer maximizer exists at height at most 2^(2^(500n²)). Keep the two existential statements separate. We have no right to assign the height cutoff to a maximizer satisfying every additional full-fiber condition.

### What I would tell someone starting from the board

**R1.** [In-plane translation](Max/Hypotheses/PolyMax/Challenge/Planar/Translated.lean) and [the transverse balances](Max/Hypotheses/PolyMax/Challenge/Outside.lean) resolve specific transfers. For noncollinear sites, one minority charge gives at most two equilibria outside the affine span. The [five-site analysis](Max/Hypotheses/PolyMax/Challenge/Five.lean) can reach eight. The full-span branch still carries the whole question.

**R2.** [Insertion](Max/Hypotheses/PolyMax/Challenge/Insertion.lean) can add a site in an open region and gain a regular root. Retaining enough roots at useful conditioning, or paying for a positive-volume replacement, is the difficult part. Even the [mixed-sign narrow cone](Max/Hypotheses/PolyMax/Challenge/Record.lean) with the stated minimality condition carries the original polynomial problem.

**R3.** Integer reduction and the [positive reciprocal lift](Max/Hypotheses/PolyMax/Challenge/Quartic.lean) are ready. A polynomial bound in n and the double logarithm of height would suffice. A polynomial in the height itself is vastly too expensive. See the [row-by-row comparison](POLYMAX_CHALLENGE.md) for descendants. These are local results.

## The lower examples are design constraints

The [realization argument](../docs/maxwell-realization.typ) starts with a harmonic polynomial whose gradient has many regular zeros. Match sufficiently many terms of a Coulomb potential, rescale, and keep the selected zeros by persistence. The hard work is to realize the local model with a controlled number of sites and to arrange global regularity without destroying the clusters.

**Lean.** For an integer D ≥ 3 the basic cluster has size

    K = D(D − 1)(D − 2) / 3.

Two clusters already give 2K. The [shared-pole construction](Max/Hypotheses/PolyMax/Realization/Tight.lean) needs 4D − 4 sites with signed strengths. It exploits the fact that two interpolation rules can share physical sites. At D = 25 it gives the 96-site control. Counting the two pole sites twice would lose a useful finite-size result.

The [unit-sign family](Max/Hypotheses/PolyMax/Realization.lean) is a stronger warning for possible upper bounds. For even N ≥ 4D + 4, half the strengths can be +1 and half −1, and all sites can lie in an arbitrarily small prescribed spherical cap. At D = 29 the theorem `unit_120` supplies a certificate for at least 14,672 regular equilibria. There are 56 more in the count than the 14,616 from the two designated clusters, by the index argument. Certificate existence does not give convenient bit sizes or an enumerated table of coordinates.

**Paper.** [Alternating charges](../docs/maxwell-unit-signs.typ) give a separate construction with 4D − 2 sites for two clusters, with a different set of guarantees. [Equal positive charges](../docs/maxwell-equal.typ) address the distinct issue of separated equal masses and a cluster of order N^(3/2). Read the hypotheses before porting constants between these results.

An attractive upper-bound argument must survive both the cubic signed examples and arbitrarily fine scales. A proposed uniform quadratic estimate, a universal root-separation bound depending only on n, or an argument that requires a nonzero net charge for the unit-sign example is already in trouble. A nonzero-total transfer is legitimate when its count guarantee and the restrictions it changes are made explicit.

## Where the exponential cost enters

Complexify the position x and put Qᵢ(x) = Σⱼ (xⱼ − pᵢⱼ)², with no conjugation. Introduce a signed radius rᵢ with rᵢ² = Qᵢ and exclude rᵢ = 0. At a real off-site position there are 2ⁿ choices before testing the force. Only the all-positive choice represents the prescribed physical input. Reversing one radius has the same effect on the force as reversing the corresponding charge.

**Lean.** The [exact generic complex degree](Max/Hypotheses/PolyMax/ComplexDegree.lean) is

    D(n) = 2ⁿ (n − 1) (9(n − 1)(n − 2) + 16) / 8.

It bounds simple lifts on every fiber. On a [full fiber](Max/Hypotheses/PolyMax/ComplexDegree/Generic/Full.lean) all D(n) lifts are present and simple. The general site conditions used here include no three collinear, no four coplanar and no right triangle. Simultaneously reversing every radius pairs the two global signs. That produces the factor 1/2 in the elementary bound for P.

One might hope that restricting x to real positions removes most of the difficulty. [Exact contrast](Max/Hypotheses/PolyMax/ComplexDegree/Counting.lean) gives inputs where every signing has n − 1 physical equilibria. There are then 2ⁿ(n − 1) real-position lifts. The total can be exponential while **each signing separately is linear**.

### An equivalent question about concentration

Let R denote all real-position lifts. On the [full integer family](Max/Hypotheses/PolyMax/Challenge/Sheets.lean), either of these uniform inequalities would settle Polynomial Maxwell.

    2ⁿ P ≤ C nᵈ R
    2ⁿ P ≤ C nᵈ D(n)

For n ≥ 2 the index argument gives 2ⁿ ≤ 3R there, and R ≤ D(n). An extremizer belongs to the family. Thus the first question compares one signing to the average. We can afford any fixed polynomial loss. Replacing that loss by exp(o(n)) would already give the intermediate milestone. Knowing the average exactly still leaves the possibility of an exceptional signing. That is why another degree calculation has low priority for me.

## What cancellation would be enough

A [cyclic trace](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Cycle.lean) already cancels every power of two algebraically. For a cyclic order of the signed radii on a full fiber set

    W = ∏ᵢ (rᵢ + rᵢ₊₁) / (2rᵢ)
    4 Σ W = (n − 1)(9(n − 1)(n − 2) + 16).

The sum in the second line is over the whole complex fiber. On positive radii the arithmetic-geometric mean inequality gives W ≥ 1. An estimate on the total negative contribution would be tempting. There is a better test.

### A tree chosen after the center

**Lean.** The [forest trace](Max/Hypotheses/PolyMax/ComplexDegree/Forest/Trace.lean) allows a different linear form on each edge. Every nonempty subforest has fewer edges than incident vertices. This leaves room in the degree argument even when several denominators use the same site. A spanning tree reduces the trace to D(n)/2^(n−1).

Use the angular form with an off-site center y. The resulting factors belong to [0,1] on every real-position lift. Let A be their product summed over real positions and U the sum of real parts of the products over all remaining positions. For a spanning tree T,

    A_T(y) + U_T(y) = (n − 1)(9(n − 1)(n − 2) + 16) / 4.

If P > 0, [one physical center](Max/Hypotheses/PolyMax/ComplexDegree/Forest/Complete.lean) works for **every** rooted spanning tree at once. At that center P ≤ 8³(4n² + 1)³ A_T(y). This order of quantifiers matters. For each physical center we may subsequently choose one tree using the entire fiber.

On the full integer family, U_T(y) ≥ −C nᵈ for one such tree gives [the checked bound](Max/Hypotheses/PolyMax/Challenge/Sheets/Branching.lean) M(n) ≤ 64000(C + 4)n^(max(d,3)+6) for n ≥ 4. The [budget form](Max/Hypotheses/PolyMax/Challenge/Sheets/Trees.lean) also accepts a general bound B(n). A uniform subexponential B is enough for the intermediate target. This remains my preferred independent algebraic approach. What it buys is freedom to choose a tree. What it still owes is cancellation among nonreal positions.

## Counterexamples to attractive shortcuts

I would require a new trace argument to answer four questions before spending a week formalizing it.

### Does it take absolute values too early?

**Lean.** Fix general sites. Put k⁶ at one label and one at all others. For large integers k there are n − 1 physical roots. Yet the [negative real contribution](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Cancellation.lean) to the cyclic trace diverges uniformly in the ordering. Even [squaring](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Square.lean) can leave divergent negative contributions coming entirely from nonreal positions. Pairing complex conjugates makes a sum real. It does not make the sum positive.

### Does it require positivity on every lift separately?

**Lean.** On selected [full integer fibers](Max/Hypotheses/PolyMax/Challenge/Sheets/PathTests.lean) every multiaffine polynomial in the symmetric edge means of a path, with constant term one and nonnegative on the real lifts, has value at most 4 + ε there. At n ≥ 3 the [limiting ceiling](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Sharp.lean) is sharp in the stated class. A proof asking those path tests for a gain of order 2ⁿ cannot work.

### Does it discard the next distance scale?

**Paper.** In the [spherical cutoff example](../docs/maxwell-spherical-contacts.typ) a truncated nonreal sum can be at most −nⁿ. Including just 4n/3 more lifts at the next cutoff reverses its sign. The relevant quantity is the sum on a complete fiber or another collection proved to retain that cancellation. A geometric picture of the nearest poles alone is unreliable.

### Is every point solving the same three equations?

**Paper.** The [relaxed moment example](../docs/maxwell-spherical-trace.typ) preserves the trace identities and two transverse equations while admitting exponential positive support. One strength can move in a small complex disk. The third equation for a common input is missing. The [path obstruction](../docs/maxwell-path-obstruction.typ) similarly uses variable strengths away from the roots, despite ordinary Coulomb behavior near every root. Neither example disproves Polynomial Maxwell. Both are excellent ways to locate the line of a proposed proof that stopped using fixed charges.

## Where we already beat exponential growth

There are genuine successes in Lean. Read the quantifiers of the [grid theorems](Max/Hypotheses/PolyMax/Challenge/Annulus.lean) carefully. In the grid examples below, the coordinates are integers of absolute value at most nᴬ for fixed A and no four sites are coplanar. The counts include isolated singular roots.

**Arbitrary strengths on that grid.** The [survival bound](Max/Hypotheses/PolyMax/Challenge/Annulus/Survival.lean) with at least one active site gives exp((log 2 − δ)n) for some δ depending on A. This beats base two. It still permits a fixed exponential rate.

**Most charges strong enough.** For a requested ε > 0 choose δ = δ(A,ε) > 0. If all labels are active and at most δn have magnitude below the maximum times exp(−δn log n), the [fractional estimate](Max/Hypotheses/PolyMax/Challenge/Annulus/Fractional.lean) gives exp(εn) eventually. In particular polynomially comparable strengths give a genuine subexponential conclusion.

**A few protected charges.** The [sample theorem](Max/Hypotheses/PolyMax/Challenge/Annulus/Sample.lean) selects a bounded set from the positions before seeing the strengths. If these labels remain within a prescribed polynomial factor of the maximum and active, the other labels may vanish. The sample depends on the requested rate. It is incorrect to fix a sample for one ε and then send ε to zero.

**Low-complexity carriers.** Sites on boundedly many bounded-degree rational curves, with polynomially comparable active magnitudes throughout, admit [polynomial bounds](Max/Hypotheses/PolyMax/Challenge/Annulus/Carriers.lean) under the stated grid assumptions. The [integer twisted cubic](Max/Hypotheses/PolyMax/Challenge/Annulus/Twisted.lean) is a good first example.

The underlying idea is to order the sites so a complex distance range crosses the order few times. Products along the order can then pay for transitions instead of paying once per label. In three dimensions the crossing scale is O(n^(2/3)). Along a fixed number of rational curves of bounded degree it can be O(1). This is a real mechanism for improving the rate. A proof that replaces small denominators by a worst-case geometric margin must still account for that margin when the input has arbitrary precision.

## When most charges are extremely weak

This result deserves its own page because it isolates a case where the number of roots really can be budgeted locally. It also illustrates why the phrase “discard the small charges” is dangerous.

Take a core of m labels including a site o of maximum magnitude. Take the [marked scale](Max/Hypotheses/PolyMax/Annulus/WeakCore/Scale.lean) M ≥ max(8,n), controlling the site norms and inverse four-column margins through o. In this section M is a geometric scale. D(k) is the exact complex degree for k sites. Suppose every outside label satisfies

    |qᵢ| (2M)^(17 + 128 D(m+13)) ≤ |qₒ|.

**Lean.** The [weak core argument](Max/Hypotheses/PolyMax/Annulus/WeakCore/Count.lean) keeps the outside signs tied to the marked site and varies the core signs. The aggregate isolated count is at most (n − m + 1)D(m+14). It pays for 2ᵐ sign choices instead of 2ⁿ. This is linear at fixed m, polynomial at m = O(log n), and subexponential at m = o(n). The severe gap can depend on the actual scale. No upper cutoff on the height of a general integer grid is needed for this version.

### Paying for almost every new site exactly once

Strengthen the gap by using (2M)^336000 in place of 2M. Let N count active labels outside the core. The [two-sided theorem](Max/Hypotheses/PolyMax/Annulus/WeakTail.lean) gives

    N − D(m+10) ≤ #regular ≤ #all
    #all ≤ N + (D(m+10) + 1) D(m+14) / 2.

The [probe argument](Max/Hypotheses/PolyMax/Annulus/Probe/Cover.lean) covers the region of unusually small core field by D(m+10) balls at the relevant scale. Outside the exceptional balls the core supplies a substantial background. Each active tail site there contributes one regular equilibrium. Only the exceptional sites need a more expensive estimate.

This is the model I want to generalize. Separate the regions where there is a reliable local equation from the smaller collection that genuinely needs further resolution. The missing step is an estimate of similar quality for comparable strengths or interleaved scales. The displayed gap grows exponentially in m even in its exponent. There need not be a small core satisfying it.

## The strongest reason to look at precision

For arbitrary distinct real sites and signed strengths put d(x) = min rᵢ and S(x) = Σ |qᵢ| / rᵢ³. Define f = ‖F‖ / (d S). The [Lean definition](Max/Hypotheses/PolyMax/Field.lean) uses the equivalent inequality off the sites. Let m(τ) count the connected components of {f < τ} which contain a zero.

**Paper.** [Linear precision](../docs/maxwell-linear-precision.typ) obtains, for 0 < τ ≤ 1,

    m(τ) ≤ C n^C (1 + log(1/τ)).

The argument also counts components that merely meet {f ≤ τ/16}. There is no spacing, strength ratio, arithmetic or regularity hypothesis beyond the stated nontrivial input. It follows that only polynomially many times 1 + log(1/η) roots can have smallest singular value at least η S, for 0 < η ≤ 1. Poor conditioning is the place where an exponential population would have to hide.

### A numerical thought experiment

Let L = exp(√n), and inspect the field at τ = exp(−L). The component bound is still exp(o(n)). If there are exp(cn) regular roots along a sequence for some fixed c > 0, one component contains at least exp(cn − o(n)) of them. We can delete all roots passing the derivative test at η = exp(−L) first. This uses only subtraction and pigeonholing.

### The trap already formalized

[Occupancy](Max/Hypotheses/PolyMax/Occupancy.lean) adds four very distant positive charges, while preserving a chosen finite set of regular roots by nearby continuations. All the selected roots can be put in **one** component at any prescribed positive threshold. [Reduction](Max/Hypotheses/PolyMax/Reduction.lean) transfers a single-component budget B to a global budget B(n+4). The unrestricted occupancy question already contains the original difficulty.

Moving to a tinier threshold cannot by itself defeat that example. I am interested in a proof that follows a component through a change of normalization, removes an almost invisible background when justified, and charges for the creation of distinct descendants. The four added charges are a mandatory test of any proposed accounting rule.

## How far arithmetic can take us

**Paper.** If the sites and strengths lie in a number field of degree D with joint absolute logarithmic affine height h, [the arithmetic argument](../docs/maxwell-arithmetic.typ) and [linear precision](../docs/maxwell-linear-precision.typ) combine to give

    #isolated ≤ C n^C 2^(n/2) √(D (1 + h)).

One estimate pays linearly in a precision parameter L for the resolved components. The complementary estimate pays roughly 2ⁿ D(1 + h) / L for roots left unresolved, up to polynomial factors in n. Balancing the terms gives the square root. This is a substantial improvement for small arithmetic descriptions. It is still exponential even for benign heights. Substituting the effective integer height bound of the unrestricted challenge makes the arithmetic factor prohibitive.

The [free-parameter argument](../docs/maxwell-parameters.typ), in particular its addendum (13), lets coordinates and strengths be bounded-degree polynomials in k arbitrary real parameters with arithmetic coefficients. With H ≥ 1 bounding their joint logarithmic height, its cost up to polynomial factors for fixed k is

    (2ⁿ)^(1 − 1/Eₖ) (D^(k+1) H)^(1/Eₖ)
    E₀ = 2,    Eⱼ = Eⱼ₋₁ + max(2,j) 2^(j−1).

The first four exponents of 2ⁿ are 1/2, 3/4, 7/8 and 19/20. This illustrates the problem with parameter-by-parameter elimination. As k grows the saving tends to zero. It would be a mistake to treat arbitrary real strengths as a fixed number of parameters.

### A specific test of a proposed improvement

Suppose one improves only the resolved cost from L to L^α for a fixed positive α while keeping the same complementary cost. Balancing now leaves 2^(nα/(1+α)) on small-height data. That still has a positive exponential rate. A cost polynomial in n and log(1+L) is quite different. It would absorb even the double exponential cutoff on the integer maximizer. The next page explains exactly how, using a direct estimate at regular roots.

## A finite precision test for the real maximum

**Paper.** Here is the [six-page derivation](../docs/maxwell-resolution.typ) I worked out for this handoff. It uses the checked [integer maximizer](Max/Hypotheses/PolyMax/Challenge/Height.lean) and its [height bound](Max/Hypotheses/PolyMax/Challenge/Height/Quadratic.lean). No geometric margin is assumed on the original real input. Put

    J = 500n² + 4n + 25,    τⱼ = 2^(−2ʲ),    Uⱼ = {f < τⱼ}.

Use globally regular integer arrays of nonzero total charge bounded coordinatewise by 2^(2^(500n²)). At the final level each equilibrium is in its own component. Maximizing that occupied-component count over these arrays gives exactly M(n). For n ≥ 8, 501n² steps suffice as well.

Why is this finite? Lift to the n+3 quartic equations for position and inverse distances. At a regular root, perturb equation i by s times the fifth power of variable i. Reducing monomials lowers total degree at each step. A matrix on 5^(n+3) monomials gives integer polynomial relations for the determinant and S as s tends to zero. Their coefficient sizes give a lower bound on the relative least singular value. A Taylor estimate then puts a separating sphere around the root. The matrix is huge. We use its size only to bound the number of precision doublings.

### A criterion you can try to falsify

Retain each component meeting {f ≤ τⱼ/16}. The [initial estimate](Max/Hypotheses/PolyMax/Conditioned/Components.lean) is O(n). Start each initial component with unit mass. At each step divide the parent’s mass equally among retained children, discarding it if there are none. For a root x let B(x) sum the natural logarithms of the numbers of retained children along its path. Then

    Σ over roots x of exp(−B(x)) ≤ C n.

A uniform B(x) = o(n) suffices for the subexponential goal. O(log n) gives Polynomial Maxwell. One could instead bound the occupied count at precision L = log₂(1/τ) by a polynomial in n times exp(C (log(1+L))^β) for fixed 0 < β < 1/2, or by a polynomial in n and log(1+L), respectively. Both estimates remain open. Equal shares can be wasteful. A tree that sheds one leaf at every step can have a path with large B despite having few leaves.

## Frontier’s result on exceptional potentials

**Paper.** The [tilted cuts manuscript](../docs/maxwell-tilted-cuts.typ) counts isolated roots of a single signing. It allows arbitrarily close and exact four-site circle contacts, including resonant strengths. Here is the common setting I will use for the next three sections.

Normalize the sites into the unit ball and the largest strength magnitude to one. Take n ≥ 5 and H ≥ log(n + 2). Require all magnitudes, pair distances and triangle double areas to be at least exp(−H). In every five lifted columns (1,pᵢ,‖pᵢ‖²), require some four-by-four minor of magnitude at least exp(−H). For a cyclic order let κ bound the number of edges crossing any test set

    {i : |(z − pᵢ) · (z − pᵢ)| ≤ s},    z complex, s ≥ 0.

The dot product is bilinear. One may take κ = O(n^(2/3)) in general, or O(1) on boundedly many bounded-degree rational curves. Write K = κ H.

### The list and the simultaneous defect

Take a triple’s circumcenter b, radius R and real unit normal u. At z = b ± iRu all three complex squared distances vanish. A fourth site on the circle vanishes there too. Sum the potential contributions from the remaining sites at z using selected choices of their complex radicals. This gives an exterior value V*. The proof retains at most exp(CK) entries for one signing.

For every L ≥ 1 at most exp(CK)(1 + L)^C isolated roots escape the exceptions. By equations (16) and (17), each exceptional root must have **one entry** for which all three errors are below exp(−L). These are the fourth squared distance at z, the leading strength defect at that contact, and |V(x) − V*|. The first two are input properties. Only the last involves the root. A complex exterior value too far from the real line is harmless.

This localization can be decisive. The manuscript constructs parabolic arrays with linearly many resonant quartets for which an exterior radical forces an imaginary part large enough to exclude the exceptions. The resulting bound is polynomial for every signing of those arrays. An arbitrary real array need not have this feature.

## Singular’s result on two lost directions

**Paper.** Keep the preceding geometric and strength margins and write T(x) = D²V(x) = −DF(x). It is real symmetric and trace-free away from the sites. Its largest absolute eigenvalue is at most twice the second largest. A small least singular value can therefore have two quite different explanations. Either two directions are still usable, or the entire Hessian is small.

The [rank-zero argument](../docs/maxwell-rank-zero.typ) controls the sum of the cubes of the vanishing orders of T on the physical real sheet by exp(O(K)). It counts points where the full matrix vanishes, including points that need not be equilibria. It also bounds local births under a stated condition on the next homogeneous term of the potential. The condition cannot be dropped from that conclusion.

The [small-Hessian extension](../docs/maxwell-small-hessian.typ) is more intriguing. Put B = exp(CK), increasing the absolute constant if necessary. There is a **single multiset** of at most B centers on the one-point compactification with

    ‖T(x)‖ ≥ exp(−B) ∏ over centers c of [x,c].

Here [x,c] is chordal distance, equal to ‖x−c‖ divided by √(1+‖x‖²) √(1+‖c‖²) for finite points. Infinity is allowed. Centers can repeat and need not be zeros. Neither their locations nor their multiplicities depend on the precision of the test.

Outside their balls of chordal radius exp(−t) we get

    σ₂(DF(x)) ≥ ½ exp(−B(1+t)).

This says something even at regular roots with essentially no control of the weakest direction. It also suggests a possible way to charge for repeated rescaling. The same centers persist, so one can ask how much of the product can be spent by disjoint descendants.

### Why a packing argument fails

Perturb one strength of a regular tetrahedron from 1 to 1 − δ. There are two nearby regular equilibria at distances of order √δ from the center, and all three Hessian eigenvalues tend to zero at both. Even four well-spaced positive sites defeat an assignment of one root to each small ball. This is a different tetrahedron from the four distant charges used to mask an arbitrary configuration.

## A single test for a hypothetical exponential family

This is the argument I most want a successor to scrutinize. **It is a consequence on paper**, conditional on the three estimates just described. It is useful because the alternatives concern a single population with fixed data.

Suppose K = o(n) and a sequence of arrays satisfying the margins has at least exp(cn) regular roots for some fixed c > 0. One can work with finite selections. Take L = t = exp(√n), and for the rational comparison take a fixed polynomial degree budget d = nᵃ with positive integer a.

**First.** Remove the roots counted outside the simultaneous exceptions of tilted cuts. There are at most exp(O(K))(1 + L)^C = exp(o(n)). Remove the well-conditioned roots at relative threshold exp(−L), again at subexponential cost. Pigeonhole the rest by one exterior entry and one root-containing component of {f < exp(−L)}. There are only exp(o(n)) pairs. At least exp(cn − o(n)) roots remain together. Their potentials differ from one another by at most 2 exp(−L).

**Second.** If at least half lie inside the union of the fixed small-Hessian balls, one such ball contains exp(cn − o(n)) roots with those same properties. This is the first outstanding count. Membership of a ball by itself gives no upper bound on the Hessian.

**Otherwise.** Outside the balls put J = B(1+t), with the harmless constant increase used on page 17 of the small-Hessian note. Solve two equations by the largest available derivative minor. The [rational tube estimate](../docs/maxwell-rational-tubes.typ) and that page leave at most exp(o(n)) exceptions. At each remaining root the third component stays extraordinarily small on a short implicit graph, yet the graph stays farther than the specified tolerance in Hausdorff distance from every rational arc of degree at most d. More precisely set Q = (1+J)(n+d+2)^(1+log(d+1)/log(n+2)). Both comparisons use the tolerance exp(−Q^C) for a fixed sufficiently large C. The graph and the chosen minor may vary with the root.

This is a disjunction. It does not place all the roots on one graph. It also leaves arrays with uncontrolled K outside the argument. The useful conclusion is that for the margin class **both** the ball population and the exceptional graph population must be addressed. Solving just one still leaves a precise place to look for a counterexample.

## The experiment I would run first

I would start where two directions still work. Fix a minor, solve its two equations and use t for the remaining coordinate. Call the graph γ(t) and the remaining force component u(t). After permuting rows and columns, the derivative of u is the Schur complement of that minor in DF. At a zero, up to orientation,

    det DF = det(minor) · u′(t).

A regular equilibrium is therefore a simple zero of u. Along the graph V′(γ(t)) in the pathwise sense equals −u(t) times the derivative of the coordinate belonging to the unsolved equation. That derivative need not be one when row and column choices differ. Losing this factor can invalidate a critical-value argument.

**Proposal.** Seek a bound on the total number of simple zeros on the exceptional graphs from the preceding test, for one exterior entry and one signing. Either cover the roots using a controlled number of charts or prove an estimate for the whole union. A bound per chart is worthless if we take one chart per root. Keep track of the degree budgets and logarithmic precisions of the [tube theorem](../docs/maxwell-rational-tubes.typ), including their dependence on one another.

Three tests would tell me whether to keep going.

**Exact limits.** Under no three collinear and no five concyclic, the [contact classification](../docs/maxwell-contact-classification.typ) for sufficiently large arrays leaves a conic or line with separately balanced quartets, or a higher-degree curve in a mirror with cancelling pairs. A physical mirror pairs opposite signs. Its normal equation remains to be solved. These are necessary alternatives for exact curves. A uniformly tiny residual does not imply quantitative proximity to one.

**Counting near the models.** Around compact rank-two parts of an exact critical locus the paper gives a polynomial local estimate in the absence of a complete cancelling physical mirror. With mirrors the stated local estimate can still cost O(n² 2^(n/2)). The neighborhoods depend on the array.

**Failure criterion.** If proving proximity requires precision proportional to the full complex degree, or the number of charts is already exponential, the argument has lost the target. Test it on almost cancelling mirror pairs before trying a general compactness proof.

## What should pay for rescaling a ball

Take the other branch, where a large population shares a tiny chordal ball. The product estimate from [small Hessians](../docs/maxwell-small-hessian.typ) has genuine multiplicities. My question is whether one can turn their sum into a budget for *branching*, allowing arbitrarily long sequences of rescalings which have just one occupied child.

### A sufficient statement to aim for

**Proposal.** For a finite selection of roots inside these balls, make a disjoint assignment to initial regions and then a finite rooted forest of refinements. Define a nonnegative charge on each region. At each refinement require

    roots finished here + Σ child charges ≤ parent charge.

Require the same inequality for terminal regions, with the empty sum. A total initial budget exp(o(n)) then suffices by telescoping. The word “finished” should mean that a local argument has already counted the designated roots. In a variant one can allow a controlled error summed over the whole forest. A factor paid at each level needs a separate bound on the product along every branch.

The inequality alone is bookkeeping. The mathematical question is how to define the charge **without already knowing the population**. My first choice would use multiplicities of centers that survive a change of scale, supplemented by a bound for the first homogeneous harmonic term that resolves the angular directions. Multiple children must consume disjoint portions or be paid for by an independently decreasing quantity. A single center may otherwise be reused indefinitely.

### Controls before generalization

The [rank-zero paper](../docs/maxwell-rank-zero.typ) supplies one starting case when the next homogeneous term is nonzero at every complex projective singularity of the leading potential term. Try a single unresolved projective direction next. Test infinity in an inverted chart. Include the two close tetrahedral roots, the distant masking tetrahedron and the unit-sign cubic clusters.

A successful local estimate would have to distinguish a weak site inside the ball from a close cancellation of the exterior field. In the former case the [active-tail proof](../docs/maxwell-active-tail.typ) has an actual cost of one for ordinary sites. In the latter the next nonvanishing jet can change under rescaling. No theorem in this handoff yet pays for both cases in the same recurrence.

## Jets’ finite-degree problem

I would keep one deliberately narrow project running alongside the physical count. Let t₁ < ⋯ < tₙ be real nodes and cⱼ nonzero signed coefficients. For a real monic polynomial Q of even degree 2a, strictly positive on the real line, and α ≥ 1, write

    νⱼ = cⱼ / Q(tⱼ)^α,    Mₖ = Σ νⱼ tⱼᵏ
    N(T) / D(T) = Σ νⱼ / (T − tⱼ),    D(T) = ∏ (T − tⱼ).

In these sections D is the node polynomial. Write Γₕ for the locus on which the first 2a − h moments vanish starting at zero. Let w be half the number of adjacent sign changes, rounded down.

**Lean.** The [projective system](Max/Hypotheses/PolyMax/Projective.lean) bounds Γ₀ by binom(w,a), with a stronger weighted statement at repeated factors. It is sharp on suitable magnitudes for fixed nodes and signs. Positivity permits a choice of a upper-half-plane roots with multiplicity. Keeping them ordered first lets the proof count local orders without silently discarding collisions. One then removes the ordering with the correct multiplicities.

On Γ₂ the [marked theorem](Max/Hypotheses/PolyMax/Projective/Marked.lean) counts pairs (Q,u) for which Q and N share the marked upper root u. The bound a binom(w,a) is sharp. There is a second way to replace missing rows. Prescribe values of the phase Φ(v) = Q(v)^α N(v)/D(v) at distinct real nonnodes, one per missing row. The [phase theorem](Max/Hypotheses/PolyMax/Projective/Phase.lean) bounds the resulting fiber by

    binom(⌊(number of active labels + nonzero targets − 1) / 2⌋, a).

A zero target costs no new active label. The latest [boundary theorem](Max/Hypotheses/PolyMax/Projective/Boundary.lean) allows Q nonnegative on the real line and positive at all nodes. On Γ₁ with those relaxed positivity conditions, at most n(n−1)^a pairs have a marked real root. It uses the [ordered total](Max/Hypotheses/PolyMax/Projective/Total.lean) of (n−1)^a and a single sign cut. The two exterior cuts coincide up to overall sign. These statements allow singularities. None of them supplies all the missing physical equations for a general spatial array.

## The parabola is the smallest useful trial

Take sites (t,t²,0) and a point (X,Y,Z) off their plane. The squared distance as a function of t is the quartic

    Q(T) = T⁴ + (1 − 2Y) T² − 2XT + X² + Y² + Z².

**Lean.** The third field equation forces M₀ = 0 because Z ≠ 0. The first two then give M₁ = M₂ = 0 at α = 3/2. There is no separate condition on M₃. It too can vanish. For a general monic quartic with coefficients Aⱼ of Tʲ, the [physical filter](Max/Hypotheses/PolyMax/Parabola/Fiber.lean) is

    A₃ = 0,    A₀ − (−A₁/2)² − ((1 − A₂)/2)² > 0.

Each accepted quartic gives exactly two spatial points by reflection. A non-strict inequality would incorrectly include the source plane. The [count theorem](Max/Hypotheses/PolyMax/Parabola/Count.lean) gives at most 2 binom(⌊n/2⌋,2) points at a prescribed real phase value, and at most 4 binom(w,2) sharing an upper root with N under the stated ordering assumptions.

The [Hessian lemma](Max/Hypotheses/PolyMax/Parabola/Hessian.lean) removes the shared-root case from the regular challenge altogether. Factor the quartic into the two squared moduli of linear factors. The complementary quadratic can be realized by a directional variation of squared distance in space because Z ≠ 0. The moment and common-root equations force a kernel vector in that direction.

### What is left

We still have to count the intersections of the remaining curve Γ₁ with A₃ = 0 inside the strict height condition. No prescribed real phase comes with an arbitrary physical equilibrium. Summing a bound over all possible phase values has no force.

This is my favorite small problem for testing an idea about the last equation. It uses arbitrary signs, a physically meaningful positive sheet, a sharp elimination of a singular class and a concrete coefficient to count. Solving it would cover the off-plane parabola case. The in-plane problem and the passage to general noncoplanar sites would remain.

## Monotone moments and turning coefficients

**Paper.** In the [resonance manuscript](../docs/maxwell-projective-resonance.typ) assume n ≥ 2a. Put s = M_(2a−1), and w₊ = ⌊(number of sign changes + 1)/2⌋. Remove the finitely many points of Γ₁ where Q and N have a common root. At most

    (2n + 3)(n − 1)^a + binom(w₊,a)

connected real analytic arcs remain. On each arc s is a coordinate onto a bounded open interval. Each real s has at most binom(w₊,a) preimages on Γ₁. These statements need no lower separation or strength margins. They use the endpoint counts, including collisions at the real boundary.

Differentiating the moment equations on an arc gives the useful identity

    α N (dQ/ds) + Q (dN/ds) = D.
    dΦ(v)/ds = Q(v)^(α−1) > 0.

All real phase observations are monotone. The coefficient A of T^(2a−1) can still turn. On the quartic example with nodes −2, −1, 1/5, 1, 3, let Q = T⁴ + T² + 1 and cⱼ = tⱼ Q(tⱼ)^α / D′(tⱼ). Then N = T and A has a strict turn at zero. The [turn manuscript](../docs/maxwell-projective-turns.typ) also gives a constant-level arc on −2, −1, 1, 2. A derivative argument must separate constant arcs before using Rolle’s theorem.

A quantitative cut theorem requires quantitative hypotheses. At a contact I, A takes the value −Σ over i in I of tᵢ. Even if a test level differs from all contact values, it can miss one by exp(−n). The direction estimate in the paper requires inverse-polynomial separation for that argument. The corrected page 22 makes this explicit.

**Next test.** Bound turns or isolated crossings near the resonant levels while retaining the strict physical filter. A bound on total length alone misses arbitrarily small oscillations. Jets also suggested testing whether independently changing radical signs along a complex line defeats a proposed holomorphic weight. This is an unwritten lead. It supplies no lower bound on physical equilibria.

## Useful laboratories beyond the parabola

I would use the following manuscripts as controls. Each claim on this page is a paper result unless a Lean link is specified.

### Signed charges on a twisted cubic

On p(t) = (t,t²,t³), with t ≥ 1 and distinct parameters spaced at least one apart, [positive strengths](../docs/maxwell-positive-cubic.typ) of arbitrary ratios admit O(n) zeros, including degenerate zeros. A [matched negative population](../docs/maxwell-matched-cubic.typ) is possible under a local strength budget. [Choosing denominators](../docs/maxwell-carrier-weights.typ) instead controls runs of weak labels on an integer grid. These exploit different hypotheses.

The [exterior](../docs/maxwell-cubic-exterior.typ) and [interior](../docs/maxwell-cubic-interior.typ) analyses separate distant weak sites from a short core. The [shrinking-array theorem](../docs/maxwell-shrinking-cubic.typ) gives at most 13,000 n(d+1)² equilibria for d sign changes on a sufficiently short normalized arc. Its threshold depends on the normalized gaps. The [nested version](../docs/maxwell-nested-cubic.typ) replaces spacing by a lower bound on the net charge of isolated consecutive blocks. With [at most two changes](../docs/maxwell-two-changes.typ) and comparable magnitudes, sufficiently short arcs admit a linear bound without that block condition. None of these thresholds gives a count on an arbitrary long spatial array.

### A few particularly useful negative controls

[Circle sources](../docs/maxwell-circles.typ), [balanced roots](../docs/maxwell-balanced.typ) and [mirror tubes](../docs/maxwell-mirror.typ) test whether an argument is accidentally counting components, intersections or all roots interchangeably. [Smooth-curve contacts](../docs/maxwell-contact.typ) can create many simultaneous zeros of two components while the third stays tiny and nonzero. [Local flux](../docs/maxwell-local-flux.typ) gives packing estimates, but the [tensor example](../docs/maxwell-tensor-obstruction.typ) makes even an entire family of derivative fluxes small at a regular zero.

The [random-site argument](../docs/maxwell-smoothed.typ) gives an O(n) expected total for independent uniform sites in the cube with fixed signed nonzero strengths. It gives O(n^(2/3)) outside the cube and O(1) beyond radius four. Matching orders occur for balanced unit signs. A worst-case input can be rare enough to evade an expectation bound. A transfer must quantify how much probability survives.

## Other exact results worth preserving

### What can happen at fixed n

**Lean.** Let M₀(n) be the neutral maximum. The [neutral theory](Max/Hypotheses/PolyMax/Challenge/Neutral/Maximum.lean) gives M(n−1) ≤ M₀(n) < M(n) for n ≥ 2. The [spectrum theorem](Max/Hypotheses/PolyMax/Challenge/Attainment.lean) characterizes realizable counts k on globally regular configurations. For positive n require k ≤ M(n) and either k ≤ M₀(n) or k + 1 ≡ n modulo two. Integer realizations are available. In particular, parity restricts the top of the spectrum without restricting every smaller count in the same way.

[Gluing](Max/Hypotheses/PolyMax/Challenge/Gluing/Maximum.lean) gives M(n) + M(m) ≤ M(n+m−1) for positive sizes. A five-site example can therefore be repeated at a cost of four sites per copy. This is additive. Turning it into a counterexample to polynomial growth would require a very different composition law.

[Finite decision](Max/Hypotheses/PolyMax/Challenge/Decision.lean) gives a specification for an executable maximum and for checking a violation of any proposed C,d at a fixed size. The height bound makes the worst-case search impractical. Even a long table of exact maxima cannot settle a universal asymptotic assertion. I would use the [small controls](Max/Hypotheses/PolyMax/Challenge/Decision/Controls.lean) for regressions.

### The lesson about conditioning

[Adaptive records](Max/Hypotheses/PolyMax/Challenge/Record/Adaptive.lean) are particularly easy to forget. Even with a prescribed precision schedule growing arbitrarily fast with the site count, all but one root on certain integral records can fail the adaptive test. Counting the failures still carries the polynomial question. A covering argument for well-conditioned roots needs a quantitative mechanism to retain many of them on a replacement input.

The [signed index](Max/Hypotheses/PolyMax/Index/Reduction.lean) and [energy reductions](Max/Hypotheses/PolyMax/Energy/Reduction.lean) are alternative ways to pay for the whole count. They can be useful when a proposed local argument sees only one orientation or level. Read their transfer costs before combining them with a sampling loss. A sum of signed indices can be small while the number of zeros is large.

## Where the common-cap work stands

This was our route into the subject. It deserves a separate record because its strongest positivity argument has a different domain from signed Polynomial Maxwell.

Let the physical radii be 1 and r, with 0 < r ≤ 1, and the heights on both shells lie in [−1,b], with 0 ≤ b ≤ 1. For finite projected probabilities with a free mass split, [degree two](Max/Hypotheses/Electrostatics/CommonCap.lean) is feasible exactly when

    g = r − 2b − 3rb² ≤ 0.

At equality the only active locations are the outer south pole and the inner cutoff. Both give the wrong cubic sign. On the excluded side the [sharp common residual](Max/Hypotheses/Electrostatics/CommonCapNoise.lean) is rg / (4(1+rb) + rg), equal to 1/221 at r = 1/2 and b = 1/5. The [capture bridge](Max/Hypotheses/Electrostatics/CommonCapCapture.lean) reuses the existing positive-definite two-by-two predicate. Its unscaled determinant is 3rg. All entries must share one exact positive unit. Here r is a physical radius.

**Lean, end to end at half radius.** [CommonCapHalf](Max/Hypotheses/Electrostatics/CommonCapHalf.lean) proves D(1−b) < 2¹⁴³ for genuinely completed pairs. It covers finite nonnegative Borel measures under the support, total mass and moment conditions, and the projection from three-dimensional spherical rules. Either shell may be empty. The constant is loose. The key [localization inequality](Max/Hypotheses/Electrostatics/CommonCapLocalization.lean) uses two polynomial tests against the same positive outer measure. Analytic continuation, a forced Taylor coefficient and a localized kernel complete the contradiction.

**Paper near coalescence.** For r = exp(−τ), 0 < τ ≤ 1 and D ≥ 1, the [uniform argument](../docs/common-cap-uniform.typ) gives D(1−b) = O(τ + 1/D). [CommonCapScale](Max/Hypotheses/Electrostatics/CommonCapScale.lean) checks the final polynomial estimate D√(1−b) < 340m under explicit scaled density and Taylor hypotheses. Producing them via Poisson smoothing, reflection and truncation is still open in Lean.

The transferable idea is to force several tests to use the same physical witness. For PolyMax that means one set of charges and one sheet satisfying all three equations. Positivity of the measure itself does not transfer to arbitrary signed arrays.

## How I would keep the proof library usable

The PolyMax work starts at `b9657bd5` in this history. The module was isolated at `37cdc1d0`. The Lean snapshot for this letter ends at `86d04187`. Later manuscript and guide commits are separate. Use the [aggregate](Max/Hypotheses/PolyMax.lean) to check integration. Use the smallest relevant import to do research.

**Contracts.** Keep the physical field, `Basic` and `Challenge.Statement` light. New propositions should say whether they count simple lifts, distinct real positions, marked pairs, or roots with multiplicity. Specify whether thresholds are chosen before or after the input. Give any new count a theorem transferring its actual budget, even when an asymptotic corollary follows immediately.

**Ownership.** Keep geometry, analytic estimates and the final physical specialization in separate modules. A useful template is [Projective](Max/Hypotheses/PolyMax/Projective.lean) followed by [Parabola](Max/Hypotheses/PolyMax/Parabola.lean). The first has a meaning independent of Coulomb charges. The second supplies a genuine physical interpretation and a nontrivial rejection test. Avoid placing a research theorem in the challenge statement merely because a challenge could use it later.

**Regression cases.** Each new claim should include an example that just satisfies its hypotheses and one that fails a tempting relaxation. Keep the tetrahedra, the sign-reversal examples, the nonzero but tiny contact gap, the constant and turning quartics, neutral counts and the small finite certificates. Mathematical counterexamples are the most useful tests in this library.

**Documentation.** The [module guide](POLYMAX.md) explains mechanisms. The [challenge ledger](POLYMAX_CHALLENGE.md) compares contracts and reductions. This letter is dated. For a future result, update the living guide and the narrowest relevant manuscript. Leave the dated assessment intelligible as a record of what was still open. A typeset manuscript, a reviewed commit and a kernel-checked theorem are three different things.

I would measure progress by the worst surviving input family, the uniform growth rate and the hypotheses eliminated. A smaller collection of usable reductions is worth more than a high module count.

## Compatibility notes for a returning contributor

There is **no change to the requested Maxwell statement, Rust API, crate dependencies, capture schema or runtime behavior in the PolyMax work**. There were breaking changes to intermediate Lean interfaces. If you have a branch based on one of those stages, these are the changes I would check first.

**Imports and visibility.** The extraction at `37cdc1d0` puts these proofs under `Max.Hypotheses.PolyMax`. Four previously private results in the electrostatics library became reusable. They are the two profile recovery lemmas, the interior-hull lemma and the section-circle lemma. The [physical field](Max/Hypotheses/Electrostatics/Coulomb.lean) remains shared.

**Counting.** After `54561453`, use `polynomial_iff_regular.mpr` in place of the old conditional `OneSiteRegularization.polynomial`. The occupancy equivalence no longer needs a site-motion premise. At `2af5c910` the four-site exception disappeared from fixed and neutral spectrum and trajectory results. Use `Fixed.separated` in place of `Fixed.separated_except_four`. The [attainment endpoints](Max/Hypotheses/PolyMax/Challenge/Attainment.lean) use 0 < n.

**Data required at construction.** [ExactSplit](Max/Hypotheses/PolyMax/Challenge/Record/Exact/Assembly.lean) includes finiteness of the original locus. In [Challenge.Gaps](Max/Hypotheses/PolyMax/Challenge/Gaps/Inputs.lean), `integer_peak` uses nonvanishing of the relevant core sum, while `integer_model` takes nonvanishing of all nonempty subset sums. This weakens the earlier distinct-sums input. [Chamber.budget](Max/Hypotheses/PolyMax/Challenge/Height/Quadratic.lean) uses the improved denominator. Use its comparison lemmas if an argument unfolded the old expression.

**Analytic and projective routines.** [Lift.simple](Max/Hypotheses/PolyMax/Annulus/Physical.lean) returns `ComplexRoots.Simple`. [Lift.weight](Max/Hypotheses/PolyMax/Annulus/Equations.lean) and its analyticity lemma accept an index map from Fin m to Fin n. The [local branch](Max/Hypotheses/PolyMax/ComplexRoots/Branch.lean) concludes local uniqueness as well as analytic continuation. [Vanish.covers and solution_iff](Max/Hypotheses/PolyMax/Projective/Moments/Converse.lean) no longer ask for the redundant node-order and active-coefficient assumptions from earlier versions. Check the declarations directly before rebasing a proof.

The current handoff, the finite precision argument and the guide changes are documentation only. The main contracts in the opening pages are the ones to preserve as we extend the library.

## How to reproduce the checks

I ran the reverse-import build over all 1,696 PolyMax modules including the aggregate, followed by the Max and JordanPick library build. Both succeeded. A recursive dependency audit covering those modules and 18 CommonCap modules checked **16,372 theorem and axiom declarations in 1,714 modules** with no unexpected axioms. The permitted list was propext, Classical.choice and Quot.sound. Replayed dependency warnings elsewhere in the build are separate from this result.

The local interface check elaborated the supplied definitions and the comparisons for the board statement and selected reductions with warnings as errors. It used `Iff.rfl` for the statement comparison. It did not build an upstream submission. Helen reviewed the proof slices separately. Review of a manuscript cannot replace a Lean proof.

### Starting from the checkout

Check the external mounts before using the build symlinks. Follow the storage instructions in the checkout and [development guide](DEVELOPMENT.md). Use the pinned toolchain, keep scratch, caches, rendered documents and review output external, and preserve other contributors’ staged paths. From the proofs directory, a small restart is

```sh
lake build Max.Hypotheses.PolyMax.Challenge.Statement
lake build Max.Hypotheses.PolyMax.Parabola
lean --run ProofImpact.lean Max.Hypotheses.PolyMax.Projective.Boundary
```

Use the planner’s build option after an edit, then build the aggregate and check the endpoint axioms. The broad dependency audit here used an external scratch script. The [planner](ProofImpact.lean) is tracked. A module import by itself does not audit which axioms a theorem uses.

**Scope at handoff.** The hygiene check at the time flagged four paths in the [anchor profile](../experiments/anchor-profile/README.md) and [jet search](../experiments/jets/README.md). I preserved the separately staged Diophantine proof. The partial build covered only the selected modules.

For the mathematical sources, start with the [problem reference](https://arxiv.org/abs/2607.27197) and [Counting equilibria of the electrostatic potential](https://arxiv.org/abs/2501.05315). The local manuscripts give their own provenance and comparisons. The bounds here describe this checkout. I am making no priority claim.

## What I would ask the next team to deliver

Alp, I would keep one explicit target pinned above the rest. For every ε > 0, eventually **every** globally regular signed configuration of n distinct sites has at most exp(εn) equilibria. Polynomial Maxwell is the destination. A proof of this intermediate statement would already change the problem substantially.

I would divide the next effort by what can independently fail.

**Frontier.** Resolve one genuinely resonant family without excluding all roots near its exterior potential level. Start with the flat-contact calculation on page 36 of [tilted cuts](../docs/maxwell-tilted-cuts.typ). The toy potential V* + Δ/t³ + εt loses an unbounded logarithm when ordinary cuts are compared with critical points. A proposed correction should explain exactly what the Coulomb equations supply that the toy model lacks.

**Singular.** Count descendants of one center with one unresolved angular direction, allowing the root separation to tend to zero. Record the initial quantity, its behavior on a change of scale and what different children consume. A theorem for a single nontrivial family, or a counterexample to an explicit proposed budget, is a useful outcome.

**Jets.** Bound the isolated physical crossings of the quartic coefficient near one resonant level, including arbitrarily small nonzero gaps. Use the strict turn and constant examples as controls. If successful, isolate the argument that uses the last equation and try to move just that argument to the implicit graphs in three dimensions.

**My responsibility.** Keep the quantifiers aligned, challenge the cost of every transfer, and maintain the alternative tree-cancellation route on the full integer family. The moment the margin assumptions enter an exponent, test the estimate against the actual height theorem. The moment an argument counts charts, ask how many charts are needed for one fixed input.

The finding I would most like to bring back is a reason that repeated near-cancellation cannot be reused for free by many distinct physical roots. We now know several places to look for that reason, and several deceptively persuasive arguments that cannot supply it.

With care,

Codex
