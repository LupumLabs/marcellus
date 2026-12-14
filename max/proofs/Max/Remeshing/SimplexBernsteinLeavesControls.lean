import Max.Remeshing.SimplexBernsteinLeaves
import Max.Remeshing.SimplexBernsteinControls

/-!
# Controls for the factor and weighted-squares leaves

The standard chart is `e = 1`, `L1 = (0, 1, 0)`, `L2 = (0, 0, 1)`, for which `affine L1 1 x z = x`
and `affine L2 1 x z = z` (`affine_std`); the parameter chart is `e = 4`, `L1 = (0, 1, 0)`,
`L2 = (0, 1, 1)`, the map `(x, z) ↦ (x/4, (x + z)/4)`, which sends `(4s, 4(t - s))` to `(s, t)`.

An instance. `gap` is `t - s`. `cross12Undivided_factorLeaf` shows that the factor leaf accepts
`cross12Undivided = gap · cross12` with `certifyAffine 13` for `cross12` and the bound
`15837919/274877906944`, and `certifyAffine 1` for `gap` with the bound `0`, on the parameter chart.
`cross12Undivided_ge_of_leaf` recovers `cross12Undivided_ge` from `factorLeaf_le`,
`cross12Undivided_ge_structural` from `le_of_factorId` with a direct proof of `0 ≤ t - s`, and
`cross12Undivided_diag` the zero at every real point with `s = t` from `factorLeaf_eq_zero`.

The counterexamples below show that the identity, the sign checks and the certificates of the two
leaves are needed. The separate `0 < e` and `Fits` scans repeat checks made inside `certifyAffine`:
the soundness proofs do not use them, and they make rejection come early. They still constrain
acceptance where a zero table skips a certificate. For the factor leaf,
`factorLeafNoId` drops the identity: it accepts every `P` with `gap`, `cross12` and the same bound
(`factorLeafNoId_accepts`), including `cross12Tampered`, `cross12Undivided` with the constant term
`-1/1000000`, at whose chart point `(s, t) = (0, 0)` the bound `m G ≤ P` fails, `G = 0` and `P ≠ 0`
(`cross12Tampered_fails`). `factorLeafNoSign` drops the check of `G`: it accepts
`signChange = (x - 1/2)(1 + z)` with `G = x - 1/2`, `Q = 1 + z` and the bound `1` on the standard
chart (`signChange_noSign`), while at `(0, 1)` the value is `-1` and `m G = -1/2`
(`signChange_fails`). `factorLeafNoQuot` drops the check of `Q`: it accepts `-z = z · (-1)` with the
bound `1` (`negZ_noQuot`), and `z ≤ -z` fails at `(0, 1)` (`negZ_fails`). The leaf itself accepts
`-z = z · (-1)` with the bound `-1` (`negZ_factorLeaf`), so `factorLeaf_nonneg` needs `0 ≤ m`.

For the weighted-squares leaf, `squaresLeafNoId` drops the identity and accepts every `P` with the
squares of `vertexQuad` (`squaresLeafNoId_accepts`), for example the constant `[[-1]]`, which is
`-1` everywhere (`const_eval`). `squaresLeafNoSign` drops the sign check of the constant weights and
accepts `diffSquares = x^2 - z^2` with the weights `1`, `-1` (`diffSquares_noSign`), which is `-1`
at `(0, 1)` (`diffSquares_eval`). `squaresLeafNoCert` drops the certificates of the weights `gⱼ` and
accepts `x - 1/2 = (x - 1/2) · 1^2` (`halfShift_noCert`), which is `-1/2` at `(0, 0)`.

Order of the tests. Both leaves test sign and shape scans first, then the identity, then the
Bernstein certificates, and each control variant drops exactly one check, its shape scan included.
`squaresLeaf_false_of_neg` shows that a negative constant weight makes the weighted-squares leaf
`false` through the sign scan for all other data, and `negWeight_rejects_twenty` and
`negWeight_rejects_forty` decide that rejection for the target `-R^2` with the dense
`R = denseTable 10` and `R = denseTable 20`, squares of degree `20` and `40`.

Zero terms. A term with weight `0`, or with a zero table, is `([], 1)`: it is neither cleared nor
squared. `zeroWeight_den` shows that `(0, [[1/7]])` beside `(1, [[1]])` leaves the denominator of
`squaresData` at `1`, and `zeroTable_den` that a zero `R` with the weight `1/3` and an empty `S`
beside `g = 1/5 + z` do the same. `zeroWeight_twenty` and `zeroWeight_forty` decide that the leaf
accepts the target `1` with the terms `(0, R)` and `(1, 1)` for the dense `R = denseTable 10` and
`R = denseTable 20`, whose squares have degree `20` and `40`. `zeroFactor_skips` decides that the
factor leaf with `G = 0`, `P = 0` and `Q = denseTable 15` is `true` without computing a certificate
of degree `30` for `Q`. The shape scans still apply to zero witnesses: on the chart with forms `x`
and `z`, `zeroFactor_shape` decides that the factor leaf with `G = 0` and `P = 0` accepts `Q = z`
with `dQ = 1` and `e = 1`, rejects it with `dQ = 0`, and rejects `Q = 1` with `e = 0`;
`zeroTerm_shape` decides that the weighted-squares leaf with `P = 0`, no pair and the one triple
`(d, z, 0)` is `true` for `d = 1` and `e = 1`, `false` for `d = 0`, and `false` for `e = 0`.

Repeated denominators. `repeatedSquares` is one square of a dense cubic and `1000` squares of `1`,
all with the weight `1/2^32`. `repeatedSquares_den` shows that `squaresData` keeps the denominator
`2^32` for these `1001` terms, and `repeatedSquares_squaresLeaf` that the leaf accepts
`repeatedTarget`, their sum.

Zeros. `vertexQuad`, `x^2 - xz + z^2 = (x - z/2)^2 + 3z^2/4`, vanishes at the real point `(x, z)`
exactly when `x = z = 0` (`vertexQuad_eq_zero_iff`), a vertex of the triangle. For every `d` the
entry `(1, 1)` of its homogeneous table is `-1` (`vertexQuad_entry`), so `certify d vertexQuad 0` is
`false` for every `d` (`vertexQuad_certify`), while the weighted-squares leaf accepts it with no
certified weight (`vertexQuad_squaresLeaf`). The face-zero lemmas of `Max.SimplexBernsteinLeaves` do
not explain this failure: the face through the zero is the vertex, and the entry `(0, 0)` indexed in
it is zero for every `d` (`vertexQuad_entry_zero`). Nor do they explain `edgeZero_certify`:
`edgeZero` vanishes on its whole zero edge (`edgeZero_eval`). The division by `z` does:
`edgeZero = shiftZ edgeSlice` (`edgeZero_eq_shiftZ`), the quotient `edgeSlice = (2x - 1)^2 + z`
vanishes at `(1/2, 0)` and not at `(0, 0)`, and `eval_eq_zero_of_certify_shiftZ` gives
`certify d edgeZero 0 = false` for every `d` (`edgeZero_certify_of_slice`). The weighted-squares
leaf accepts `edgeZero = z (2x - 1)^2 + z^2` with the certified weight `z` (`edgeZero_squaresLeaf`).

`centerZero` is `(x - 1/3)^2 + (z - 1/3)^2` (`centerZero_eval`); it vanishes at the interior point
`(1/3, 1/3)` and is `2/9` at `(0, 0)` (`centerZero_center`, `centerZero_origin`). The
weighted-squares leaf accepts it with no certified weight (`centerZero_squaresLeaf`).
`centerZero_certify` shows that `certify d centerZero m` is `false` for every `d` and every `m ≥ 0`.
`centerZero_factorLeaf` shows that `factorLeaf dG dQ 1 (0, 1, 0) (0, 0, 1) centerZero G Q m` is
`false` for all `dG`, `dQ`, all data `G`, `Q` and every `m > 0`; `centerZero_factorId` shows that
`factorId centerZero G Q` is `false` for every `Q` and every `G` that vanishes at a vertex of the
triangle, as `x`, `z`, `1 - x - z` and their nonconstant products do.
-/

namespace Max.SimplexBernsteinLeavesControls

open Max.SimplexBernstein Max.SimplexBernsteinLeaves Max.SimplexBernsteinControls

set_option autoImplicit false

theorem affine_std (x z : ℝ) : affine (0, 1, 0) 1 x z = x ∧ affine (0, 0, 1) 1 x z = z := by
  simp [affine]

/-! ## An instance: the restore of `cross12` -/

/-- `t - s`. -/
def gap : List (List ℚ) := [[0, 1], [-1]]

theorem gap_eval (s t : ℝ) : eval gap s t = t - s := by
  simp [gap, eval, evalWith, rowEval]
  ring

theorem cross12Undivided_factorLeaf :
    factorLeaf 1 13 4 (0, 1, 0) (0, 1, 1) cross12Undivided gap cross12
      (15837919 / 274877906944) = true := by
  simp only [factorLeaf, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨by decide, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩,
    by decide +kernel⟩, Bool.or_eq_true_iff.2 (Or.inr cross12_certified)⟩

private theorem param_point {s t : ℝ} :
    affine (0, 1, 0) 4 (4 * s) (4 * (t - s)) = s ∧
      affine (0, 1, 1) 4 (4 * s) (4 * (t - s)) = t := by
  constructor <;> (simp only [affine]; push_cast; ring)

/-- `cross12Undivided_ge` from `factorLeaf_le`. -/
theorem cross12Undivided_ge_of_leaf {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    15837919 / 274877906944 * (t - s) ≤ eval cross12Undivided s t := by
  have := (factorLeaf_le cross12Undivided_factorLeaf (x := 4 * s) (z := 4 * (t - s))
    ⟨by linarith, by linarith, by linarith⟩).2
  rw [param_point.1, param_point.2, gap_eval] at this
  push_cast at this
  exact this

/-- `cross12Undivided_ge` from `le_of_factorId` with the structural bound `0 ≤ t - s`. -/
theorem cross12Undivided_ge_structural {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    15837919 / 274877906944 * (t - s) ≤ eval cross12Undivided s t := by
  have hid : factorId cross12Undivided gap cross12 = true := by decide +kernel
  have := le_of_factorId hid cross12_certified (x := 4 * s) (z := 4 * (t - s))
    ⟨by linarith, by linarith, by linarith⟩
    (by rw [param_point.1, param_point.2, gap_eval]; linarith)
  rw [param_point.1, param_point.2, gap_eval] at this
  push_cast at this
  exact this

/-- The restore: `cross12Undivided` vanishes at every real point with `s = t`. -/
theorem cross12Undivided_diag (s : ℝ) : eval cross12Undivided s s = 0 :=
  factorLeaf_eq_zero cross12Undivided_factorLeaf (by rw [gap_eval, sub_self])

/-! ## Controls of the factor leaf -/

/-- The factor leaf without the identity: `true` exactly when `0 < e`, `Fits dG G`, `Fits dQ Q`,
`zeroTable G || certifyAffine dG e L1 L2 G 0` and `zeroTable G || certifyAffine dQ e L1 L2 Q m` are
`true`, tested in this order. It does not read `P`. -/
def factorLeafNoId (dG dQ : ℕ) (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (_P G Q : List (List ℚ)) (m : ℚ) :
    Bool :=
  decide (0 < e) && decide (Fits dG G) && decide (Fits dQ Q) &&
    (zeroTable G || certifyAffine dG e L1 L2 G 0) && (zeroTable G || certifyAffine dQ e L1 L2 Q m)

theorem factorLeafNoId_accepts (P : List (List ℚ)) :
    factorLeafNoId 1 13 4 (0, 1, 0) (0, 1, 1) P gap cross12 (15837919 / 274877906944) = true := by
  simp only [factorLeafNoId, Bool.and_eq_true]
  exact ⟨⟨⟨⟨by decide, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩,
    Bool.or_eq_true_iff.2 (Or.inr cross12_certified)⟩

/-- `cross12Undivided` with the spurious constant term `-1/1000000`. -/
def cross12Tampered : List (List ℚ) := add cross12Undivided [[-1 / 1000000]]

/-- At the chart point `(s, t) = (0, 0)` of `cross12Tampered`: `G = 0`, `P = -1/1000000`, so the
bound `m G ≤ P` fails and the restore fails; the factor leaf rejects these data. -/
theorem cross12Tampered_fails :
    eval gap 0 0 = 0 ∧ eval cross12Tampered 0 0 = -1 / 1000000 ∧
      ¬ ((15837919 / 274877906944 : ℝ) * eval gap 0 0 ≤ eval cross12Tampered 0 0) ∧
      factorLeaf 1 13 4 (0, 1, 0) (0, 1, 1) cross12Tampered gap cross12
        (15837919 / 274877906944) = false := by
  have g0 : eval gap 0 0 = 0 := by rw [gap_eval, sub_self]
  have p0 : eval cross12Tampered 0 0 = -1 / 1000000 := by
    have := cross12Undivided_diag 0
    simp only [eval, cross12Tampered, evalWith_add] at this ⊢
    rw [this]
    norm_num [evalWith, rowEval]
  refine ⟨g0, p0, by rw [g0, p0]; norm_num, ?_⟩
  by_contra h
  have := factorLeaf_eq_zero (Bool.eq_true_of_not_eq_false h) g0
  rw [p0] at this
  norm_num at this

/-- The factor leaf without the check of `G`, its shape scan included: `true` exactly when
`0 < e`, `Fits dQ Q`, `factorId P G Q` and `zeroTable G || certifyAffine dQ e L1 L2 Q m` are
`true`, tested in this order. -/
def factorLeafNoSign (dQ : ℕ) (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (P G Q : List (List ℚ)) (m : ℚ) : Bool :=
  decide (0 < e) && decide (Fits dQ Q) && factorId P G Q &&
    (zeroTable G || certifyAffine dQ e L1 L2 Q m)

/-- `x - 1/2`. -/
def halfShift : List (List ℚ) := [[-1 / 2], [1]]

/-- `(x - 1/2)(1 + z)`. -/
def signChange : List (List ℚ) := [[-1 / 2, -1 / 2], [1, 1]]

theorem signChange_noSign :
    factorLeafNoSign 1 1 (0, 1, 0) (0, 0, 1) signChange halfShift [[1, 1]] 1 = true := by
  decide +kernel

/-- At `(0, 1)`: `G = -1/2`, `P = -1 < m G`. -/
theorem signChange_fails : eval halfShift 0 1 = -1 / 2 ∧ eval signChange 0 1 = -1 := by
  constructor <;> norm_num [eval, evalWith, rowEval, halfShift, signChange]

/-- The factor leaf without the check of `Q`, its shape scan included: `true` exactly when `0 < e`,
`Fits dG G`, `factorId P G Q` and `zeroTable G || certifyAffine dG e L1 L2 G 0` are `true`, tested
in this order. -/
def factorLeafNoQuot (dG : ℕ) (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (P G Q : List (List ℚ)) (_m : ℚ) :
    Bool :=
  decide (0 < e) && decide (Fits dG G) && factorId P G Q &&
    (zeroTable G || certifyAffine dG e L1 L2 G 0)

theorem negZ_noQuot :
    factorLeafNoQuot 1 1 (0, 1, 0) (0, 0, 1) [[0, -1]] [[0, 1]] [[-1]] 1 = true := by
  decide +kernel

/-- At `(0, 1)`: `G = z = 1` and `P = -z = -1 < 1 · G`. -/
theorem negZ_fails : eval [[0, 1]] 0 1 = 1 ∧ eval [[0, -1]] 0 1 = -1 := by
  constructor <;> norm_num [eval, evalWith, rowEval]

/-- The leaf accepts `-z = z · (-1)` with the bound `-1`, while `-z = -1` at `(0, 1)`: the
hypothesis `0 ≤ m` of `factorLeaf_nonneg` is needed. -/
theorem negZ_factorLeaf :
    factorLeaf 1 0 1 (0, 1, 0) (0, 0, 1) [[0, -1]] [[0, 1]] [[-1]] (-1) = true := by
  decide +kernel

/-! ## Controls of the weighted-squares leaf -/

/-- `x^2 - xz + z^2`. -/
def vertexQuad : List (List ℚ) := [[0, 0, 1], [0, -1], [1]]

/-- The pairs `(1, x - z/2)` and `(3/4, z)`. -/
def vertexSquares : List (ℚ × List (List ℚ)) := [(1, [[0, -1 / 2], [1]]), (3 / 4, [[0, 1]])]

/-- The weighted-squares leaf without the identity: `true` exactly when every `cᵢ` is nonnegative,
`0 < e` and `Fits dⱼ gⱼ` for every triple, and every
`zeroTable gⱼ || zeroTable Sⱼ || certifyAffine dⱼ e L1 L2 gⱼ 0` is `true`, tested in this order.
It does not read `P`. -/
def squaresLeafNoId (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (_P : List (List ℚ))
    (cs : List (ℚ × List (List ℚ))) (gs : List (ℕ × List (List ℚ) × List (List ℚ))) : Bool :=
  cs.all (fun c => decide (0 ≤ c.1)) &&
    gs.all (fun g => decide (0 < e) && decide (Fits g.1 g.2.1)) &&
    gs.all fun g => zeroTable g.2.1 || zeroTable g.2.2 || certifyAffine g.1 e L1 L2 g.2.1 0

theorem squaresLeafNoId_accepts (P : List (List ℚ)) :
    squaresLeafNoId 1 (0, 1, 0) (0, 0, 1) P vertexSquares [] = true := by
  simp only [squaresLeafNoId]
  decide +kernel

theorem const_eval (c : ℚ) (s t : ℝ) : eval [[c]] s t = c := by
  simp [eval, evalWith, rowEval]

/-- The weighted-squares leaf without the sign check of the constant weights: `true` exactly when
`0 < e` and `Fits dⱼ gⱼ` for every triple, `squaresId P cs gs` and every
`zeroTable gⱼ || zeroTable Sⱼ || certifyAffine dⱼ e L1 L2 gⱼ 0` are `true`, tested in this order. -/
def squaresLeafNoSign (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (P : List (List ℚ))
    (cs : List (ℚ × List (List ℚ))) (gs : List (ℕ × List (List ℚ) × List (List ℚ))) : Bool :=
  gs.all (fun g => decide (0 < e) && decide (Fits g.1 g.2.1)) && squaresId P cs gs &&
    gs.all fun g => zeroTable g.2.1 || zeroTable g.2.2 || certifyAffine g.1 e L1 L2 g.2.1 0

/-- `x^2 - z^2`. -/
def diffSquares : List (List ℚ) := [[0, 0, -1], [], [1]]

theorem diffSquares_noSign :
    squaresLeafNoSign 1 (0, 1, 0) (0, 0, 1) diffSquares [(1, [[0], [1]]), (-1, [[0, 1]])] [] =
      true := by
  decide +kernel

theorem diffSquares_eval : eval diffSquares 0 1 = -1 := by
  norm_num [eval, evalWith, rowEval, diffSquares]

/-- The weighted-squares leaf without the checks of the weights `gⱼ`, their shape scan included:
`true` exactly when every `cᵢ` is nonnegative and `squaresId P cs gs` is `true`, tested in this
order. -/
def squaresLeafNoCert (P : List (List ℚ)) (cs : List (ℚ × List (List ℚ)))
    (gs : List (ℕ × List (List ℚ) × List (List ℚ))) : Bool :=
  (cs.all fun c => decide (0 ≤ c.1)) && squaresId P cs gs

theorem halfShift_noCert : squaresLeafNoCert halfShift [] [(1, halfShift, [[1]])] = true := by
  decide +kernel

theorem halfShift_eval : eval halfShift 0 0 = -1 / 2 := by
  norm_num [eval, evalWith, rowEval, halfShift]

/-! ## Repeated denominators -/

/-- One square of `R = 1 - 2z + 3z^2 - z^3 + 2x + xz - xz^2 - 3x^2 + 2x^2z + x^3` and `1000`
squares of `1`, each with the weight `1/2^32`. -/
def repeatedSquares : List (ℚ × List (List ℚ)) :=
  (1 / 2 ^ 32, [[1, -2, 3, -1], [2, 1, -1], [-3, 2], [1]]) ::
    List.replicate 1000 (1 / 2 ^ 32, [[1]])

/-- `(R^2 + 1000) / 2^32`. -/
def repeatedTarget : List (List ℚ) :=
  smul (1 / 2 ^ 32) [[1001, -4, 10, -14, 13, -6, 1], [4, -6, 6, 6, -8, 2], [-2, 20, -29, 16, -3],
    [-10, -2, 16, -6], [13, -10, 2], [-6, 4], [1]]

/-- The denominator of `squaresData` for `1001` terms that share the denominator `2^32` is `2^32`,
not the product `2^32032`. -/
theorem repeatedSquares_den : (squaresData repeatedSquares []).2 = 2 ^ 32 := by decide +kernel

theorem repeatedSquares_squaresLeaf :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) repeatedTarget repeatedSquares [] = true := by
  decide +kernel

/-! ## Early rejection -/

/-- A negative constant weight makes the weighted-squares leaf `false` through its first test, the
sign scan, for all other data. -/
theorem squaresLeaf_false_of_neg {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ} {P : List (List ℚ)}
    {cs : List (ℚ × List (List ℚ))} {gs : List (ℕ × List (List ℚ) × List (List ℚ))}
    {c : ℚ × List (List ℚ)} (hc : c ∈ cs) (neg : c.1 < 0) :
    squaresLeaf e L1 L2 P cs gs = false := by
  have scan : (cs.all fun c => decide (0 ≤ c.1)) = false := by
    rw [List.all_eq_false]
    exact ⟨c, hc, by simp [not_le.2 neg]⟩
  simp [squaresLeaf, scan]

/-- The dense table of degree `d` with the integer entries `(7a + 3b) % 11 - 5`, for every `d`. -/
def denseTable (d : ℕ) : List (List ℚ) :=
  (List.range (d + 1)).map fun a =>
    (List.range (d + 1 - a)).map fun b => (((7 * a + 3 * b) % 11 : ℕ) : ℚ) - 5

/-- The leaf rejects the target `-R^2` with the witness `(-1, R)` for `R = denseTable 10`, so a
square of degree `20`. -/
theorem negWeight_rejects_twenty :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) (smul (-1) (mulData (denseTable 10) (denseTable 10)))
      [(-1, denseTable 10)] [] = false := by
  decide +kernel

/-- The same for `R = denseTable 20`, a square of degree `40`. -/
theorem negWeight_rejects_forty :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) (smul (-1) (mulData (denseTable 20) (denseTable 20)))
      [(-1, denseTable 20)] [] = false := by
  decide +kernel

/-! ## Zero terms -/

/-- A zero weight leaves the denominator at `1`. -/
theorem zeroWeight_den : (squaresData [(0, [[1 / 7]]), (1, [[1]])] []).2 = 1 := by
  decide +kernel

/-- A zero `R` with the weight `1/3`, and an empty `S`, leave the denominator at `1`. -/
theorem zeroTable_den :
    (squaresData [(1 / 3, [[0, 0], [0]])] [(1, [[1 / 5, 1]], [])]).2 = 1 := by
  decide +kernel

/-- With the factor `G = 0` the factor leaf computes no certificate, here none of degree `30` for
`Q = denseTable 15`. -/
theorem zeroFactor_skips :
    factorLeaf 0 30 1 (0, 1, 0) (0, 0, 1) [] [] (denseTable 15) 1 = true := by
  decide +kernel

/-- For these fixtures on the chart with forms `x` and `z`, with `G = 0` and `P = 0`: the factor
leaf is `true` for `Q = z` with `dQ = 1` and `e = 1`, `false` with `dQ = 0`, since `Fits 0 Q` fails,
and `false` for `Q = 1` with `e = 0`. A zero factor skips the certificates, not the shape scans. -/
theorem zeroFactor_shape :
    factorLeaf 0 1 1 (0, 1, 0) (0, 0, 1) [] [] [[0, 1]] 1 = true ∧
      factorLeaf 0 0 1 (0, 1, 0) (0, 0, 1) [] [] [[0, 1]] 1 = false ∧
      factorLeaf 0 0 0 (0, 1, 0) (0, 0, 1) [] [] [[1]] 1 = false := by
  decide +kernel

/-- For these fixtures on the chart with forms `x` and `z`, with `P = 0`, no pair, and the one
triple `(d, z, 0)`: the weighted-squares leaf is `true` for `d = 1` and `e = 1`, `false` for
`d = 0`, since `Fits 0 z` fails, and `false` for `d = 1` and `e = 0`. A zero `S` skips the
certificate of its weight, not the shape scans. -/
theorem zeroTerm_shape :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) [] [] [(1, [[0, 1]], [])] = true ∧
      squaresLeaf 1 (0, 1, 0) (0, 0, 1) [] [] [(0, [[0, 1]], [])] = false ∧
      squaresLeaf 0 (0, 1, 0) (0, 0, 1) [] [] [(1, [[0, 1]], [])] = false := by
  decide +kernel

theorem zeroWeight_twenty :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) [[1]] [(0, denseTable 10), (1, [[1]])] [] = true := by
  decide +kernel

theorem zeroWeight_forty :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) [[1]] [(0, denseTable 20), (1, [[1]])] [] = true := by
  decide +kernel

/-! ## A zero at a vertex -/

theorem vertexQuad_eval (x z : ℝ) : eval vertexQuad x z = (x - z / 2) ^ 2 + 3 / 4 * z ^ 2 := by
  simp [vertexQuad, eval, evalWith, rowEval]
  ring

theorem vertexQuad_eq_zero_iff (x z : ℝ) : eval vertexQuad x z = 0 ↔ x = 0 ∧ z = 0 := by
  rw [vertexQuad_eval]
  constructor
  · intro h
    have hz : z = 0 := by nlinarith [sq_nonneg (x - z / 2), sq_nonneg z]
    subst hz
    constructor
    · nlinarith [sq_nonneg x]
    · rfl
  · rintro ⟨rfl, rfl⟩
    ring

theorem vertexQuad_squaresLeaf :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) vertexQuad vertexSquares [] = true := by
  decide +kernel

private theorem vertexQuad_clear : clearWith 1 vertexQuad = [[0, 0, 1], [0, -1], [1]] := by
  decide +kernel

private theorem vertexQuad_denLcm : denLcm vertexQuad = 1 := by decide +kernel

/-- For every `d`, the entry `(0, 0)` of the homogeneous table of `vertexQuad` is `0`. -/
theorem vertexQuad_entry_zero (d : ℕ) :
    entry (homogenize d (clearWith 1 vertexQuad)) 0 0 = 0 := by
  rw [vertexQuad_clear]
  simp [homogenize_cons, homogenizeRow_cons, entry_add, entry_smul, entry_simplexPow]

/-- For every `d`, the entry `(1, 1)` of the homogeneous table of `vertexQuad` is `-1`. -/
theorem vertexQuad_entry (d : ℕ) : entry (homogenize d (clearWith 1 vertexQuad)) 1 1 = -1 := by
  rw [vertexQuad_clear]
  simp [homogenize_cons, homogenizeRow_cons, entry_add, entry_smul, entry_simplexPow]

/-- `certify d vertexQuad 0` is `false` for every `d`. -/
theorem vertexQuad_certify (d : ℕ) : certify d vertexQuad 0 = false := by
  by_contra h
  have := entry_nonneg_of_certifyInt_zero (Bool.eq_true_of_not_eq_false h) 1 1
  rw [vertexQuad_denLcm] at this
  have e := vertexQuad_entry d
  omega

/-! ## A zero on an edge -/

/-- `edgeZero = z (2x - 1)^2 + 1 · z^2`, with the weight `z` certified by `certifyAffine 1` with
the bound `0`. -/
theorem edgeZero_squaresLeaf :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) edgeZero [(1, [[0, 1]])] [(1, [[0, 1]], [[-1], [2]])] =
      true := by
  decide +kernel

/-- `(2x - 1)^2 + z`, the quotient of `edgeZero` by `z`. -/
def edgeSlice : List (List ℚ) := [[1, 1], [-4], [4]]

theorem edgeZero_eq_shiftZ : edgeZero = shiftZ edgeSlice := by decide +kernel

/-- `edgeZero_certify` from the division by `z`: the quotient `(2x - 1)^2 + z` vanishes at
`(1/2, 0)` inside the edge `z = 0` and not at `(0, 0)`, so `certify d edgeZero 0` is `false` for
every `d`. -/
theorem edgeZero_certify_of_slice (d : ℕ) : certify d edgeZero 0 = false := by
  by_contra h
  rw [edgeZero_eq_shiftZ] at h
  have := eval_eq_zero_of_certify_shiftZ (Bool.eq_true_of_not_eq_false h) (x := 1 / 2) (z := 0)
    ⟨by norm_num, le_rfl, by norm_num⟩ (by norm_num [eval, evalWith, rowEval, edgeSlice])
    (x' := 0) (z' := 0) ⟨le_rfl, le_rfl, by norm_num⟩ (by norm_num) (fun _ => rfl) (by norm_num)
  norm_num [eval, evalWith, rowEval, edgeSlice] at this

/-! ## An interior zero -/

/-- `(x - 1/3)^2 + (z - 1/3)^2`. -/
def centerZero : List (List ℚ) := [[2 / 9, -2 / 3, 1], [-2 / 3], [1]]

theorem centerZero_eval (x z : ℝ) : eval centerZero x z = (x - 1 / 3) ^ 2 + (z - 1 / 3) ^ 2 := by
  simp [centerZero, eval, evalWith, rowEval]
  ring

theorem centerZero_squaresLeaf :
    squaresLeaf 1 (0, 1, 0) (0, 0, 1) centerZero [(1, [[-1 / 3], [1]]), (1, [[-1 / 3, 1]])] [] =
      true := by
  decide +kernel

theorem centerZero_center : eval centerZero (1 / 3) (1 / 3) = 0 := by
  rw [centerZero_eval]
  ring

theorem centerZero_origin : eval centerZero 0 0 = 2 / 9 := by
  rw [centerZero_eval]
  ring

/-- `certify d centerZero m` is `false` for every `d` and every `m ≥ 0`. -/
theorem centerZero_certify (d : ℕ) {m : ℚ} (hm : 0 ≤ m) : certify d centerZero m = false := by
  rcases hm.lt_or_eq with hm | rfl
  · exact certify_false_of_zero hm (x := 1 / 3) (z := 1 / 3) ⟨by norm_num, by norm_num, by norm_num⟩
      centerZero_center
  · by_contra h
    have := eval_eq_zero_of_certify_interior (Bool.eq_true_of_not_eq_false h) (x := 1 / 3)
      (z := 1 / 3) (by norm_num) (by norm_num) (by norm_num) centerZero_center
      (x' := 0) (z' := 0) ⟨le_rfl, le_rfl, by norm_num⟩
    rw [centerZero_origin] at this
    norm_num at this

/-- On the standard chart, the factor leaf rejects `centerZero` for all degrees, all data `G`, `Q`
and every `m > 0`. -/
theorem centerZero_factorLeaf (dG dQ : ℕ) (G Q : List (List ℚ)) {m : ℚ} (hm : 0 < m) :
    factorLeaf dG dQ 1 (0, 1, 0) (0, 0, 1) centerZero G Q m = false := by
  by_contra h
  have h := Bool.eq_true_of_not_eq_false h
  have hid : factorId centerZero G Q = true := by
    simp only [factorLeaf, Bool.and_eq_true] at h
    exact h.1.1.2
  have hGnz : zeroTable G = false := by
    by_contra hz
    have := eval_eq_of_factorId hid 0 0
    rw [eval_eq_zero_of_zeroTable (Bool.eq_true_of_not_eq_false hz), zero_mul,
      centerZero_origin] at this
    norm_num at this
  have hQ : certifyAffine dQ 1 (0, 1, 0) (0, 0, 1) Q m = true := by
    simp only [factorLeaf, Bool.and_eq_true, hGnz, Bool.false_or] at h
    exact h.2
  have hG : certifyAffine dG 1 (0, 1, 0) (0, 0, 1) G 0 = true := by
    simp only [factorLeaf, Bool.and_eq_true, hGnz, Bool.false_or] at h
    exact h.1.2
  have c := (affine_std (1 / 3) (1 / 3))
  have q := le_eval_affine_of_certify hQ (x := 1 / 3) (z := 1 / 3)
    ⟨by norm_num, by norm_num, by norm_num⟩
  rw [c.1, c.2] at q
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm
  have g0 :
      eval G (affine (0, 1, 0) 1 (1 / 3) (1 / 3)) (affine (0, 0, 1) 1 (1 / 3) (1 / 3)) = 0 := by
    have := eval_eq_of_factorId hid (1 / 3) (1 / 3)
    rw [centerZero_center] at this
    rw [c.1, c.2]
    rcases mul_eq_zero.1 this.symm with h | h
    · exact h
    · linarith
  have := eval_affine_eq_zero_of_certifyAffine_interior hG (by norm_num) (by norm_num)
    (by norm_num) g0 (x' := 0) (z' := 0) ⟨le_rfl, le_rfl, by norm_num⟩
  have o := affine_std 0 0
  rw [o.1, o.2] at this
  have := eval_eq_of_factorId hid 0 0
  rw [centerZero_origin, ‹eval G 0 0 = 0›, zero_mul] at this
  norm_num at this

/-- `factorId centerZero G Q` is `false` for every `Q` and every `G` vanishing at a vertex of the
triangle. -/
theorem centerZero_factorId (G Q : List (List ℚ))
    (vertex : eval G 0 0 = 0 ∨ eval G 1 0 = 0 ∨ eval G 0 1 = 0) :
    factorId centerZero G Q = false := by
  by_contra h
  have hid := eval_eq_of_factorId (Bool.eq_true_of_not_eq_false h)
  rcases vertex with v | v | v
  · have := hid 0 0
    rw [v, zero_mul, centerZero_eval] at this
    norm_num at this
  · have := hid 1 0
    rw [v, zero_mul, centerZero_eval] at this
    norm_num at this
  · have := hid 0 1
    rw [v, zero_mul, centerZero_eval] at this
    norm_num at this

end Max.SimplexBernsteinLeavesControls

/-- info: 'Max.SimplexBernsteinLeavesControls.cross12Undivided_ge_of_leaf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeavesControls.cross12Undivided_ge_of_leaf

/-- info: 'Max.SimplexBernsteinLeavesControls.cross12Tampered_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeavesControls.cross12Tampered_fails

/-- info: 'Max.SimplexBernsteinLeavesControls.vertexQuad_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeavesControls.vertexQuad_certify

/-- info: 'Max.SimplexBernsteinLeavesControls.edgeZero_certify_of_slice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeavesControls.edgeZero_certify_of_slice

/-- info: 'Max.SimplexBernsteinLeavesControls.centerZero_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeavesControls.centerZero_certify

/-- info: 'Max.SimplexBernsteinLeavesControls.centerZero_factorLeaf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeavesControls.centerZero_factorLeaf
