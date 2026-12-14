import Max.Whitney.ConvexGradientInterpolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-! # The irrational-only interpolation input

The state and edge tables are from the compact interpolation certificate. The input is
rational. Cubic coefficients describe the witness, including the weights on
the tight ordered pairs.
-/

namespace Max.ConvexGradientInterpolation.Cubic

open scoped BigOperators

set_option autoImplicit false

private abbrev SiteIndex := Fin 29
private abbrev EdgeIndex := Fin 43
private abbrev Coeff := ℚ × ℚ × ℚ

private structure Site where
  kind : Fin 3
  heightLinear : ℤ
  heightQuadraticTwice : ℤ
  driveTwice : ℤ

private structure Edge where
  source : SiteIndex
  target : SiteIndex
  coefficients : ℤ × ℤ × ℤ

private def sites : SiteIndex → Site := ![
  ⟨0, -1, 0, -4⟩,
  ⟨0, -1, 0, 0⟩,
  ⟨0, -1, 2, -4⟩,
  ⟨0, -1, 2, -3⟩,
  ⟨0, -1, 2, 0⟩,
  ⟨0, -1, 2, 2⟩,
  ⟨0, -1, 2, 3⟩,
  ⟨0, 0, 0, -4⟩,
  ⟨0, 0, 0, -1⟩,
  ⟨0, 1, -2, -4⟩,
  ⟨0, 1, -2, -2⟩,
  ⟨0, 1, -2, -1⟩,
  ⟨0, 1, -2, 0⟩,
  ⟨0, 1, 0, 0⟩,
  ⟨0, 1, 0, 4⟩,
  ⟨1, -1, 1, 3⟩,
  ⟨1, 0, 1, -1⟩,
  ⟨1, 0, 1, 2⟩,
  ⟨1, 0, 1, 4⟩,
  ⟨1, 1, -1, -2⟩,
  ⟨1, 1, -1, 0⟩,
  ⟨1, 1, -1, 4⟩,
  ⟨1, 1, 1, 0⟩,
  ⟨2, -1, 2, 1⟩,
  ⟨2, 0, 0, 0⟩,
  ⟨2, 0, 2, 0⟩,
  ⟨2, 0, 2, 2⟩,
  ⟨2, 0, 2, 3⟩,
  ⟨2, 0, 2, 4⟩]

private def edges : EdgeIndex → Edge := ![
  ⟨0, 15, (16280940, -10513076, 1929832)⟩,
  ⟨1, 15, (8102014, 72477368, -55566089)⟩,
  ⟨2, 27, (-154220626, 89914752, 25811649)⟩,
  ⟨2, 28, (144675502, -130136106, 13224813)⟩,
  ⟨3, 26, (24356192, 32631360, -33343208)⟩,
  ⟨4, 26, (53501504, -156904432, 90938388)⟩,
  ⟨5, 25, (144439892, -130153680, 12486172)⟩,
  ⟨5, 28, (-152320286, 139710722, -14658959)⟩,
  ⟨6, 26, (-79300806, 156529086, -74124807)⟩,
  ⟨7, 18, (6453824, 7446102, 557986)⟩,
  ⟨8, 16, (-74249736, 111495872, -41383720)⟩,
  ⟨8, 17, (-49771632, -24842552, 53588032)⟩,
  ⟨9, 20, (41166756, 1908200, -24864184)⟩,
  ⟨10, 21, (55092842, -56022020, 20790695)⟩,
  ⟨11, 19, (-25121426, -12438850, 26055375)⟩,
  ⟨12, 19, (17241032, 21995892, -28228162)⟩,
  ⟨13, 22, (135584994, 534048, -85255140)⟩,
  ⟨14, 22, (13385514, -128373450, 93615372)⟩,
  ⟨15, 6, (-79300806, 156529086, -74124807)⟩,
  ⟨15, 23, (-25415440, 7788808, 20244824)⟩,
  ⟨15, 27, (129099200, -102353602, 243726)⟩,
  ⟨16, 3, (24356192, 32631360, -33343208)⟩,
  ⟨17, 4, (53501504, -156904432, 90938388)⟩,
  ⟨17, 25, (-103273136, 132061880, -37350356)⟩,
  ⟨18, 5, (-7880394, 9557042, -2172787)⟩,
  ⟨18, 26, (14334218, -2110940, 2730773)⟩,
  ⟨19, 7, (6453824, 7446102, 557986)⟩,
  ⟨20, 0, (16280940, -10513076, 1929832)⟩,
  ⟨21, 1, (8102014, 72477368, -55566089)⟩,
  ⟨21, 14, (13385514, -128373450, 93615372)⟩,
  ⟨21, 24, (33605314, -125938, -17258588)⟩,
  ⟨22, 2, (-9545124, -40221354, 39036462)⟩,
  ⟨23, 8, (-124021368, 86653320, 12204312)⟩,
  ⟨23, 16, (98605928, -78864512, 8040512)⟩,
  ⟨24, 13, (135584994, 534048, -85255140)⟩,
  ⟨24, 19, (-101979680, -659986, 67996552)⟩,
  ⟨25, 9, (41166756, 1908200, -24864184)⟩,
  ⟨26, 10, (55092842, -56022020, 20790695)⟩,
  ⟨26, 19, (116313898, -1450954, -65265779)⟩,
  ⟨26, 22, (-158515632, 87618048, 30676230)⟩,
  ⟨27, 11, (-25121426, -12438850, 26055375)⟩,
  ⟨28, 12, (17241032, 21995892, -28228162)⟩,
  ⟨28, 20, (-24885816, -12421276, 26794016)⟩]

private def scalar (c : ℚ) : Coeff := (c, 0, 0)

/-- Multiply polynomials of degree at most two and reduce by `a³ = 2`. -/
private def mul (p q : Coeff) : Coeff :=
  let (p₀, p₁, p₂) := p
  let (q₀, q₁, q₂) := q
  (p₀ * q₀ + 2 * (p₁ * q₂ + p₂ * q₁),
   p₀ * q₁ + p₁ * q₀ + 2 * p₂ * q₂,
   p₀ * q₂ + p₁ * q₁ + p₂ * q₀)

private def eval (a : ℝ) : Coeff →+ ℝ where
  toFun p := (p.1 : ℝ) + (p.2.1 : ℝ) * a + (p.2.2 : ℝ) * a ^ 2
  map_zero' := by simp
  map_add' p q := by
    change ((p.1 + q.1 : ℚ) : ℝ) + ((p.2.1 + q.2.1 : ℚ) : ℝ) * a +
      ((p.2.2 + q.2.2 : ℚ) : ℝ) * a ^ 2 = _
    push_cast
    ring

@[simp] private theorem eval_scalar (a : ℝ) (c : ℚ) : eval a (scalar c) = (c : ℝ) := by
  change (c : ℝ) + (↑(0 : ℚ) : ℝ) * a + (↑(0 : ℚ) : ℝ) * a ^ 2 = _
  simp

private theorem eval_mul {a : ℝ} (root : a ^ 3 = 2) (p q : Coeff) :
    eval a (mul p q) = eval a p * eval a q := by
  rcases p with ⟨p₀, p₁, p₂⟩
  rcases q with ⟨q₀, q₁, q₂⟩
  change (↑(p₀ * q₀ + 2 * (p₁ * q₂ + p₂ * q₁)) : ℝ) +
    ↑(p₀ * q₁ + p₁ * q₀ + 2 * p₂ * q₂) * a + ↑(p₀ * q₂ + p₁ * q₁ + p₂ * q₀) * a ^ 2 =
      (↑p₀ + ↑p₁ * a + ↑p₂ * a ^ 2) * (↑q₀ + ↑q₁ * a + ↑q₂ * a ^ 2)
  push_cast
  linear_combination -((p₁ : ℝ) * q₂ + p₂ * q₁ + p₂ * q₂ * a) * root

private def indicator (kind selected : Fin 3) : ℤ := if kind = selected then 1 else 0

private def pinned (i : SiteIndex) : Prop := (sites i).kind = 0

private instance (i : SiteIndex) : Decidable (pinned i) := inferInstanceAs (Decidable (_ = _))

private def heightCoeff (i : SiteIndex) : Coeff :=
  let s := sites i
  (0, s.heightLinear, (s.heightQuadraticTwice : ℚ) / 2)

private def zCoeff (i : SiteIndex) : Coeff :=
  if pinned i then 0 else if (sites i).kind = 1 then (0, 1, 0) else (0, 0, 1)

private def r (i : SiteIndex) : ℚ := (sites i).driveTwice / (2 : ℚ)

private def activeConstant (i j : SiteIndex) : ℚ :=
  let a := (sites i).kind
  let b := (sites j).kind
  let u := indicator a 1 - indicator b 1
  let v := indicator a 2 - indicator b 2
  ((-2 * (u * v) : ℤ) : ℚ)

private def weightCoeff (e : EdgeIndex) : Coeff :=
  let (c₀, c₁, c₂) := (edges e).coefficients
  ((c₀ : ℚ) / 228481842, (c₁ : ℚ) / 228481842, (c₂ : ℚ) / 228481842)

private def activeEdgeCoeff (i j : SiteIndex) : Coeff :=
  let dz := zCoeff i - zCoeff j
  mul (zCoeff i) (scalar (r j - r i)) + mul (scalar (1 / 2)) (mul dz dz) +
    scalar (activeConstant i j)

private def sourceSlope (e : EdgeIndex) : Coeff :=
  let i := (edges e).source
  let j := (edges e).target
  mul (weightCoeff e) (scalar (r j - r i) + (zCoeff i - zCoeff j))

private def targetSlope (e : EdgeIndex) : Coeff :=
  let i := (edges e).source
  let j := (edges e).target
  mul (weightCoeff e) (zCoeff j - zCoeff i)

private def rootLo : ℚ := 1259921049894873 / 1000000000000000
private def rootHi : ℚ := 1259921049894874 / 1000000000000000

private def termLower (c lo hi : ℚ) : ℚ := c * (if 0 ≤ c then lo else hi)

private def evalLower (p : Coeff) : ℚ :=
  p.1 + termLower p.2.1 rootLo rootHi + termLower p.2.2 (rootLo ^ 2) (rootHi ^ 2)

private theorem checked_active (e : EdgeIndex) :
    (edges e).source ≠ (edges e).target ∧
    activeEdgeCoeff (edges e).source (edges e).target =
      heightCoeff (edges e).target - heightCoeff (edges e).source := by
  revert e
  decide +kernel

private theorem checked_positive (e : EdgeIndex) : 1 / 6000 < evalLower (weightCoeff e) := by
  revert e
  decide +kernel

private theorem checked_balance (i : SiteIndex) :
    (∑ e : EdgeIndex, if (edges e).source = i then weightCoeff e else 0) =
      (∑ e : EdgeIndex, if (edges e).target = i then weightCoeff e else 0) := by
  revert i
  decide +kernel

private theorem checked_stationary (i : SiteIndex) : ¬pinned i →
    (∑ e : EdgeIndex, if (edges e).source = i then sourceSlope e else 0) +
      (∑ e : EdgeIndex, if (edges e).target = i then targetSlope e else 0) = 0 := by
  revert i
  decide +kernel

private theorem checked_anchor (i : SiteIndex) : ¬pinned i → ∃ e : EdgeIndex,
    ((edges e).source = i ∧ pinned (edges e).target) ∨
    ((edges e).target = i ∧ pinned (edges e).source) := by
  revert i
  decide +kernel

private theorem checked_site_bounds (i : SiteIndex) :
    -2 ≤ r i ∧ r i ≤ 2 ∧ |(sites i).heightLinear| ≤ 1 ∧ |(sites i).heightQuadraticTwice| ≤ 2 := by
  revert i
  decide +kernel

private def supported (i j : SiteIndex) : Prop :=
  ∃ e : EdgeIndex, (edges e).source = i ∧ (edges e).target = j

private instance (i j : SiteIndex) : Decidable (supported i j) :=
  inferInstanceAs (Decidable (∃ e : EdgeIndex, (edges e).source = i ∧ (edges e).target = j))

private def constant (i j : SiteIndex) : ℚ :=
  if i = j then 0 else if supported i j then activeConstant i j else -32

private def driveTail (i c : SiteIndex) : ℚ := if i = c then 0 else constant c i - 1
private def oneHot (i c : SiteIndex) : ℚ := if c = i then 1 else 0
private def lower (i : SiteIndex) : ℚ := if pinned i then 0 else 1
private def upper (i : SiteIndex) : ℚ := if pinned i then 0 else 2

/-- The interpolation problem's rational input. Site `i` has label `vᵢ` and coordinate zero is the scalar lane. -/
def rationalInput : Input 29 30 ℚ where
  L := 1
  x i := Fin.cases (r i) (driveTail i)
  lo i := Fin.cases (lower i) (oneHot i)
  hi i := Fin.cases (upper i) (oneHot i)

/-- The diagonal zero in each pinned coordinate identifies its site. -/
theorem drives_distinct : Function.Injective rationalInput.x := by
  intro i j equal
  by_contra different
  have opposite : j ≠ i := fun h => different h.symm
  have lane : driveTail i i = driveTail j i := congrFun equal i.succ
  have constOne : constant i j = 1 := by
    rw [driveTail, driveTail, if_pos rfl, if_neg opposite] at lane
    linarith
  by_cases h : supported i j
  · rw [constant, if_neg different, if_pos h] at constOne
    let u := indicator (sites i).kind 1 - indicator (sites j).kind 1
    let v := indicator (sites i).kind 2 - indicator (sites j).kind 2
    change (↑(-2 * (u * v) : ℤ) : ℚ) = 1 at constOne
    have intOne : -2 * (u * v) = (1 : ℤ) := by exact_mod_cast constOne
    generalize u * v = k at intOne
    omega
  · rw [constant, if_neg different, if_neg h] at constOne
    norm_num at constOne

/-- Fourteen boxes have a positive width among the 870 registered coordinates. -/
theorem free_coordinate_count :
    (Finset.univ.filter (fun c : Fin 29 × Fin 30 => rationalInput.lo c.1 c.2 < rationalInput.hi c.1 c.2)).card
      = 14 := by
  decide +kernel

noncomputable section

def realInput : Input 29 30 ℝ := rationalInput.toReal

/-- Restore the full gradient table whose final 29 coordinates are pinned at each site. -/
def liftCorrection (z : Fin 29 → ℝ) : Table 29 30 ℝ := fun i =>
  Fin.cases (z i) (fun c => (oneHot i c : ℝ))

private def reducedEdge (z : SiteIndex → ℝ) (i j : SiteIndex) : ℝ :=
  z i * ((r j : ℝ) - (r i : ℝ)) + (z i - z j) ^ 2 / 2 + (constant i j : ℝ)

@[simp] private theorem oneHot_real (i c : SiteIndex) :
    (oneHot i c : ℝ) = if c = i then 1 else 0 := by
  by_cases h : c = i <;> simp [oneHot, h]

private theorem tail_terms (i j : SiteIndex) :
    (∑ c : SiteIndex, ((oneHot i c : ℝ) * ((driveTail j c : ℝ) - (driveTail i c : ℝ)) +
      ((oneHot i c : ℝ) - (oneHot j c : ℝ)) ^ 2 / 2)) = (constant i j : ℝ) := by
  by_cases same : i = j
  · subst j
    simp [constant]
  have opposite : j ≠ i := fun h => same h.symm
  have work :
      (∑ c : SiteIndex, (oneHot i c : ℝ) * ((driveTail j c : ℝ) - (driveTail i c : ℝ))) =
        (constant i j : ℝ) - 1 := by
    simp [ite_mul, driveTail, opposite]
  have norm : (∑ c : SiteIndex, ((oneHot i c : ℝ) - (oneHot j c : ℝ)) ^ 2 / 2) = 1 := by
    have terms (c : SiteIndex) : ((oneHot i c : ℝ) - (oneHot j c : ℝ)) ^ 2 / 2 =
        (if c = i then (1 / 2 : ℝ) else 0) + (if c = j then 1 / 2 else 0) := by
      by_cases hi : c = i <;> by_cases hj : c = j <;> norm_num [hi, hj, same, opposite]
    simp_rw [terms, Finset.sum_add_distrib]
    norm_num
  rw [Finset.sum_add_distrib, work, norm, sub_add_cancel]

/-- Every original ordered-pair row reduces to the scalar row with its registered constant. -/
theorem edge_on_lift (z : Fin 29 → ℝ) (i j : Fin 29) :
    realInput.edge (liftCorrection z) i j = reducedEdge z i j := by
  rw [Input.edge, Fin.sum_univ_succ]
  change z i * ((r j : ℝ) - (r i : ℝ)) + (z i - z j) ^ 2 / (2 * (↑(1 : ℚ) : ℝ)) +
    (∑ c : SiteIndex, ((oneHot i c : ℝ) * ((driveTail j c : ℝ) - (driveTail i c : ℝ)) +
      ((oneHot i c : ℝ) - (oneHot j c : ℝ)) ^ 2 / (2 * (↑(1 : ℚ) : ℝ)))) = _
  simp only [Rat.cast_one, mul_one, tail_terms, reducedEdge]

/-- The listed scalar intervals and the one-hot pins are exactly the input boxes. -/
theorem box_on_lift (z : Fin 29 → ℝ) :
    realInput.InBox (liftCorrection z) ↔ ∀ i, (lower i : ℝ) ≤ z i ∧ z i ≤ (upper i : ℝ) := by
  constructor
  · intro box i
    exact box i 0
  · intro box i c
    refine Fin.cases (box i) (fun _ => ⟨le_rfl, le_rfl⟩) c

private theorem exists_root : ∃ a : ℝ, a ^ 3 = 2 ∧ (rootLo : ℝ) ≤ a ∧ a ≤ (rootHi : ℝ) := by
  have borders : (rootLo : ℝ) ≤ (rootHi : ℝ) := by norm_num [rootLo, rootHi]
  have inside : (2 : ℝ) ∈ Set.Icc ((rootLo : ℝ) ^ 3) ((rootHi : ℝ) ^ 3) := by
    constructor <;> norm_num [rootLo, rootHi]
  obtain ⟨a, ha, equation⟩ := intermediate_value_Icc borders
    (f := fun t : ℝ => t ^ 3) (continuous_pow 3).continuousOn inside
  exact ⟨a, equation, ha.1, ha.2⟩

private theorem root_bounds {a : ℝ} (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) :
    1 < a ∧ a < 2 ∧ 1 < a ^ 2 ∧ a ^ 2 < 2 := by
  have low : (1 : ℝ) < (rootLo : ℝ) := by norm_num [rootLo]
  have high : (rootHi : ℝ) < 2 := by norm_num [rootHi]
  have lowSq : (1 : ℝ) ^ 2 < (rootLo : ℝ) ^ 2 := by norm_num [rootLo]
  have highSq : (rootHi : ℝ) ^ 2 < 2 := by norm_num [rootHi]
  exact ⟨low.trans_le lo, hi.trans_lt high,
    by simpa using lowSq.trans_le (pow_le_pow_left₀ (by positivity) lo 2),
    (pow_le_pow_left₀ (by linarith) hi 2).trans_lt highSq⟩

private theorem term_lower (c lo hi : ℚ) (a : ℝ) (hlo : (lo : ℝ) ≤ a) (hhi : a ≤ (hi : ℝ)) :
    (termLower c lo hi : ℝ) ≤ (c : ℝ) * a := by
  by_cases nonneg : 0 ≤ c
  · simp only [termLower, if_pos nonneg, Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left hlo (by exact_mod_cast nonneg)
  · simp only [termLower, if_neg nonneg, Rat.cast_mul]
    exact mul_le_mul_of_nonpos_left hhi (by exact_mod_cast (le_of_not_ge nonneg))

private theorem eval_lower {a : ℝ} (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) (p : Coeff) :
    (evalLower p : ℝ) ≤ eval a p := by
  have lowerPos : 0 ≤ (rootLo : ℝ) := by norm_num [rootLo]
  have loSq : ((rootLo ^ 2 : ℚ) : ℝ) ≤ a ^ 2 := by
    simpa only [Rat.cast_pow] using pow_le_pow_left₀ lowerPos lo 2
  have hiSq : a ^ 2 ≤ ((rootHi ^ 2 : ℚ) : ℝ) := by
    simpa only [Rat.cast_pow] using pow_le_pow_left₀ (lowerPos.trans lo) hi 2
  change (↑(evalLower p) : ℝ) ≤ (p.1 : ℝ) + (p.2.1 : ℝ) * a + (p.2.2 : ℝ) * a ^ 2
  simp only [evalLower, Rat.cast_add]
  exact add_le_add (add_le_add le_rfl (term_lower p.2.1 _ _ _ lo hi)) (term_lower p.2.2 _ _ _ loSq hiSq)

private def z (a : ℝ) (i : SiteIndex) : ℝ := eval a (zCoeff i)
private def height (a : ℝ) (i : SiteIndex) : ℝ := eval a (heightCoeff i)

private theorem z_is (a : ℝ) (i : SiteIndex) :
    z a i = if pinned i then 0 else if (sites i).kind = 1 then a else a ^ 2 := by
  by_cases pin : pinned i
  · simp [z, zCoeff, pin]
  · by_cases one : (sites i).kind = 1 <;> norm_num [z, zCoeff, eval, pin, one]

private theorem witness_box {a : ℝ} (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) :
    realInput.InBox (liftCorrection (z a)) := by
  apply (box_on_lift _).mpr
  intro i
  obtain ⟨loA, hiA, loSq, hiSq⟩ := root_bounds lo hi
  rw [z_is]
  by_cases pin : pinned i
  · simp [lower, upper, pin]
  · simp only [lower, upper, pin, if_false, Rat.cast_one, Rat.cast_ofNat]
    split
    · exact ⟨loA.le, hiA.le⟩
    · exact ⟨loSq.le, hiSq.le⟩

private theorem z_bounds {a : ℝ} (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) (i : SiteIndex) :
    0 ≤ z a i ∧ z a i ≤ 2 := by
  obtain ⟨loA, hiA, loSq, hiSq⟩ := root_bounds lo hi
  rw [z_is]
  split
  · norm_num
  · split
    · exact ⟨by linarith, hiA.le⟩
    · exact ⟨by linarith, hiSq.le⟩

private theorem height_bound {a : ℝ} (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) (i : SiteIndex) :
    |height a i| ≤ 4 := by
  obtain ⟨loA, hiA, loSq, hiSq⟩ := root_bounds lo hi
  have lin : |((sites i).heightLinear : ℝ)| ≤ 1 := by
    exact_mod_cast (checked_site_bounds i).2.2.1
  have quadTwice : |((sites i).heightQuadraticTwice : ℝ)| ≤ 2 := by
    exact_mod_cast (checked_site_bounds i).2.2.2
  have quad : |((sites i).heightQuadraticTwice : ℝ) / 2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have absA : |a| ≤ 2 := by rw [abs_of_pos (by linarith)]; exact hiA.le
  have absSq : |a ^ 2| ≤ 2 := by rw [abs_of_pos (by linarith)]; exact hiSq.le
  have formula : height a i = (sites i).heightLinear * a + ((sites i).heightQuadraticTwice : ℝ) / 2 * a ^ 2 := by
    change (↑(0 : ℚ) : ℝ) + (↑((sites i).heightLinear : ℚ) : ℝ) * a +
      (↑((sites i).heightQuadraticTwice / (2 : ℚ)) : ℝ) * a ^ 2 = _
    simp
  calc
    |height a i| ≤ |(sites i).heightLinear * a| + |((sites i).heightQuadraticTwice : ℝ) / 2 * a ^ 2| := by
      rw [formula]
      exact abs_add_le _ _
    _ ≤ (1 : ℝ) * 2 + 1 * 2 := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul lin absA (abs_nonneg _) (by norm_num))
        (mul_le_mul quad absSq (abs_nonneg _) (by norm_num))
    _ = 4 := by norm_num

private theorem active_edge {a : ℝ} (root : a ^ 3 = 2) (e : EdgeIndex) :
    realInput.edge (liftCorrection (z a)) (edges e).source (edges e).target =
      height a (edges e).target - height a (edges e).source := by
  let i := (edges e).source
  let j := (edges e).target
  have ec : constant i j = activeConstant i j := by
    rw [constant, if_neg (checked_active e).1, if_pos (show supported i j from ⟨e, rfl, rfl⟩)]
  have equal := congrArg (fun p => eval a p) (checked_active e).2
  change eval a (activeEdgeCoeff i j) = eval a (heightCoeff j - heightCoeff i) at equal
  rw [edge_on_lift, reducedEdge, ec]
  unfold activeEdgeCoeff at equal
  simp only [map_add, map_sub, eval_mul root, eval_scalar, Rat.cast_sub, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] at equal
  change _ = eval a (heightCoeff j) - eval a (heightCoeff i)
  rw [← equal]
  unfold z
  ring

private theorem witness_rows {a : ℝ} (root : a ^ 3 = 2) (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) :
    realInput.Rows (liftCorrection (z a)) (height a) := by
  intro i j
  by_cases same : i = j
  · subst j
    simp [Input.edge]
  by_cases support : supported i j
  · rcases support with ⟨e, he₁, he₂⟩
    rw [← he₁, ← he₂, active_edge root]
  · obtain ⟨zi₀, zi₂⟩ := z_bounds lo hi i
    obtain ⟨zj₀, zj₂⟩ := z_bounds lo hi j
    have ri : (-2 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (checked_site_bounds i).1
    have rj : (r j : ℝ) ≤ 2 := by exact_mod_cast (checked_site_bounds j).2.1
    have linear : z a i * ((r j : ℝ) - (r i : ℝ)) ≤ 8 := calc
      _ ≤ z a i * 4 := mul_le_mul_of_nonneg_left (by linarith) zi₀
      _ ≤ 2 * 4 := mul_le_mul_of_nonneg_right zi₂ (by norm_num)
      _ = 8 := by norm_num
    have dz : |z a i - z a j| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have quadratic : (z a i - z a j) ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) dz 2
    have minHeight := (abs_le.mp (height_bound lo hi j)).1
    have maxHeight := (abs_le.mp (height_bound lo hi i)).2
    rw [edge_on_lift, reducedEdge, constant, if_neg same, if_neg support]
    push_cast
    linarith

private def weights (a : ℝ) : Weights 29 ℝ := fun i j =>
  ∑ e : EdgeIndex, if (edges e).source = i ∧ (edges e).target = j then eval a (weightCoeff e) else 0

private theorem real_weight_pos {a : ℝ} (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) (e : EdgeIndex) :
    0 < eval a (weightCoeff e) := by
  have lowerPos : 0 < evalLower (weightCoeff e) := lt_trans (by norm_num) (checked_positive e)
  exact (show (0 : ℝ) < (evalLower (weightCoeff e) : ℝ) from by exact_mod_cast lowerPos).trans_le
    (eval_lower lo hi _)

private theorem weights_nonneg {a : ℝ} (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) (i j : SiteIndex) :
    0 ≤ weights a i j := by
  apply Finset.sum_nonneg
  intro e _
  split
  · exact (real_weight_pos lo hi e).le
  · exact le_rfl

private theorem weight_pos_on_edge {a : ℝ} (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) (e : EdgeIndex) :
    0 < weights a (edges e).source (edges e).target := by
  let f (k : EdgeIndex) : ℝ :=
    if (edges k).source = (edges e).source ∧ (edges k).target = (edges e).target then
      eval a (weightCoeff k) else 0
  have nonneg (k : EdgeIndex) (_ : k ∈ Finset.univ) : 0 ≤ f k := by
    unfold f
    split
    · exact (real_weight_pos lo hi k).le
    · exact le_rfl
  exact (real_weight_pos lo hi e).trans_le (by
    simpa only [weights, f, and_self, if_true] using Finset.single_le_sum nonneg (Finset.mem_univ e))

private theorem sum_out (a : ℝ) (i : SiteIndex) (f : SiteIndex → ℝ) :
    (∑ j, weights a i j * f j) =
      ∑ e : EdgeIndex, if (edges e).source = i then eval a (weightCoeff e) * f (edges e).target else 0 := by
  simp only [weights, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (edges e).source = i <;> simp [h]

private theorem sum_in (a : ℝ) (i : SiteIndex) (f : SiteIndex → ℝ) :
    (∑ j, weights a j i * f j) =
      ∑ e : EdgeIndex, if (edges e).target = i then eval a (weightCoeff e) * f (edges e).source else 0 := by
  simp only [weights, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (edges e).target = i <;> simp [h]

private theorem weights_balanced (a : ℝ) : Balanced (weights a) := by
  intro i
  have out := sum_out a i (fun _ => 1)
  have incoming := sum_in a i (fun _ => 1)
  simp only [mul_one] at out incoming
  rw [out, incoming]
  simpa only [map_sum, apply_ite, map_zero] using congrArg (fun p => eval a p) (checked_balance i)

private theorem stationary {a : ℝ} (root : a ^ 3 = 2) (i : SiteIndex) (free : ¬pinned i) :
    realInput.partialSlope (weights a) (liftCorrection (z a)) i 0 = 0 := by
  change (∑ j, weights a i j * ((r j : ℝ) - (r i : ℝ) + (z a i - z a j) / (↑(1 : ℚ) : ℝ))) +
    (∑ j, weights a j i * ((z a i - z a j) / (↑(1 : ℚ) : ℝ))) = 0
  simp only [Rat.cast_one, div_one]
  rw [sum_out a i (fun j => (r j : ℝ) - (r i : ℝ) + (z a i - z a j)),
    sum_in a i (fun j => z a i - z a j)]
  have coefficient := congrArg (fun p => eval a p) (checked_stationary i free)
  simp only [sourceSlope, targetSlope, map_add, map_sum, apply_ite, map_zero, eval_mul root,
    eval_scalar, map_sub, Rat.cast_sub] at coefficient
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) coefficient
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : (edges e).source = i <;> simp [h, z]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : (edges e).target = i <;> simp [h, z]

private theorem witness_signs {a : ℝ} (root : a ^ 3 = 2) :
    realInput.BoxSigns (weights a) (liftCorrection (z a)) := by
  intro i c
  refine Fin.cases ?_ ?_ c
  · by_cases pin : pinned i
    · change ((lower i : ℝ) < z a i → _) ∧ (z a i < (upper i : ℝ) → _)
      simp [lower, upper, z_is, pin]
    · simp [stationary root i pin]
  · intro j
    change ((oneHot i j : ℝ) < (oneHot i j : ℝ) → _) ∧ ((oneHot i j : ℝ) < (oneHot i j : ℝ) → _)
    simp

private theorem witness_objective {a : ℝ} (root : a ^ 3 = 2) :
    realInput.objective (weights a) (liftCorrection (z a)) = 0 := by
  calc
    _ = ∑ i, ∑ j, weights a i j * (height a j - height a i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases supp : supported i j
      · rcases supp with ⟨e, he₁, he₂⟩
        rw [← he₁, ← he₂, active_edge root]
      · have zero : weights a i j = 0 := by
          have absent (e : EdgeIndex) : ¬ ((edges e).source = i ∧ (edges e).target = j) :=
            fun h => supp ⟨e, h⟩
          simp [weights, absent]
        simp [zero]
    _ = 0 := balanced_height_sum (weights_balanced a) (height a)

private theorem L_pos : 0 < realInput.L := by
  change (0 : ℝ) < (↑(1 : ℚ) : ℝ)
  norm_num

private theorem unique_correction {a : ℝ} (root : a ^ 3 = 2) (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ))
    {g : Table 29 30 ℝ} {h : SiteIndex → ℝ} (box : realInput.InBox g) (rows : realInput.Rows g h) :
    g = liftCorrection (z a) := by
  let m := liftCorrection (z a)
  have pinned_zero (i : SiteIndex) (pin : pinned i) : (g - m) i 0 = 0 := by
    have hg := box i 0
    change (lower i : ℝ) ≤ g i 0 ∧ g i 0 ≤ (upper i : ℝ) at hg
    simp only [lower, upper, if_pos pin, Rat.cast_zero] at hg
    change g i 0 - z a i = 0
    simp [le_antisymm hg.2 hg.1, z_is, pin]
  have on_edge (e : EdgeIndex) : (g - m) (edges e).source 0 = (g - m) (edges e).target 0 :=
    realInput.equal_displacement_on_support L_pos (weights_nonneg lo hi)
      (weights_balanced a) (witness_signs root) (ge_of_eq (witness_objective root)) box rows
      (weight_pos_on_edge lo hi e) 0
  funext i c
  refine Fin.cases ?_ ?_ c
  · apply sub_eq_zero.mp
    change (g - m) i 0 = 0
    by_cases pin : pinned i
    · exact pinned_zero i pin
    · obtain ⟨e, ⟨source, target⟩ | ⟨target, source⟩⟩ := checked_anchor i pin
      · rw [← source, on_edge, pinned_zero _ target]
      · rw [← target, ← on_edge, pinned_zero _ source]
  · intro j
    exact le_antisymm (box i j.succ).2 (box i j.succ).1

private theorem root_irrational {a : ℝ} (root : a ^ 3 = 2) (lo : (rootLo : ℝ) ≤ a) (hi : a ≤ (rootHi : ℝ)) :
    Irrational a := by
  refine irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast root) ?_ (by decide)
  rintro ⟨b, hb⟩
  obtain ⟨hlo, hhi, _, _⟩ := root_bounds lo hi
  rw [hb] at hlo hhi
  have low : (1 : ℤ) < b := by exact_mod_cast hlo
  have high : b < 2 := by exact_mod_cast hhi
  omega

/-- The rational 29-site, 30-coordinate input has one real correction and no
rational correction, even when a rational correction is allowed arbitrary real heights. -/
theorem irrational_only : realInput.Feasible ∧
    (∃! g : Table 29 30 ℝ, realInput.InBox g ∧ ∃ h, realInput.Rows g h) ∧
    ¬ (∃ (g : Table 29 30 ℚ) (h : Fin 29 → ℝ),
      realInput.InBox (realTable g) ∧ realInput.Rows (realTable g) h) := by
  obtain ⟨a, root, lo, hi⟩ := exists_root
  have box := witness_box lo hi
  have rows := witness_rows root lo hi
  refine ⟨⟨L_pos, liftCorrection (z a), height a, box, rows⟩,
    ⟨liftCorrection (z a), ⟨box, height a, rows⟩, ?_⟩, ?_⟩
  · rintro g ⟨inBox, h, validRows⟩
    exact unique_correction root lo hi inBox validRows
  · rintro ⟨g, h, inBox, validRows⟩
    have equal := unique_correction root lo hi inBox validRows
    have value := congrFun (congrFun equal (15 : SiteIndex)) (0 : Fin 30)
    change (g 15 0 : ℝ) = z a 15 at value
    have label : (sites 15).kind = 1 := rfl
    rw [z_is] at value
    simp [pinned, label] at value
    exact root_irrational root lo hi ⟨g 15 0, value⟩

end

end Max.ConvexGradientInterpolation.Cubic
