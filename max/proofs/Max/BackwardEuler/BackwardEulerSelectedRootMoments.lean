import Max.Arithmetic.SelectedRoot
import Max.BackwardEuler.BackwardEulerWindowMoments

/-! # Selected-root evidence for exact backward Euler moments -/

namespace Max.BackwardEulerSelectedRootMoments

open SelectedRoot (Limits Section Reduction value)
open Set
open scoped BigOperators NNReal

set_option autoImplicit false

structure Problem (m : ℕ) where
  cutoff : ℚ
  scale : ℚ
  degrees : Vector ℕ m

def Problem.degree {m : ℕ} (p : Problem m) (i : Fin m) : ℕ := p.degrees.get i

def Problem.target {m : ℕ} (p : Problem m) (d : ℕ) : ℚ := (1 + p.scale * (d : ℚ))⁻¹

private def Problem.targetChecked {m : ℕ} (p : Problem m) (bits d : ℕ) : Option ℚ := do
  let scale ← RationalPolynomial.checkCoefficient bits p.scale
  let degree ← RationalPolynomial.checkCoefficient bits (d : ℚ)
  let scaled ← RationalPolynomial.checkCoefficient bits (scale * degree)
  let denominator ← RationalPolynomial.checkCoefficient bits (1 + scaled)
  RationalPolynomial.checkCoefficient bits denominator⁻¹

private theorem Problem.targetChecked_eq {m bits d : ℕ} {p : Problem m} {out : ℚ}
    (h : p.targetChecked bits d = some out) : out = p.target d := by
  obtain ⟨scale, scaleRan, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨degree, degreeRan, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨scaled, scaleMulRan, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨denominator, denominatorRan, invRan⟩ := Option.bind_eq_some_iff.mp rest
  rw [RationalPolynomial.checkCoefficient_eq invRan,
    RationalPolynomial.checkCoefficient_eq denominatorRan,
    RationalPolynomial.checkCoefficient_eq scaleMulRan,
    RationalPolynomial.checkCoefficient_eq scaleRan,
    RationalPolynomial.checkCoefficient_eq degreeRan, target]

structure Atom where
  node : RationalPolynomial
  mass : RationalPolynomial
  lower : Reduction
  upper : Reduction
  positive : Reduction

private def Atom.withinLimits (a : Atom) (limits : Limits) (rootLength : ℕ) : Bool :=
  !a.mass.isEmpty && limits.allowsPolynomial a.node && limits.allowsPolynomial a.mass &&
    limits.allowsReduction rootLength a.lower && limits.allowsReduction rootLength a.upper &&
    limits.allowsReduction rootLength a.positive

private def Atom.expansionLength (a : Atom) (degree : ℕ) : ℕ :=
  a.mass.length + (1 + degree * a.node.length)

private structure AtomWork where
  constant : ℕ
  linear : ℕ
  quadratic : ℕ
  reductions : ℕ

private def AtomWork.add (left right : AtomWork) : AtomWork :=
  ⟨left.constant + right.constant, left.linear + right.linear,
    left.quadratic + right.quadratic, left.reductions + right.reductions⟩

/-- The power and weighted-product charge of an atom is quadratic in the moment degree. -/
private def Atom.workCoefficients (a : Atom) (rootLength : ℕ) : AtomWork :=
  let node := a.node.length
  let mass := a.mass.length
  ⟨3 * mass, 1 + 2 * node + 2 * mass * node, node * (1 + 2 * node),
    a.lower.convolutionWork rootLength + a.upper.convolutionWork rootLength +
      a.positive.convolutionWork rootLength⟩

private structure DegreeSums where
  linear : ℕ
  quadratic : ℕ

private def DegreeSums.addDegree (sums : DegreeSums) (degree : ℕ) : DegreeSums :=
  ⟨sums.linear + degree, sums.quadratic + degree * degree⟩

private theorem vector_all_eq_true {α : Type*} {n : ℕ} {xs : Vector α n} {test : α → Bool} :
    xs.all test = true ↔ ∀ i : Fin n, test (xs.get i) = true := by
  rw [Vector.all_eq_true]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- All nodes and masses are interpreted at one root. Every reduction is
checked against a polynomial constructed from the problem and these atoms. -/
structure Certificate (n m : ℕ) where
  bracket : Section
  atoms : Vector Atom n
  normalization : Reduction
  moments : Vector Reduction m

structure ExactLaw {n m : ℕ} (p : Problem m) (node mass : Fin n → ℝ) : Prop where
  support : ∀ j, node j ∈ Icc (p.cutoff : ℝ) 1
  positive : ∀ j, 0 < mass j
  normalization : ∑ j, mass j = 1
  moments : ∀ i, ∑ j, mass j * node j ^ p.degree i = (p.target (p.degree i) : ℝ)

namespace Certificate

variable {n m : ℕ}

def node (c : Certificate n m) (j : Fin n) : RationalPolynomial := (c.atoms.get j).node

def mass (c : Certificate n m) (j : Fin n) : RationalPolynomial := (c.atoms.get j).mass

def massResidual (c : Certificate n m) : RationalPolynomial :=
  (RationalPolynomial.sum (List.ofFn c.mass)).sub [1]

def powerResidual (c : Certificate n m) (p : Problem m) (i : Fin m) : RationalPolynomial :=
  (RationalPolynomial.sum (List.ofFn (fun j => (c.mass j).mul ((c.node j).pow (p.degree i))))).sub
    [p.target (p.degree i)]

private def atomWork (c : Certificate n m) : AtomWork :=
  let rootLength := c.bracket.poly.length
  c.atoms.foldl (fun totals atom => totals.add (atom.workCoefficients rootLength)) ⟨0, 0, 0, 0⟩

/-- Charge for all moment powers, weighted products, and reduction products
before constructing any of them. Separate sums over atoms and degrees give
the same total as charging every pair. -/
def convolutionWork (c : Certificate n m) (p : Problem m) : ℕ :=
  let rootLength := c.bracket.poly.length
  let atoms := c.atomWork
  let degrees := p.degrees.foldl DegreeSums.addDegree ⟨0, 0⟩
  let reductions := c.moments.foldl (fun work reduction => work + reduction.convolutionWork rootLength)
    (atoms.reductions + c.normalization.convolutionWork rootLength)
  reductions + m * atoms.constant + degrees.linear * atoms.linear + degrees.quadratic * atoms.quadratic

private theorem vector_fold_project_sum {α β : Type*} {k : ℕ} (xs : Vector α k)
    (step : β → α → β) (init : β) (project : β → ℕ) (weight : α → ℕ)
    (update : ∀ b a, project (step b a) = project b + weight a) :
    project (xs.foldl step init) = project init + ∑ i : Fin k, weight (xs.get i) := by
  have mapped : xs.map weight = Vector.ofFn (fun i => weight (xs.get i)) := by
    ext i hi
    simp [Vector.get]
  calc
    _ = (xs.map weight).foldl (· + ·) (project init + 0) := by
      rw [Vector.foldl_map, Nat.add_zero]
      exact (Vector.foldl_hom project (fun b a => (update b a).symm)).symm
    _ = _ := by
      rw [Vector.foldl_assoc, ← Vector.sum_eq_foldl_nat, ← Vector.sum_toList,
        mapped, Vector.toList_ofFn, List.sum_ofFn]

private theorem atomWork_eq_sum (c : Certificate n m) (project : AtomWork → ℕ)
    (zero : project ⟨0, 0, 0, 0⟩ = 0)
    (add : ∀ a b, project (a.add b) = project a + project b) :
    project c.atomWork =
      ∑ j : Fin n, project ((c.atoms.get j).workCoefficients c.bracket.poly.length) := by
  unfold atomWork
  rw [vector_fold_project_sum c.atoms _ _ project _ (fun acc a => add acc (a.workCoefficients _)),
    zero, zero_add]

private theorem Atom.pairWork_eq (a : Atom) (rootLength degree : ℕ) :
    RationalPolynomial.powerConvolutionWork a.node.length degree +
      RationalPolynomial.convolutionWork a.mass.length (1 + degree * a.node.length) =
    (a.workCoefficients rootLength).constant + degree * (a.workCoefficients rootLength).linear +
      (degree * degree) * (a.workCoefficients rootLength).quadratic := by
  simp only [RationalPolynomial.powerConvolutionWork, RationalPolynomial.convolutionWork,
    Atom.workCoefficients]
  ring

/-- Factoring the degree-dependent charges preserves the full replay charge. -/
theorem convolutionWork_eq_pairwise (c : Certificate n m) (p : Problem m) :
    c.convolutionWork p =
      (∑ j : Fin n,
        ((c.atoms.get j).lower.convolutionWork c.bracket.poly.length +
          (c.atoms.get j).upper.convolutionWork c.bracket.poly.length +
          (c.atoms.get j).positive.convolutionWork c.bracket.poly.length)) +
      c.normalization.convolutionWork c.bracket.poly.length +
      (∑ i : Fin m, (c.moments.get i).convolutionWork c.bracket.poly.length) +
      ∑ i : Fin m, ∑ j : Fin n,
        (RationalPolynomial.powerConvolutionWork (c.node j).length (p.degree i) +
          RationalPolynomial.convolutionWork (c.mass j).length (1 + p.degree i * (c.node j).length)) := by
  have constantTotal := atomWork_eq_sum c AtomWork.constant rfl (fun _ _ => rfl)
  have linearTotal := atomWork_eq_sum c AtomWork.linear rfl (fun _ _ => rfl)
  have quadraticTotal := atomWork_eq_sum c AtomWork.quadratic rfl (fun _ _ => rfl)
  have supportTotal := atomWork_eq_sum c AtomWork.reductions rfl (fun _ _ => rfl)
  have linearDegrees := vector_fold_project_sum p.degrees DegreeSums.addDegree ⟨0, 0⟩
    DegreeSums.linear (fun d => d) (fun _ _ => rfl)
  have quadraticDegrees := vector_fold_project_sum p.degrees DegreeSums.addDegree ⟨0, 0⟩
    DegreeSums.quadratic (fun d => d * d) (fun _ _ => rfl)
  have momentReductions := vector_fold_project_sum c.moments
    (fun work reduction => work + reduction.convolutionWork c.bracket.poly.length)
    (c.atomWork.reductions + c.normalization.convolutionWork c.bracket.poly.length)
    (fun work => work) (fun reduction => reduction.convolutionWork c.bracket.poly.length) (fun _ _ => rfl)
  dsimp only at linearDegrees quadraticDegrees momentReductions
  rw [zero_add] at linearDegrees quadraticDegrees
  unfold convolutionWork
  dsimp only
  rw [momentReductions, supportTotal, constantTotal, linearTotal, quadraticTotal,
    linearDegrees, quadraticDegrees]
  simp only [node, mass]
  simp_rw [Atom.pairWork_eq (rootLength := c.bracket.poly.length), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    Atom.workCoefficients, Finset.sum_add_distrib, Problem.degree, add_assoc]

private def expansionsWithinLimits (c : Certificate n m) (limits : Limits) (p : Problem m) : Bool :=
  match p.degrees.toArray.max? with
  | none => true
  | some degree => c.atoms.all (fun atom => decide (atom.expansionLength degree ≤ limits.maxCoefficients))

private theorem expansionsWithinLimits_iff (c : Certificate n m) (limits : Limits) (p : Problem m) :
    c.expansionsWithinLimits limits p = true ↔
      ∀ (i : Fin m) (j : Fin n), (c.atoms.get j).expansionLength (p.degree i) ≤ limits.maxCoefficients := by
  unfold expansionsWithinLimits
  split
  · rename_i empty
    have size : m = 0 := by
      simpa using congrArg Array.size (Array.max?_eq_none_iff.mp empty)
    subst m
    simp
  · rename_i degree largest
    obtain ⟨member, maximal⟩ := Array.max?_eq_some_iff.mp largest
    obtain ⟨k, hk, equal⟩ := Array.mem_iff_getElem.mp member
    let iMax : Fin m := ⟨k, by simpa using hk⟩
    have attained : p.degree iMax = degree := equal
    have bounds (i : Fin m) : p.degree i ≤ degree :=
      maximal _ (Array.getElem_mem (i := i.val) (by simp))
    simp only [vector_all_eq_true, decide_eq_true_eq]
    constructor
    · intro admitted i j
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bounds i)) 1) _).trans
        (admitted j)
    · intro admitted j
      simpa only [attained] using admitted iMax j

/-- Check record sizes and the dense expansion bound using only lengths and
degrees. The scans are linear in the number of atoms and moments. An empty
mass is rejected because it cannot have strictly positive value. -/
def withinLimits (c : Certificate n m) (limits : Limits) (p : Problem m) : Bool :=
  decide (3 * n + 1 + m ≤ limits.maxClaims ∧ 1 ≤ limits.maxCoefficients) &&
    c.bracket.withinLimits limits && limits.allowsRat p.cutoff && limits.allowsRat p.scale &&
    (let rootLength := c.bracket.poly.length
     c.atoms.all (fun atom => atom.withinLimits limits rootLength) &&
       limits.allowsReduction rootLength c.normalization &&
       p.degrees.all (fun degree => decide (degree ≤ limits.maxDegree)) &&
       c.moments.all (limits.allowsReduction rootLength) &&
       c.expansionsWithinLimits limits p && decide (c.convolutionWork p ≤ limits.maxConvolutionWork))

private theorem withinLimits_iff (c : Certificate n m) (limits : Limits) (p : Problem m) :
    c.withinLimits limits p = true ↔
      3 * n + 1 + m ≤ limits.maxClaims ∧ 1 ≤ limits.maxCoefficients ∧
      c.bracket.withinLimits limits = true ∧ limits.allowsRat p.cutoff = true ∧
      limits.allowsRat p.scale = true ∧
      (∀ j : Fin n, (c.atoms.get j).withinLimits limits c.bracket.poly.length = true) ∧
      limits.allowsReduction c.bracket.poly.length c.normalization = true ∧
      (∀ i : Fin m, p.degree i ≤ limits.maxDegree) ∧
      (∀ i : Fin m, limits.allowsReduction c.bracket.poly.length (c.moments.get i) = true) ∧
      (∀ (i : Fin m) (j : Fin n), (c.atoms.get j).expansionLength (p.degree i) ≤ limits.maxCoefficients) ∧
      c.convolutionWork p ≤ limits.maxConvolutionWork := by
  simp only [withinLimits, Bool.and_eq_true, decide_eq_true_eq, vector_all_eq_true,
    expansionsWithinLimits_iff, Problem.degree, and_assoc]

theorem powerResidual_length_le {c : Certificate n m} {limits : Limits} {p : Problem m}
    (bounded : c.withinLimits limits p = true) (i : Fin m) :
    (c.powerResidual p i).length ≤ limits.maxCoefficients := by
  obtain ⟨_, one, _, _, _, _, _, _, _, expansions, _⟩ := (withinLimits_iff c limits p).mp bounded
  rw [powerResidual, RationalPolynomial.length_sub_eq_max]
  refine max_le (RationalPolynomial.length_sum_le _ _ ?_) one
  intro poly member
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
  exact (RationalPolynomial.length_mul_le _ _).trans
    ((Nat.add_le_add_left (RationalPolynomial.length_pow_le _ _) _).trans (expansions i j))

theorem convolutionWork_le {c : Certificate n m} {limits : Limits} {p : Problem m}
    (bounded : c.withinLimits limits p = true) : c.convolutionWork p ≤ limits.maxConvolutionWork := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, work⟩ := (withinLimits_iff c limits p).mp bounded
  exact work

private def massResidualChecked (c : Certificate n m) (bits : ℕ) :
    Option RationalPolynomial := do
  let total ← RationalPolynomial.sumChecked bits (List.ofFn c.mass)
  RationalPolynomial.subChecked bits total [1]

private theorem massResidualChecked_eq {c : Certificate n m} {bits : ℕ} {out : RationalPolynomial}
    (h : c.massResidualChecked bits = some out) : out = c.massResidual := by
  obtain ⟨total, summed, subtracted⟩ := Option.bind_eq_some_iff.mp h
  rw [RationalPolynomial.subChecked_eq subtracted, RationalPolynomial.sumChecked_eq summed,
    massResidual]

private def weightedStep (bits degree : ℕ) (atom : RationalPolynomial × RationalPolynomial)
    (acc : RationalPolynomial) : Option RationalPolynomial := do
  let powered ← RationalPolynomial.powChecked bits atom.2 degree
  let weighted ← RationalPolynomial.mulChecked bits atom.1 powered
  RationalPolynomial.addChecked bits weighted acc

private theorem weightedStep_eq {bits degree : ℕ} {atom : RationalPolynomial × RationalPolynomial}
    {acc out : RationalPolynomial} (h : weightedStep bits degree atom acc = some out) :
    out = RationalPolynomial.add (atom.1.mul (atom.2.pow degree)) acc := by
  obtain ⟨powered, ranPower, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨weighted, ranWeighted, ranAdd⟩ := Option.bind_eq_some_iff.mp rest
  rw [RationalPolynomial.addChecked_eq ranAdd, RationalPolynomial.mulChecked_eq ranWeighted,
    RationalPolynomial.powChecked_eq ranPower]

private def powerResidualChecked (c : Certificate n m) (bits : ℕ) (p : Problem m) (i : Fin m) :
    Option RationalPolynomial := do
  let target ← p.targetChecked bits (p.degree i)
  let total ← (List.ofFn (fun j => (c.mass j, c.node j))).foldrM (weightedStep bits (p.degree i)) []
  RationalPolynomial.subChecked bits total [target]

private theorem powerResidualChecked_eq {c : Certificate n m} {bits : ℕ} {p : Problem m}
    {i : Fin m} {out : RationalPolynomial} (h : c.powerResidualChecked bits p i = some out) :
    out = c.powerResidual p i := by
  obtain ⟨target, ranTarget, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨total, ranFold, ranSub⟩ := Option.bind_eq_some_iff.mp rest
  have summed := RationalPolynomial.foldrM_eq_foldr_of_some
    (fun atom acc => RationalPolynomial.add (atom.1.mul (atom.2.pow (p.degree i))) acc)
    (fun _ _ _ ran => weightedStep_eq ran) ranFold
  rw [← List.foldr_map, List.map_ofFn] at summed
  rw [RationalPolynomial.subChecked_eq ranSub, summed, Problem.targetChecked_eq ranTarget,
    powerResidual, RationalPolynomial.sum]
  rfl

private def checkComputed (c : Certificate n m) (limits : Limits) (result : Option RationalPolynomial)
    (relation : SelectedRoot.Relation) (reduction : Reduction) : Bool :=
  match result with
  | none => false
  | some poly => c.bracket.checkClaim limits poly relation reduction

private theorem checkedClaim_of_computed {c : Certificate n m} {limits : Limits}
    {result : Option RationalPolynomial} {relation : SelectedRoot.Relation} {reduction : Reduction}
    (h : c.checkComputed limits result relation reduction = true) :
    ∃ poly, result = some poly ∧ c.bracket.checkClaim limits poly relation reduction = true := by
  cases result with
  | none => contradiction
  | some poly => exact ⟨poly, rfl, h⟩

def check (c : Certificate n m) (limits : Limits) (p : Problem m) : Bool :=
  if c.withinLimits limits p then
    let bits := limits.maxCoefficientBits
    c.bracket.check limits && decide (0 < p.cutoff ∧ 0 < p.scale) &&
      (List.finRange n).all (fun j =>
        let atom := c.atoms.get j
        c.checkComputed limits (atom.node.subChecked bits [p.cutoff]) .nonneg atom.lower &&
        c.checkComputed limits (RationalPolynomial.subChecked bits [1] atom.node) .nonneg atom.upper &&
        c.bracket.checkClaim limits atom.mass .positive atom.positive) &&
      c.checkComputed limits (c.massResidualChecked bits) .eqZero c.normalization &&
      (List.finRange m).all (fun i =>
        c.checkComputed limits (c.powerResidualChecked bits p i) .eqZero (c.moments.get i))
  else false

private theorem value_massResidual (c : Certificate n m) (θ : ℝ) :
    value θ c.massResidual = (∑ j, value θ (c.mass j)) - 1 := by
  simp [massResidual, value, RationalPolynomial.eval_sub, RationalPolynomial.eval_sum,
    List.map_ofFn, List.sum_ofFn, RationalPolynomial.eval]

private theorem value_powerResidual (c : Certificate n m) (p : Problem m) (i : Fin m) (θ : ℝ) :
    value θ (c.powerResidual p i) =
      (∑ j, value θ (c.mass j) * value θ (c.node j) ^ p.degree i) - (p.target (p.degree i) : ℝ) := by
  simp [powerResidual, value, RationalPolynomial.eval_sub, RationalPolynomial.eval_sum,
    RationalPolynomial.eval_mul, RationalPolynomial.eval_pow, List.map_ofFn, List.sum_ofFn,
    RationalPolynomial.eval]

theorem check_sound {c : Certificate n m} {limits : Limits} {p : Problem m}
    (accepted : c.check limits p = true) :
    ∃ θ ∈ Ioo (c.bracket.lower : ℝ) (c.bracket.upper : ℝ),
      value θ c.bracket.poly = 0 ∧
      ExactLaw p (fun j => value θ (c.node j)) (fun j => value θ (c.mass j)) := by
  unfold check at accepted
  split at accepted <;> try contradiction
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  rcases accepted with ⟨⟨⟨⟨sectionChecked, _⟩, atoms⟩, total⟩, moments⟩
  obtain ⟨θ, inside, root⟩ := c.bracket.exists_root limits sectionChecked
  have closed : θ ∈ Icc (c.bracket.lower : ℝ) (c.bracket.upper : ℝ) :=
    ⟨inside.1.le, inside.2.le⟩
  refine ⟨θ, inside, root, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j
    obtain ⟨⟨low, high⟩, _⟩ := atoms j (List.mem_finRange j)
    obtain ⟨lower, lowerRan, low⟩ := checkedClaim_of_computed low
    obtain ⟨upper, upperRan, high⟩ := checkedClaim_of_computed high
    rw [RationalPolynomial.subChecked_eq lowerRan] at low
    rw [RationalPolynomial.subChecked_eq upperRan] at high
    have lo := c.bracket.checkClaim_sound limits _ .nonneg _ low closed root
    have hi := c.bracket.checkClaim_sound limits _ .nonneg _ high closed root
    change 0 ≤ value θ ((c.node j).sub [p.cutoff]) at lo
    change 0 ≤ value θ (RationalPolynomial.sub [1] (c.node j)) at hi
    simp [value, RationalPolynomial.eval_sub, RationalPolynomial.eval, sub_nonneg] at lo hi
    exact ⟨lo, hi⟩
  · intro j
    exact c.bracket.checkClaim_sound limits _ .positive _ (atoms j (List.mem_finRange j)).2 closed root
  · obtain ⟨residual, ran, checked⟩ := checkedClaim_of_computed total
    rw [massResidualChecked_eq ran] at checked
    have zero := c.bracket.checkClaim_sound limits _ .eqZero _ checked closed root
    change value θ c.massResidual = 0 at zero
    simpa only [value_massResidual, sub_eq_zero] using zero
  · intro i
    obtain ⟨residual, ran, checked⟩ := checkedClaim_of_computed (moments i (List.mem_finRange i))
    rw [powerResidualChecked_eq ran] at checked
    have zero := c.bracket.checkClaim_sound limits _ .eqZero _ checked closed root
    change value θ (c.powerResidual p i) = 0 at zero
    simpa only [value_powerResidual, sub_eq_zero] using zero

/-- A complete spectral cover and a physical deadline bind the checked
algebraic law to the existing Euler window theorem. -/
theorem exactFlow_window {c : Certificate n m} {limits : Limits} {p : Problem m}
    (accepted : c.check limits p = true)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (psd : L.PosSemidef)
    (h H : ℝ≥0) {rate : ℝ} (hrate : 0 < rate)
    (scale : (p.scale : ℝ) = (h : ℝ) * rate)
    (deadline : Real.exp (-((H : ℝ) * rate)) ≤ (p.cutoff : ℝ))
    (cover : ∀ i, psd.isHermitian.eigenvalues i = 0 ∨
      ∃ j, psd.isHermitian.eigenvalues i = (p.degree j : ℝ) * rate) :
    Max.LossRelative.implicitEuler L h ∈ convexHull ℝ (Max.LossRelative.exactFlow L '' Iic H) := by
  obtain ⟨θ, _, _, law⟩ := check_sound accepted
  let degrees := Finset.univ.image p.degree
  have covers (i : ι) : psd.isHermitian.eigenvalues i = 0 ∨
      ∃ d ∈ degrees, psd.isHermitian.eigenvalues i = (d : ℝ) * rate := by
    rcases cover i with zero | ⟨j, degree⟩
    · exact Or.inl zero
    · exact Or.inr ⟨p.degree j, Finset.mem_image_of_mem p.degree (Finset.mem_univ j), degree⟩
  refine Max.LossRelative.implicitEuler_mem_convexHull_exactFlow_of_power_moments
    psd h H hrate covers (fun j => value θ (c.node j)) (fun j => value θ (c.mass j))
    (fun j => ⟨deadline.trans (law.support j).1, (law.support j).2⟩)
    (fun j => (law.positive j).le) law.normalization ?_
  intro d hd
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
  rw [law.moments j, Problem.target]
  push_cast
  rw [scale, mul_right_comm (h : ℝ) rate, mul_assoc]

end Certificate

/-- info: 'Max.BackwardEulerSelectedRootMoments.Certificate.convolutionWork_eq_pairwise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.convolutionWork_eq_pairwise

/-- info: 'Max.BackwardEulerSelectedRootMoments.Certificate.check_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.check_sound

/-- info: 'Max.BackwardEulerSelectedRootMoments.Certificate.exactFlow_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.exactFlow_window

end Max.BackwardEulerSelectedRootMoments
