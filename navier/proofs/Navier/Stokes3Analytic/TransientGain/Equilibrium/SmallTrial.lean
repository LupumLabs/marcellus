import Navier.Stokes3Analytic.TransientGain.Equilibrium.Model
import Navier.Stokes3Analytic.TransientGain.Sensitivity

/-! A sparse projection of the archived cutoff-48 trial for certifying onset. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

/-- The 16 positive representatives of the largest 32 coefficient rows in
`equilibrium/trial_48.tsv`. The opposite rows carry the negated numerators. -/
private def smallTrialPositiveWords : Fin 16 → Mode × Mode :=
  ![(![0, 1, -4], ![-3282797939619960, 44881505756544648, 18700627398560270]),
    (![0, 1, 3], ![-15548900654217348, 30950701666156134, -17194834258975630]),
    (![0, 2, -1], ![-44765944592033920, -28175444246196948, -93918147487323160]),
    (![1, -1, 2], ![159111054090638112, 457132193700890760, 182054677137444660]),
    (![1, 0, -2], ![-52726557807936144, 82889207653824300, -65908197259920180]),
    (![1, 0, 5], ![-5242741160321640, 11512322901487410, 2621370580160820]),
    (![1, 1, 1], ![223431123671082240, -682366551529086000, 578699776704104400]),
    (![1, 2, -3], ![18610489412821800, -16308208305224064, -2611490272897460]),
    (![1, 3, 0], ![4239135679582620, -2119567839791310, -11798477377696620]),
    (![2, -1, 0], ![5283129653635260, 15849388960905780, -7528127188342680]),
    (![2, 0, 3], ![34064713936063062, -32495245335993750, -56774523226771770]),
    (![2, 1, -1], ![91112674076245934, -138763656960474840, 224290608780438270]),
    (![2, 3, -2], ![3220372618224942, -4066314441288210, -2114854557658170]),
    (![3, 0, 1], ![3513325641541164, -15803111418615540, -26349942311558730]),
    (![3, 1, 4], ![-4306636546121902, 2582820103137075, 6998768481004785]),
    (![4, 1, 2], ![-1085267496931362, 2112991184858220, 3665511497274960])]

private abbrev TrialIndex := Fin 16 × Bool

private def smallTrialModeAt (i : TrialIndex) : Mode :=
  if i.2 then (smallTrialPositiveWords i.1).1 else -(smallTrialPositiveWords i.1).1

private def smallTrialWordAt (i : TrialIndex) : Mode :=
  if i.2 then (smallTrialPositiveWords i.1).2 else -(smallTrialPositiveWords i.1).2

private def reflectIndex : TrialIndex ≃ TrialIndex where
  toFun i := (i.1, !i.2)
  invFun i := (i.1, !i.2)
  left_inv := by rintro ⟨i, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨i, b⟩; cases b <;> rfl

private theorem smallTrialModeAt_reflect (i : TrialIndex) :
    smallTrialModeAt (reflectIndex i) = -smallTrialModeAt i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [reflectIndex, smallTrialModeAt]

private theorem smallTrialWordAt_reflect (i : TrialIndex) :
    smallTrialWordAt (reflectIndex i) = -smallTrialWordAt i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [reflectIndex, smallTrialWordAt]

set_option maxRecDepth 4096 in
private theorem smallTrialModeAt_injective : Function.Injective smallTrialModeAt := by
  decide +kernel

def smallTrialSupport : Finset Mode := Finset.univ.image smallTrialModeAt

def smallTrialWords (l : Mode) : Mode := fun j =>
  ∑ i : TrialIndex, if smallTrialModeAt i = l then smallTrialWordAt i j else 0

def smallTrialDenominator : ℚ := 2 ^ 62

def smallTrial (l : Mode) : RationalRow := fun j =>
  (smallTrialWords l j : ℚ) / smallTrialDenominator

private theorem smallTrialWords_at_mode (i : TrialIndex) :
    smallTrialWords (smallTrialModeAt i) = smallTrialWordAt i := by
  funext j
  simp [smallTrialWords, smallTrialModeAt_injective.eq_iff]

theorem smallTrialWords_eq_zero {l : Mode} (hl : l ∉ smallTrialSupport) : smallTrialWords l = 0 := by
  funext j
  have h (i : TrialIndex) : smallTrialModeAt i ≠ l := fun hi =>
    hl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  simp [smallTrialWords, h]

theorem smallTrial_eq_zero {l : Mode} (hl : l ∉ smallTrialSupport) : smallTrial l = 0 := by
  funext j
  simp [smallTrial, smallTrialWords_eq_zero hl]

theorem smallTrialWords_neg (l : Mode) : smallTrialWords (-l) = -smallTrialWords l := by
  funext j
  change (∑ i : TrialIndex, if smallTrialModeAt i = -l then smallTrialWordAt i j else 0) =
    -(∑ i : TrialIndex, if smallTrialModeAt i = l then smallTrialWordAt i j else 0)
  rw [← reflectIndex.sum_comp, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : smallTrialModeAt i = l <;>
    simp [smallTrialModeAt_reflect, smallTrialWordAt_reflect, h]

theorem smallTrial_neg (l : Mode) : smallTrial (-l) = -smallTrial l := by
  funext j
  simp [smallTrial, smallTrialWords_neg, neg_div]

set_option maxRecDepth 4096 in
theorem smallTrialSupport_ne_zero {l : Mode} (hl : l ∈ smallTrialSupport) : l ≠ 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
  have h : ∀ i : TrialIndex, smallTrialModeAt i ≠ 0 := by decide +kernel
  exact h i

set_option maxRecDepth 4096 in
theorem smallTrialSupport_primitive {l : Mode} (hl : l ∈ smallTrialSupport) : PrimitiveMode l := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
  have h : ∀ i : TrialIndex, (-smallTrialModeAt i 0 + 5 * smallTrialModeAt i 1 +
      3 * smallTrialModeAt i 2) % 7 = 0 := by decide +kernel
  exact h i

set_option maxRecDepth 4096 in
theorem smallTrialWords_solenoidal (l : Mode) :
    rowDot (ordinaryNormal l) (smallTrialWords l) = 0 := by
  by_cases hl : l ∈ smallTrialSupport
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    rw [smallTrialWords_at_mode]
    have h : ∀ i : TrialIndex, rowDot (ordinaryNormal (smallTrialModeAt i))
        (smallTrialWordAt i) = 0 := by decide +kernel
    exact h i
  · simp [smallTrialWords_eq_zero hl, rowDot]

theorem smallTrial_solenoidal (l : Mode) :
    rowDot (fun j => (ordinaryNormal l j : ℚ)) (smallTrial l) = 0 := by
  simp only [rowDot, smallTrial, ← mul_div_assoc, ← Finset.sum_div, ← Int.cast_mul,
    ← Int.cast_sum]
  change (rowDot (R := ℤ) (ordinaryNormal l) (smallTrialWords l) : ℚ) / smallTrialDenominator = 0
  rw [smallTrialWords_solenoidal]
  simp

/-- Every mode from the force, trial diffusion, and quadratic trial convolution. -/
def smallResidualSupport : Finset Mode :=
  smallTrialSupport ∪ witnessSupport ∪
    (smallTrialSupport ×ˢ smallTrialSupport).image (fun p => p.1 + p.2)

def smallTrialFluxWords (l : Mode) : Mode := fun j =>
  ∑ m ∈ smallTrialSupport, rowDot (ordinaryNormal l) (smallTrialWords (l - m)) * smallTrialWords m j

/-- The viscous term less the force, with its factor `π²` removed. -/
def smallTrialAlphaQ (l : Mode) : RationalRow := fun j =>
  (rowDot (R := ℤ) (ordinaryNormal l) (ordinaryNormal l) : ℚ) *
    (smallTrial l j - seedAmplitudes l j) / 4500

/-- The projected steady convolution, with its factor `π` removed. -/
def smallTrialBetaQ (l : Mode) : RationalRow := fun j =>
  let d := ordinaryNormal l
  let flux := smallTrialFluxWords l
  ((flux j : ℚ) - (d j : ℚ) *
    ((rowDot (R := ℤ) d flux : ℚ) / (rowDot (R := ℤ) d d : ℚ))) / (15 * smallTrialDenominator ^ 2)

def smallResidualPiQ : ℚ := 314159265 / 100000000

def smallResidualQuantum : ℕ := 100000000

/-- A componentwise outward bound at a rational approximation to `π`. The
error of `π²` is bounded by `8 ⋅ 10⁻⁸`, and the error of `π` by `10⁻⁸`. -/
def smallResidualQuantized (l : Mode) (j : Fin 3) : ℕ :=
  let a := smallTrialAlphaQ l j
  let b := smallTrialBetaQ l j
  let p := smallResidualPiQ
  (⌈(↑smallResidualQuantum : ℚ) *
      (|p ^ 2 * a + p * b| + (8 * |a| + |b|) / 100000000)⌉ : ℤ).toNat

def smallTrialConvectionCoefficient : ℚ := convectionCoeffQ smallTrial witnessRows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem smallTrialConvectionCoefficient_gt : (1557 / 100000 : ℚ) < smallTrialConvectionCoefficient := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem convectionCovector_square :
    (63 / 20 : ℚ) ^ 2 * (∑ l ∈ witnessDifferences, ∑ j, (convectionRowQ l j) ^ 2) ≤
      (7 / 25 : ℚ) ^ 2 := by
  decide +kernel

/-! Evaluate the convolution using lists of Cartesian integers. The representation
avoids rebuilding and comparing function-valued finite sets during kernel reduction. -/

private abbrev Triple := ℤ × ℤ × ℤ

private def toTriple (l : Mode) : Triple := (l 0, l 1, l 2)

private def toMode (x : Triple) : Mode := ![x.1, x.2.1, x.2.2]

private theorem toMode_toTriple (l : Mode) : toMode (toTriple l) = l := by
  funext j
  fin_cases j <;> rfl

private theorem toTriple_toMode (x : Triple) : toTriple (toMode x) = x := by
  rcases x with ⟨x, y, z⟩
  rfl

private theorem toTriple_injective : Function.Injective toTriple :=
  Function.LeftInverse.injective toMode_toTriple

private def tripleAdd (x y : Triple) : Triple :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

private def tripleDot (x y : Triple) : ℤ := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

private def tripleScale (c : ℤ) (x : Triple) : Triple := (c * x.1, c * x.2.1, c * x.2.2)

private def tripleNormal (x : Triple) : Triple := (15 * x.1, 10 * x.2.1, 6 * x.2.2)

private theorem tripleAdd_eq (l m : Mode) : tripleAdd (toTriple l) (toTriple m) = toTriple (l + m) := rfl

private theorem tripleDot_eq (l m : Mode) : tripleDot (toTriple l) (toTriple m) = rowDot l m := by
  simp [rowDot, tripleDot, toTriple, Fin.sum_univ_three, add_assoc]

private theorem tripleNormal_eq (l : Mode) : tripleNormal (toTriple l) = toTriple (ordinaryNormal l) := rfl

private def trialIndices : List TrialIndex := (List.finRange 16).flatMap fun i => [(i, true), (i, false)]

private theorem mem_trialIndices (i : TrialIndex) : i ∈ trialIndices := by
  rcases i with ⟨i, b⟩
  apply List.mem_flatMap.mpr ⟨i, List.mem_finRange _, ?_⟩
  cases b <;> simp

private theorem trialIndices_toFinset : trialIndices.toFinset = Finset.univ := by
  ext i
  simp [mem_trialIndices]

private theorem trialIndices_nodup : trialIndices.Nodup := by decide +kernel

private def trialEntries : List (Triple × Triple) :=
  trialIndices.map fun i => (toTriple (smallTrialModeAt i), toTriple (smallTrialWordAt i))

private def seedEntries : List (Triple × Triple) :=
  (List.finRange 7).map fun i => (toTriple (witnessModes i), toTriple (seedNumeratorAt i))

private def trialLookup (l : Triple) : Triple := (trialEntries.lookup l).getD (0, 0, 0)

private def seedLookup (l : Triple) : Triple := (seedEntries.lookup l).getD (0, 0, 0)

set_option maxRecDepth 4096 in
private theorem trialLookup_eq (l : Mode) : trialLookup (toTriple l) = toTriple (smallTrialWords l) := by
  by_cases hl : l ∈ smallTrialSupport
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    rw [smallTrialWords_at_mode]
    have h : ∀ i : TrialIndex, trialLookup (toTriple (smallTrialModeAt i)) =
        toTriple (smallTrialWordAt i) := by decide +kernel
    exact h i
  · have hnone : trialEntries.lookup (toTriple l) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      simp only [bne_iff_ne, ne_eq, toTriple_injective.eq_iff]
      rintro rfl
      exact hl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [trialLookup, hnone, smallTrialWords_eq_zero hl]
    rfl

set_option maxRecDepth 4096 in
private theorem seedLookup_eq (l : Mode) : seedLookup (toTriple l) = toTriple (seedNumerator l) := by
  by_cases hl : l ∈ witnessSupport
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    have h : ∀ i : Fin 7, seedLookup (toTriple (witnessModes i)) =
        toTriple (seedNumerator (witnessModes i)) := by decide +kernel
    exact h i
  · have hnone : seedEntries.lookup (toTriple l) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      simp only [bne_iff_ne, ne_eq, toTriple_injective.eq_iff]
      rintro rfl
      exact hl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [seedLookup, hnone, seedNumerator_eq_zero hl]
    rfl

private def convolutionPairs : List (Triple × Triple × Triple) :=
  trialEntries.flatMap fun p => trialEntries.map fun q => (tripleAdd p.1 q.1, p.2, q.2)

private def addFlux (d l : Triple) (acc : Triple) (p : Triple × Triple × Triple) : Triple :=
  if p.1 = l then tripleAdd acc (tripleScale (tripleDot d p.2.1) p.2.2) else acc

private def tripleFlux (d l : Triple) : Triple := convolutionPairs.foldl (addFlux d l) (0, 0, 0)

private theorem foldFlux_component (d l : Triple) (j : Fin 3)
    (ps : List (Triple × Triple × Triple)) (acc : Triple) :
    toMode (ps.foldl (addFlux d l) acc) j = toMode acc j +
      (ps.map fun p => if p.1 = l then tripleDot d p.2.1 * toMode p.2.2 j else 0).sum := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, addFlux]
    split_ifs with hp
    · have h (x y : Triple) (c : ℤ) :
          toMode (tripleAdd x (tripleScale c y)) j = toMode x j + c * toMode y j := by
        fin_cases j <;> rfl
      rw [h, add_assoc]
    · simp

private theorem list_sum_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → ℤ) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem tripleFlux_eq (l : Mode) :
    tripleFlux (tripleNormal (toTriple l)) (toTriple l) = toTriple (smallTrialFluxWords l) := by
  apply (Function.LeftInverse.injective toTriple_toMode)
  funext j
  rw [toMode_toTriple, tripleFlux, foldFlux_component, show toMode (0, 0, 0) j = 0 from
      (by fin_cases j <;> rfl), zero_add, convolutionPairs, list_sum_flatMap]
  simp only [trialEntries, List.map_map, Function.comp_def]
  simp_rw [← List.sum_toFinset _ trialIndices_nodup, trialIndices_toFinset]
  simp only [tripleNormal_eq, tripleAdd_eq, tripleDot_eq, toTriple_injective.eq_iff, toMode_toTriple]
  rw [Finset.sum_comm, smallTrialFluxWords, smallTrialSupport,
    Finset.sum_image smallTrialModeAt_injective.injOn]
  apply Finset.sum_congr rfl
  intro m _
  rw [smallTrialWords_at_mode]
  simp only [smallTrialWords, rowDot, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h : smallTrialModeAt i + smallTrialModeAt m = l ↔ smallTrialModeAt i = l - smallTrialModeAt m :=
    eq_sub_iff_add_eq.symm
  by_cases h' : smallTrialModeAt i = l - smallTrialModeAt m <;> simp [h, h']

private def quantaFromWords (d f df dd a u : ℤ) : ℕ :=
  let α := (dd : ℚ) * (a / smallTrialDenominator - u / 400) / 4500
  let β := ((f : ℚ) - d * ((df : ℚ) / dd)) / (15 * smallTrialDenominator ^ 2)
  let p := smallResidualPiQ
  (⌈(↑smallResidualQuantum : ℚ) *
      (|p ^ 2 * α + p * β| + (8 * |α| + |β|) / 100000000)⌉ : ℤ).toNat

private def reflectedSquareSum (l : Triple) : ℕ :=
  let d := tripleNormal l
  let f := tripleFlux d l
  let a := trialLookup l
  let u := seedLookup l
  let df := tripleDot d f
  let dd := tripleDot d d
  (quantaFromWords d.1 f.1 df dd a.1 u.1) ^ 2 +
  (quantaFromWords d.2.1 f.2.1 df dd a.2.1 u.2.1) ^ 2 +
  (quantaFromWords d.2.2 f.2.2 df dd a.2.2 u.2.2) ^ 2

private theorem reflectedSquareSum_eq (l : Mode) :
    reflectedSquareSum (toTriple l) = ∑ j, (smallResidualQuantized l j) ^ 2 := by
  simp only [reflectedSquareSum, tripleFlux_eq]
  simp only [tripleNormal_eq, trialLookup_eq, seedLookup_eq, tripleDot_eq, Fin.sum_univ_three]
  rfl

private def outputModes : List Triple :=
  ((trialEntries.map Prod.fst) ++ (seedEntries.map Prod.fst) ++
    (convolutionPairs.map Prod.fst)).eraseDups

private theorem mem_outputModes {l : Mode} : toTriple l ∈ outputModes ↔ l ∈ smallResidualSupport := by
  have htrial : toTriple l ∈ trialEntries.map Prod.fst ↔ l ∈ smallTrialSupport := by
    simp [trialEntries, smallTrialSupport, mem_trialIndices, toTriple_injective.eq_iff]
  have hseed : toTriple l ∈ seedEntries.map Prod.fst ↔ l ∈ witnessSupport := by
    simp [seedEntries, witnessSupport, List.mem_finRange, toTriple_injective.eq_iff]
  have hpairs : toTriple l ∈ convolutionPairs.map Prod.fst ↔
      l ∈ (smallTrialSupport ×ˢ smallTrialSupport).image (fun p => p.1 + p.2) := by
    simp only [convolutionPairs, trialEntries, List.map_flatMap, List.flatMap_map, List.map_map,
      Function.comp_apply, List.mem_flatMap, List.mem_map, tripleAdd_eq, toTriple_injective.eq_iff,
      mem_trialIndices, true_and, Finset.mem_image, Finset.mem_product, smallTrialSupport,
      Finset.mem_univ, Prod.exists]
    constructor
    · rintro ⟨i, b, j, c, rfl⟩
      exact ⟨_, _, ⟨⟨i, b, rfl⟩, ⟨j, c, rfl⟩⟩, rfl⟩
    · rintro ⟨_, _, ⟨⟨i, b, rfl⟩, ⟨j, c, rfl⟩⟩, rfl⟩
      exact ⟨i, b, j, c, rfl⟩
  simp only [outputModes, List.mem_eraseDups, List.mem_append, htrial, hseed, hpairs,
    smallResidualSupport, Finset.mem_union]

private theorem sum_toFinset_le_list (xs : List Mode) (f : Mode → ℕ) :
    ∑ x ∈ xs.toFinset, f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      omega
    · rw [Finset.sum_insert ha]
      omega

private theorem smallResidualQuantized_sum_le_reflected :
    (∑ l ∈ smallResidualSupport, ∑ j, (smallResidualQuantized l j) ^ 2) ≤
      (outputModes.map reflectedSquareSum).sum := by
  have hs : smallResidualSupport = (outputModes.map toMode).toFinset := by
    ext l
    rw [← mem_outputModes, List.mem_toFinset, List.mem_map]
    constructor
    · intro hl
      exact ⟨toTriple l, hl, toMode_toTriple l⟩
    · rintro ⟨p, hp, rfl⟩
      simpa only [toTriple_toMode] using hp
  rw [hs]
  refine (sum_toFinset_le_list _ _).trans_eq ?_
  simp only [List.map_map, Function.comp_def, ← reflectedSquareSum_eq, toTriple_toMode]

/-! Bound the four consecutive blocks separately to release each kernel reduction's cache. -/

private def reflectedSum (ls : List Triple) : ℕ := (ls.map reflectedSquareSum).sum

private theorem reflectedSum_split (ls : List Triple) (n : ℕ) :
    reflectedSum ls = reflectedSum (ls.take n) + reflectedSum (ls.drop n) := by
  simp only [reflectedSum, ← List.sum_append, ← List.map_append, List.take_append_drop]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem reflectedSum_first : reflectedSum (outputModes.take 44) ≤ 323000000000 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem reflectedSum_second :
    reflectedSum ((outputModes.drop 44).take 44) ≤ 1700000000000 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem reflectedSum_third :
    reflectedSum (((outputModes.drop 44).drop 44).take 44) ≤ 597000000000 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem reflectedSum_last :
    reflectedSum (((outputModes.drop 44).drop 44).drop 44) ≤ 71000000000 := by
  decide +kernel

/-- Complete outward residual bound for the 32-row trial. -/
theorem smallResidualQuantized_sum_le :
    (∑ l ∈ smallResidualSupport, ∑ j, (smallResidualQuantized l j) ^ 2) ≤ (1700000 : ℕ) ^ 2 := by
  apply smallResidualQuantized_sum_le_reflected.trans
  change reflectedSum outputModes ≤ _
  rw [reflectedSum_split outputModes 44, reflectedSum_split (outputModes.drop 44) 44,
    reflectedSum_split ((outputModes.drop 44).drop 44) 44]
  have h₁ := reflectedSum_first
  have h₂ := reflectedSum_second
  have h₃ := reflectedSum_third
  have h₄ := reflectedSum_last
  omega

end Navier.Stokes3Analytic.TransientGain
