import Max.Remeshing.CoalescingOwnership
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Prod

/-! Physical parent membership and exact height fibers of the grid ownership controls. -/

namespace Max.CoalescingOwnership

open Aeneas Aeneas.Std Result Set MaxCoalescingOwnershipSource

set_option autoImplicit false

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def shearReference : Set Point :=
  Icc (-1 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)

def currentHeight (x : ℝ) : ℝ := x ^ 2

def fieldHeight (profile : ShearProfile) (x : ℝ) : ℝ := currentHeight x + shearGap profile x

def shearChart (height : ℝ → ℝ) (q : Point) : Point :=
  (q.1, q.2.1, height q.1 + q.2.2)

def shearInverse (height : ℝ → ℝ) (p : Point) : Point :=
  (p.1, p.2.1, p.2.2 - height p.1)

@[simp] theorem shear_inverse_chart (height : ℝ → ℝ) (q : Point) :
    shearInverse height (shearChart height q) = q := by
  rcases q with ⟨x, y, s⟩
  simp [shearInverse, shearChart]

@[simp] theorem shear_chart_inverse (height : ℝ → ℝ) (p : Point) :
    shearChart height (shearInverse height p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [shearInverse, shearChart]

def shearOverlap (profile : ShearProfile) : Set Point :=
  (shearChart currentHeight '' shearReference) ∩ (shearChart (fieldHeight profile) '' shearReference)

def shearLower (profile : ShearProfile) (x : ℝ) : ℝ :=
  max (currentHeight x) (fieldHeight profile x)

def shearUpper (profile : ShearProfile) (x : ℝ) : ℝ :=
  min (currentHeight x + 1) (fieldHeight profile x + 1)

private theorem shear_mem_image (height : ℝ → ℝ) (p : Point) :
    p ∈ shearChart height '' shearReference ↔ shearInverse height p ∈ shearReference := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨shearInverse height p, hp, shear_chart_inverse height p⟩

/-- The true shear interval retains the strict lower and weak upper face rules. -/
theorem shear_overlap_iff (profile : ShearProfile) (p : Point) :
    p ∈ shearOverlap profile ↔ p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      p.2.2 ∈ Ioc (shearLower profile p.1) (shearUpper profile p.1) := by
  rw [shearOverlap, mem_inter_iff, shear_mem_image currentHeight, shear_mem_image (fieldHeight profile)]
  rcases p with ⟨x, y, z⟩
  simp only [shearReference, shearInverse, mem_prod, mem_Ioc, shearLower, shearUpper,
    max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hx, hy, hs0, hs1⟩, ⟨_, _, ht0, ht1⟩⟩
    exact ⟨hx, hy, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨hx, hy, ⟨hs0, ht0⟩, hs1, ht1⟩
    exact ⟨⟨hx, hy, by linarith, by linarith⟩, ⟨hx, hy, by linarith, by linarith⟩⟩

theorem shear_overlap_inverses {profile : ShearProfile} {p : Point}
    (hp : p ∈ shearOverlap profile) :
    shearInverse currentHeight p ∈ shearReference ∧
      shearInverse (fieldHeight profile) p ∈ shearReference ∧
      shearChart currentHeight (shearInverse currentHeight p) = p ∧
      shearChart (fieldHeight profile) (shearInverse (fieldHeight profile) p) = p :=
  ⟨(shear_mem_image currentHeight p).mp hp.1, (shear_mem_image (fieldHeight profile) p).mp hp.2,
    shear_chart_inverse currentHeight p, shear_chart_inverse (fieldHeight profile) p⟩

theorem shear_touch_center (y z : ℝ) :
    (0, y, z) ∈ shearOverlap .Touch ↔ y ∈ Ioc (0 : ℝ) 1 ∧ z ∈ Ioc (0 : ℝ) 1 := by
  rw [shear_overlap_iff]
  norm_num [shearLower, shearUpper, fieldHeight, currentHeight, shearGap, shearEpsilon]

theorem shear_touch_endpoint_empty (x y z : ℝ) (hx : x = -1 ∨ x = 1) :
    (x, y, z) ∉ shearOverlap .Touch := by
  rw [shear_overlap_iff]
  rcases hx with rfl | rfl <;>
    norm_num [shearLower, shearUpper, fieldHeight, currentHeight, shearGap, shearEpsilon]

def shearStratumFiber (profile : ShearProfile) (x : ℝ) : ShearStratum → Set ℝ
  | .Outside => ∅
  | .Positive => Ioc (fieldHeight profile x) (currentHeight x + 1)
  | .Negative => Ioc (currentHeight x) (fieldHeight profile x + 1)
  | .LeftCrossing | .RightCrossing | .DoubleTouch => Ioc (currentHeight x) (currentHeight x + 1)

private theorem shear_fiber_nonneg (profile : ShearProfile) (x y z : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hg : 0 ≤ shearGap profile x) :
    (x, y, z) ∈ shearOverlap profile ↔ y ∈ Ioc (0 : ℝ) 1 ∧
      z ∈ Ioc (fieldHeight profile x) (currentHeight x + 1) := by
  have height : currentHeight x ≤ fieldHeight profile x := by unfold fieldHeight; linarith
  have ceiling : currentHeight x + 1 ≤ fieldHeight profile x + 1 := by linarith
  simp only [shear_overlap_iff, shearLower, shearUpper, hx, max_eq_right height,
    min_eq_left ceiling, true_and]

private theorem shear_fiber_zero (profile : ShearProfile) (x y z : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hg : shearGap profile x = 0) :
    (x, y, z) ∈ shearOverlap profile ↔ y ∈ Ioc (0 : ℝ) 1 ∧
      z ∈ Ioc (currentHeight x) (currentHeight x + 1) := by
  simpa [fieldHeight, hg] using shear_fiber_nonneg profile x y z hx hg.ge

theorem shear_stratum_fiber (profile : ShearProfile) (x y z : ℝ) (stratum : ShearStratum)
    (h : ShearStratumAt profile x stratum) :
    (x, y, z) ∈ shearOverlap profile ↔
      y ∈ Ioc (0 : ℝ) 1 ∧ z ∈ shearStratumFiber profile x stratum := by
  cases stratum with
  | Outside =>
    rw [shear_overlap_iff]
    simp only [shearStratumFiber, notMem_empty, and_false, iff_false]
    intro hs
    rcases h with left | right
    · exact (not_le_of_gt left) hs.1.1
    · exact (not_le_of_gt right) hs.1.2
  | Positive =>
    exact shear_fiber_nonneg profile x y z ⟨h.1, h.2.1⟩ h.2.2.le
  | Negative =>
    have hx : x ∈ Icc (-1 : ℝ) 1 := ⟨h.1, h.2.1⟩
    have hgap : shearGap profile x < 0 := h.2.2
    have height : fieldHeight profile x ≤ currentHeight x := by unfold fieldHeight; linarith
    have ceiling : fieldHeight profile x + 1 ≤ currentHeight x + 1 := by linarith
    simp only [shear_overlap_iff, shearStratumFiber, shearLower, shearUpper, hx,
      max_eq_left height, min_eq_right ceiling, true_and]
  | LeftCrossing =>
    rcases h with ⟨rfl, rfl⟩
    exact shear_fiber_zero .Split (-1 / 2) y z (by norm_num) (by norm_num [shearGap, shearEpsilon])
  | RightCrossing =>
    rcases h with ⟨rfl, rfl⟩
    exact shear_fiber_zero .Split (1 / 2) y z (by norm_num) (by norm_num [shearGap, shearEpsilon])
  | DoubleTouch =>
    rcases h with ⟨rfl, rfl⟩
    exact shear_fiber_zero .Touch 0 y z (by norm_num) (by norm_num [shearGap, shearEpsilon])

theorem classify_shear_physical (profile : ShearProfile) (x : I16) (y z : ℝ)
    (stratum : ShearStratum) (h : classify_shear profile x = ok stratum) :
    (decodeTick x, y, z) ∈ shearOverlap profile ↔
      y ∈ Ioc (0 : ℝ) 1 ∧ z ∈ shearStratumFiber profile (decodeTick x) stratum :=
  shear_stratum_fiber profile (decodeTick x) y z stratum ((classify_shear_iff profile x stratum).mp h)

/-- The current inverse gives an admitted reference point with the wrong field image. -/
theorem shear_wrong_inverse_in_range :
    let p : Point := (0, 1, 1 / 2)
    p ∈ shearOverlap .Split ∧
      shearInverse currentHeight p ∈ shearReference ∧
      shearInverse (fieldHeight .Split) p ∈ shearReference ∧
      shearChart (fieldHeight .Split) (shearInverse currentHeight p) = (0, 1, 1 / 4) := by
  dsimp
  rw [shear_overlap_iff]
  norm_num [shearReference, shearChart, shearInverse, shearLower, shearUpper, fieldHeight,
    currentHeight, shearGap, shearEpsilon, mem_prod, mem_Icc, mem_Ioc]

def foldCurrent : Set Point :=
  Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1)

def foldReference : Set Point :=
  Ioc (-1 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)

def foldChart (q : Point) : Point :=
  (q.1 ^ 2 + foldLambda * q.2.2, q.2.1, -q.1)

def foldInverse (p : Point) : Point :=
  (-p.2.2, p.2.1, (p.1 - p.2.2 ^ 2) / foldLambda)

@[simp] theorem fold_inverse_chart (q : Point) : foldInverse (foldChart q) = q := by
  rcases q with ⟨u, v, t⟩
  simp only [foldInverse, foldChart, Prod.mk.injEq, neg_neg, neg_sq, true_and]
  unfold foldLambda
  ring

@[simp] theorem fold_chart_inverse (p : Point) : foldChart (foldInverse p) = p := by
  rcases p with ⟨x, y, z⟩
  simp only [foldInverse, foldChart, Prod.mk.injEq, neg_neg, neg_sq, and_true]
  unfold foldLambda
  ring

def foldOverlap : Set Point := foldCurrent ∩ (foldChart '' foldReference)

private theorem fold_mem_image (p : Point) :
    p ∈ foldChart '' foldReference ↔ foldInverse p ∈ foldReference := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨foldInverse p, hp, fold_chart_inverse p⟩

theorem fold_overlap_inverses {p : Point} (hp : p ∈ foldOverlap) :
    p ∈ foldCurrent ∧ foldInverse p ∈ foldReference ∧ foldChart (foldInverse p) = p :=
  ⟨hp.1, (fold_mem_image p).mp hp.2, fold_chart_inverse p⟩

/-- The two inverse memberships reduce to the intrinsic signed inequalities. -/
theorem fold_overlap_iff (p : Point) :
    p ∈ foldOverlap ↔ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ FoldMember p.1 p.2.2 := by
  rw [foldOverlap, mem_inter_iff, fold_mem_image]
  rcases p with ⟨x, y, z⟩
  simp only [foldCurrent, foldReference, foldInverse, mem_prod, mem_Ioc, FoldMember, foldLambda]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, hy, _⟩, ⟨_, _, ht0, ht1⟩⟩
    exact ⟨hy, hx0, hx1, by linarith, by linarith⟩
  · rintro ⟨hy, hx0, hx1, hlow, hup⟩
    have hz : -1 < z ∧ z < 1 := by
      have square : z ^ 2 < (1 : ℝ) ^ 2 := by simpa using hup.trans_le hx1
      exact abs_lt_of_sq_lt_sq' square zero_le_one
    exact ⟨⟨⟨hx0, hx1⟩, hy, hz.1, hz.2.le⟩, ⟨⟨by linarith, by linarith⟩, hy,
      by linarith, by linarith⟩⟩

theorem fold_connected_fiber {x z : ℝ} (hx0 : 0 < x) (hx : x ≤ foldLambda) :
    FoldMember x z ↔ z ∈ Ioo (-Real.sqrt x) (Real.sqrt x) := by
  have hOuter : z ^ 2 < x ↔ z ∈ Ioo (-Real.sqrt x) (Real.sqrt x) := by
    calc
      _ ↔ z ^ 2 < (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hx0.le]
      _ ↔ _ := by rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg x), abs_lt, mem_Ioo]
  have hx1 : x ≤ 1 := hx.trans (by norm_num [foldLambda])
  have hInner : x - foldLambda ≤ z ^ 2 :=
    (sub_nonpos.mpr hx).trans (sq_nonneg z)
  simp [FoldMember, hx0, hx1, hInner, hOuter]

theorem fold_split_fiber {x z : ℝ} (hx : foldLambda < x) (hx1 : x ≤ 1) :
    FoldMember x z ↔
      z ∈ Ioc (-Real.sqrt x) (-Real.sqrt (x - foldLambda)) ∨
      z ∈ Ico (Real.sqrt (x - foldLambda)) (Real.sqrt x) := by
  have hx0 : 0 < x := (by norm_num [foldLambda] : 0 < foldLambda).trans hx
  have hgap : 0 < x - foldLambda := sub_pos.mpr hx
  have hOuter : z ^ 2 < x ↔ -Real.sqrt x < z ∧ z < Real.sqrt x := by
    calc
      _ ↔ z ^ 2 < (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hx0.le]
      _ ↔ _ := by rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg x), abs_lt]
  have hInner : x - foldLambda ≤ z ^ 2 ↔
      z ≤ -Real.sqrt (x - foldLambda) ∨ Real.sqrt (x - foldLambda) ≤ z := by
    calc
      _ ↔ (Real.sqrt (x - foldLambda)) ^ 2 ≤ z ^ 2 := by rw [Real.sq_sqrt hgap.le]
      _ ↔ _ := by
        rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), le_abs]
        have neg : Real.sqrt (x - foldLambda) ≤ -z ↔ z ≤ -Real.sqrt (x - foldLambda) := by
          constructor <;> intro h <;> linarith
        rw [neg, or_comm]
  have rootPos := Real.sqrt_pos.mpr hgap
  simp only [FoldMember, hx0, hx1, true_and, hOuter, hInner, mem_Ioc, mem_Ico]
  constructor
  · rintro ⟨hl | hr, hlo, hup⟩
    · exact Or.inl ⟨hlo, hl⟩
    · exact Or.inr ⟨hr, hup⟩
  · rintro (⟨hlo, hl⟩ | ⟨hr, hup⟩)
    · exact ⟨Or.inl hl, hlo, by linarith [Real.sqrt_nonneg x]⟩
    · exact ⟨Or.inr hr, by linarith [Real.sqrt_nonneg x], hup⟩

/-- The branch convention gives exactly one label at every real fiber point. -/
theorem fold_owner_unique (x z : ℝ) : ∃! owner, FoldOwnerAt x z owner := by
  by_cases member : FoldMember x z
  · by_cases merged : x ≤ foldLambda
    · refine ⟨.Connected, ⟨member, merged⟩, ?_⟩
      intro o ho
      cases o <;> simp [FoldOwnerAt, member, merged, not_lt_of_ge merged] at ho ⊢
    · have split := lt_of_not_ge merged
      by_cases negative : z < 0
      · refine ⟨.Lower, ⟨member, split, negative⟩, ?_⟩
        intro o ho
        cases o <;> simp [FoldOwnerAt, member, merged, negative, not_lt_of_ge negative.le] at ho ⊢
      · have positive : 0 < z := by
          have hgap := member.2.2.1
          by_contra h
          have zero : z = 0 := le_antisymm (le_of_not_gt h) (le_of_not_gt negative)
          simp [zero] at hgap
          linarith
        refine ⟨.Upper, ⟨member, split, positive⟩, ?_⟩
        intro o ho
        cases o <;> simp [FoldOwnerAt, member, merged, negative, positive] at ho ⊢
  · refine ⟨.Outside, member, ?_⟩
    intro o ho
    cases o <;> simp [FoldOwnerAt, member] at ho ⊢

theorem fold_join_owned (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) :
    (foldLambda, y, 0) ∈ foldOverlap ∧ FoldOwnerAt foldLambda 0 .Connected := by
  rw [fold_overlap_iff]
  norm_num [hy, FoldOwnerAt, FoldMember, foldLambda]

theorem fold_gap_outside (x y z : ℝ) (gap : z ^ 2 < x - foldLambda) :
    (x, y, z) ∉ foldOverlap := by
  rw [fold_overlap_iff]
  exact fun h => (not_le_of_gt gap) h.2.2.2.1

/-- With y admitted, the captured label describes the true physical overlap. -/
theorem classify_fold_physical_iff (x z : I16) (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) (owner : FoldOwner) :
    classify_fold x z = ok owner ↔
      match owner with
      | .Outside => (decodeTick x, y, decodeTick z) ∉ foldOverlap
      | .Connected => (decodeTick x, y, decodeTick z) ∈ foldOverlap ∧ decodeTick x ≤ foldLambda
      | .Lower => (decodeTick x, y, decodeTick z) ∈ foldOverlap ∧ foldLambda < decodeTick x ∧ decodeTick z < 0
      | .Upper => (decodeTick x, y, decodeTick z) ∈ foldOverlap ∧ foldLambda < decodeTick x ∧ 0 < decodeTick z := by
  cases owner <;> simp [classify_fold_iff, FoldOwnerAt, fold_overlap_iff, hy]

theorem classify_fold_physical_owner (x z : I16) (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) :
    (decodeTick x, y, decodeTick z) ∈ foldOverlap ↔
      ∃! owner, owner ≠ FoldOwner.Outside ∧ classify_fold x z = ok owner := by
  constructor
  · intro member
    obtain ⟨owner, run⟩ := classify_fold_total x z
    have owned : owner ≠ .Outside := by
      rintro rfl
      exact (classify_fold_physical_iff x z y hy .Outside).mp run member
    refine ⟨owner, ⟨owned, run⟩, ?_⟩
    intro other h
    exact Result.ok.inj (h.2.symm.trans run)
  · rintro ⟨owner, ⟨owned, run⟩, _⟩
    have h := (classify_fold_physical_iff x z y hy owner).mp run
    cases owner
    · exact False.elim (owned rfl)
    · exact h.1
    · exact h.1
    · exact h.1

end

end Max.CoalescingOwnership

/-- info: 'Max.CoalescingOwnership.classify_shear_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.classify_shear_physical

/-- info: 'Max.CoalescingOwnership.classify_fold_physical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.classify_fold_physical_iff

/-- info: 'Max.CoalescingOwnership.classify_fold_physical_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.classify_fold_physical_owner
