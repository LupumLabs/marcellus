import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Planar completion for two complete rows on six cyclically ordered terminals. The first
measured position is zero and the second is at distance one, two, or three
after normalizing the cyclic order. The result concerns completed responses
with the weak signed circular-minor inequalities. The physical realization
theorem for those responses is external to this development. -/

namespace Max.PartialPlanarTerminalCompletion

open scoped BigOperators

set_option autoImplicit false

abbrev Terminal := Fin 6
abbrev BoundaryMatrix (K : Type*) := Terminal → Terminal → K

inductive Separation
  | adjacent
  | distanceTwo
  | opposite
  deriving DecidableEq

def Separation.second : Separation → Terminal
  | .adjacent => 1
  | .distanceTwo => 2
  | .opposite => 3

theorem Separation.second_pos (s : Separation) : 0 < s.second := by
  cases s <;> decide

def Separation.hidden (s : Separation) (i : Terminal) : Prop :=
  i ≠ 0 ∧ i ≠ s.second

/-- Both open arcs are directed from the first measured terminal to the second. -/
def Separation.earlier (s : Separation) (i j : Terminal) : Prop :=
  (0 < i ∧ i < j ∧ j < s.second) ∨ (s.second < j ∧ j < i)

instance (s : Separation) (i j : Terminal) : Decidable (s.earlier i j) :=
  inferInstanceAs (Decidable ((0 < i ∧ i < j ∧ j < s.second) ∨
    (s.second < j ∧ j < i)))

private theorem earlier_hidden {s : Separation} {i j : Terminal} (h : s.earlier i j) :
    s.hidden i ∧ s.hidden j := by
  rcases h with ⟨hi, hij, hj⟩ | ⟨hj, hji⟩
  · exact ⟨⟨(ne_of_lt hi).symm, ne_of_lt (hij.trans hj)⟩,
      ⟨(ne_of_lt (hi.trans hij)).symm, ne_of_lt hj⟩⟩
  · exact ⟨⟨(ne_of_lt (s.second_pos.trans (hj.trans hji))).symm, (ne_of_lt (hj.trans hji)).symm⟩,
      ⟨(ne_of_lt (s.second_pos.trans hj)).symm, (ne_of_lt hj).symm⟩⟩

/-- Common mutual magnitude and the two measured-to-hidden magnitude vectors.
The vectors are evaluated only at hidden terminals. -/
structure Observation (K : Type*) where
  c : K
  alpha : Terminal → K
  beta : Terminal → K

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Observation.crossing (o : Observation K) (i j : Terminal) : K :=
  o.alpha j * o.beta i

def Observation.delta (o : Observation K) (i j : Terminal) : K :=
  o.alpha i * o.beta j - o.crossing i j

def Observation.Nonnegative (o : Observation K) (s : Separation) : Prop :=
  0 ≤ o.c ∧ ∀ i, s.hidden i → 0 ≤ o.alpha i ∧ 0 ≤ o.beta i

def ObservedTest (s : Separation) (o : Observation K) : Prop :=
  o.Nonnegative s ∧
    ((0 < o.c ∧ ∀ i j, s.earlier i j → 0 ≤ o.delta i j) ∨
     (o.c = 0 ∧ ∀ i j, s.earlier i j → o.crossing i j = 0))

def Symmetric (w : BoundaryMatrix K) : Prop :=
  ∀ i j, w i j = w j i

def AgreesWith (s : Separation) (o : Observation K) (w : BoundaryMatrix K) : Prop :=
  w 0 s.second = o.c ∧
    ∀ i, s.hidden i → w 0 i = o.alpha i ∧ w s.second i = o.beta i

/-- The two distinct circular two-minors cut from four increasing positions. -/
def twoMinorNested (w : BoundaryMatrix K) (a b c d : Terminal) : K :=
  w a d * w b c - w a c * w b d

def twoMinorSeparated (w : BoundaryMatrix K) (a b c d : Terminal) : K :=
  w a b * w c d - w a c * w b d

private abbrev Triple := Terminal × Terminal × Terminal

private def threeMinorCut (k : Fin 3) : Triple × Triple :=
  if k = 0 then ((0, 1, 2), (5, 4, 3))
  else if k = 1 then ((1, 2, 3), (0, 5, 4))
  else ((2, 3, 4), (1, 0, 5))

private def tripleDet (w : BoundaryMatrix K) (p q : Triple) : K :=
  let (a, b, c) := p
  let (d, e, f) := q
  w a d * (w b e * w c f - w b f * w c e) -
    w a e * (w b d * w c f - w b f * w c d) +
    w a f * (w b d * w c e - w b e * w c d)

/-- The determinant for rows `(k, k+1, k+2)` and columns `(k+5, k+4, k+3)`
with positions taken modulo six. -/
def threeMinor (w : BoundaryMatrix K) (k : Fin 3) : K :=
  tripleDet w (threeMinorCut k).1 (threeMinorCut k).2

/-- The 15 order-one, 30 order-two, and three order-three sign tests on
off-diagonal magnitudes, using representatives modulo transpose and simultaneous reversal. -/
def CircularMinorSigns (w : BoundaryMatrix K) : Prop :=
  (∀ i j, i < j → 0 ≤ w i j) ∧
  (∀ a b c d, a < b → b < c → c < d →
    0 ≤ twoMinorNested w a b c d ∧ 0 ≤ twoMinorSeparated w a b c d) ∧
  (∀ k, 0 ≤ threeMinor w k)

def BaselineCompatible (s : Separation) (o : Observation K) : Prop :=
  ∃ w : BoundaryMatrix K, Symmetric w ∧ AgreesWith s o w ∧ CircularMinorSigns w

omit [IsStrictOrderedRing K] in
private theorem signedEntry_nonnegative {w : BoundaryMatrix K} (hs : Symmetric w)
    (h : CircularMinorSigns w) {i j : Terminal} (hne : i ≠ j) : 0 ≤ w i j := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact h.1 i j hij
  · rw [hs i j]
    exact h.1 j i hji

omit [IsStrictOrderedRing K] in
/-- Both observed inequalities follow from the two circular cuts of the same
four endpoints. The second inequality retains its hidden coefficient. -/
theorem sameArc_minorBounds {s : Separation} {o : Observation K} {w : BoundaryMatrix K}
    (hs : Symmetric w) (ha : AgreesWith s o w) (hm : CircularMinorSigns w)
    {i j : Terminal} (hij : s.earlier i j) :
    0 ≤ o.delta i j ∧ 0 ≤ o.c * w i j - o.crossing i j := by
  obtain ⟨hi, hj⟩ := earlier_hidden hij
  obtain ⟨hai, hbi⟩ := ha.2 i hi
  obtain ⟨haj, hbj⟩ := ha.2 j hj
  rcases hij with ⟨hi0, hij, hjb⟩ | ⟨hbj', hji⟩
  · obtain ⟨hn, hp⟩ := hm.2.1 0 i j s.second hi0 hij hjb
    rw [twoMinorSeparated, hai, hs j s.second, hbj, haj, hs i s.second, hbi] at hp
    rw [twoMinorNested, ha.1, haj, hs i s.second, hbi] at hn
    exact ⟨hp, hn⟩
  · obtain ⟨hn, hp⟩ := hm.2.1 0 s.second j i s.second_pos hbj' hji
    rw [twoMinorNested, hai, hbj, haj, hbi] at hn
    rw [twoMinorSeparated, ha.1, hs j i, haj, hbi] at hp
    exact ⟨hn, hp⟩

private theorem crossing_nonnegative {s : Separation} {o : Observation K}
    (ho : o.Nonnegative s) {i j : Terminal} (hij : s.earlier i j) :
    0 ≤ o.crossing i j := by
  obtain ⟨hi, hj⟩ := earlier_hidden hij
  exact mul_nonneg (ho.2 j hj).1 (ho.2 i hi).2

theorem observedTest_of_compatible {s : Separation} {o : Observation K}
    (h : BaselineCompatible s o) : ObservedTest s o := by
  obtain ⟨w, hs, ha, hm⟩ := h
  have ho : o.Nonnegative s := by
    refine ⟨ha.1 ▸ hm.1 0 s.second s.second_pos, ?_⟩
    intro i hi
    rw [← (ha.2 i hi).1, ← (ha.2 i hi).2]
    exact ⟨signedEntry_nonnegative hs hm hi.1.symm, signedEntry_nonnegative hs hm hi.2.symm⟩
  refine ⟨ho, ?_⟩
  rcases ho.1.eq_or_lt with hc | hc
  · refine Or.inr ⟨hc.symm, ?_⟩
    intro i j hij
    have hp := (sameArc_minorBounds hs ha hm hij).2
    rw [← hc, zero_mul, zero_sub, neg_nonneg] at hp
    exact le_antisymm hp (crossing_nonnegative ho hij)
  · exact Or.inl ⟨hc, fun _ _ hij => (sameArc_minorBounds hs ha hm hij).1⟩

private def Separation.longArcCount : Separation → ℕ
  | .adjacent | .distanceTwo => 1
  | .opposite => 2

private def upperWeight (s : Separation) (o : Observation K) (scale : K)
    (i j : Terminal) : K :=
  if i = j then 0
  else if i = 0 then
    if j = s.second then o.c else o.alpha j
  else if i = s.second then o.beta j
  else if j = s.second then o.beta i
  else if j < s.second then o.crossing i j * scale
  else if s.second < i then o.crossing j i * scale
  else 0

private def completeWithScale (s : Separation) (o : Observation K) (scale : K) : BoundaryMatrix K :=
  fun i j => upperWeight s o scale (min i j) (max i j)

/-- The canonical completion sets cross-arc magnitudes to zero. Within an arc
it sets the hidden magnitude to the crossing product divided by that sector's
share of the mutual magnitude. At zero mutual magnitude all hidden pairs are zero. -/
def canonicalCompletion (s : Separation) (o : Observation K) : BoundaryMatrix K :=
  completeWithScale s o (if o.c = 0 then 0 else (s.longArcCount : K) / o.c)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem completeWithScale_symm (s : Separation) (o : Observation K) (scale : K) :
    Symmetric (completeWithScale s o scale) := by
  intro i j
  unfold completeWithScale
  rw [min_comm i j, max_comm i j]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem completeWithScale_agrees (s : Separation) (o : Observation K) (scale : K) :
    AgreesWith s o (completeWithScale s o scale) := by
  constructor
  · simp [completeWithScale, upperWeight, s.second_pos.le, ne_of_lt s.second_pos]
  · intro i hi
    have hi0 := Fin.pos_iff_ne_zero.mpr hi.1
    constructor
    · simp [completeWithScale, upperWeight, hi0.le, hi.1.symm, hi.2]
    · rcases lt_or_gt_of_ne hi.2 with hib | hbi
      · simp [completeWithScale, upperWeight, min_eq_right hib.le, max_eq_left hib.le, hi.1, hi.2]
      · simp [completeWithScale, upperWeight, min_eq_left hbi.le, max_eq_right hbi.le,
          hi.2.symm, (ne_of_lt s.second_pos).symm]

private theorem completeWithScale_nonnegative {s : Separation} {o : Observation K} {scale : K}
    (ho : o.Nonnegative s) (ht : 0 ≤ scale) {i j : Terminal} (hij : i < j) :
    0 ≤ completeWithScale s o scale i j := by
  have hj0 := (ne_of_gt ((Fin.zero_le i).trans_lt hij))
  simp only [completeWithScale, min_eq_left hij.le, max_eq_right hij.le, upperWeight,
    if_neg (ne_of_lt hij)]
  by_cases hi0 : i = 0
  · by_cases hjb : j = s.second
    · simpa [hi0, hjb] using ho.1
    · simpa [hi0, hjb] using (ho.2 j ⟨hj0, hjb⟩).1
  · by_cases hib : i = s.second
    · have hjb : j ≠ s.second := hib ▸ (ne_of_gt hij)
      simpa only [if_neg hi0, if_pos hib] using (ho.2 j ⟨hj0, hjb⟩).2
    · by_cases hjb : j = s.second
      · simpa only [if_neg hi0, if_neg hib, if_pos hjb] using (ho.2 i ⟨hi0, hib⟩).2
      · have hai := (ho.2 i ⟨hi0, hib⟩).1
        have hbi := (ho.2 i ⟨hi0, hib⟩).2
        have haj := (ho.2 j ⟨hj0, hjb⟩).1
        have hbj := (ho.2 j ⟨hj0, hjb⟩).2
        simp only [if_neg hi0, if_neg hib, if_neg hjb, Observation.crossing]
        split_ifs <;> positivity

private abbrev Quad := Terminal × Terminal × Terminal × Terminal

private def increasingQuadruples : List Quad :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 3, 4), (0, 1, 3, 5), (0, 1, 4, 5),
   (0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 4, 5), (0, 3, 4, 5), (1, 2, 3, 4), (1, 2, 3, 5),
   (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5)]

private theorem mem_increasingQuadruples {a b c d : Terminal}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (a, b, c, d) ∈ increasingQuadruples :=
  (by decide +kernel : ∀ a b c d : Terminal,
    a < b → b < c → c < d → (a, b, c, d) ∈ increasingQuadruples) a b c d hab hbc hcd

private def orderTwoSigns (w : BoundaryMatrix K) (q : Quad) : Prop :=
  0 ≤ twoMinorNested w q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
  0 ≤ twoMinorSeparated w q.1 q.2.1 q.2.2.1 q.2.2.2

/-- In both branches the same polynomial certificate applies. The only place
the mutual magnitude matters is in the same-arc inequalities with a hidden factor. -/
private theorem scaledOrderTwo_nonnegative {s : Separation} {o : Observation K} {t : K}
    (ho : o.Nonnegative s) (ht : 0 ≤ t)
    (hd : ∀ i j, s.earlier i j → 0 ≤ o.delta i j)
    (hm : ∀ i j, s.earlier i j → 0 ≤ o.c * (o.crossing i j * t) - o.crossing i j)
    {a b c d : Terminal} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    orderTwoSigns (completeWithScale s o t) (a, b, c, d) := by
  apply (show ∀ q ∈ increasingQuadruples, orderTwoSigns (completeWithScale s o t) q from ?_)
    (a, b, c, d) (mem_increasingQuadruples hab hbc hcd)
  clear a b c d hab hbc hcd
  simp only [Observation.delta, Observation.crossing, sub_nonneg] at hd hm
  have h1 := ho.2 1
  have h2 := ho.2 2
  have h3 := ho.2 3
  have h4 := ho.2 4
  have h5 := ho.2 5
  cases s <;> simp [Separation.hidden, Separation.second] at h1 h2 h3 h4 h5
  all_goals
    try obtain ⟨ha1, hb1⟩ := h1
    try obtain ⟨ha2, hb2⟩ := h2
    try obtain ⟨ha3, hb3⟩ := h3
    try obtain ⟨ha4, hb4⟩ := h4
    try obtain ⟨ha5, hb5⟩ := h5
    simp [increasingQuadruples, orderTwoSigns, twoMinorNested,
      twoMinorSeparated, completeWithScale, upperWeight, min_def, max_def, Separation.second,
      Observation.crossing]
    repeat' apply And.intro
  all_goals
    first
    | positivity
    | exact hd _ _ (by decide)
    | exact hm _ _ (by decide)
    | linear_combination
    | skip
  -- One measured terminal in the adjacent case.
  · linear_combination (o.alpha 2 * t) * hd 4 3 (by decide)
  · linear_combination (o.alpha 2 * t) * hd 5 3 (by decide)
  · linear_combination (o.alpha 2 * t) * hd 5 4 (by decide)
  · linear_combination (o.alpha 3 * t) * hd 5 4 (by decide)
  · linear_combination (o.beta 4 * t) * hd 3 2 (by decide)
  · linear_combination (o.beta 5 * t) * hd 3 2 (by decide)
  · linear_combination (o.beta 5 * t) * hd 4 2 (by decide)
  · linear_combination (o.beta 5 * t) * hd 4 3 (by decide)
  -- Four hidden terminals in the adjacent case, then the distance-two case.
  · linear_combination (o.alpha 2 * o.beta 5 * t ^ 2) * hd 4 3 (by decide)
  · linear_combination (o.alpha 3 * t) * hd 5 4 (by decide)
  · linear_combination (o.beta 5 * t) * hd 4 3 (by decide)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem scaledOrderThree_zero (s : Separation) (o : Observation K) (t : K)
    (ht : t = 0 ∨ o.c * t = (s.longArcCount : K)) (k : Fin 3) :
    threeMinor (completeWithScale s o t) k = 0 := by
  cases s <;> fin_cases k <;>
    simp [threeMinor, threeMinorCut, tripleDet, completeWithScale, upperWeight,
      Separation.second, Observation.crossing, -mul_eq_zero, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff] <;> (first | ring1 | skip)
  -- The middle cut for opposite terminals uses both sector shares.
  rcases ht with rfl | h
  · ring
  · have h' : o.c * t = 2 := h
    linear_combination (o.alpha 2 * o.beta 1 * o.alpha 4 * o.beta 5 * t) * h'

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mul_sectorScale_cancel (s : Separation) (o : Observation K) (hc : o.c ≠ 0) :
    o.c * ((s.longArcCount : K) / o.c) = (s.longArcCount : K) := by
  rw [mul_comm, div_mul_cancel₀ _ hc]

omit [IsStrictOrderedRing K] in
theorem canonicalCompletion_threeMinor_zero (s : Separation) (o : Observation K) (k : Fin 3) :
    threeMinor (canonicalCompletion s o) k = 0 := by
  unfold canonicalCompletion
  apply scaledOrderThree_zero
  split
  · exact Or.inl rfl
  · rename_i hc
    exact Or.inr (mul_sectorScale_cancel s o hc)

private theorem scaledMinorSigns {s : Separation} {o : Observation K} {t : K}
    (ho : o.Nonnegative s) (ht : 0 ≤ t)
    (hs : t = 0 ∨ o.c * t = (s.longArcCount : K))
    (hd : ∀ i j, s.earlier i j → 0 ≤ o.delta i j)
    (hm : ∀ i j, s.earlier i j → 0 ≤ o.c * (o.crossing i j * t) - o.crossing i j) :
    CircularMinorSigns (completeWithScale s o t) := by
  refine ⟨fun _ _ hij => completeWithScale_nonnegative ho ht hij, ?_, ?_⟩
  · intro a b c d hab hbc hcd
    exact scaledOrderTwo_nonnegative ho ht hd hm hab hbc hcd
  · intro k
    rw [scaledOrderThree_zero s o t hs k]

theorem canonicalCompletion_valid {s : Separation} {o : Observation K} (h : ObservedTest s o) :
    Symmetric (canonicalCompletion s o) ∧ AgreesWith s o (canonicalCompletion s o) ∧
      CircularMinorSigns (canonicalCompletion s o) := by
  refine ⟨completeWithScale_symm s o _, completeWithScale_agrees s o _, ?_⟩
  obtain ⟨ho, ⟨hc, hd⟩ | ⟨hc, hp⟩⟩ := h
  · have hCount : (1 : K) ≤ (s.longArcCount : K) := by
      cases s <;> norm_num [Separation.longArcCount]
    have ht := div_nonneg (zero_le_one.trans hCount) hc.le
    have hmul := mul_sectorScale_cancel s o hc.ne'
    unfold canonicalCompletion
    rw [if_neg hc.ne']
    apply scaledMinorSigns ho ht (Or.inr hmul) hd
    intro i j hij
    rw [← mul_left_comm (o.crossing i j) o.c, hmul]
    exact sub_nonneg.mpr (le_mul_of_one_le_right (crossing_nonnegative ho hij) hCount)
  · unfold canonicalCompletion
    rw [if_pos hc]
    apply scaledMinorSigns ho le_rfl (Or.inl rfl)
    · intro i j hij
      obtain ⟨hi, hj⟩ := earlier_hidden hij
      simpa [Observation.delta, hp i j hij] using mul_nonneg (ho.2 i hi).1 (ho.2 j hj).2
    · intro i j hij
      simp [hp i j hij]

theorem baselineCompatible_iff_observedTest (s : Separation) (o : Observation K) :
    BaselineCompatible s o ↔ ObservedTest s o :=
  ⟨observedTest_of_compatible, fun h => ⟨canonicalCompletion s o, canonicalCompletion_valid h⟩⟩

def observationOfRows (s : Separation) (rowA rowB : Terminal → K) : Observation K :=
  ⟨-rowA s.second, fun i => -rowA i, fun i => -rowB i⟩

def RowsConservativeReciprocal (s : Separation) (rowA rowB : Terminal → K) : Prop :=
  rowA s.second = rowB 0 ∧ (∑ i, rowA i) = 0 ∧ (∑ i, rowB i) = 0

def FullRowsCompatible (s : Separation) (rowA rowB : Terminal → K) : Prop :=
  ∃ response : BoundaryMatrix K, Symmetric response ∧
    (∀ i, ∑ j, response i j = 0) ∧ CircularMinorSigns (fun i j => -response i j) ∧
    response 0 = rowA ∧ response s.second = rowB

/-- Convert magnitudes to signed off-diagonals and set each diagonal by conservation. -/
def signedResponse (w : BoundaryMatrix K) : BoundaryMatrix K :=
  fun i j => if i = j then ∑ k ∈ Finset.univ.erase i, w i k else -w i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem signedResponse_symmetric {w : BoundaryMatrix K} (hs : Symmetric w) :
    Symmetric (signedResponse w) := by
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [signedResponse, hij, hji, hs i j]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem signedResponse_conservative (w : BoundaryMatrix K) (i : Terminal) :
    ∑ j, signedResponse w i j = 0 := by
  have hoff : (∑ j ∈ Finset.univ.erase i, signedResponse w i j) =
      ∑ j ∈ Finset.univ.erase i, -w i j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact if_neg (Finset.mem_erase.mp hj).1.symm
  rw [← Finset.sum_erase_add Finset.univ (signedResponse w i) (Finset.mem_univ i),
    hoff, Finset.sum_neg_distrib]
  simp [signedResponse]

omit [IsStrictOrderedRing K] in
private theorem signedResponse_minorSigns {w : BoundaryMatrix K} (hm : CircularMinorSigns w) :
    CircularMinorSigns (fun i j => -signedResponse w i j) := by
  have hoff (i j : Terminal) (hij : i ≠ j) : -signedResponse w i j = w i j := by
    simp [signedResponse, hij]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    change 0 ≤ -signedResponse w i j
    rw [hoff i j (ne_of_lt hij)]
    exact hm.1 i j hij
  · intro a b c d hab hbc hcd
    simpa only [twoMinorNested, twoMinorSeparated, hoff a b (ne_of_lt hab),
      hoff a c (ne_of_lt (hab.trans hbc)), hoff a d (ne_of_lt (hab.trans (hbc.trans hcd))),
      hoff b c (ne_of_lt hbc), hoff b d (ne_of_lt (hbc.trans hcd)), hoff c d (ne_of_lt hcd)]
      using hm.2.1 a b c d hab hbc hcd
  · intro k
    have hk := hm.2.2 k
    fin_cases k <;> simpa [threeMinor, threeMinorCut, tripleDet, signedResponse] using hk

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eq_row_of_conservation {r r' : Terminal → K} {i : Terminal}
    (h : ∀ j, j ≠ i → r j = r' j) (hr : (∑ j, r j) = 0) (hr' : (∑ j, r' j) = 0) : r = r' := by
  have hoff : (∑ j ∈ Finset.univ.erase i, r j) = ∑ j ∈ Finset.univ.erase i, r' j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact h j (Finset.mem_erase.mp hj).1
  rw [← Finset.sum_erase_add Finset.univ r (Finset.mem_univ i), hoff] at hr
  rw [← Finset.sum_erase_add Finset.univ r' (Finset.mem_univ i)] at hr'
  funext j
  by_cases hj : j = i
  · subst j
    exact add_left_cancel (hr.trans hr'.symm)
  · exact h j hj

/-- The decision for the complete signed rows. The observed test supplies the
off-diagonal signs, while reciprocity and conservation validate the remaining
reported entries. -/
theorem fullRowsCompatible_iff_observedTest (s : Separation) (rowA rowB : Terminal → K) :
    FullRowsCompatible s rowA rowB ↔
      RowsConservativeReciprocal s rowA rowB ∧ ObservedTest s (observationOfRows s rowA rowB) := by
  constructor
  · rintro ⟨response, hs, hr, hm, hA, hB⟩
    constructor
    · refine ⟨?_, hA ▸ hr 0, hB ▸ hr s.second⟩
      rw [← hA, ← hB]
      exact hs 0 s.second
    · apply observedTest_of_compatible
      refine ⟨fun i j => -response i j, fun i j => congrArg Neg.neg (hs i j), ?_, hm⟩
      refine ⟨congrArg Neg.neg (congrFun hA s.second), fun i _ => ?_⟩
      exact ⟨congrArg Neg.neg (congrFun hA i), congrArg Neg.neg (congrFun hB i)⟩
  · rintro ⟨⟨hReciprocal, hA, hB⟩, hTest⟩
    obtain ⟨w, hs, ha, hm⟩ := (baselineCompatible_iff_observedTest _ _).mpr hTest
    refine ⟨signedResponse w, signedResponse_symmetric hs, signedResponse_conservative w,
      signedResponse_minorSigns hm, ?_, ?_⟩
    · refine eq_row_of_conservation (i := 0) ?_ (signedResponse_conservative w 0) hA
      intro j hj
      rw [signedResponse, if_neg hj.symm]
      by_cases hjb : j = s.second
      · subst j
        rw [ha.1]
        exact neg_neg _
      · rw [(ha.2 j ⟨hj, hjb⟩).1]
        exact neg_neg _
    · refine eq_row_of_conservation (i := s.second) ?_ (signedResponse_conservative w s.second) hB
      intro j hj
      rw [signedResponse, if_neg hj.symm]
      by_cases hj0 : j = 0
      · subst j
        rw [hs s.second 0, ha.1]
        simpa [observationOfRows] using hReciprocal
      · rw [(ha.2 j ⟨hj0, hj⟩).2]
        exact neg_neg _

private def entryObserved (s : Separation) (i j : Terminal) : Prop :=
  i = 0 ∨ i = s.second ∨ j = 0 ∨ j = s.second

private instance (s : Separation) (i j : Terminal) : Decidable (entryObserved s i j) :=
  inferInstanceAs (Decidable (i = 0 ∨ i = s.second ∨ j = 0 ∨ j = s.second))

private def submatrixObserved (s : Separation) (rows columns : List Terminal) : Prop :=
  ∀ i ∈ rows, ∀ j ∈ columns, entryObserved s i j

private instance (s : Separation) (rows columns : List Terminal) :
    Decidable (submatrixObserved s rows columns) :=
  inferInstanceAs (Decidable (∀ i ∈ rows, ∀ j ∈ columns, entryObserved s i j))

private def Triple.positions (t : Triple) : List Terminal :=
  [t.1, t.2.1, t.2.2]

/-- The shortcut that checks a minor only when every submatrix entry is reported. -/
def EntrywiseMinorSigns (s : Separation) (w : BoundaryMatrix K) : Prop :=
  (∀ i j, i < j → entryObserved s i j → 0 ≤ w i j) ∧
  (∀ a b c d, a < b → b < c → c < d →
    (submatrixObserved s [a, b] [d, c] → 0 ≤ twoMinorNested w a b c d) ∧
    (submatrixObserved s [b, c] [a, d] → 0 ≤ twoMinorSeparated w a b c d)) ∧
  (∀ k, submatrixObserved s (threeMinorCut k).1.positions (threeMinorCut k).2.positions →
    0 ≤ threeMinor w k)

private theorem adjacent_entrywiseTwo (q : Quad) (hq : q ∈ increasingQuadruples) :
    (submatrixObserved .adjacent [q.1, q.2.1] [q.2.2.2, q.2.2.1] →
      q.1 = 0 ∧ q.2.1 = 1) ∧
    ¬submatrixObserved .adjacent [q.2.1, q.2.2.1] [q.1, q.2.2.2] := by
  revert q
  decide +kernel

private theorem adjacent_no_entrywiseThree (k : Fin 3) :
    ¬submatrixObserved .adjacent (threeMinorCut k).1.positions (threeMinorCut k).2.positions := by
  fin_cases k <;> decide

/-- The complete signed rows in this control have diagonal four, mutual entry
zero, and four negative unit entries each. -/
def zeroMutualControl : Observation ℚ := ⟨0, fun _ => 1, fun _ => 1⟩

theorem zeroMutualControl_entrywiseSigns {w : BoundaryMatrix ℚ}
    (ha : AgreesWith .adjacent zeroMutualControl w) : EntrywiseMinorSigns .adjacent w := by
  have h01 : w 0 1 = 0 := ha.1
  have ones (i : Terminal) (hi : Separation.adjacent.hidden i) : w 0 i = 1 ∧ w 1 i = 1 :=
    ha.2 i hi
  refine ⟨?_, ?_, fun k hk => (adjacent_no_entrywiseThree k hk).elim⟩
  · intro i j hij hObs
    change i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1 at hObs
    have hi : i = 0 ∨ i = 1 := by
      rcases hObs with hi | hi | hj | hj
      · exact Or.inl hi
      · exact Or.inr hi
      · exact ((not_lt_of_ge (Fin.zero_le i)) (hj ▸ hij)).elim
      · subst j
        exact Or.inl (Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hij)))
    rcases hi with rfl | rfl
    · by_cases hj : j = 1
      · rw [hj, h01]
      · rw [(ones j ⟨(ne_of_lt hij).symm, hj⟩).1]
        norm_num
    · have h0j := Separation.adjacent.second_pos.trans hij
      have hj : Separation.adjacent.hidden j := ⟨(ne_of_lt h0j).symm, (ne_of_lt hij).symm⟩
      rw [(ones j hj).2]
      norm_num
  · intro a b c d hab hbc hcd
    obtain ⟨hnested, hseparated⟩ :=
      adjacent_entrywiseTwo (a, b, c, d) (mem_increasingQuadruples hab hbc hcd)
    refine ⟨?_, fun h => (hseparated h).elim⟩
    intro h
    obtain ⟨rfl, rfl⟩ := hnested h
    have hc : Separation.adjacent.hidden c :=
      ⟨(ne_of_lt (hab.trans hbc)).symm, (ne_of_lt hbc).symm⟩
    have hd : Separation.adjacent.hidden d :=
      ⟨(ne_of_lt (hab.trans (hbc.trans hcd))).symm, (ne_of_lt (hbc.trans hcd)).symm⟩
    norm_num [twoMinorNested, (ones c hc).1, (ones c hc).2, (ones d hd).1, (ones d hd).2]

/-- The unreported entry `w 2 3` has coefficient zero. -/
theorem zeroMutualControl_constant_obstruction {w : BoundaryMatrix ℚ}
    (ha : AgreesWith .adjacent zeroMutualControl w) : twoMinorSeparated w 0 1 2 3 = -1 := by
  have h01 : w 0 1 = 0 := ha.1
  have h02 : w 0 2 = 1 := (ha.2 2 (by decide : (2 : Terminal) ≠ 0 ∧ (2 : Terminal) ≠ 1)).1
  have h13 : w 1 3 = 1 := (ha.2 3 (by decide : (3 : Terminal) ≠ 0 ∧ (3 : Terminal) ≠ 1)).2
  norm_num [twoMinorSeparated, h01, h02, h13]

theorem zeroMutualControl_entrywise_shortcut_fails :
    (∃ w : BoundaryMatrix ℚ, Symmetric w ∧ AgreesWith .adjacent zeroMutualControl w ∧
      EntrywiseMinorSigns .adjacent w) ∧ ¬BaselineCompatible .adjacent zeroMutualControl := by
  let w := completeWithScale .adjacent zeroMutualControl 0
  have ha : AgreesWith .adjacent zeroMutualControl w := completeWithScale_agrees _ _ _
  refine ⟨⟨w, completeWithScale_symm _ _ _, ha, zeroMutualControl_entrywiseSigns ha⟩, ?_⟩
  rintro ⟨_, _, ha, hm⟩
  have h := (hm.2.1 0 1 2 3 (by decide) (by decide) (by decide)).2
  rw [zeroMutualControl_constant_obstruction ha] at h
  norm_num at h

end Max.PartialPlanarTerminalCompletion
