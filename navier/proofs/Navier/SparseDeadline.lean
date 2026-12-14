import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse certificates for a sampled guard deadline

Each occurrence is a signed observation on the same frozen, pre-firing
continuation. A nonnegative mixture certifies that each compatible input has
an inclusive hit among its supported occurrences. The firing occurrence can
depend on the input. Authorizing a particular first batch additionally reads
the actual owner's earlier guard outcomes and all occurrences at that tick.

The algebraic checker works over exact ordered rings. Machine arithmetic,
the authenticity of rows and their residual bounds, completeness of a native
sealed schedule, and any relation to unsampled physical time are separate
obligations. The Helly theorem concerns one shared finite family of queries.
-/

namespace Navier.SparseDeadline

open scoped BigOperators
open Set

structure AffineRow (K ι : Type*) where
  coefficient : ι → K
  offset : K

section Checker

variable {K ι J : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

def AffineRow.eval (p : AffineRow K ι) (x : ι → K) : K := p.offset + ∑ i, p.coefficient i * x i

def InCube (x : ι → K) : Prop := ∀ i, |x i| ≤ 1

instance (x : ι → K) : Decidable (InCube x) := by unfold InCube; infer_instance

def AffineRow.cubeMin (p : AffineRow K ι) : K := p.offset - ∑ i, |p.coefficient i|

def AffineRow.minimizer (p : AffineRow K ι) (i : ι) : K := if p.coefficient i < 0 then 1 else -1

omit [Fintype ι] in
theorem AffineRow.minimizer_in_cube (p : AffineRow K ι) : InCube p.minimizer := by
  intro i
  unfold minimizer
  split_ifs <;> simp

theorem AffineRow.cubeMin_attained (p : AffineRow K ι) : p.eval p.minimizer = p.cubeMin := by
  simp only [eval,cubeMin,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases neg : p.coefficient i < 0
  · simp [minimizer,neg,abs_of_neg neg]
  · simp [minimizer,neg,abs_of_nonneg (le_of_not_gt neg)]

theorem AffineRow.cubeMin_le (p : AffineRow K ι) {x : ι → K} (inside : InCube x) :
    p.cubeMin ≤ p.eval x := by
  simp only [eval,cubeMin,sub_eq_add_neg,← Finset.sum_neg_distrib]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  have bound : |p.coefficient i * x i| ≤ |p.coefficient i| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (inside i) (abs_nonneg (p.coefficient i))
  exact (abs_le.mp bound).1

theorem AffineRow.le_cubeMin_iff (p : AffineRow K ι) (level : K) :
    level ≤ p.cubeMin ↔ ∀ x, InCube x → level ≤ p.eval x := by
  constructor
  · exact fun h _ inside => h.trans (p.cubeMin_le inside)
  · intro all
    rw [← p.cubeMin_attained]
    exact all p.minimizer p.minimizer_in_cube

/-- Native row admission compares the declared estimate with the immutable
scheduled row on the entire cube. The charge is one-sided. -/
def Dominates (actual estimated : AffineRow K ι) (charge : K) : Prop :=
  ∑ i, |actual.coefficient i - estimated.coefficient i| ≤ actual.offset - estimated.offset + charge

theorem dominates_iff (actual estimated : AffineRow K ι) (charge : K) :
    Dominates actual estimated charge ↔ ∀ x, InCube x → estimated.eval x - charge ≤ actual.eval x := by
  let gap : AffineRow K ι :=
    ⟨fun i => actual.coefficient i - estimated.coefficient i, actual.offset - estimated.offset + charge⟩
  have minGap : Dominates actual estimated charge ↔ 0 ≤ gap.cubeMin := by
    change _ ≤ _ ↔ 0 ≤ _ - _
    exact sub_nonneg.symm
  have value (x : ι → K) : gap.eval x = actual.eval x - (estimated.eval x - charge) := by
    simp only [gap,AffineRow.eval,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [minGap,gap.le_cubeMin_iff]
  simp only [value,sub_nonneg]

/-- The charged offset includes the supplied one-sided row error. -/
def combine (visits : Finset J) (rows : J → AffineRow K ι) (weight charge : J → K) : AffineRow K ι where
  coefficient i := ∑ j ∈ visits, weight j * (rows j).coefficient i
  offset := ∑ j ∈ visits, weight j * ((rows j).offset - charge j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem combine_eval (visits : Finset J) (rows : J → AffineRow K ι) (weight charge : J → K) (x : ι → K) :
    (combine visits rows weight charge).eval x =
      ∑ j ∈ visits, weight j * ((rows j).eval x - charge j) := by
  simp only [combine,AffineRow.eval,add_sub_right_comm,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

/-- Exact validation needs no division by the total weight. Entries with
zero weight do not witness an occurrence. A radiused row must supply a
nonnegative charge, independently of the requested signed margin. -/
def Accepts (visits : Finset J) (rows : J → AffineRow K ι) (weight charge : J → K) (margin : K) : Prop :=
  (∀ j ∈ visits, 0 ≤ weight j ∧ 0 ≤ charge j) ∧
  0 < ∑ j ∈ visits, weight j ∧
  (∑ j ∈ visits, weight j) * margin ≤ (combine visits rows weight charge).cubeMin

instance (visits : Finset J) (rows : J → AffineRow K ι) (weight charge : J → K) (margin : K) :
    Decidable (Accepts visits rows weight charge margin) := by unfold Accepts; infer_instance

theorem weighted_hit (visits : Finset J) (weight score : J → K) (margin : K)
    (nonneg : ∀ j ∈ visits, 0 ≤ weight j) (positive : 0 < ∑ j ∈ visits, weight j)
    (lower : (∑ j ∈ visits, weight j) * margin ≤ ∑ j ∈ visits, weight j * score j) :
    ∃ j ∈ visits, 0 < weight j ∧ margin ≤ score j := by
  by_contra! misses
  obtain ⟨j,hj,wj⟩ := (Finset.sum_pos_iff_of_nonneg nonneg).mp positive
  have less : (∑ i ∈ visits, weight i * score i) < ∑ i ∈ visits, weight i * margin := by
    apply Finset.sum_lt_sum
    · intro i hi
      rcases (nonneg i hi).eq_or_lt with zero | pos
      · simp [← zero]
      · exact mul_le_mul_of_nonneg_left (misses i hi pos).le pos.le
    · exact ⟨j,hj,mul_lt_mul_of_pos_left (misses j hj wj) wj⟩
  rw [← Finset.sum_mul] at less
  exact less.not_ge lower

/-- Universal deadline on a nonempty family of compatible states. The same
state determines the latent coordinates and every tested guard of the run.
Each residual premise is one-sided and is needed only with positive weight. -/
theorem accepts_deadline {X : Type*} {visits : Finset J} {rows : J → AffineRow K ι}
    {weight charge : J → K} {margin : K} (accepted : Accepts visits rows weight charge margin)
    {F : Set X} (realized : F.Nonempty) (encode : X → ι → K) (actual : X → J → K)
    (cube : ∀ x ∈ F, InCube (encode x))
    (sound : ∀ x ∈ F, ∀ j ∈ visits, 0 < weight j → (rows j).eval (encode x) - charge j ≤ actual x j) :
    F.Nonempty ∧ ∀ x ∈ F, ∃ j ∈ visits, 0 < weight j ∧ margin ≤ actual x j := by
  refine ⟨realized,?_⟩
  intro x hx
  apply weighted_hit visits weight (actual x) margin (fun j hj => (accepted.1 j hj).1) accepted.2.1
  apply le_trans (accepted.2.2.trans ((combine visits rows weight charge).cubeMin_le (cube x hx)))
  rw [combine_eval]
  apply Finset.sum_le_sum
  intro j hj
  rcases (accepted.1 j hj).1.eq_or_lt with zero | pos
  · simp [← zero]
  · exact mul_le_mul_of_nonneg_left (sound x hx j hj pos) pos.le

theorem accepts_admitted_rows {visits : Finset J} {actual estimated : J → AffineRow K ι}
    {weight charge : J → K} {margin : K}
    (accepted : Accepts visits estimated weight charge margin)
    (admitted : ∀ j ∈ visits, 0 < weight j → Dominates (actual j) (estimated j) (charge j))
    {x : ι → K} (inside : InCube x) :
    ∃ j ∈ visits, 0 < weight j ∧ margin ≤ (actual j).eval x := by
  have domain : ({y : ι → K | InCube y} : Set (ι → K)).Nonempty := ⟨x,inside⟩
  apply (accepts_deadline accepted domain id (fun y j => (actual j).eval y) (fun _ hy => hy) ?_).2 x inside
  intro y hy j hj pos
  exact (dominates_iff ..).mp (admitted j hj pos) y hy

end Checker

section Sparse

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- By the contrapositive of finite Helly, a universal inclusive hit has
one sparse set of occurrences. Strict avoidance handles equality at the
guard without an artificial positive margin. -/
theorem sparse_deadline (visits : Finset J) (someVisit : visits.Nonempty) (F : Set E)
    (score : J → E → ℝ) (margin : ℝ)
    (conv : ∀ j ∈ visits, Convex ℝ {x | x ∈ F ∧ score j x < margin})
    (hit : ∀ x ∈ F, ∃ j ∈ visits, margin ≤ score j x) :
    ∃ used ⊆ visits, used.card ≤ Module.finrank ℝ E + 1 ∧
      ∀ x ∈ F, ∃ j ∈ used, margin ≤ score j x := by
  classical
  by_contra! bad
  let avoid := fun j => {x | x ∈ F ∧ score j x < margin}
  have common : (⋂ j ∈ visits, avoid j).Nonempty := by
    apply Convex.helly_theorem' conv
    intro used sub card
    obtain ⟨x,hx,low⟩ := bad used sub card
    exact ⟨x,Set.mem_iInter₂.mpr fun j hj => ⟨hx,low j hj⟩⟩
  obtain ⟨x,hx⟩ := common
  have fails (j : J) (hj : j ∈ visits) : x ∈ F ∧ score j x < margin := Set.mem_iInter₂.mp hx j hj
  obtain ⟨j,hj⟩ := someVisit
  obtain ⟨k,hk,good⟩ := hit x (fails j hj).1
  exact (fails k hk).2.not_ge good

/-- Two uses of the same uniform model error give an actual margin of
`margin - 2*ε` on at most `r+1` occurrences, with `r` the dimension of
the latent space. A small forward rank needs a margin to retain a hit. -/
theorem sparse_approximate_deadline {X : Type*} (visits : Finset J) (someVisit : visits.Nonempty)
    (F : Set X) (encode : X → E) (actual : J → X → ℝ) (model : J → E → ℝ) (margin ε : ℝ)
    (conv : ∀ j ∈ visits, Convex ℝ {y | y ∈ encode '' F ∧ model j y < margin - ε})
    (close : ∀ x ∈ F, ∀ j ∈ visits, |actual j x - model j (encode x)| ≤ ε)
    (hit : ∀ x ∈ F, ∃ j ∈ visits, margin ≤ actual j x) :
    ∃ used ⊆ visits, used.card ≤ Module.finrank ℝ E + 1 ∧
      ∀ x ∈ F, ∃ j ∈ used, margin-2*ε ≤ actual j x := by
  have latent (y) (hy : y ∈ encode '' F) : ∃ j ∈ visits, margin-ε ≤ model j y := by
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨j,hj,good⟩ := hit x hx
    exact ⟨j,hj,by linarith [(abs_le.mp (close x hx j hj)).2]⟩
  obtain ⟨used,sub,card,cover⟩ := sparse_deadline visits someVisit _ model _ conv latent
  refine ⟨used,sub,card,?_⟩
  intro x hx
  obtain ⟨j,hj,good⟩ := cover (encode x) ⟨x,hx,rfl⟩
  exact ⟨j,hj,by linarith [(abs_le.mp (close x hx j (sub hj))).1]⟩

end Sparse

section FirstBatch

variable {K J : Type*} [LinearOrder K] [Zero K]

/-- Authorization concerns the complete sampled prefix of this owner. The
reported batch contains exactly the nonnegative occurrences at the first
tick. Distinct labels sharing a tick remain distinguishable occurrence IDs. -/
structure FirstBatch (visits : Finset J) (stamp : J → ℕ) (score : J → K)
    (tick : ℕ) (active : Finset J) : Prop where
  fires : active.Nonempty
  earlier : ∀ j ∈ visits, stamp j < tick → score j < 0
  exactBatch : ∀ j, j ∈ active ↔ j ∈ visits ∧ stamp j = tick ∧ 0 ≤ score j

def authorizeAt (visits : Finset J) (stamp : J → ℕ) (score : J → K) (tick : ℕ) : Option (Finset J) :=
  if ∀ j ∈ visits, stamp j < tick → score j < 0 then
    let active := visits.filter (fun j => stamp j = tick ∧ 0 ≤ score j)
    if active.Nonempty then some active else none
  else none

theorem authorizeAt_iff (visits : Finset J) (stamp : J → ℕ) (score : J → K) (tick : ℕ) (active : Finset J) :
    authorizeAt visits stamp score tick = some active ↔ FirstBatch visits stamp score tick active := by
  unfold authorizeAt
  constructor
  · intro accepted
    split at accepted <;> try contradiction
    next earlier =>
      dsimp only at accepted
      split at accepted <;> try contradiction
      next nonempty =>
        have eq := Option.some.inj accepted
        subst active
        exact ⟨nonempty,earlier,fun _ => Finset.mem_filter⟩
  · intro first
    rw [if_pos first.earlier]
    have eq : visits.filter (fun j => stamp j = tick ∧ 0 ≤ score j) = active :=
      Finset.ext fun j => Finset.mem_filter.trans (first.exactBatch j).symm
    simp [eq,first.fires]

/-- Any observed hit bounds the first tick on this particular complete
schedule. An earlier occurrence outside a certificate's support can win. -/
theorem first_no_later_than_hit {visits : Finset J} {stamp : J → ℕ} {score : J → K} {j : J}
    (scheduled : j ∈ visits) (hit : 0 ≤ score j) :
    ∃ t ≤ stamp j, ∃ active, authorizeAt visits stamp score t = some active := by
  classical
  let P := fun t => ∃ i ∈ visits, stamp i = t ∧ 0 ≤ score i
  have here : P (stamp j) := ⟨j,scheduled,rfl,hit⟩
  have existsTick : ∃ t, P t := ⟨stamp j,here⟩
  let t := Nat.find existsTick
  let active := visits.filter (fun i => stamp i = t ∧ 0 ≤ score i)
  refine ⟨t,Nat.find_min' existsTick here,active,(authorizeAt_iff ..).2 ?_⟩
  obtain ⟨i,hi,atTick,positive⟩ := Nat.find_spec existsTick
  refine ⟨⟨i,Finset.mem_filter.mpr ⟨hi,atTick,positive⟩⟩,?_,fun _ => Finset.mem_filter⟩
  intro k hk before
  exact lt_of_not_ge fun crossed =>
    Nat.find_min existsTick before (show P (stamp k) from ⟨k,hk,rfl,crossed⟩)

theorem FirstBatch.unique {visits : Finset J} {stamp : J → ℕ} {score : J → K} {t u : ℕ} {a b : Finset J}
    (left : FirstBatch visits stamp score t a) (right : FirstBatch visits stamp score u b) :
    t = u ∧ a = b := by
  have noLater {s t : ℕ} {a b : Finset J} (p : FirstBatch visits stamp score s a)
      (q : FirstBatch visits stamp score t b) : ¬ s < t := by
    intro later
    obtain ⟨j,hj⟩ := p.fires
    obtain ⟨vis,time,hit⟩ := (p.exactBatch j).mp hj
    exact (q.earlier j vis (time ▸ later)).not_ge hit
  have time : t = u := le_antisymm (le_of_not_gt (noLater right left)) (le_of_not_gt (noLater left right))
  subst u
  exact ⟨rfl,Finset.ext fun j => (left.exactBatch j).trans (right.exactBatch j).symm⟩

/-- Reuse a first-batch decision across representations only when both
interpretations have the same inclusive guard outcomes on the whole sampled
prefix, including every contender at the candidate tick. -/
theorem FirstBatch.transfer_prefix {visits : Finset J} {stamp : J → ℕ} {pred actual : J → K}
    {t : ℕ} {active : Finset J} (first : FirstBatch visits stamp pred t active)
    (same : ∀ j ∈ visits, stamp j ≤ t → (0 ≤ pred j ↔ 0 ≤ actual j)) :
    FirstBatch visits stamp actual t active := by
  refine ⟨first.fires, ?_, ?_⟩
  · intro j hj before
    exact lt_of_not_ge fun hit => (first.earlier j hj before).not_ge ((same j hj before.le).mpr hit)
  · intro j
    rw [first.exactBatch]
    exact and_congr_right fun hj => and_congr_right fun eq => same j hj eq.le

end FirstBatch

namespace Control

abbrev Point := Fin 2 → ℚ

def triangle : Fin 3 → AffineRow ℚ (Fin 2) :=
  ![⟨![1,0],0⟩,⟨![0,1],0⟩,⟨![-1,-1],3/8⟩]

def scores (x : Point) (j : Fin 3) := (triangle j).eval x

theorem triangle_checker :
    (combine Finset.univ triangle (fun _ => 1) (fun _ => 0)).cubeMin = 3/8 ∧
    Accepts Finset.univ triangle (fun _ => 1) (fun _ => 0) (1/8) ∧
    Accepts Finset.univ triangle (fun _ => 1) (fun _ => 1/8) 0 ∧
    ¬ Accepts Finset.univ triangle (fun _ => 1) (fun _ => 9/64) 0 ∧
    ¬ Accepts Finset.univ triangle (fun _ => 0) (fun _ => 0) 0 := by decide +kernel

/-- At this feasible point the positive margin is attained by all three
rows. Subtracting precisely that radius leaves three inclusive zero hits. -/
theorem triangle_margin_attained :
    InCube (![1/8,1/8] : Point) ∧ ∀ j, scores ![1/8,1/8] j = 1/8 := by decide +kernel

private theorem missing {I : Type*} [Fintype I] (s : Finset I) (small : s.card < Fintype.card I) :
    ∃ i, i ∉ s := by
  by_contra! all
  have eq := Finset.eq_univ_of_forall all
  simp [eq] at small

def pairAvoider : Fin 3 → Point := ![![1,-1/4],![-1/4,1],![-1,-1]]

theorem no_two_times (used : Finset (Fin 3)) (small : used.card ≤ 2) :
    ∃ x : Point, InCube x ∧ ∀ j ∈ used, scores x j < 0 := by
  obtain ⟨i,absent⟩ := missing used (by simpa using (show used.card < 3 by omega))
  have entries : ∀ i, InCube (pairAvoider i) ∧ ∀ j, j ≠ i → scores (pairAvoider i) j < 0 := by decide +kernel
  exact ⟨pairAvoider i,(entries i).1,fun j hj => (entries i).2 j (fun eq => absent (eq ▸ hj))⟩

/-- The same scalar sensor and the same deadline witness can accompany
different actual first ticks. -/
theorem distinct_first_same_sensor :
    let a : Point := ![1/2,-1/2]
    let b : Point := ![-1/2,1/2]
    a 0 + a 1 = b 0 + b 1 ∧
    authorizeAt Finset.univ Fin.val (scores a) 0 = some {0} ∧
    authorizeAt Finset.univ Fin.val (scores b) 0 = none ∧
    authorizeAt Finset.univ Fin.val (scores b) 1 = some {1} ∧
    authorizeAt Finset.univ Fin.val (scores a) 1 = none := by decide +kernel

theorem simultaneous_zero_control :
    let stamp := fun j : Fin 3 => if j = 2 then 1 else 0
    let score := fun j : Fin 3 => if j = 2 then (-1 : ℚ) else 0
    authorizeAt Finset.univ stamp score 0 = some {0,1} ∧
    authorizeAt Finset.univ stamp score 1 = none := by decide +kernel

/-- Perturbations on two states and two occurrences can use up both copies
of the model error in the rank-zero sparsification theorem. The compressed
model always reports one, while the actual margin two needs both times. -/
theorem rank_zero_loss :
    let value := fun owner t : Bool => if owner = t then (2 : ℚ) else 0
    (∀ owner t, |value owner t - 1| ≤ 1) ∧ (∀ owner, ∃ t, value owner t = 2) ∧
    (∀ t, ∃ owner, value owner t = 0) := by decide +kernel

def corner : Fin 4 → Point := ![![1,1],![1,-1],![-1,1],![-1,-1]]

def cornerScore (j : Fin 4) (x : Point) : ℚ := (AffineRow.mk (corner j) (-1)).eval x

theorem corners_nonconvex : ¬ Convex ℚ (Set.range corner) := by
  intro convex
  have midpoint := convex (Set.mem_range_self (f := corner) 0) (Set.mem_range_self (f := corner) 3)
    (by norm_num : (0 : ℚ) ≤ 1/2) (by norm_num : (0 : ℚ) ≤ 1/2) (by norm_num)
  obtain ⟨i,eq⟩ := midpoint
  have diff : ∀ k, corner k 0 ≠ (((1/2 : ℚ) • corner 0 + (1/2 : ℚ) • corner 3) : Point) 0 :=
    by decide +kernel
  exact diff i (congrFun eq 0)

/-- Four feasible corners have four single-corner hits although the latent
space has only two coordinates. Every three occurrences admit a common
avoider; the convex-hull midpoint misses all four. -/
theorem nonconvex_four_times :
    (∀ k, cornerScore k (corner k) = 1) ∧
    (∀ j, cornerScore j ![0,0] = -1) ∧
    ∀ used : Finset (Fin 4), used.card ≤ 3 → ∃ k, ∀ j ∈ used, cornerScore j (corner k) < 0 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro used small
  obtain ⟨k,absent⟩ := missing used (by simpa using (show used.card < 4 by omega))
  have entries : ∀ (k j : Fin 4), j ≠ k → cornerScore j (corner k) < 0 := by decide +kernel
  exact ⟨k,fun j hj => entries k j (fun eq => absent (eq ▸ hj))⟩

def frozenScore (x : ℚ) (j : Bool) : ℚ := if j then -x else x

def changedScore (x : ℚ) (j : Bool) : ℚ := if j then -1 else x

/-- On the common no-firing branch the two opposite rows guarantee a hit.
The changed continuation agrees on the first sample of the same input and
loses the deadline by violating the residual premise at the second sample. -/
theorem altered_branch_control :
    (∀ x : ℚ, ∃ j, 0 ≤ frozenScore x j) ∧
    changedScore (-1) false = frozenScore (-1) false ∧
    (∀ j, changedScore (-1) j < 0) ∧ ¬ (frozenScore (-1) true ≤ changedScore (-1) true) := by
  constructor
  · intro x
    by_cases pos : 0 ≤ x
    · exact ⟨false,pos⟩
    · exact ⟨true,neg_nonneg.mpr (le_of_not_ge pos)⟩
  · decide +kernel

end Control

end Navier.SparseDeadline
