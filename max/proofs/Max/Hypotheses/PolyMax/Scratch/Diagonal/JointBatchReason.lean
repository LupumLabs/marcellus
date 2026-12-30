import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFailure

/-! # The first failed tests at an unpaid original start

Keep independent information about the existence of opposite
probes and the leading signal. A leader at a surviving start
has to be expensive at every real probe on its coordinate,
including probes with the opposite signed direction.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchReason

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge (merge)
open JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed orient)
open JointBatchResponse JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open JointMixedSliceMap
open JointMixedNetwork JointOrderStar JointOrderReuse JointMixedMate JointWeakDeleteSpine
open JointDoseOutside JointDoseScreen
open JointDoseForce (demand capacity)
open JointBatchNine (pivots)
open JointBatchRoster
open JointBatchChoose JointBatchAnchor JointBatchSample
open JointMixedLinear Resolution.SplitScale JointDoseStrong
open JointBatchTrim JointBatchMenu
open JointBatchLead JointBatchFailure JointMixedLocus
open JointDoseUncovered (rest)
open JointBatchScale (mass)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a l : ↥(senders j)} {d : ℤ} {t : ℝ}

inductive Stage
  | noAnchor
  | noOpposite
  | exposure
  | noPivot
  deriving DecidableEq, Fintype

inductive Test
  | invisible
  | noSignal
  | expensive
  deriving DecidableEq, Fintype

def stage (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (x : Space) : Stage :=
  if ∃ i y k w, Probe p q j T F m i x y k w ∅ then
    if ∃ i u k w v, Two p q j T F m x i u k w v then
      if ∃ i u k w v, Wide p q j T F m x i u k w v then .noPivot else .exposure
    else .noOpposite
  else .noAnchor

def SignalAt (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (k : Axis)
    (m : ℕ) :=
  ∃ V : Finset ↥(senders j), n ≤ V.card+3 ∧
    ∃ a ∈ V, Pivotal p q j k (m+n+2) x V a

def test (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (m : ℕ) (x : Space)
    (i : Fin n) (k : Axis) : Test :=
  if Visible p q (merge q i j) k m x then
    if SignalAt p q j x k m then .expensive else .noSignal
  else .invisible

theorem later (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (hi : i ∈ users p q j T F x y) (vis : Visible p q (merge q i j) k m x) :
    ∃ w, Probe p q j T F m i x y k w ∅ ∧
      IsMaxOn Prod.fst (component p q i j x) w := by
  have active := (mem_filter.mp hi).1
  have d := JointOrderSides.direction big sub active
  have pair := (used r big sub active).1
  obtain ⟨root,mate⟩ := ends r d pair
  obtain ⟨w,hw,sing,high⟩ := JointMixedComponent.summit r d root (other pair) mate
  exact ⟨w,⟨hi,vis,hw,sing.1.1,by simp⟩,high⟩

theorem blank (no : ¬SignalAt p q j x k m) (many : n ≤ V.card+3) (ha : a ∈ V) :
    |signed p q j k x a.val| ≤ 2*margin p q j (m+n+2) x V := by
  exact le_of_not_gt (fun piv => no ⟨V,many,a,ha,piv⟩)

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
  (good : Good p q j T m F) (out : ¬covers p q j T F m 1 2 x)
include r big sub

theorem dim (h : Probe p q j T F m i x y k w ∅) (many : n ≤ V.card+3)
    (no : ¬SignalAt p q j x k m) (ha : a ∈ V)
    (maximal : ∀ l ∈ V, magnitude p (delta q j l) x ≤ magnitude p (delta q j a) x) :
    ¬Visible p q (merge q a.val j) k m x := by
  obtain ⟨di,pair⟩ := real r big sub h
  exact fun vis => no ⟨V,many,a,ha,JointBatchResponse.pivot r big (ends r di pair).1.1
    vis maximal⟩

include out

theorem costly (h : Probe p q j T F m i x y k w ∅) (many : n ≤ V.card+3) (ha : a ∈ V)
    (piv : Pivotal p q j k (m+n+2) x V a) (lead : Level p q j k x 1 V a) :
    2*demand p q k w.2 < capacity p q a.val j k w.2 := by
  obtain ⟨di,pair⟩ := real r big sub h
  have sp := slope_pos ⟨i,r.prepared.active i⟩ (ends r di pair).1.1
  exact lt_of_not_ge (fun le => out ⟨V,many,absolute h ha piv lead sp (by rwa [pow_one])⟩)

theorem persistent (yes : SignalAt p q j x k m) :
    ∃ V : Finset ↥(senders j), n ≤ V.card+3 ∧ ∃ a ∈ V, Top p q j k x V a ∧
      Pivotal p q j k (m+n+2) x V a ∧
      ∀ i y w, Probe p q j T F m i x y k w ∅ →
        2*demand p q k w.2 < capacity p q a.val j k w.2 := by
  obtain ⟨V,many,l,hl,piv⟩ := yes
  obtain ⟨a,ha,top,ok⟩ := best hl piv
  exact ⟨V,many,a,ha,top,ok,fun _ _ _ h => costly r big sub out h many ha ok (level top 1)⟩

include good

theorem first (hs : stage p q j T F m x = .noPivot) :
    (∃ i u k w v, Wide p q j T F m x i u k w v) ∧
    ∀ i u k w v, Wide p q j T F m x i u k w v →
      pivots p q j k m x (JointBatchNine.rest j i u) = ∅ := by
  refine ⟨?_,fun _ _ _ _ _ h => JointBatchFailure.none r big sub good h out⟩
  unfold stage at hs
  split_ifs at hs
  first | contradiction | assumption

omit out in
theorem survives (hi : i ∈ rest p q j T F m (H+1) x y) (h : Probe p q j T F m i x y k w ∅) :
    ¬ Screen p q i j k x w.2 H :=
  fun ok => JointDoseUncovered.missed r big sub good hi h ok h.vis

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchReason
