import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchDull
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTag

/-! # Name the senders before passing to disjoint rows

On a chosen coordinate a visible family member either faces
one fixed costly leader or is outweighed by three fixed invisible
senders. Naming the three slots costs at most n^3.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrio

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
open JointBatchLead JointBatchFailure JointBatchReason
open JointDoseUncovered (rest)
open JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointBatchScale (mass)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a l : ↥(senders j)} {d : ℤ} {t : ℝ}

abbrev Labels (n : ℕ) := Fin 3 → Fin n

def Leader (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (k : Axis)
    (m : ℕ) (i : Fin n) :=
  ∃ V : Finset ↥(senders j), n ≤ V.card+3 ∧ ∃ a ∈ V, a.val = i ∧
    Top p q j k x V a ∧ Pivotal p q j k (m+n+2) x V a

def Triple (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (k : Axis)
    (m : ℕ) (D : Labels n) :=
  Function.Injective D ∧ ∀ s, ∃ a ∈ JointBatchDull.high p q j x k m, a.val = D s

def Fits (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (k : Axis)
    (m : ℕ) (D : Labels n) :=
  (SignalAt p q j x k m → Leader p q j x k m (D 0)) ∧
    (¬SignalAt p q j x k m → (∃ a : ↥(senders j), Visible p q (merge q a.val j) k m x) →
      Triple p q j x k m D)

def namesAt (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space)
    (k : Axis) (m : ℕ) : Labels n :=
  if h : ∃ D, Fits p q j x k m D then h.choose else fun _ => j

theorem roles (r : Ready p q) (big : Hub q j) (off : ∀ i, x ≠ p i) (k : Axis) (m : ℕ) :
    Fits p q j x k m (namesAt p q j x k m) := by
  suffices ex : ∃ D, Fits p q j x k m D by
    rw [namesAt,dif_pos ex]
    exact ex.choose_spec
  by_cases yes : SignalAt p q j x k m
  · obtain ⟨V,many,l,hl,base⟩ := yes
    obtain ⟨a,ha,top,piv⟩ := best hl base
    have sig : SignalAt p q j x k m := ⟨V,many,l,hl,base⟩
    exact ⟨fun _ => a.val,fun _ => ⟨V,many,a,ha,rfl,top,piv⟩,
      fun no => (no sig).elim⟩
  by_cases vis : ∃ a : ↥(senders j), Visible p q (merge q a.val j) k m x
  · obtain ⟨a,ha⟩ := vis
    have card : Fintype.card (Fin 3) ≤ Fintype.card ↥(JointBatchDull.high p q j x k m) := by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact JointBatchDull.three r big off yes ha
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
    refine ⟨fun s => (e s).val.val,fun y => (yes y).elim,fun _ _ => ⟨?_,?_⟩⟩
    · exact fun _ _ eq => e.injective (Subtype.ext (Subtype.ext eq))
    exact fun s => ⟨_,(e s).property,rfl⟩
  exact ⟨fun _ => j,fun y => (yes y).elim,fun _ a => (vis a).elim⟩

variable {D : Labels n} (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)

include r big sub in
theorem expensive (hs : JointBatchReason.test p q j m x i k = .expensive) (fit : Fits p q j x k m D)
    (out : ¬covers p q j T F m 1 2 x) :
    Leader p q j x k m (D 0) ∧ ∀ u y w, Probe p q j T F m u x y k w ∅ →
      2*demand p q k w.2 < capacity p q (D 0) j k w.2 := by
  have yes : SignalAt p q j x k m := by
    simp only [JointBatchReason.test] at hs
    split_ifs at hs
    assumption
  refine ⟨fit.1 yes,?_⟩
  obtain ⟨V,many,a,ha,eq,top,piv⟩ := fit.1 yes
  intro u y w h
  rw [← eq]
  exact costly r big sub out h many ha piv (level top 1)

include big sub in
theorem missing (hi : i ∈ donors T x F) (hs : JointBatchReason.test p q j m x i k = .noSignal)
    (fit : Fits p q j x k m D) : Triple p q j x k m D := by
  have d := JointOrderSides.direction big sub hi
  have visible : Visible p q (merge q i j) k m x ∧ ¬ SignalAt p q j x k m := by
    simp only [JointBatchReason.test] at hs
    split_ifs at hs
    exact ⟨by assumption,by assumption⟩
  exact fit.2 visible.2 ⟨⟨i,mem_erase.mpr ⟨d.ne,mem_univ _⟩⟩,visible.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrio
