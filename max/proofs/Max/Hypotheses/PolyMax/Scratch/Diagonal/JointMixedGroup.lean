import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedColumns

/-! # A disjoint collection through any specified four-donor row

The row that triggered the test is present in the collection.
Across rows even the mates for different donors are disjoint.
Within a row a mate may serve several donors, always with the
same pattern of coincidences.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGroup

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedMinority JointMixedColumns
open JointMixedScales JointMixedScaleBudget JointMixedSeparate
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k N : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {d : Donors n} {x : Space}

structure Rows (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (d : Donors n) (x : Space) (U : Finset Space) : Prop where
  anchor : x ∈ U
  kept : U ⊆ T
  active : ∀ y ∈ U, applies T F d y
  sign : ∀ y ∈ U, plus p q y = plus p q x
  fixed : ∀ y ∈ U, ∀ a, location p q (entry p q j d a y) = location p q (entry p q j d a x)
  pattern : ∀ y ∈ U, ∀ a b,
    entry p q j d a y = entry p q j d b y ↔ entry p q j d a x = entry p q j d b x
  separate : Apart (entry p q j d) U

def Abundant (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (N : ℕ) :=
  ∀ x d, applies T F d x → ∃ U, N < U.card ∧ Rows p q j T F d x U

def matching (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (d : Donors n) (x : Space) :=
  T.filter fun y => applies T F d y ∧ record p q j d y = record p q j d x

theorem many (r : Ready p q) (big : Hub q j)
    (h : AtScales p q j T (senders j) k (tests n 18) F)
    (rich : JointMixedPatterns.Dense (fits p q j T) (fun _ => 25*N) F)
    (all : applies T F d x) :
    x ∈ matching p q j T F d x ∧ 25*N < (matching p q j T F d x).card := by
  obtain ⟨e,he,eq⟩ := Finset.mem_image.mp (all.2 0)
  obtain ⟨mem,hx⟩ := Finset.mem_filter.mp he
  have high := rich (record p q j d x) e mem ⟨valid r big h all,eq,x,hx,all,rfl⟩
  refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,all,rfl⟩,high.trans_le ?_⟩
  let V := F.filter (fits p q j T (record p q j d x) F)
  have get (f : V) : ∃ y ∈ starts T f.val.2, y ∈ matching p q j T F d x := by
    obtain ⟨_,_,_,y,hy,uses,tag⟩ := Finset.mem_filter.mp f.property
    exact ⟨y,hy,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,uses,tag⟩⟩
  choose y hy inside using get
  have first (f : V) : f.val.1 = d 0 := (Finset.mem_filter.mp f.property).2.2.1
  have second (f : V) : f.val.2 = JointMixedLocus.component p q (d 0) j (y f) := by
    rw [← first f]
    have mix := (Finset.mem_sigma.mp (h.mixed (Finset.mem_filter.mp f.property).1)).2
    exact recover (Finset.mem_filter.mp mix).1 (Finset.mem_filter.mp (hy f)).2
  have inj : Function.Injective (fun f : V => (⟨y f,inside f⟩ : matching p q j T F d x)) := by
    intro f g same
    have eq := (second f).trans ((congrArg (JointMixedLocus.component p q (d 0) j)
      (show y f = y g from congrArg Subtype.val same)).trans (second g).symm)
    exact Subtype.ext (Sigma.ext ((first f).trans (first g).symm) (heq_of_eq eq))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

theorem abundant (r : Ready p q) (big : Hub q j)
    (h : AtScales p q j T (senders j) k (tests n 18) F)
    (rich : JointMixedPatterns.Dense (fits p q j T) (fun _ => 25*N) F) :
    Abundant p q j T F N := by
  intro x d all
  obtain ⟨here,high⟩ := many r big h rich all
  have inj (a : Column) : Function.Injective (entry p q j d a) := by
    cases a with
    | none => exact Function.injective_id
    | some s =>
      have use := used r big (h.mixed.trans (JointMixedScales.sub (Finset.Subset.refl _))) (all.2 s)
      have mem := (Finset.mem_sigma.mp (h.mixed use.2.2.2.2)).1
      exact (involutive r (show Directed q (d s) j from
        ⟨(Finset.mem_erase.mp mem).1,big _⟩)).injective
  obtain ⟨U,sub,keep,free,pay⟩ := extend inj (matching p q j T F d x) {x}
    (Finset.singleton_subset_iff.mpr here) (by simp [Apart])
  rw [show Fintype.card Column = 5 by simp [Column],show 5^2 = 25 by rfl,mul_comm] at pay
  refine ⟨U,lt_of_mul_lt_mul_left (high.trans_le pay) (by decide : 0 ≤ (25:ℕ)),
    Finset.singleton_subset_iff.mp keep,sub.trans (Finset.filter_subset ..),
    fun y hy => (Finset.mem_filter.mp (sub hy)).2.1,?_,?_,?_,free⟩
  · intro y hy
    exact congrArg (fun t : Record n => t.2.2.1) (Finset.mem_filter.mp (sub hy)).2.2
  · intro y hy a
    exact congrArg (fun t : Record n => t.2.1 a) (Finset.mem_filter.mp (sub hy)).2.2
  intro y hy a b
  have e := congrArg (fun t : Record n => t.2.2.2 a b) (Finset.mem_filter.mp (sub hy)).2.2
  simpa only [record,decide_eq_decide] using e

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGroup
