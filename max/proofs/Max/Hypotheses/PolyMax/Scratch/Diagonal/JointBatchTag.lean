import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderRows

/-! # Keep the same four labels after testing both ends

The extra finite label can record actual unpaid incidences and
the first failed test at every entry. Work on the original F.
The exceptional starts are charged only once, even when many
different quartets witness a failure of repetition.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTag

open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointMixedSeparate Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R N : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x : Space} {d : Donors n}
  {α : Type} [Fintype α] {f : Donors n → Space → α}

def fiber (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (f : Donors n → Space → α) (t : Record n × α) :=
  T.filter fun x => applies T F t.1.1 x ∧ record p q j t.1.1 x = t.1 ∧ f t.1.1 x = t.2

def bill (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (f : Donors n → Space → α) (N : ℕ) :=
  (names p q T ×ˢ univ).biUnion fun t =>
    let S := fiber p q j T F f t
    if S.card ≤ 25*N then S else ∅

theorem count :
    ∃ C : ℕ, ∀ {α : Type} [Fintype α] {n : ℕ} [NeZero n] {p : Fin n → Space}
      {q : Fin n → ℝ} {j : Fin n},
      Ready p q → ∀ (T : Finset Space) (F : Finset (Edge n)) (f : Donors n → Space → α)
        (N : ℕ), (bill p q j T F f N).card ≤ C*Fintype.card α*n^24*N := by
  obtain ⟨K,cap⟩ := JointMixedColumns.size
  refine ⟨K*25,?_⟩
  intro α _ n _ p q j r T F f N
  apply (card_biUnion_le_card_mul _ _ (25*N) ?_).trans
  · rw [card_product,card_univ]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (cap (p := p) ⟨j,r.prepared.active j⟩ T))).trans_eq (by ring)
  intro t _
  dsimp only
  split <;> simp_all only [card_empty,Nat.zero_le]

variable (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
include r big rich

theorem copies (tx : x ∈ T) (active : applies T F d x) (away : x ∉ bill p q j T F f N) :
    ∃ U, N < U.card ∧ Rows p q j T F d x U ∧ ∀ z ∈ U, f d z = f d x := by
  let t := (record p q j d x,f d x)
  let S := fiber p q j T F f t
  have mem : x ∈ S := mem_filter.mpr ⟨tx,active,rfl,rfl⟩
  have hi : 25*N < S.card := by
    by_contra! low
    have valid := JointMixedColumns.valid r big rich.family.toAtScales active
    apply away
    exact mem_biUnion.mpr ⟨t,mem_product.mpr ⟨valid,mem_univ _⟩,by
      change x ∈ if S.card ≤ 25*N then S else ∅
      rwa [if_pos low]⟩
  have inj (a : Column) : Function.Injective (entry p q j d a) := by
    cases a with
    | none => exact Function.injective_id
    | some s =>
      have di := JointOrderSides.direction big rich.family.mixed (active.2 s)
      exact (involutive r di).injective
  obtain ⟨U,sub,keep,apart,bound⟩ := extend inj S {x} (singleton_subset_iff.mpr mem)
    (by simp [Apart])
  rw [show Fintype.card Column = 5 by simp [Column],show 5^2 = 25 by rfl,mul_comm] at bound
  have item (z) (hz : z ∈ U) :
      applies T F d z ∧ record p q j d z = record p q j d x ∧ f d z = f d x :=
    (mem_filter.mp (sub hz)).2
  refine ⟨U,lt_of_mul_lt_mul_left (hi.trans_le bound) (by decide : 0 ≤ (25:ℕ)),
    ⟨singleton_subset_iff.mp keep,sub.trans (filter_subset ..),
      fun z hz => (item z hz).1,?_,?_,?_,apart⟩,fun z hz => (item z hz).2.2⟩
  · exact fun z hz => congrArg (fun u : Record n => u.2.2.1) (item z hz).2.1
  · exact fun z hz a => congrArg (fun u : Record n => u.2.1 a) (item z hz).2.1
  intro z hz a b
  have e := congrArg (fun u : Record n => u.2.2.2 a b) (item z hz).2.1
  simpa only [record,decide_eq_decide] using e

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTag
