import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRemainder

/-! # A positive capped remainder repeats three distinct mates

All four donors are unpaid at both ends. On each fixed axis
one specified member of the triple is invisible on every copy.
This does not remove that member's actual return.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchDifferent

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointOrderScale JointOrderFour JointOrderRows JointOrderStar
open JointOrderReuse JointOrderCapacity JointDoseUncovered JointDoseNet
open JointWeakDeleteMerge (merge)
open JointBatchTrace JointBatchRemainder JointBatchNet
open JointBatchMenu JointBatchReason JointBatchTrio Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y : Space} {d : Donors n} {k : Axis}
  {D : Labels n} {i : Fin n} {z : Space}

def roster (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (H : ℕ) (U : Finset Space) (x : Space) :=
  (donors T x F).filter fun i =>
    let y := mate p q i j x
    y ∈ U ∧ i ∈ rest p q j T F (2*n^17) H x y

theorem choose (high : 0 < diversity p q j T F H U x) :
    ∃ d : Donors n, Function.Injective d ∧ (∀ s, d s ∈ roster p q j T F H U x) ∧
      Function.Injective (fun a : Fin 3 => mate p q (d a.succ) j x) := by
  let S := roster p q j T F H U x
  let f (i) := mate p q i j x
  have mem : Set.MapsTo f ↑S ↑U := fun _ hi => (mem_filter.mp hi).2.1
  have base : 6 < ∑ y ∈ U, min 3 (S.filter (fun i => f i = y)).card := by
    apply lt_of_lt_of_le (Nat.lt_of_sub_pos high)
    apply sum_le_sum
    intro y hy
    apply min_le_min le_rfl
    apply card_le_card
    intro i hi
    have e := mem_filter.mp (JointDoseUncovered.mem.mp hi).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨e.1,by dsimp only; rw [e.2]; exact ⟨hy,hi⟩⟩,e.2⟩
  have many : 6 < S.card := by
    rw [card_eq_sum_card_fiberwise mem]
    exact base.trans_le (sum_le_sum fun _ _ => min_le_right ..)
  have three : 3 ≤ (S.image f).card := by
    let g (y) := min 3 (S.filter fun i => f i = y).card
    have le : ∑ y ∈ U, g y ≤ ∑ _y ∈ S.image f, 3 := by
      have inc : S.image f ⊆ U := image_subset_iff.mpr fun _ h => mem h
      rw [← sum_subset inc (f := g) (by
        intro y _ out
        have emp : S.filter (fun i => f i = y) = ∅ :=
          filter_eq_empty_iff.mpr fun i hi eq => out (mem_image.mpr ⟨i,hi,eq⟩)
        simp [g,emp])]
      exact sum_le_sum fun _ _ => min_le_left ..
    rw [sum_const,smul_eq_mul] at le
    have := base.trans_le le
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card ↥(S.image f) by simpa using three)
  choose D hd eq using fun s => mem_image.mp (e s).property
  have inj : Function.Injective (fun a => f (D a)) := by
    intro a b h
    exact e.injective (Subtype.ext ((eq a).symm.trans (h.trans (eq b))))
  have low : (univ.image D).card < S.card :=
    lt_of_le_of_lt (card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])) (by omega)
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card low
  have first : i ∉ Set.range D := by
    rintro ⟨a,rfl⟩
    exact out (mem_image_of_mem _ (mem_univ _))
  refine ⟨Fin.cons i D,Fin.cons_injective_iff.mpr
    ⟨first,fun _ _ h => inj (congrArg f h)⟩,?_,?_⟩
  · intro a
    cases a using Fin.cases
    · exact hi
    rename_i a
    simpa using hd a
  simpa only [Fin.cons_succ] using inj

def Three (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (d : Donors n) (x : Space) :=
  Function.Injective fun a : Fin 3 => mate p q (d a.succ) j x

theorem stays (t : Trace p q j T F R h H d x k D U)
    (three : Three p q j d x) (hz : z ∈ U) : Three p q j d z :=
  fun a b h => three ((t.rows.pattern z hz (some a.succ) (some b.succ)).mp h)

theorem hidden (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T (2*n^17) F) (t : Trace p q j T F R h H d x k D U)
    (three : Three p q j d x) (l : Axis) :
    ∃ a : Fin 3, ∀ z ∈ U, ¬Visible p q (merge q (d a.succ) j) l (2*n^17) z := by
  have one : ∃ a : Fin 3, ¬Visible p q (merge q (d a.succ) j) l (2*n^17) x := by
    by_contra! vis
    let f (a : Fin 3) := decide (x l < mate p q (d a.succ) j x l)
    have inj : Function.Injective f := by
      intro a b eq
      have active := (t.rows.active x t.rows.anchor).2
      have u := active a.succ
      have v := active b.succ
      obtain ⟨tx,out⟩ := good.start u
      exact three (JointOrderMates.neighbor r (JointOrderSides.direction big sub u)
        (JointOrderSides.direction big sub v) (used r big sub u).1 (used r big sub v).1
        tx out (vis a) (vis b) (decide_eq_decide.mp eq))
    have bad := Fintype.card_le_of_injective f inj
    simp at bad
  obtain ⟨a,ha⟩ := one
  refine ⟨a,?_⟩
  intro z hz vi
  have eq : JointBatchReason.test p q j (2*n^17) z (d a.succ) l =
      JointBatchReason.test p q j (2*n^17) x (d a.succ) l :=
    congrArg (fun u : Marks => u.2.2.2.1 none a.succ l) (t.same z hz)
  simp only [JointBatchReason.test,if_pos vi,if_neg ha] at eq
  split at eq <;> contradiction

theorem repeated (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (hx : x ∈ kept p q j T F R h H)
    (high : 0 < diversity p q j T F H (kept p q j T F R h H) x) (k : Axis) :
    ∃ d D U, Trace p q j T F R h H d x k D U ∧ (∀ z ∈ U, Three p q j d z) ∧
      ∀ l, ∃ a : Fin 3, ∀ z ∈ U, ¬Visible p q (merge q (d a.succ) j) l (2*n^17) z := by
  obtain ⟨d,inj,live,three⟩ := choose high
  obtain ⟨D,U,t⟩ := JointBatchRemainder.copies r big rich hx inj
    (fun s => (mem_filter.mp (live s)).2) k
  exact ⟨d,D,U,t,fun _ hz => stays t three hz,hidden r big rich.family.mixed good t three⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchDifferent
