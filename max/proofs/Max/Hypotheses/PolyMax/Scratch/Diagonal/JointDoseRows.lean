import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSender

/-! # A fixed quartet must meet the demand on the same disjoint copies

Read just the first donor's actual rows. The other three columns
are tested without using their pairings or asking whether their
prospective edges survived. Use both original locations and signs.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRows

open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate JointMixedColumns
open JointMixedGroup JointMixedGroupPrice JointOrderStar JointOrderReuse JointOrderFour
open JointOrderRows JointOrderCapacity JointDoseSender Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y z : Space} {d : Donors n}

def anchors (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x y : Space) :=
  T.filter fun z => i ∈ donors T z F ∧ plus p q z = plus p q x ∧
    location p q z = location p q x ∧
      location p q (mate p q i j z) = location p q y

def fits (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (L : ℕ) (x y : Space) (d : Donors n) :=
  (anchors p q j (d 0) T F x y).filter fun z =>
    let w := mate p q (d 0) j z
    Tested p q j d L z w ∧ ∀ a, d a ∈ sendersFor p q j (d 0) L z w

theorem copies (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T L F) (s : Shared p q j T F d x y) (row : Rows p q j T F d x U) :
    U ⊆ fits p q j T F L x y d := by
  intro z hz
  have h := JointOrderRows.copies s row hz
  have entryEq : location p q (mate p q (d 0) j z) = location p q y := by
    rw [← s.2 0]
    exact row.fixed z hz (some 0)
  have member (a) : d a ∈ users p q j T F z (mate p q (d 0) j z) :=
    mem_filter.mpr ⟨h.1.2 a,h.2 a⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨row.kept hz,h.1.2 0,row.sign z hz,
    row.fixed z hz none,entryEq⟩,fun _ => necessary r big sub good h,
    fun a => allowed r big sub good (member 0) (member a)⟩

theorem population (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (good : Good p q j T L F) (s : Shared p q j T F d x y) :
    R*n^32 < (fits p q j T F L x y d).card := by
  obtain ⟨U,high,row⟩ := rich.abundant x d s.1
  exact high.trans_le (card_le_card (copies r big rich.family.mixed good s row))

def Thin (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (L R H : ℕ) (x y : Space) :=
  ∃ i ∈ users p q j T F x y, ∃ E : Finset (Fin n), E.card ≤ H ∧
    ∀ d : Donors n, d 0 = i → Function.Injective d →
      (∀ a, d a ∈ sendersFor p q j i L x y) → (∀ a, d a = i ∨ d a ∉ E) →
        (fits p q j T F L x y d).card ≤ R*n^32

theorem cap (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (good : Good p q j T L F) (thin : Thin p q j T F L R H x y) :
    tally p q j T F x y ≤ H := by
  obtain ⟨i,hi,E,low,few⟩ := thin
  let users' := users p q j T F x y
  let S := insert i (users' \ E)
  have sub : S ⊆ users' := insert_subset hi sdiff_subset
  suffices three : S.card ≤ 3 by
    have le : (users' \ E).card ≤ S.card := card_le_card (subset_insert ..)
    have due := card_le_card_sdiff_add_card (s := users') (t := E)
    change users'.card - 3 ≤ H
    omega
  by_contra! high
  have le : Fintype.card (Fin 4) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact high
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le le
  let e := Equiv.swap (g 0) (⟨i,mem_insert_self ..⟩ : S)
  let d (a) := (e (g a)).val
  have a0 : d 0 = i := by simp [d,e]
  have inj : Function.Injective d := fun _ _ h => g.injective (e.injective (Subtype.ext h))
  have mem (a) : d a ∈ S := (e (g a)).property
  have use (a) := mem_filter.mp (sub (mem a))
  have s : Shared p q j T F d x y := ⟨⟨inj,fun a => (use a).1⟩,fun a => (use a).2⟩
  exact (population r big rich good s).not_ge (few d a0 inj
    (fun a => allowed r big rich.family.mixed good hi (sub (mem a)))
    (fun a => (mem_insert.mp (mem a)).imp_right fun h => (mem_sdiff.mp h).2))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRows
