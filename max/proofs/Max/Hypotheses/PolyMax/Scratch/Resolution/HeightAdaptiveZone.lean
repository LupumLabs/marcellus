import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusBands

/-! # Common source choices across a set of rows

For a fixed centre c, each row x has a lower and an upper set of labels,
cut at r/65536 and 65536r with r the distance from x to c. The labels in
their difference are unresolved. Among rows with at most b such labels,
binning the lower rank in intervals of length b+1 leaves at most 2b
unresolved labels across the whole bin. The same interior and exterior
labels then work for every row, with no requirement on the ratio of
largest and smallest radii or on separation between sources.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveZone

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {p : Fin n → Space} {c x y : Space} {S : Finset Space}

def lower (p : Fin n → Space) (c x : Space) :=
  univ.filter fun i => 65536 * dist c (p i) ≤ dist x c

def upper (p : Fin n → Space) (c x : Space) :=
  univ.filter fun i => dist c (p i) < 65536 * dist x c

def middle (p : Fin n → Space) (c x : Space) := upper p c x \ lower p c x

theorem nested (p : Fin n → Space) (le : dist x c ≤ dist y c) :
    lower p c x ⊆ lower p c y :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans le⟩

theorem inside (p : Fin n → Space) (pos : 0 < dist x c) :
    lower p c x ⊆ upper p c x := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,by linarith only [pos,(mem_filter.mp hi).2]⟩

theorem edge {i : Fin n} (h : i ∈ middle p c x) :
    dist c (p i) < 65536 * dist x c ∧ dist x c < 65536 * dist c (p i) := by
  obtain ⟨a,d⟩ := mem_sdiff.mp h
  exact ⟨(mem_filter.mp a).2,lt_of_not_ge fun u => d (mem_filter.mpr ⟨mem_univ _,u⟩)⟩

def index (p : Fin n → Space) (c : Space) (b : ℕ) (x : Space) : Fin (n/(b+1)+1) :=
  ⟨(lower p c x).card/(b+1),Nat.lt_succ_of_le (Nat.div_le_div_right
    ((card_le_univ _).trans_eq (Fintype.card_fin _)))⟩

theorem width (tie : index p c b x = index p c b y) :
    (lower p c y).card ≤ (lower p c x).card+b := by
  have eq : (lower p c x).card/(b+1) = (lower p c y).card/(b+1) := congrArg Fin.val tie
  have ay := Nat.mod_add_div (lower p c y).card (b+1)
  have ax := Nat.mod_add_div (lower p c x).card (b+1)
  rw [eq] at ax
  have r := Nat.mod_lt (lower p c y).card (show 0 < b+1 by omega)
  omega

def Eligible (p : Fin n → Space) (c : Space) (b : ℕ) (T : Finset Space) : Prop :=
  ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ (∀ x ∈ T, 8*U ≤ dist x c ∧ 8*dist x c ≤ V) ∧
    ∃ E : Finset (Fin n), E.card ≤ 2*b ∧
      ∀ i ∉ E, dist c (p i) ≤ U/1024 ∨ 128*V ≤ dist c (p i)

theorem eligible (pos : ∀ x ∈ S, 0 < dist x c) (ne : S.Nonempty)
    (light : ∀ x ∈ S, (middle p c x).card ≤ b)
    (tie : ∀ x ∈ S, ∀ y ∈ S, index p c b x = index p c b y) : Eligible p c b S := by
  obtain ⟨x,hx,lo⟩ := exists_min_image S (fun x => dist x c) ne
  obtain ⟨y,hy,hi⟩ := exists_max_image S (fun y => dist y c) ne
  have px := pos x hx
  have py := pos y hy
  refine ⟨dist x c/8,8*dist y c,by positivity,by positivity,?_,
    upper p c y \ lower p c x,?_,?_⟩
  · intro z hz
    exact ⟨by linarith only [lo z hz],by linarith only [hi z hz]⟩
  · have le := width (tie x hx y hy)
    have lt := light y hy
    have low := inside p py
    rw [middle,card_sdiff_of_subset low] at lt
    rw [card_sdiff_of_subset ((nested p (lo y hy)).trans low)]
    omega
  intro i he
  by_cases h : i ∈ lower p c x
  · left
    linarith only [(mem_filter.mp h).2,px]
  right
  have out : 65536 * dist y c ≤ dist c (p i) :=
    le_of_not_gt fun u => he (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,h⟩)
  linarith only [py,out]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveZone
