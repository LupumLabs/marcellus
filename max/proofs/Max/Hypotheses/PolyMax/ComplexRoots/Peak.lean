import Max.Hypotheses.PolyMax.ComplexRoots.Continuation

/-! # Maximal finite families of simple complex roots

The maximum ranges over simple roots alone. Entire components of
singular solutions may be present, even at a maximizing parameter. -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {A ι : Type} [Fintype ι] {F : A → Vec ι → Vec ι} {B : ℕ}

def Bounded (F : A → Vec ι → Vec ι) (B : ℕ) : Prop :=
  ∀ a (s : Finset (Vec ι)), (∀ z ∈ s, Simple (F a) z) → s.card ≤ B

namespace Bounded

variable (h : Bounded F B)

theorem finite (h : Bounded F B) (a) : {z | Simple (F a) z}.Finite := by
  by_contra inf
  obtain ⟨s,sub,e⟩ := Set.Infinite.exists_subset_card_eq inf (B+1)
  exact Nat.not_succ_le_self B (e.ge.trans (h a s (fun _ hz => sub hz)))

def fiber (h : Bounded F B) (a) := (h.finite a).toFinset

@[simp] theorem mem {a : A} {x : Vec ι} : x ∈ h.fiber a ↔ Simple (F a) x :=
  Set.Finite.mem_toFinset _

theorem card (a) : (h.fiber a).card ≤ B := h a _ fun _ hz => (h.mem).mp hz

def good (h : Bounded F B) : Set A := {a | ∀ b, (h.fiber b).card ≤ (h.fiber a).card}

theorem good_nonempty [Nonempty A] : h.good.Nonempty := by
  let count (a : A) := (h.fiber a).card
  have fin : (range count).Finite := Set.finite_iff_bddAbove.mpr
    ⟨B,Set.forall_mem_range.mpr (h.card)⟩
  obtain ⟨_,⟨a,rfl⟩,max⟩ := Set.exists_max_image _ id fin (range_nonempty _)
  exact ⟨a,fun b => max (count b) (mem_range_self b)⟩

variable {h} {a b : A}

/-- A moving copy of the initial fiber exhausts every new simple root. -/
theorem complete (ha : a ∈ h.good) {g : h.fiber a → Vec ι}
    (inj : Function.Injective g) (sol : ∀ j, Simple (F b) (g j)) :
    b ∈ h.good ∧ Finset.univ.image g = h.fiber b := by
  have sub : Finset.univ.image g ⊆ h.fiber b := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (h.mem).mpr (sol j)
  have size : (Finset.univ.image g).card = (h.fiber a).card := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
  refine ⟨fun c => (ha c).trans (size.ge.trans (Finset.card_le_card sub)),?_⟩
  exact Finset.eq_of_subset_of_card_le sub ((ha b).trans_eq size.symm)

def total (h : Bounded F B) (W : Vec ι → ℝ) (a) := ∑ z ∈ h.fiber a, W z

theorem total_eq (ha : a ∈ h.good) {g : h.fiber a → Vec ι}
    (inj : Function.Injective g) (sol : ∀ j, Simple (F b) (g j)) (W : Vec ι → ℝ) :
    h.total W b = ∑ j, W (g j) := by
  rw [total,← (complete ha inj sol).2,Finset.sum_image inj.injOn]

theorem total_le (h : Bounded F B) {J : Type} [Fintype J] {g : J → Vec ι}
    (inj : Function.Injective g) (sol : ∀ j, Simple (F b) (g j))
    {W : Vec ι → ℝ} (pos : ∀ z, 0 ≤ W z) :
    ∑ j, W (g j) ≤ h.total W b := by
  rw [← Finset.sum_image inj.injOn,total]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pos _)
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  exact (h.mem).mpr (sol j)

theorem generic {u : ℂ → A} {t : ℂ} (ha : u t ∈ h.good)
    (pol : Pencil (F ∘ u)) : ∀ᶠ v in cofinite, u v ∈ h.good := by
  have reg (j : h.fiber (u t)) : Simple ((F ∘ u) t) j.val := (h.mem).mp j.property
  filter_upwards [continuation pol Subtype.val_injective reg] with v hv
  obtain ⟨w,inj,sol⟩ := hv
  exact (complete (b := u v) ha inj sol).1

end Bounded

end
end Max.Hypotheses.PolyMax.ComplexRoots
