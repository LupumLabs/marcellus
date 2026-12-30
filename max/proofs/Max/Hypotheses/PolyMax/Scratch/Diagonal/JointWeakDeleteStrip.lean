import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMenu

/-! # Testing all planes on one physical sender population

The list of at most eight times n cubed normals is generated from
the changes and widths before choosing any subset of the senders.
After both the plane and the subset are chosen, the entire covered
portion, when of size at least three, still fits one listed normal.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStrip

open Electrostatics JointWeakDeletePlane JointWeakDeleteMenu JointWeakDeleteCofactor
open JointWeakDeleteMerge JointWeakDeleteVertex RayPruneProjectionAtom
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {c : ℝ}
  {j : Fin n} {T : Finset (Fin n)} {b : Fin n → ℝ}

def shift (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j i : Fin n) :=
  field p (merge q i j) x - field p q x

def hits (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n)
    (b : Fin n → ℝ) (T : Finset (Fin n)) (e : Space) :=
  T.filter fun i => |delta p q x e j i| ≤ b i

def menu (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) (b : Fin n → ℝ) :=
  (Finset.univ.image (normal (shift p q x j) b)).filter fun e => ‖e‖ = 1

theorem size (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n)
    (b : Fin n → ℝ) : (menu p q x j b).card ≤ 8*n^3 :=
  (Finset.card_filter_le ..).trans (Finset.card_image_le.trans
    ((Finset.card_univ).trans_le (JointWeakDeleteMenu.count n)))

theorem live (hc : 0 ≤ c) (th : Thick p q c) (root : Equilibrium p q x)
    (sub : T ⊆ Finset.univ.erase j) : Live (shift p q x j) T := by
  intro f mem
  apply nonsingular
  intro e unit
  by_contra! low
  let D := (Finset.univ.erase j).filter fun i => |delta p q x e j i| ≤ c
  have inc : ∀ a, f a ∈ D := by
    intro a
    have h := low a
    rw [Function.comp_apply,shift,change] at h
    exact Finset.mem_filter.mpr ⟨sub (mem a),h.trans hc⟩
  let g : Fin 3 → D := fun a => ⟨_,inc a⟩
  have inj : Function.Injective g := fun _ _ eq => f.injective (congrArg Subtype.val eq)
  have high : 3 ≤ D.card := by simpa using Fintype.card_le_of_injective g inj
  exact (show ¬ (3 ≤ 2) by decide) (high.trans (th x root e unit j))

theorem cover (hc : 0 ≤ c) (th : Thick p q c) (root : Equilibrium p q x)
    (sub : T ⊆ Finset.univ.erase j) (unit : ‖e‖ = 1)
    (many : 3 ≤ (hits p q x j b T e).card) :
    ∃ d ∈ menu p q x j b, hits p q x j b T e ⊆ hits p q x j b T d := by
  have fit : Fits (shift p q x j) b (hits p q x j b T e) := by
    refine ⟨e,fun i hi => ?_,unit⟩
    rw [shift,change]
    exact (Finset.mem_filter.mp hi).2
  have inc := (show hits p q x j b T e ⊆ T from Finset.filter_subset ..).trans sub
  obtain ⟨t,_,nd,yes⟩ := JointWeakDeleteMenu.choose many (live hc th root inc) fit
  refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,nd⟩,?_⟩
  intro i hi
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,?_⟩
  rw [← change]
  exact yes i hi

theorem test (hc : 0 ≤ c) (th : Thick p q c) (root : Equilibrium p q x)
    (sub : T ⊆ Finset.univ.erase j) {k : ℕ} (hk : 2 ≤ k) :
    (∀ e : Space, ‖e‖ = 1 → (hits p q x j b T e).card ≤ k) ↔
      ∀ d ∈ menu p q x j b, (hits p q x j b T d).card ≤ k := by
  refine ⟨fun h _ hd => h _ (Finset.mem_filter.mp hd).2,fun h e unit => ?_⟩
  by_contra! high
  obtain ⟨d,mem,inc⟩ := cover hc th root sub unit ((Nat.succ_le_succ hk).trans high)
  exact high.not_ge ((Finset.card_le_card inc).trans (h d mem))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStrip
