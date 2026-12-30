import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableTable
import Max.Hypotheses.PolyMax.Challenge.Record.Transfer

/-! # Splitting one spectator with exact preservation of the physical graph

An unused label can receive an arbitrary opposite pair. A duplicate
of strength zero can also be inserted at any label, even one being
reversed. These operations do not introduce any new pole positions
before perturbation. The connected component is compared in the
ambient time-position space to keep both graph types identical.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelSplit

open Electrostatics Challenge Record Set Filter Topology Component Transport EndMap

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open StableTable StableTip

variable {n : ℕ} {A : P n} {i j : Fin n} {s : ℝ} {x z : Space} {t : unitInterval}

def add (A : P n) (j : Fin n) (s : ℝ) : P (n+1) := (duplicate A.1 j,split A.2 j s)

def Allowed (i j : Fin n) (s : ℝ) := i ≠ j ∨ s = 0

theorem active {q : Fin n → ℝ} (h : Allowed i j s) : split q j s i.succ = q i := by
  rcases h with h|rfl
  · simp [split,balanced,h]
  simp [split]

theorem path (h : Allowed i j s) (q : Fin n → ℝ) (t : unitInterval) :
    move (split q j s) i.succ t = split (move q i t) j s := by
  ext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [move,Ne.symm i.succ_ne_zero]
  by_cases e : l = i
  · subst l
    rw [active h,move,Function.update_self,active h,move,Function.update_self]
  rw [move,Function.update_of_ne (mt Fin.succ_inj.mp e)]
  simp only [split,Pi.add_apply,Fin.cons_succ,move,Function.update_of_ne e]

theorem reg {p : Fin n → Space} {q : Fin n → ℝ} :
    Nondegenerate (duplicate p j) (split q j s) x ↔ Nondegenerate p q x := by
  refine ⟨fun h => ?_,fun h => Record.regular h j s⟩
  obtain ⟨⟨off,zero⟩,bij⟩ := h
  rw [same] at zero bij
  exact ⟨⟨fun k => by simpa [duplicate] using off k.succ,zero⟩,bij⟩

theorem graph (h : Allowed i j s) (A : P n) :
    StableChart.regular i.succ (add A j s) = StableChart.regular i A := by
  ext a
  change Nondegenerate (duplicate A.1 j) (move (split A.2 j s) i.succ a.1) a.2 ↔ _
  rw [path h,reg]
  rfl

theorem arrive (h : Allowed i j s) (e : Ends A.1 A.2 i x t z) :
    Ends (add A j s).1 (add A j s).2 i.succ x t z := by
  obtain ⟨⟨⟨off,zero⟩,bad⟩,start,cl⟩ := e
  have live := Record.regular start j s
  refine ⟨?_,live,?_⟩
  · change FoldWindow.Event (duplicate A.1 j) (split A.2 j s) i.succ t z
    rw [FoldWindow.Event,path h,reg]
    exact ⟨⟨duplicate_off off j,by rw [same]; exact zero⟩,bad⟩
  have link : ((0:unitInterval),x) ∈ StableChart.regular i A := (base start i).property
  have ext : ((0:unitInterval),x) ∈ StableChart.regular i.succ (add A j s) :=
    (base live i.succ).property
  suffices (t,z) ∈ closure
      (connectedComponentIn (StableChart.regular i.succ (add A j s)) (0,x)) by
    rw [connectedComponentIn_eq_image ext] at this
    exact this
  rw [graph h A,connectedComponentIn_eq_image link]
  exact cl

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelSplit
