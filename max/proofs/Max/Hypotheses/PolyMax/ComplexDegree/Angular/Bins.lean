import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Ratio
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Collision
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Kernel

/-! # Cubic growth of the direction labels -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments.PathTest

variable {m n : ℕ} {p : Fin n → Space} {x : Fin m → Space}

def view (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (z : Space) (i : Fin n) :=
  direction z (p (e i)) (p (e (finRotate n i)))

def label (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (x : Fin m → Space)
    (t : Fin n → Choice) (j : Fin m) (i : Fin n) := bin (t i) (view p e (x j) i)

def regions (n : ℕ) := 8^3 * (4*n + 1)^3

def edgeLabel (a b : Fin n → Space) (x : Fin m → Space) (t : Fin n → Choice)
    (j : Fin m) (i : Fin n) := bin (t i) (direction (x j) (a i) (b i))

theorem edge_label_bound {a b : Fin n → Space} (distinct : ∀ i, a i ≠ b i)
    (left : ∀ j i, x j ≠ a i) (right : ∀ j i, x j ≠ b i) (t : Fin n → Choice) :
    (univ.image (edgeLabel a b x t)).card ≤ regions n := by
  let tests (i : Fin n) : Option (Fin 3) → Set (Fin m)
    | some k => {j | 0 ≤ direction (x j) (a i) (b i) k}
    | none => {j | (t i).2.val ≤ (direction (x j) (a i) (b i) (t i).1)^2}
  have ok (i : Fin n) (k) : Ratio x (fun j => direction (x j) (a i) (b i) k) :=
    direction_ratio (distinct i) (fun j => left j _) (fun j => right j _) k
  have valid (z : Fin n × Option (Fin 3)) : tests z.1 z.2 ∈ quartics x := by
    rcases z with ⟨i,_|k⟩
    · exact ((ok i (t i).1).squares _).1
    · exact (ok i k).sign
  have read (j l : Fin m) (h : ∀ z : Fin n × Option (Fin 3), j ∈ tests z.1 z.2 ↔
      l ∈ tests z.1 z.2) : edgeLabel a b x t j = edgeLabel a b x t l := by
    funext i
    apply Prod.ext
    · funext k
      exact decide_eq_decide.mpr (h (i,some k))
    exact decide_eq_decide.mpr (h (i,none))
  simpa only [regions,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,mul_comm n 4]
    using code_count x _ _ valid read

theorem label_bound (hn : 2 ≤ n) (hp : Function.Injective p) (off : ∀ j i, x j ≠ p i)
    (e : Equiv.Perm (Fin n)) (t : Fin n → Choice) :
    (univ.image (label p e x t)).card ≤ regions n :=
  edge_label_bound (a := fun i => p (e i)) (b := fun i => p (e (finRotate n i)))
    (fun i => hp.ne (edge_ne hn e i)) (fun j _ => off j _) (fun j _ => off j _) t

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
