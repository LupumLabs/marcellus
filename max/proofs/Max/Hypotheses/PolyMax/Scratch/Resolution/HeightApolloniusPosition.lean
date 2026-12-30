import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProfiles
import Max.Hypotheses.PolyMax.Challenge.Position
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Two disjoint profile ties force four coplanar sites

Even if the two tests represent the same geometric plane or sphere,
their coefficient identity makes the four endpoints affinely
dependent. General position therefore forbids two disjoint ties
on more observations than the quadratic chart price. This hypothesis
concerns the source positions. The observation positions are arbitrary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPosition

open Challenge HeightApolloniusForm HeightApolloniusTransfer HeightApolloniusProfiles
open scoped Matrix

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {S : Set Space} {x : Space}
  {i j k l : Fin n} {s t : ℝ}

theorem independent (gp : GeneralPosition p) (e : Fin 4 ↪ Fin n) :
    ¬Same (ratio (p (e 1)) (p (e 0)) s) (ratio (p (e 2)) (p (e 3)) t) := by
  rintro ⟨a,_,h⟩
  have lead : 1-s = a*(1-t) := congrArg Prod.fst h
  let c : Fin 3 → ℝ := ![1,-a,a*t]
  have zero : c ᵥ* edges p e = 0 := by
    funext j
    have h' := congrArg (fun A : Form => A.2.1 j) h
    simp only [ratio,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Prod.smul_snd,Prod.smul_fst]
      at h'
    simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three,c,edges,Matrix.cons_val_two]
    linear_combination -1/2 * h' - (p (e 0) j) * lead
  have bad := congrFun (Matrix.eq_zero_of_vecMul_eq_zero (gp e) zero) 0
  norm_num [c] at bad

theorem disjoint (gp : GeneralPosition p)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    ¬Same (ratio (p i) (p j) s) (ratio (p k) (p l) t) := by
  let e : Fin 4 ↪ Fin n := ⟨![j,i,k,l],by
    intro u v h
    fin_cases u <;> fin_cases v <;>
      simp_all [Matrix.cons_val_two,Matrix.cons_val_three,Ne.symm]⟩
  exact independent gp e

theorem distinct (gp : GeneralPosition p) (inj : Function.Injective p)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    Distinct (ratio (p i) (p j) s) (ratio (p k) (p l) t) :=
  ⟨ratio_ne (inj.ne ij) s,ratio_ne (inj.ne kl) t,disjoint gp ij kl ik il jk jl⟩

theorem limit (price : Limited S K) (gp : GeneralPosition p) (inj : Function.Injective p)
    (hx : x ∈ S) (off : ∀ i, x ≠ p i)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (left : profile S x (p i) = profile S x (p j))
    (right : profile S x (p k) = profile S x (p l)) : S.encard ≤ K := by
  obtain ⟨s,hs⟩ := repeated hx (off i) (off j) left
  obtain ⟨t,ht⟩ := repeated hx (off k) (off l) right
  apply transfer price (distinct gp inj ij kl ik il jk jl (s := s) (t := t))
  · exact fun y hy => by rw [ratio_value,hs y hy,sub_self]
  exact fun y hy => by rw [ratio_value,ht y hy,sub_self]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPosition
