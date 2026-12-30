import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDrift

/-! # Four fixed lengths per pair of sites

The inner labels are a prefix of the distances to a nearest pole,
including all ties at the cutoff. One candidate per last label suffices.
For that prefix we use one intersite distance and three crossover
lengths. The chosen candidate for the observation maximizes the
two-sided ratio across the entire fixed list.

The construction includes zero distances, zero bias, zero combined
inner charge and an empty exterior. No positive lower bound on any
source strength or intersite distance is imposed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLengths

open Electrostatics RaySplit RayCrossover Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {i : Fin n} {M : ℝ}

abbrev Index (n : ℕ) := Fin n × Fin 4

def group (p : Fin n → Space) (i j : Fin n) :=
  univ.filter fun k => dist (p i) (p k) ≤ dist (p i) (p j)

def lengths (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : Index n) :=
  let s := group p i u.1
  let A := load q s
  let B := grade p q (p i) s
  let W := ‖bias p q (p i) s‖
  ![dist (p i) (p u.1),cut 3 A B,cut 2 A W,cut 1 W B] u.2

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : Index n) :
    0 ≤ lengths p q i u := by
  rcases u with ⟨j,k⟩
  have a := load_nonneg q (group p i j)
  have b := grade_nonneg p q (p i) (group p i j)
  fin_cases k
  · exact dist_nonneg
  · exact cut_nonneg 3 a b
  · exact cut_nonneg 2 a (norm_nonneg _)
  exact cut_nonneg 1 (norm_nonneg _) b

theorem layout (off : x ≠ p i) (nearest : ∀ k, dist x (p i) ≤ dist x (p k)) :
    ∃ j, Layout p x (p i) (group p i j) := by
  let T := univ.filter fun k => dist (p i) (p k) ≤ 4 * dist x (p i)
  have mem : i ∈ T := mem_filter.mpr ⟨mem_univ _,by rw [dist_self]; positivity⟩
  obtain ⟨j,hj,big⟩ := exists_max_image T (fun k => dist (p i) (p k)) ⟨i,mem⟩
  refine ⟨j,dist_pos.mpr off,nearest,?_,?_⟩
  · exact fun _ h => (mem_filter.mp h).2.trans (mem_filter.mp hj).2
  intro k hk
  exact lt_of_not_ge fun lo => (mem_compl.mp hk)
    (mem_filter.mpr ⟨mem_univ _,big k (mem_filter.mpr ⟨mem_univ _,lo⟩)⟩)

theorem select (off : x ≠ p i) (nearest : ∀ k, dist x (p i) ≤ dist x (p k))
    (slope : dist x (p i) * Conditioned.slope p q x ≤ M) (hf : ‖field p q x‖ ≤ M) :
    ∃ (u : Index n) (k : ℝ), ‖fderiv ℝ (field p q) x (x-p i) - k • field p q x‖ ≤
      524288 * tail (dist x (p i)) (lengths p q i u) * M := by
  obtain ⟨j,h⟩ := layout off nearest
  let value (u : Index n) := tail (dist x (p i)) (lengths p q i u)
  obtain ⟨u,_,big⟩ := exists_max_image univ value ⟨(i,0),mem_univ _⟩
  have e := RayCrossover.nonneg h.pos.le (nonneg p q i u)
  exact ⟨u,RayDrift.pay h e slope hf (fun k => big (k,0) (mem_univ _))
    (big (j,1) (mem_univ _)) (big (j,2) (mem_univ _)) (big (j,3) (mem_univ _))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLengths
