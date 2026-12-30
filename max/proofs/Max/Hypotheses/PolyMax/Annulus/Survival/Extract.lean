import Max.Hypotheses.PolyMax.Annulus.Survival.Weight
import Max.Hypotheses.PolyMax.Annulus.Survival.Frame

/-! # One family of groups controls every solution and every signing -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Blocks

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Lift
open scoped Classical

variable {n m k B : ℕ} {X : ℝ} {o : Fin n} {g : Blocks n m k} {r : Fin n → ℂ}

private theorem greatest (hx : 2 ≤ X) (nz : ∀ i, r i ≠ 0) {j : Fin n} (hj : j ∈ g.pool)
    (peak : g.peak (relative X o r) = relative X o r j) :
    IsGreatest ((fun i => ‖r i‖^2) '' (g.pool : Set (Fin n))) (‖r j‖^2) := by
  refine ⟨⟨j,hj,rfl⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  have le : relative X o r i ≤ relative X o r j :=
    (Finset.le_sup' (relative X o r) (show i ∈ g.pool from hi)).trans_eq peak
  unfold relative at le
  simpa using (level_le_iff hx nz i j 0).mp (by push_cast; linarith)

private theorem valid (hx : 2 ≤ X) (nz : ∀ i, r i ≠ 0)
    (control : ∀ N : ℝ, 0 < N →
      IsGreatest ((fun i => ‖r i‖^2) '' (g.pool : Set (Fin n))) N →
      (∀ i, ‖r i‖^2 ≤ X^(2*B+6) * N) →
      (∀ i j l, X^10 * ‖r (g.index (i,j))^2 - r (g.index (i,l))^2‖ ≤ N) ∧
      ((univ.filter fun i => X * ‖r (g.rep i)‖^2 ≤ N).card : ℝ) ≤ fraction B/8 * m) :
    g.Valid B (relative X o r) r := by
  intro region
  obtain ⟨j,hj,peak⟩ := Finset.exists_mem_eq_sup' g.nonempty (relative X o r)
  change g.peak _ = _ at peak
  have global (i) : ‖r i‖^2 ≤ X^(2*B+6) * ‖r j‖^2 := by
    have top : relative X o r i ≤ g.largest (relative X o r) :=
      Finset.le_sup' _ (mem_univ i)
    have le := top.trans region
    rw [peak] at le
    unfold relative at le
    exact (level_le_iff hx nz i j (2*B+6)).mp (by linarith)
  obtain ⟨close,few⟩ := control _ (pow_pos (norm_pos_iff.mpr (nz j)) 2)
    (greatest hx nz hj peak) global
  have gap (i) : g.deficit (relative X o r) i = level X r j - level X r (g.rep i) := by
    rw [deficit,peak,relative,relative,sub_sub_sub_cancel_right]
  constructor
  · unfold Selection.Sparse
    simp_rw [gap,one_le_gap hx nz]
    exact few
  intro i hi l
  exact wall hx nz _ _ _ (close i l ⟨0,g.width⟩) ((gap i).symm.trans_le hi)

/-- Select the groups once for an array. There is no condition on
the charges or the geometry of the sites in this step. -/
theorem extract (B k : ℕ) (hk : 0 < k) :
    ∃ c X₀ : ℝ, 0 < c ∧ ∀ {n : ℕ} {X : ℝ}, 2 ≤ X → X₀ ≤ X → X^1024 ≤ (n:ℝ) →
      ∀ (p : Fin n → Space) (o : Fin n), ∃ (m : ℕ) (g : Blocks n m k),
        c*n ≤ (m:ℝ) ∧ g.Adapted p B X o := by
  obtain ⟨c,T,pos,groups⟩ := Frame.groups (2*B+6) k hk
    (div_pos (fraction_pos B) (show (0:ℝ) < 8 by norm_num))
  refine ⟨c,T,pos,?_⟩
  intro n X hx hT hn p o
  obtain ⟨v,hv⟩ := coordinates p
  obtain ⟨m,G,J,size,mem,control⟩ := groups hx hT hn v
  have npos : 0 < n := Nat.zero_lt_of_lt o.isLt
  have mpos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) size)
  let g : Blocks n m k := ⟨mpos,hk,G,J,mem⟩
  refine ⟨m,g,size,?_⟩
  intro a z hz
  obtain ⟨l,eq⟩ := hv a z hz
  refine valid hx (nonzero hz) ?_
  intro N hN
  have h := control l N hN
  simp only [← eq,norm_pow] at h
  exact h

end
end Max.Hypotheses.PolyMax.Annulus.Survival.Blocks
