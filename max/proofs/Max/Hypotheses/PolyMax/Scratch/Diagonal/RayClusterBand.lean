import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGrid

/-! # A radial cover with linear cost in the dyadic level

All centres and radii are prescribed by the sites and strengths before
any test points are selected. The zero-length candidates need no special
cells. Positive candidates contribute at most 2L+55 dyadic bands each.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterBand

open Electrostatics Resolution.SplitScale RayClusterHessian RayClusterScale
open RayCrossover RayGrid RayLengths

set_option autoImplicit false
noncomputable section

variable {n L N : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {C r d : ℝ}

theorem powers (pos : 0 < d) (low : d ≤ r) (hi : r ≤ 2^N*d) :
    ∃ j : Fin (N+1), 2^j.val*d ≤ r ∧ r < 2*(2^j.val*d) := by
  induction N with
  | zero =>
    rw [pow_zero,one_mul] at hi
    exact ⟨0,by simpa using low,by simpa only [Fin.val_zero,pow_zero,one_mul] using
      (by linarith : r < 2*d)⟩
  | succ N ih =>
    rcases le_or_gt r (2^N*d) with small|large
    · obtain ⟨j,hj⟩ := ih small
      exact ⟨j.castSucc,hj⟩
    by_cases eq : r < 2*(2^N*d)
    · exact ⟨⟨N,by omega⟩,large.le,eq⟩
    have val : r = 2^(N+1)*d := by rw [pow_succ] at hi ⊢; linarith
    refine ⟨⟨N+1,by omega⟩,val.ge,?_⟩
    change r < 2*(2^(N+1)*d)
    rw [← val]
    linarith

def radius (N : ℕ) (d : ℝ) (j : Fin (2*N+1)) := 2^j.val*(d/2^N)

theorem band (rp : 0 < r) (h : 1 ≤ 2^N * tail r d) :
    ∃ j, 0 < radius N d j ∧ radius N d j ≤ r ∧ r < 2*radius N d j := by
  have m := le_min_iff.mp ((div_le_iff₀' (by positivity : (0:ℝ) < 2^N)).mpr h)
  have dn : 0 < d := (div_pos_iff_of_pos_right rp).mp
    ((div_pos one_pos (by positivity)).trans_le m.2)
  have low : d/2^N ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    have a := (div_le_div_iff₀ (by positivity) dn).mp m.1
    linarith
  have upper : r ≤ 2^(2*N)*(d/2^N) := by
    have a := (div_le_div_iff₀ (by positivity) rp).mp m.2
    rw [two_mul,pow_add]
    field_simp
    linarith
  obtain ⟨j,hj⟩ := powers (by positivity) low upper
  exact ⟨j,by unfold radius; positivity,hj⟩

abbrev Label (n L : ℕ) := Fin n × Index n × Fin (2*(L+27)+1)

def reachAt (p : Fin n → Space) (q : Fin n → ℝ) (u : Label n L) :=
  radius (L+27) (lengths p q u.1 u.2.1) u.2.2

theorem cover (cp : 0 < C) (cap : Cap C) (crit : Discriminant.critical p q x)
    (active : ∃ i, q i ≠ 0) (vis : Visible p q x L C) :
    ∃ u : Label n L, Shell p (p u.1) (reachAt p q u) x := by
  obtain ⟨i,u,hi,ok⟩ := locate cp cap crit active vis
  obtain ⟨j,pos,le,lt⟩ := band (gap_pos crit.1) ok
  exact ⟨(i,u,j),pos,by rwa [← hi],by
    change radius _ _ _ ≤ 256 * gap p x
    linarith⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterBand
