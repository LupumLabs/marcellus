import Max.Hypotheses.PolyMax.Conditioned.Directional.BlockCount
import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Count

/-! # Moving a witness gap to the common chart center

The label witnessing a gap can vary with the equilibrium and need not
be a nearest site. Only a bounded number of octaves is spent moving
from this label to a fitted chart.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics Packing.Charts Finset

set_option autoImplicit false
noncomputable section

variable {n a k h g L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {c : Chart Space} {r : ℝ} {j : Fin n}

/-- A dyadic gap allows a corresponding increase in the precision loss.
All witnesses are local to an individual equilibrium. -/
def Eligible (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) : Prop :=
  ∃ (d : ℝ) (j : Fin n) (h a k : ℕ), (∃ i, dist x (p i) = d) ∧
    (∀ i, d ≤ dist x (p i)) ∧ Adaptive.gap p x j h ∧
    Test p q x d a k ∧ cost n a k ≤ L*(h+1)

def core (p : Fin n → Space) (c : Chart Space) : Block n := ⟨c.center,c.near p⟩

variable [DecidableEq Space]

theorem Eligible.at_fit (ok : Eligible p q L x) (fit : Fits (univ.image p) c x r) :
    ∃ (j : Fin n) (h a k : ℕ), Adaptive.gap p x j h ∧ Test p q x r a k ∧ cost n a k ≤ L*(h+1) := by
  obtain ⟨d,j,h,a,k,⟨i,hit⟩,low,gap,test,hk⟩ := ok
  have eq : r = d := by
    obtain ⟨z,hz,a⟩ := fit.realized
    obtain ⟨m,_,rfl⟩ := mem_image.mp hz
    exact le_antisymm ((fit.minimal _ (mem_image_of_mem p (mem_univ i))).trans hit.le)
      ((low m).trans a.le)
  exact ⟨j,h,a,k,gap,eq.symm ▸ test,hk⟩

private theorem transfer (fit : Fits (univ.image p) c x r)
    (gap : Adaptive.gap p x j (g+21)) :
    (core p c).Gap p (dist x c.center) (g+14) := by
  let D := (2:ℝ)^g
  have one : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hr := fit.positive
  have near := fit.close
  have upper := fit.upper
  have low := fit.minimal _ fit.center
  have le := fit.minimal _ (mem_image_of_mem p (mem_univ j))
  have rule (z : Space) (hz : z ∈ univ.image p) :
      D*2097152 * dist (p j) z ≤ dist x (p j) ∨ D*2097152 * dist x (p j) ≤ dist (p j) z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have t := gap i
    rw [pow_add] at t
    norm_num at t
    exact t
  have bound (z : Space) (hz : z ∈ univ.image p) (hz' : dist x z ≤ 3*r) :
      D*2097152 * dist (p j) z ≤ dist x (p j) := by
    refine (rule _ hz).resolve_right ?_
    have big := le_mul_of_one_le_left (dist_nonneg (x := x) (y := p j)) one
    linarith [dist_triangle_left (p j) z x]
  have center := bound c.center fit.center (by linarith)
  have close : dist (p j) c.center ≤ r/16 := by
    linarith [le_mul_of_one_le_left (dist_nonneg (x := p j) (y := c.center)) one,
      dist_triangle x c.center (p j),dist_comm c.center (p j)]
  have a : dist x (p j) ≤ 2*r := by
    linarith [dist_triangle_right x (p j) c.center]
  have rd := le_mul_of_one_le_left hr.le one
  have dy := mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ D)
  have tri (i) := mul_le_mul_of_nonneg_left
    (dist_triangle_left c.center (p i) (p j)) (by linarith : 0 ≤ D)
  refine ⟨hr.trans_le low,?_,?_⟩
  · intro i hi
    have hi' : dist c.center (p i) ≤ c.radius := (mem_filter.mp hi).2
    have z := bound _ (mem_image_of_mem p (mem_univ i))
      (by linarith [dist_triangle x c.center (p i)])
    change dist c.center (p i) ≤ _
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),le_div_iff₀ (by positivity),pow_add]
    norm_num
    change dist c.center (p i) * 8 * (D * 16384) ≤ _
    linarith only [z,center,tri i,a,low,hr]
  · intro i hi
    have hi' : c.radius < dist c.center (p i) := lt_of_not_ge fun h =>
      hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have far := fit.far _ (mem_image_of_mem p (mem_univ i)) hi'
    have dd := mul_le_mul_of_nonneg_left far (by linarith : 0 ≤ D)
    have b := (rule _ (mem_image_of_mem p (mem_univ i))).resolve_left (by
      linarith only [tri i,dd,rd,hr,center,a])
    change 4 * ((2:ℝ)^(g+14) * dist x c.center) ≤ dist c.center (p i)
    rw [pow_add]
    norm_num
    change 4 * (D*16384 * dist x c.center) ≤ _
    have du := mul_le_mul_of_nonneg_left near (by linarith : 0 ≤ D)
    linarith only [b,dy,du,rd,close,dist_triangle (p j) c.center (p i),hr]

theorem core_covers (fit : Fits (univ.image p) c x r) (test : Test p q x r a k)
    (depth : (core p c).Gap p (dist x c.center) (g+14))
    (hk : cost n a k + cost n 1 1 ≤ L*(g+1)) : (core p c).Covers p q L x := by
  have hr := fit.positive
  have lo := fit.minimal _ fit.center
  have up := fit.close
  have clear (i) : dist x c.center / 2 ≤ dist x (p i) :=
    le_trans (by linarith : dist x c.center / 2 ≤ r)
      (fit.minimal _ (mem_image_of_mem p (mem_univ i)))
  exact ⟨_,_,_,_,test.adjust (L := 1) depth.pos clear (by linarith) (by linarith),depth,rfl,by rwa [cost_add]⟩

/-- Either one fixed block works or the test already has bounded loss. -/
theorem alternative (fit : Fits (univ.image p) c x r) (ok : Eligible p q L x) :
    (core p c).Covers p q (22*L+cost n 60 60) x ∨
      (∃ a k, cost n a k ≤ 21*L ∧ Test p q x r a k) ∧ ¬ (core p c).Gap p (dist x c.center) 14 := by
  obtain ⟨j,h,a,k,gap,test,hk⟩ := ok.at_fit fit
  by_cases deep : 21 ≤ h
  · obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le' deep
    left
    apply core_covers fit test (transfer fit gap)
    unfold cost at *
    nlinarith [Nat.zero_le (L*g),Nat.zero_le (n*g)]
  have small : cost n a k ≤ 21*L := by nlinarith [Nat.mul_le_mul_left L (show h+1 ≤ 21 by omega)]
  by_cases gd : (core p c).Gap p (dist x c.center) 14
  · exact Or.inl (core_covers (g := 0) fit test gd (by unfold cost at *; omega))
  exact Or.inr ⟨⟨_,_,small,test⟩,gd⟩

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
