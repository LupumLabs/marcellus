import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRefute
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependDecide

/-! # Opposite round maxima at two fixed observations

The failure holds on an open set of quadruples. At the displayed pair
the marks, observations, source positions, observation distances and
strengths can all be taken rational. The eight positive labels are an
upper bound, independent of the size of the rational coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFailure

open Jet Exclusion ModeCanonical ModeSlope ModeChord ModeRefute
open DependOpen DependGrid DependExact ConverseSigned Filter Topology

set_option autoImplicit false
noncomputable section

def A : V := mark (15/8) (84/13)
def B : V := mark 0 (220/21)
def normal : V := (-12863,42900)

theorem coords : A = (-65/159,-104/477) ∧ B = (0,-21/220) := by
  norm_num [A,B,mark,Prod.smul_mk]

theorem geometry : dot normal (B-A) = 0 ∧ dot normal (0-A) = 4095 ∧
    dot normal (e-A) = -8768 := by
  rw [coords.1,coords.2]
  norm_num [normal,e,dot]

theorem failed : Failure A B 0 e := by
  have pq : (15/8 : ℝ) ≠ 84/13 := by norm_num
  have rs : (0 : ℝ) ≠ 220/21 := by norm_num
  obtain ⟨ne,opp⟩ := (opposite pq rs).mp (by norm_num)
  refine ⟨ne,opp,?_⟩
  rintro ⟨L,cert⟩
  obtain ⟨W,rfl⟩ := TrustBasis.realize (d := e) (by simp [e])
    (Far.uniform_zero (Limits.extend cert))
  exact impossible (WindowBlock.weights W) ((support_iff pq rs).mpr cert)

/-- All four positions can vary in a neighborhood. The witness is allowed
to depend on the positions. -/
theorem open_family :
    ∀ᶠ z : V × V × V × V in 𝓝 (A,B,0,e),
      z.1 ≠ z.2.1 ∧ Opposite z.1 z.2.1 z.2.2.1 z.2.2.2 ∧
      RoundPair z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have h := failed.near (o := (A,B,0,e)) (A := fun z => z.1) (B := fun z => z.2.1)
    (X := fun z => z.2.2.1) (Y := fun z => z.2.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  filter_upwards [h] with z hz
  exact ⟨hz.ne,hz.opp,(alternative hz.opp).mp hz.fail⟩

private theorem good {p q : ℝ} (h : p ≠ q) (a : p ∈ K) (b : q ∈ K)
    (c : R p ∈ K) (d : R q ∈ K) : Good 0 e (mark p q) := by
  have inv := K.inv_mem (K.sub_mem a b)
  have ab : |(p-q)⁻¹| ∈ K := by
    rcases le_total 0 (p-q)⁻¹ with g | g
    · rwa [abs_of_nonneg g]
    rw [abs_of_nonpos g]
    exact K.neg_mem inv
  refine ⟨Grid.smul (show Grid (p,1) from ⟨a,K.one_mem⟩) inv,?_,?_⟩
  · rw [sub_zero,mark,radius_mul]
    exact K.mul_mem ab c
  rw [move h,radius_mul]
  exact K.mul_mem ab d

theorem rational : Realized A B 0 e := by
  apply realize failed zero_grid unit_grid
  · apply good (by norm_num)
    · exact K.div_mem (by simp) (by simp)
    · exact K.div_mem (by simp) (by simp)
    · rw [r₁]; exact K.div_mem (by simp) (by simp)
    rw [r₂]; exact K.div_mem (by simp) (by simp)
  apply good (by norm_num)
  · exact K.zero_mem
  · exact K.div_mem (by simp) (by simp)
  · rw [r₀]; exact K.one_mem
  rw [r₃]; exact K.div_mem (by simp) (by simp)

theorem fixed_pair : RoundPair A B 0 e := forget rational

theorem physical {v : Space} (C : Actual.Axes v) :
    ConverseLift.Instance (Actual.vector C A) (Actual.vector C B)
      (Actual.vector C 0) (Actual.vector C e) v 0 :=
  ConverseLift.copy C failed.ne fixed_pair

theorem not_eight : ¬Converse.Eight :=
  fun h => not_separates (Converse.separates_of_small h)

theorem not_rejects : ¬DependCheck.Rejects :=
  fun h => not_separates (DependDecide.separates_iff.mpr h)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFailure
