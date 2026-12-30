import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowMass
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAlong

/-! # A small exceptional area for each surviving row

Sum individual escape areas before restricting any row. The budget
left by the two half allowances pays for removing every starting point
with a large individual escape area. The condition on a start then
holds for the entire square, independently of the chosen column.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowRows

open Electrostatics RayAngle RayAtlas RayIntegral RaySurface RayTrace RayFoldDirections
open Set MeasureTheory FlowWindow JointRoute JointThresholdDomain
open scoped ENNReal Classical
open JointPermit JointRows RaySignedPlan

set_option autoImplicit false
noncomputable section

variable {n d L J b c : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {a : Plane} {T : Finset Space} {G : Set Space}

def safe (p : Fin n → Space) (q : Fin n → ℝ) (d L : ℕ) (x : Space) :=
  2^L * volume (exposed p q d x) ≤ 1

theorem many (p : Fin n → Space) (hq : ∀ i, q i ≠ 0) (d L : ℕ) (T : Finset Space) :
    ∃ U ⊆ T, T.card ≤ 2^L * JointRoute.price n d + U.card ∧ ∀ x ∈ U, safe p q d L x := by
  let B := T.filter fun x => ¬safe p q d L x
  have small : B.card ≤ 2^L * JointRoute.price n d := by
    have h := mul_le_mul_right (JointWindowMass.area p hq d B) ((2:ℝ≥0∞)^L)
    rw [Finset.mul_sum] at h
    have lo (x) (hx : x ∈ B) : 1 ≤ 2^L * volume (exposed p q d x) :=
      le_of_not_ge (Finset.mem_filter.mp hx).2
    have t := (Finset.sum_le_sum lo).trans h
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at t
    exact_mod_cast t
  refine ⟨T.filter (safe p q d L),Finset.filter_subset ..,?_,
    fun _ hx => (Finset.mem_filter.mp hx).2⟩
  have eq := Finset.card_filter_add_card_filter_not (s := T) (safe p q d L)
  unfold B at small
  omega

omit [NeZero n] in
theorem room (pay : JointAlong.price n L b c ≤ 2^(5*L)) :
    2 * (2^L * JointRoute.price n (JointBitBudget.cut L)) ≤ 2^(6*L) := by
  have h : 2 * JointRoute.price n (JointBitBudget.cut L) ≤ 2^(5*L) := by
    unfold JointAlong.price at pay
    omega
  rw [mul_left_comm,show 6*L=L+5*L by omega,pow_add]
  exact Nat.mul_le_mul_left _ h

theorem place (hq : ∀ i, q i ≠ 0) (perm : Permit p q G d J a)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (enough : 2 * (2^L * JointRoute.price n d) ≤ J) :
    ∃ U ⊆ T, ∃ g, T.card ≤ n + 2*J + U.card ∧ Placement p q a U g ∧
      (∀ x ∈ U, g x ∉ G) ∧ (∀ x ∈ U, stays p q d a x) ∧ ∀ x ∈ U, safe p q d L x := by
  obtain ⟨W,wt,loss,ok⟩ := many p hq d L T
  obtain ⟨V,vw,g,len,h,miss⟩ := JointRows.place perm.1 (T := W) (fun x hx => reg x (wt hx))
  obtain ⟨U,uv,size,quiet⟩ := JointRoute.restrict perm.2 V
  exact ⟨U,uv.trans (vw.trans wt),g,by omega,JointRows.restrict h uv,
    fun _ hx => miss _ (uv hx),quiet,fun _ hx => ok _ (vw (uv hx))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowRows
