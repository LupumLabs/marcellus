import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcEdit

/-! # The edit count holds uniformly in direction

A single radius works over the entire punctured edit space. It may
still depend on the initial array and the balanced observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcUniform

open Electrostatics BranchCircleInverse BranchCircleCone BranchArcEdit BranchArcRate
open BranchArcFrame BranchArcPolynomial Filter Metric Topology Set

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e v : Space} {a b : ℝ}

def Pay (p : Fin n → Space) (q : Fin n → ℝ) (x e v : Space) (a b ρ : ℝ) (u : Space) :=
  ∀ f ∈ ball (p,q) ρ, (roots f x ρ).Infinite →
    ∀ t : ℝ, t ≠ 0 → f+t • edit p x e v a b u ∈ ball (p,q) ρ →
      (roots (f+t • edit p x e v a b u) x ρ).encard ≤ budget a b

omit [NeZero n] in
theorem mono {f : Data n} {ρ r : ℝ} (le : ρ ≤ r) : roots f x ρ ⊆ roots f x r :=
  fun _ h => ⟨h.1.trans le,h.2⟩

variable (C : BranchChartLine.Param p q x e L M) (h : Frame p x e v a b)
  (live : a ≠ 0 ∨ b ≠ 0) (zero : ∑ i, weight p q x i = 0) (active : q 0 ≠ 0)

include C h live zero active in
theorem compact : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ u ∈ sphere (0:Space) 1, Pay p q x e v a b ρ u := by
  apply (isCompact_sphere (0:Space) 1).eventually_forall_of_forall_eventually
  intro u hu
  have norm : ‖u‖ = 1 := by simpa using hu
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [norm]; norm_num)
  obtain ⟨r,rp,cap⟩ := price C h live zero (detect h active nz)
  have dir : Continuous (fun z : ℝ × Space => edit p x e v a b z.2) :=
    (edit ..).continuous.comp continuous_snd
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds rp),
    dir.continuousAt.eventually (ball_mem_nhds (edit p x e v a b u) rp)] with w lo close
  intro f hf many t nz ht
  have le : w.1 ≤ r := lo.le
  have inc := ball_subset_ball (x := (p,q)) le
  exact (encard_le_encard (mono le)).trans
    (cap f (inc hf) (many.mono (mono le)) _ close t nz (inc ht))

include C h live zero active in
theorem common :
    ∃ ρ > 0, ∀ f ∈ ball (p,q) ρ, (roots f x ρ).Infinite →
      ∀ u : Space, u ≠ 0 → f+edit p x e v a b u ∈ ball (p,q) ρ →
        (roots (f+edit p x e v a b u) x ρ).encard ≤ budget a b := by
  obtain ⟨ρ,pay,pos⟩ := (((compact C h live zero active).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  refine ⟨ρ,pos,?_⟩
  intro f hf many u nz ht
  have nn := norm_ne_zero_iff.mpr nz
  have unit : ‖u‖⁻¹ • u ∈ sphere (0:Space) 1 := by simp [norm_smul,inv_mul_cancel₀ nn]
  have eq : ‖u‖ • edit p x e v a b (‖u‖⁻¹ • u) = edit p x e v a b u := by
    rw [← map_smul,smul_inv_smul₀ nn]
  have le := pay _ unit f hf many _ nn (by rwa [eq])
  rwa [eq] at le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcUniform
