import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedLoss

/-! # A strictly smaller residual can still consume nearly the full mass

The single regular zero at the origin reaches a common small region
for every direction in a closed strip. All conclusions hold for every
atlas and every tested resolution on the same six-site array. Allowing
even an arbitrarily large finite list of signed transports does not
remove this example. No maximality or large population is asserted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedRefusal

open Electrostatics (field)
open RayPairSplit RayPairSample RayPairReach RayAtlas RayReached RaySignedPatch RaySignedLoss
open RaySignedFee RaySignedMenu RayDirection RayAngle RayBiasReach Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {A t u B δ η : ℝ} {K : ℕ}

theorem patches (K : ℕ) (one : 1 ≤ B) (small : 0 < δ) (up : 0 < η) (cap : η < 1) :
    ∃ r ∈ Ioc (0:ℝ) δ, ∀ᶠ A in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      Witness A t u K B r η := by
  obtain ⟨r,pos,h⟩ := common
  have rp := lt_min pos small
  refine ⟨min r δ,⟨rp,min_le_right ..⟩,?_⟩
  filter_upwards [RayPairReach.actual K (1048576*B) rp up] with A ha
  filter_upwards [ha,h A] with t ht ht'
  filter_upwards [ht,ht'] with u w good
  exact ⟨w,fun x hx => good x (lt_min_iff.mp hx).1,up,cap,one⟩

structure Example (A t u : ℝ) (K : ℕ) (δ η : ℝ) : Prop where
  valid : Valid A t u
  atlas : Nonempty (Atlas (ends valid.sample))
  hit : ∀ a ∈ strip (η/2), ∃ x, Accessible (dir a) valid.sample x ∧
    ‖x‖ < δ ∧ ‖field (P u) (Q A t u) x‖ < δ ∧ RaySignedPatch.Good (P u) (Q A t u) x
  strict : ∀ k ≤ K, ∀ b D (M : Atlas (ends valid.sample)),
    RaySignedArea.rest valid.sample M (joined (P u) (Q A t u)) k b D <
      RayFoldLoss.rest valid.sample M k b D
  lower : ∀ k ≤ K, ∀ b D (M : Atlas (ends valid.sample)),
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (L : Fin 6 → ι → ℝ),
      ENNReal.ofReal (1-η) ≤ RaySignedArea.rest valid.sample M L k b D

theorem actual (K : ℕ) (small : 0 < δ) (up : 0 < η) (cap : η < 1) :
    ∀ᶠ A in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      Example A t u K δ η := by
  obtain ⟨l,_,fee⟩ := RayPairRefusal.precision K up
  obtain ⟨r,hr,h⟩ := patches K (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := l))
    small (half_pos up) (by linarith)
  filter_upwards [h] with A ha
  filter_upwards [ha] with t ht
  filter_upwards [ht] with u w
  refine ⟨w.patch.valid,charts w.patch.valid.inj w.patch.valid.active 0 w.patch.valid.sample,
    ?_,fun _ hk => RaySignedLoss.strict w hk,?_⟩
  · intro a ha
    obtain ⟨x,hit,near⟩ := w.patch.hit a ha
    exact ⟨x,hit,near.2.1.trans_le hr.2,near.2.2.1.trans_le hr.2,w.large x near.2.1⟩
  intro k hk b D M ι _ _ L
  exact fee.trans (ceiling w hk b D M L)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedRefusal
