import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixOpen
import Max.Hypotheses.PolyMax.SignSpread.GenericDense

/-! # The four-site local cap fails for six live circular sites

A fixed balanced circle with a nonzero transverse derivative has
arbitrarily small perturbations producing at least five distinct
nondegenerate equilibria in any prescribed ball about the original
center. The nearby arrays have the original four positive and two
negative signs, full general position, and simultaneous regularity of
all signings. This is a count of three-dimensional equilibria. It
does not assert that any of them is a planar maximum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixRefusal

open Electrostatics BranchArcSystem BranchSixData BranchSixChart BranchCircleInverse
open BranchCircleCone Filter Metric Set Topology
open Challenge SignSpread Chamber Height

set_option autoImplicit false
noncomputable section

def Generic (a : Data 6) :=
  Prepared.Data a.1 a.2 ∧ GeneralPosition a.1 ∧ AllGood (parameters a.1 a.2) ∧
    ∀ i, 0 < q 0 0 i * a.2 i

theorem lower {ρ : ℝ} (pos : 0 < ρ) :
    ∃ᶠ a in 𝓝 base, Generic a ∧ 5 ≤ (roots a 0 ρ).encard := by
  have signs : ∀ᶠ a in 𝓝 base, ∀ i, 0 < q 0 0 i * a.2 i := by
    refine eventually_all.mpr fun i => ?_
    have ct : Continuous (fun a : Data 6 => q 0 0 i * a.2 i) := by fun_prop
    exact ct.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr (live i)))
  rw [← frequently_frequently_nhds]
  apply ((BranchSixOpen.frequent pos).and_eventually signs.eventually_nhds).mono
  rintro a ⟨many,stable⟩
  refine ((GenericDense.full (n := 6) (by decide) a).and_eventually (stable.and many)).mono ?_
  rintro f ⟨⟨prep,gen,all⟩,sign,rich⟩
  exact ⟨⟨prep,gen,all,sign⟩,rich⟩

def localRoots (a : Data 6) (ρ : ℝ) := {z | dist 0 z ≤ ρ ∧ z ∈ isolatedLocus a.1 a.2}

theorem actual {ρ δ : ℝ} (rp : 0 < ρ) (dp : 0 < δ) :
    ∃ f ∈ ball base δ, Generic f ∧ 5 ≤ (localRoots f ρ).encard := by
  obtain ⟨f,⟨good,many⟩,near⟩ := ((lower rp).and_eventually (ball_mem_nhds _ dp)).exists
  refine ⟨f,near,good,many.trans (encard_mono ?_)⟩
  intro z hz
  have reg := good.1.initial _ hz.2
  exact ⟨hz.1,hz.2,reg.isolated.mono fun _ h u => h u.2⟩

theorem refusal :
    BranchCircleSites.Ring (p 0) 0 Z 1 ∧ Function.Injective (p 0) ∧ (∀ i, q 0 0 i ≠ 0) ∧
    Equilibrium (p 0) (q 0 0) 0 ∧ (∑ i, weight (p 0) (q 0 0) 0 i = 0) ∧
    (∀ z : ℝ, Equilibrium (p 0) (q 0 0) (z • Z)) ∧
    (∃ L, Nonempty (Model L)) ∧
    ¬∃ ρ > 0, ∃ δ > 0, ∀ f ∈ ball base δ, Generic f → (localRoots f ρ).encard ≤ 4 := by
  refine ⟨circle,distinct,live,root,balanced,BranchSixAxis.reference,chart,?_⟩
  rintro ⟨ρ,rp,δ,dp,cap⟩
  obtain ⟨f,near,good,lo⟩ := actual rp dp
  exact (by norm_num : ¬(5:ℕ∞) ≤ 4) (lo.trans (cap f near good))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixRefusal
