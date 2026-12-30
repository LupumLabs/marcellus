import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeError

/-! # One universal exponent for the three-label alternative

The bound on each input may grow with the configuration.
The exponent governing required accuracy is fixed before
any sites, charges or probes are chosen.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeGap

open JointThreeScale JointThreeResidue JointThreeTransfer JointThreeError
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {s : Scale} {R δ : ℝ}

structure Box (R : ℝ) (r W X Y b Z : Fin 3 → ℝ) (ρ c : ℝ) : Prop where
  weight : ∀ i, |r i| ≤ R
  balance : ∀ i, |W i| ≤ R
  x : ∀ i, |X i| ≤ R
  y : ∀ i, |Y i| ≤ R
  radius : ∀ i, |b i| ≤ R
  z : ∀ i, |Z i| ≤ R
  scale : |ρ| ≤ R
  bend : |c| ≤ R

theorem power :
    ∃ D : ℕ, ∀ {R : ℝ} {r W X Y b Z : Fin 3 → ℝ} {ρ c : ℝ},
      2 ≤ R → Box R r W X Y b Z ρ c → ¬ Near R (R^D)⁻¹ r W X Y b Z ρ c := by
  by_contra! bad
  choose E r W X Y b Z ρ c low box good using bad
  let t : Scale := ⟨E,low⟩
  apply limit (s := t)
    (fun j => pack t (fun i => r i j) (fun i => (box i).weight j))
    (fun j => pack t (fun i => W i j) (fun i => (box i).balance j))
    (fun j => pack t (fun i => X i j) (fun i => (box i).x j))
    (fun j => pack t (fun i => Y i j) (fun i => (box i).y j))
    (fun j => pack t (fun i => b i j) (fun i => (box i).radius j))
    (fun j => pack t (fun i => Z i j) (fun i => (box i).z j))
    (pack t ρ (fun i => (box i).scale)) (pack t c (fun i => (box i).bend))
  intro i
  exact good i

theorem sharper {r W X Y b Z : Fin 3 → ℝ} {ρ c v : ℝ} (le : δ ≤ v)
    (good : Near R δ r W X Y b Z ρ c) : Near R v r W X Y b Z ρ c :=
  ⟨good.mass,good.weights,good.localSite,fun i => (good.unit i).trans le,
    fun i => (good.scale i).trans le,good.fx.trans le,good.fy.trans le,
    good.weak.trans le,good.side.trans le,good.third.trans le,
    fun i => (good.along i).trans le,good.bend.trans le,good.last.trans le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeGap
