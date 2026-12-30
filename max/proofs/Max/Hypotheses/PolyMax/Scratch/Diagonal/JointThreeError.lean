import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTransfer
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeCusp

/-! # All errors in the three-label test have a common power law

The scale R bounds the data, the reciprocal signed slope and
the reciprocal of at least one distance ratio. It need not bound
the reciprocal of any angular separation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeError

open JointThreeScale JointThreeResidue JointThreeTransfer
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {s : Scale} {R δ : ℝ}

structure Near (R δ : ℝ) (r W X Y b Z : Fin 3 → ℝ) (ρ c : ℝ) : Prop where
  mass : 1 ≤ R^2 * (∑ i, r i)^2
  weights : 1 ≤ ∑ i, W i^2
  localSite : 1 ≤ R^2 * ∑ i, b i^2
  unit : ∀ i, |X i^2+Y i^2-1| ≤ δ
  scale : ∀ i, |b i*W i-ρ| ≤ δ
  fx : |∑ i, r i * (X i * W i)| ≤ δ
  fy : |∑ i, r i * (Y i * W i)| ≤ δ
  weak : |∑ i, r i * (1-3*X i^2)| ≤ δ
  side : |∑ i, r i * (X i * Y i)| ≤ δ
  third : |∑ i, r i * (b i * (15*X i^3-9*X i))| ≤ δ
  along : ∀ i, |Z i-c*Y i| ≤ δ
  bend : |(∑ i, r i * (c-3*Z i*Y i)) - ∑ i, r i * (b i * (15*X i^2-3)*Y i)| ≤ δ
  last : |(∑ i, r i * (b i^2*(-105*X i^4+90*X i^2-9))) -
    3 * ∑ i, r i * (b i * (15*X i^2-3)*Z i)| ≤ δ

attribute [local simp] map_ofNat

theorem limit (r W X Y b Z : Fin 3 → ↥(terms s)) (ρ c : ↥(terms s))
    (good : ∀ i, Near (s.val i) (s.val i^i)⁻¹ (view s i ∘ r) (view s i ∘ W) (view s i ∘ X)
      (view s i ∘ Y) (view s i ∘ b) (view s i ∘ Z) (view s i ρ) (view s i c)) : False := by
  let E := pack s s.val (fun i => le_of_eq (abs_of_nonneg (by linarith [s.low i])))
  have mass : 1 ≤ image s E^2 * (∑ j, image s (r j))^2 := by
    have h : image s 1 ≤ image s (E^2 * (∑ j, r j)^2) := by
      apply order
      intro i
      simpa [E] using (good i).mass
    simpa using h
  have weights : 1 ≤ ∑ j, image s (W j)^2 := by
    have h : image s 1 ≤ image s (∑ j, (W j)^2) := by
      apply order
      intro i
      simpa using (good i).weights
    simpa using h
  have localSite : 1 ≤ image s E^2 * ∑ j, image s (b j)^2 := by
    have h : image s 1 ≤ image s (E^2 * ∑ j, (b j)^2) := by
      apply order
      intro i
      simpa [E] using (good i).localSite
    simpa using h
  apply JointThreeCusp.impossible (r := image s ∘ r) (W := image s ∘ W)
    (X := image s ∘ X) (Y := image s ∘ Y) (b := image s ∘ b) (Z := image s ∘ Z)
    (ρ := image s ρ) (c := image s c)
  · intro h
    simp at h
    simp [h] at mass
    exact zero_lt_one.not_ge mass
  · by_contra! no
    simp at no
    simp [no] at weights
    exact zero_lt_one.not_ge weights
  · by_contra! no
    simp at no
    simp [no] at localSite
    exact zero_lt_one.not_ge localSite
  · intro j
    have h := same (s := s) (x := X j ^ 2+Y j ^ 2) (y := 1) fun i => by
      simpa using (good i).unit j
    simpa using h
  · intro j
    have h := same (s := s) (x := b j*W j) (y := ρ) fun i => by simpa using (good i).scale j
    simpa using h
  · have h := vanish (s := s) (x := ∑ j, r j * (X j * W j)) fun i => by
      simpa using (good i).fx
    simpa using h
  · have h := vanish (s := s) (x := ∑ j, r j * (Y j * W j)) fun i => by
      simpa using (good i).fy
    simpa using h
  · have h := vanish (s := s) (x := ∑ j, r j * (1-3*X j^2)) fun i => by
      simpa using (good i).weak
    simpa using h
  · have h := vanish (s := s) (x := ∑ j, r j * (X j * Y j)) fun i => by
      simpa using (good i).side
    simpa using h
  · have h := vanish (s := s) (x := ∑ j, r j * (b j * (15*X j^3-9*X j))) fun i => by
      simpa using (good i).third
    simpa using h
  · intro j
    have h := same (s := s) (x := Z j) (y := c*Y j) fun i => by simpa using (good i).along j
    simpa using h
  · have h := same (s := s) (x := ∑ i, r i * (c-3*Z i*Y i))
      (y := ∑ i, r i * (b i * (15*X i^2-3)*Y i)) fun i => by simpa using (good i).bend
    simpa using h
  have h := same (s := s) (x := ∑ i, r i * (b i^2*(-105*X i^4+90*X i^2-9)))
    (y := 3 * ∑ i, r i * (b i * (15*X i^2-3)*Z i)) fun i => by simpa using (good i).last
  simpa using h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeError
