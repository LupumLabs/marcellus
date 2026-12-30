import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldBuy

/-! # Reached hard positions on the same ray

For a fixed regular zero sample the inequality applies to the outer
area of the failure set. It counts spatial positions, allowing any
multiplicities of the direction map. The aperture is the open unit
square, of area one in the chosen projective coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldDirections

open Level RaySurface RayAtlas RayPanels RayPartition RayIntegral RayReached RayFoldHard
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m b L j : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {C D : ℝ} {z : Fin m → Space} {S : Set Space} {a : Plane}

def multiplicity (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (a : Plane) :=
  number S (bearing p q) a * RayBudget.window a

theorem measurable (A : Atlas S) (sub : S ⊆ Domain p q) :
    AEMeasurable (multiplicity p q S) volume := by
  have h (k) := RayArea.measurable (A.image k) (RayIntegral.smooth A (differentiable sub) k)
    RayBudget.measurable
  unfold multiplicity
  simp_rw [count A,← ENNReal.tsum_mul_right]
  exact AEMeasurable.tsum h

theorem dominates (wa : a ∈ RayBudget.square) (P : Finset Space)
    (hp : ∀ x ∈ P, x ∈ S ∧ bearing p q x = a) :
    P.card ≤ multiplicity p q S a := by
  have h : (P : Set Space) ⊆ S ∩ bearing p q ⁻¹' {a} := fun x hx => hp x hx
  rw [multiplicity,RayBudget.window,indicator_of_mem wa,Pi.one_apply,mul_one]
  simpa [number] using ENat.toENNReal_mono (encard_mono h)

variable [NeZero n]

def Enough (s : Sample p q 0 z) (L b j : ℕ) (D : ℝ) (a : Plane) :=
  ∃ P : Finset Space, m ≤ n + 2 * (P.card + j) ∧
    ∀ x ∈ P, RayDirection.Accessible (RayAngle.dir a) s x ∧ Hard p q L b D x

def missed (s : Sample p q 0 z) (L b j : ℕ) (D : ℝ) :=
  {a ∈ RayBudget.square | ¬ Enough s L b j D a}

theorem split (s : Sample p q 0 z) (P : Finset Space) (many : m ≤ n + 2 * P.card)
    (access : ∀ x ∈ P, RayDirection.Accessible (RayAngle.dir a) s x)
    (fail : a ∈ missed s L b j D) :
    (↑(j+1) : ℝ≥0∞) ≤ multiplicity p q (ends s ∩ bought p q L b D) a := by
  let B := bought p q L b D
  let T := P.filter fun x => x ∈ B
  let U := P.filter fun x => x ∉ B
  have hits (x) (hx : x ∈ P) := (fiber s).mpr (access x hx)
  have lower : j+1 ≤ T.card := by
    by_contra! small
    apply fail.2
    have ct : T.card + U.card = P.card := Finset.card_filter_add_card_filter_not ..
    refine ⟨U,by omega,fun x hx => ?_⟩
    obtain ⟨xp,xb⟩ := Finset.mem_filter.mp hx
    exact ⟨access x xp,hard ((hits x xp).1.1) xb⟩
  apply (Nat.cast_le.mpr lower).trans
  apply dominates fail.1
  intro x hx
  obtain ⟨xp,xb⟩ := Finset.mem_filter.mp hx
  exact ⟨⟨(hits x xp).1,xb⟩,(hits x xp).2⟩

theorem actual (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (L j : ℕ) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) :
    (↑(j+1) : ℝ≥0∞) * volume (missed s L b j D) ≤ RayFoldBuy.price n L b := by
  let T := ends s ∩ bought p q L b D
  obtain ⟨A⟩ := charts hp hq 0 s
  have hT : MeasurableSet T :=
    (RayReached.measurable hp hq s).inter (RayFoldHard.measurable ..)
  have h := measurable (trim A inter_subset_left hT) (inter_subset_left.trans (sub s))
  apply le_trans _ (RayFoldBuy.actual hc hd L hp hq live s)
  apply le_trans _ (mul_meas_ge_le_lintegral₀ h (↑(j+1) : ℝ≥0∞))
  apply mul_le_mul_right _ _
  apply measure_mono_ae
  filter_upwards [reachable hp hq 0 s] with a ha
  obtain ⟨P,cost,reach⟩ := ha
  exact fun fail => split s P cost reach fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldDirections
