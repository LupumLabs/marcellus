import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPrice

/-! # Sampling rank as a criterion for the severe angular remainder

After choosing a bearing one may partition any subset of the reached
fiber into at most l groups, allowing overlap. Different square tests
in each group may use their own exceptions. The residual multiplicity
outside the groups is integrated against the chosen probability
density. No measurable selection of groups or witnesses is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryMass

open Electrostatics Diagonal Diagonal.Level Diagonal.RaySurface Diagonal.RayAtlas
open Diagonal.RayAngle Diagonal.RayIntegral Diagonal.RayPartition Diagonal.RayReached
open HeightApolloniusBinaryPrice HeightApolloniusRayTrace HeightApolloniusRelax
open Set MeasureTheory Filter
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m b d K l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {s : Sample p q 0 z} {S : Set Space} {a : Plane} {w r : Plane → ℝ≥0∞} {v : ℝ≥0∞}

def Grouped (p : Fin n → Space) (S : Set Space) (b d K l : ℕ) (v : ℝ≥0∞) :=
  ∃ L : Finset (Set Space), L.card ≤ l ∧
    (∀ T ∈ L, T ⊆ S ∧ rank p T d K ≤ b) ∧
    ((S \ {y | ∃ T ∈ L, y ∈ T}).encard : ℝ≥0∞) ≤ v

def Budget (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (b d K l : ℕ)
    (w r : Plane → ℝ≥0∞) :=
  ∀ᵐ a : Plane ∂volume, w a ≠ 0 →
    Grouped p (S ∩ bearing p q ⁻¹' {a}) b d K l (r a)

theorem single (low : rank p S d K ≤ b) : Grouped p S b d K 1 0 := by
  refine ⟨{S},by simp,by simpa using low,?_⟩
  simp

theorem subtotal (ok : RayDirection.Good p q (dir a)) (ev : ∀ y ∈ S, Event p q a y)
    (h : Grouped p S b d K l v) :
    (S.encard : ℝ≥0∞) ≤ ↑(l * cost n b d K) + v := by
  obtain ⟨L,len,low,rest⟩ := h
  let U := {y | ∃ T ∈ L, y ∈ T}
  have pay : U.encard ≤ ↑(L.card * cost n b d K) := by
    refine HeightApolloniusAtlas.combine L id (fun _ h => h) ?_
    intro T hT
    obtain ⟨sub,test⟩ := low T hT
    exact (encard_mono inter_subset_right).trans (HeightApolloniusBinaryPrice.fiber ok
      (fun y hy => ev y (sub hy)) test)
  have cover : S ⊆ U ∪ (S \ U) := fun _ h => or_iff_not_imp_left.mpr fun no => ⟨h,no⟩
  have add := ENat.toENNReal_mono ((encard_mono cover).trans (encard_union_le ..))
  have lim : U.encard ≤ ↑(l * cost n b d K) :=
    pay.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ len))
  rw [ENat.toENNReal_add] at add
  exact add.trans (add_le_add (by simpa using ENat.toENNReal_mono lim) rest)

theorem integral (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (sub : S ⊆ ends s) (hw : Measurable w) (unit : ∫⁻ a, w a = 1)
    (pay : Budget p q S b d K l w r) :
    (∫⁻ a, number S (bearing p q) a * w a) ≤ ↑(l * cost n b d K) + ∫⁻ a, r a * w a := by
  obtain ⟨A⟩ := exists_atlas hp hq i
  have h : (∫⁻ a, number S (bearing p q) a * w a) ≤
      ∫⁻ a, (↑(l * cost n b d K) : ℝ≥0∞) * w a + r a * w a := by
    apply lintegral_mono_ae
    filter_upwards [RayPanels.generic A,pay] with a ok hit
    by_cases zero : w a = 0
    · simp [zero]
    rw [← add_mul]
    exact mul_le_mul_left (subtotal ok
      (fun y hy => HeightApolloniusRayMenu.terminal s (sub hy.1) hy.2) (hit zero)) _
  rwa [lintegral_add_left (measurable_const.mul hw),lintegral_const_mul _ hw,unit,mul_one] at h

theorem window (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (sub : S ⊆ ends s) (pay : Budget p q S b d K l RayBudget.window r) :
    (∫⁻ a, number S (bearing p q) a * RayBudget.window a) ≤
      ↑(l * cost n b d K) + ∫⁻ a, r a * RayBudget.window a :=
  integral hp hq i sub RayBudget.measurable RayBudget.unit pay

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryMass
