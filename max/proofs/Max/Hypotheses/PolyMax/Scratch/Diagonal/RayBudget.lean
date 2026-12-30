import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayIntegral

/-! # A scalar angular budget for finite zero-field samples

Every probability density on projective directions gives the same
factor-two estimate. The normalized unit square is an explicit example.
One may restrict the physical set whenever it contains a sufficient
number of critical positions on almost every ray. In particular it is
enough to include all reachable positions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBudget

open Electrostatics RaySurface RayAtlas RayAngle RayPanels RayPartition RayIntegral
open Set Filter Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {S : Set Space} {w : Plane → ℝ≥0∞}

def Demand (m : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) :=
  ∀ᵐ a : Plane ∂volume, ∃ P : Finset Space, m ≤ n + 2 * P.card ∧
    ∀ x ∈ P, x ∈ S ∧ bearing p q x = a

theorem lower (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (s : Level.Sample p q 0 z)
    (holds : ∀ a x, RayDirection.Accessible (dir a) s x → x ∈ S) :
    Demand m p q S := by
  filter_upwards [reachable hp hq i s] with a hit
  obtain ⟨P,h,reach⟩ := hit
  exact ⟨P,h,fun x hx => ⟨holds _ _ (reach x hx),
    (position.mp (RayDirection.on_ray (reach x hx))).2⟩⟩

theorem side (h : Demand m p q S) :
    ∀ᵐ a : Plane ∂volume,
      (m : ℝ≥0∞) ≤ n + 2 * number S (bearing p q) a := by
  filter_upwards [h] with a hi
  obtain ⟨P,bound,reach⟩ := hi
  have sub : (P : Set Space) ⊆ S ∩ bearing p q ⁻¹' {a} := fun x hx => reach x hx
  have count : (P.card : ℝ≥0∞) ≤ number S (bearing p q) a := by
    simpa [number] using
      ENat.toENNReal_mono (encard_mono sub)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right count 2))
  exact_mod_cast bound

theorem charge (A : Atlas S) (sub : S ⊆ Domain p q)
    (h : Demand m p q S) (hw : Measurable w) (unit : ∫⁻ a, w a = 1) :
    (m : ℝ≥0∞) ≤ n + 2 * area A (bearing p q) w := by
  have b : (∫⁻ a, (m : ℝ≥0∞) * w a) ≤
      ∫⁻ a, (n : ℝ≥0∞) * w a + 2 * (number S (bearing p q) a * w a) := by
    apply lintegral_mono_ae
    filter_upwards [side h] with a ha
    simpa only [add_mul,mul_assoc] using mul_le_mul_left ha (w a)
  rwa [lintegral_add_left (measurable_const.mul hw),lintegral_const_mul _ hw,
    lintegral_const_mul _ hw,lintegral_const_mul' 2 _ (by simp),angular A sub hw,unit,
    mul_one,mul_one] at b

def square : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1

def window := square.indicator (1 : Plane → ℝ≥0∞)

theorem measurable : Measurable window :=
  measurable_one.indicator (measurableSet_Ioo.prod measurableSet_Ioo)

theorem unit : ∫⁻ a, window a = 1 := by
  rw [window,square,lintegral_indicator_one (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
  simp

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (s : Level.Sample p q 0 z) (A : Atlas (Domain p q)) :
    (m : ℝ≥0∞) ≤ n + 2 * area A (bearing p q) window :=
  charge A (Subset.refl _) (lower hp hq i s
    (fun _ _ e => (position.mp (RayDirection.on_ray e)).1)) measurable unit

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBudget
