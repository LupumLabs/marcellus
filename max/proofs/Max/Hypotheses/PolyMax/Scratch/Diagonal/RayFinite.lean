import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayReached
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEndpoint

/-! # Finite area of the reachable locus

After aligning any two truncations, a regular start has at most one
transverse terminal position on the chosen ray. For almost every direction
the number of reached positions is at most the number of selected starts.
The integral on this restricted locus is finite for any probability density.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFinite

open Electrostatics Level RayEnd RayCount RayDirection RaySurface RayAtlas RayAngle
open RayPanels RayScale RayReached RayIntegral RayPartition Set Filter Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {x y c : Space} {a : Plane} {w : Plane → ℝ≥0∞} {s : Sample p q 0 z}
  {R S : ℝ} {t u : unitInterval} {j : Fin m}

def hit (c : Space) (s : Sample p q 0 z) (j : Fin m) (R : ℝ) (t : unitInterval) (x : Space) :=
  Reaches (starts (path c R) (sample c R s) j) t x

theorem align (pos : 0 < R) (big : R ≤ S) (h : hit c s j R t x) :
    ∃ u, hit c s j S u x := by
  have sp := pos.trans_le big
  have endpt : (t:ℝ)*(R/S) ≤ 1 :=
    mul_le_one₀ (unitInterval.le_one t) (by positivity) ((div_le_one sp).mpr big)
  have eq (v) (le : v ≤ t) : path c R v = path c S (intervalMap (R/S) v) := by
    rw [path,path,rescale _ (by positivity) endpt v le]
    congr 1
    field_simp
  have ct : Continuous (path c R) := by unfold path; fun_prop
  have lim := RayScale.change _ (RayScale.continuous _) (RayScale.initial _) ct eq
    ((sample c R s).reg j) h
  rw [connectedComponentIn_eq_image
    (show ((0:unitInterval),z j) ∈ RayChart.locus p q (path c S) from (sample c S s).reg j)] at lim
  exact ⟨_,h.1,h.2.1.trans (eq t le_rfl),lim⟩

theorem same (hc : c ≠ 0) (tr : RayTransverse.Transverse p q c x)
    (a : 0 < R) (b : 0 < S) (hx : hit c s j R t x) (hy : hit c s j S u y) :
    x = y := by
  obtain ⟨_,h₁⟩ := align a (le_max_left R S) hx
  obtain ⟨_,h₂⟩ := align b (le_max_right R S) hy
  exact RayEndpoint.unique (line hc (a.trans_le (le_max_left _ _))) rfl tr h₁ h₂

theorem per_ray (s : Sample p q 0 z) (ok : Good p q (dir a)) :
    number (ends s) (bearing p q) a ≤ m := by
  let T := ends s ∩ bearing p q ⁻¹' {a}
  have each (x : T) : ∃ j R t, 0 < R ∧ hit (dir a) s j R t x.val := by
    obtain ⟨R,hR,j,t,_,h⟩ := (fiber s).mp (show x.val ∈ ends s ∧ bearing p q x.val = a
      from x.property)
    exact ⟨j,R,t,hR,h⟩
  choose j R t pos hits using each
  have inj : Function.Injective j := by
    intro x y eq
    have tr := ok x.val (on_ray ((fiber s).mp x.property))
    have b := hits y
    rw [← eq] at b
    exact Subtype.ext (same (RayAngle.live a) tr (pos x) (pos y) (hits x) b)
  letI := Fintype.ofInjective j inj
  have le := Fintype.card_le_of_injective j inj
  rw [Fintype.card_fin] at le
  change (T.encard : ℝ≥0∞) ≤ _
  rw [← Set.coe_fintypeCard]
  exact_mod_cast le

theorem charge (s : Sample p q 0 z) (A : Atlas (ends s)) (B : Atlas (Domain p q))
    (hw : Measurable w) (unit : ∫⁻ a, w a = 1) :
    area A (bearing p q) w ≤ m := by
  rw [← angular A (sub s) hw]
  calc
    _ ≤ ∫⁻ a, (m : ℝ≥0∞) * w a := by
      apply lintegral_mono_ae
      filter_upwards [generic B] with a ha
      exact mul_le_mul_left (per_ray s ha) _
    _ = m := by rw [lintegral_const_mul _ hw,unit,mul_one]

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (s : Sample p q 0 z) (A : Atlas (ends s)) :
    area A (bearing p q) RayBudget.window ≤ m ∧
      (m : ℝ≥0∞) ≤ n + 2 * area A (bearing p q) RayBudget.window := by
  obtain ⟨B⟩ := exists_atlas hp hq i
  exact ⟨charge s A B RayBudget.measurable RayBudget.unit,RayReached.actual hp hq i s A⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFinite
