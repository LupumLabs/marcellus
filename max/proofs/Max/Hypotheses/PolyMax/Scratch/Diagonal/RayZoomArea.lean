import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZoom
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGrid
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel

/-! # A quadratic discount when the field dominates its scaled derivative

Use a common bounded projection on each spatial shell. Its three
coordinate differentials control the whole derivative, regardless of
the tangent plane. The area price gains the square of the small ratio
between gap times unsigned slope and field norm.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZoomArea

open Electrostatics RayZoom RayGrid RaySurface RayAtlas RayIntegral RayRows RayBudget
open Resolution.SplitScale Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {R B : ℝ} {S : Set Space} {f : Plane → Space} {y : Plane}

omit [NeZero n] in
theorem rows (d : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y) (pos : 0 < R)
    (h : ‖f y-c‖ ≤ R) (v : Plane) :
    fderiv ℝ (bearing p q ∘ f) y v =
      ∑ i, RayWedge.row (scaleAt c R i) f y v • output p q (f y)
        (fderiv ℝ (field p q) (f y) (column c R (f y) i)) := by
  rw [← derivative d hf,RayZoom.inverse pos h (fderiv ℝ f y v)]
  simp only [map_sum,map_smul]
  rfl

omit [NeZero n] in
theorem cap (d : x ∈ Domain p q) (inside : bearing p q x ∈ square)
    (pos : 0 < R) (h : ‖x-c‖ ≤ R) (b : 0 ≤ B)
    (low : R * Conditioned.slope p q x ≤ B * ‖field p q x‖) (i : Fin 3) :
    ‖output p q x (fderiv ℝ (field p q) x (column c R x i))‖ ≤ 80 * B := by
  have sn : 0 ≤ Conditioned.slope p q x := Finset.sum_nonneg fun j _ => by positivity
  have a := mul_le_mul_of_nonneg_left (short pos h i) sn
  rw [output,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr d.2),
    inv_mul_le_iff₀ d.2]
  apply (bounded inside _).trans
  rw [fderiv_field d.1.1]
  linarith only [Conditioned.WeakSite.jacobian_bound q d.1.1 (column c R x i),a,low,
    mul_le_mul_of_nonneg_left (amplitude d inside) b]

theorem estimate {ι : Type} [Fintype ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S)
    (b : 0 ≤ B) (low : ∀ x ∈ S, gap p x * Conditioned.slope p q x ≤ B * ‖field p q x‖)
    (a : ι → Space) (r : ι → ℝ) (cover : ∀ x ∈ S, ∃ i, Shell p (a i) (r i) x) :
    RayApart.charge p q S ≤ Fintype.card ι * ENNReal.ofReal B ^ 2 *
      ((3*80*512)^2 * (9 * (4 * RayLines.cost n))) := by
  let T (u : ι × Fin 3 × Fin 3) := RayWedge.pairs (scaleAt (a u.1) (2*r u.1)) u.2
  rw [RayApart.charge,angular A sub RayBudget.measurable]
  apply (RaySelect.area_le hp hq mass sub T
    (sq_nonneg ((Fintype.card (Fin 3) : ℝ) * (80 * (512*B)))) A ?_).trans_eq
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat]
    rw [ENNReal.ofReal_pow (by positivity)]
    simp only [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 3),
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 80),
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 512),ENNReal.ofReal_ofNat]
    push_cast
    ring
  intro j y hy inside
  obtain ⟨mem,_,hf⟩ := RayPanels.represented A j y hy
  have hs := A.sub j mem
  obtain ⟨i,pos,near,small⟩ := cover _ hs
  rw [dist_eq_norm] at near
  have rp : 0 < 2*r i := by positivity
  have sn : 0 ≤ Conditioned.slope p q (A.param j y) :=
    Finset.sum_nonneg fun k _ => by positivity
  have fee : 2*r i * Conditioned.slope p q (A.param j y) ≤
      512*B * ‖field p q (A.param j y)‖ := by
    linarith only [mul_le_mul_of_nonneg_right small sn,low _ hs]
  obtain ⟨u,paid⟩ := RayWedge.pay hf (scaleAt (a i) (2*r i)) id _ (legal rp near.le)
    (cap (sub hs) inside rp near.le (by positivity) fee) (rows (sub hs) hf rp near.le)
  exact ⟨(i,u),paid⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZoomArea
