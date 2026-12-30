import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDisplace
import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # A scale-relative test on the whole critical locus

For an observation where gap times the unsigned inverse-cube slope
is at most B times the total field norm, one of 384n² fixed ratio
pairs pays the physical directional Jacobian. The list uses no
positive field threshold, lower derivative bound or choice of chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlope

open Electrostatics Resolution.SplitScale RayAtlas RayIntegral RaySurface RayBudget
open RayRows RayCompass RayDisplace RayRatio RayWedge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {B k : ℝ} {f : Plane → Space} {y : Plane}

abbrev Label (n : ℕ) := RayCompass.Choice n × Axis × Axis

def menu (p : Fin n → Space) (q : Fin n → ℝ) (a : Label n) :=
  pairs (readings p q a.1) a.2

omit [NeZero n] in
theorem project (d : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (C : RayCoordinate.Frame p q (f y)) (i : Fin n) (u : RayLengths.Index n)
    (live : q i ≠ 0) (b : 0 ≤ B)
    (low : ‖diff p q (f y) i k‖ ≤
      524288 * RayCrossover.tail (dist (f y) (p i)) (RayLengths.lengths p q i u) * B)
    (v : Plane) :
    fderiv ℝ (bearing p q ∘ f) y v =
      ∑ l, row (readings p q (choose C i u) l) f y v •
        output p q (f y) (vector C i u k l) := by
  have h := congrArg (output p q (f y)) (RayDisplace.lift C i u live b low
    (fderiv ℝ f y v))
  rw [map_sub,map_smul,map_smul,radial d,smul_zero,smul_zero,sub_zero,
    RayRows.derivative d hf,map_sum] at h
  simp only [map_smul] at h
  exact h

omit [NeZero n] in
theorem factor (d : x ∈ Domain p q) (inside : bearing p q x ∈ square) (b : 0 ≤ B)
    {v : Space} (le : ‖v‖ ≤ 4194304 * (B * ‖field p q x‖)) :
    ‖output p q x v‖ ≤ 16777216 * B := by
  rw [output,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr d.2),
    inv_mul_le_iff₀ d.2]
  apply (bounded inside _).trans
  linarith only [le,mul_le_mul_of_nonneg_left (amplitude d inside) b]

theorem selected (d : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (inside : bearing p q (f y) ∈ square) (live : ∀ i, q i ≠ 0) (b : 1 ≤ B)
    (small : gap p (f y) * Conditioned.slope p q (f y) ≤ B * ‖field p q (f y)‖) :
    RaySelect.Pays (menu p q) (((Fintype.card Axis : ℝ) * (16777216 * B))^2) p q f y := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => dist (f y) (p j))
  change gap p (f y) = dist (f y) (p i) at h
  rw [h] at small
  obtain ⟨u,k,low⟩ := RayLengths.select (d.1.1 i) (fun j => h ▸ nearest p (f y) j)
    small (le_mul_of_one_le_left (norm_nonneg _) b)
  obtain ⟨C⟩ := RayCoordinate.exists_frame d.1.1 q i
  have pos := zero_le_one.trans b
  have m := mul_nonneg pos (norm_nonneg (field p q (f y)))
  have cap (l : Axis) := factor d inside pos (bound C i u d.1.1 m small low l)
  obtain ⟨w,paid⟩ := pay hf (readings p q (choose C i u)) id _
    (valid C i u (live i)) cap (project d hf C i u (live i) m low)
  exact ⟨(choose C i u,w),paid⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlope
