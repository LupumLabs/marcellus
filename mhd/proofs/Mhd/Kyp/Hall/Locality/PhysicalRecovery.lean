import Mhd.Kyp.Hall.Locality.PhysicalAction
import Mhd.Kyp.Hall.Locality.PhysicalPerturbation
import Mhd.Kyp.Hall.Locality.LocalIntervals
import Mhd.Kyp.Hall.Locality.SampledRadius

/-!
# Strict recovery at the original physical radius

After the two spatial projections, retain the four edges of the modal
block. Only the coupling of the two velocities at the same site needs a
correction. One common perturbation works for the finite set of live
modes. Mixing with the original witness gives every larger rate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Mhd.HallCycle Matrix Filter Topology

variable {m R : ℕ} {l L : ℝ}

namespace Physical

variable [NeZero (2*m)] {K : Kernel m}

private def weight : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,1/2,1/2,0; 1/2,0,0,1/2; 1/2,0,0,1/2; 0,1/2,1/2,0]

private def onsite (d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![6/5,0,0,0; 0,6/5,0,-d/2; 0,0,6/5,0; 0,-d/2,0,6/5]

private def adjust (K : Kernel m) (d : ℝ) : Kernel m :=
  fun a b t => weight a b * K a b t + if t = 0 then onsite d a b else 0

private theorem Local.adjust (h : Local R K) (d : ℝ) : Local R (Physical.adjust K d) := by
  intro a b t ht
  have hn : t ≠ 0 := by rintro rfl; simp [distance] at ht
  simp [Physical.adjust,h _ _ _ ht,hn]

private theorem site_type (d : ℝ) (a b : Fin 4) (h : onsite d a b ≠ 0) :
    sign a * sign b = 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [onsite,sign,Fin.ext_iff,Matrix.cons_val] at *

private theorem Matched.adjust (h : Matched K) (d : ℝ) : Matched (Physical.adjust K d) := by
  constructor
  · intro a b t ht
    rw [Physical.adjust,h.support _ _ _ ht,mul_zero,zero_add]
    split
    · subst t
      by_contra hn
      exact ht (by simpa [alt] using site_type d a b hn)
    rfl
  intro a b t
  simp only [Physical.adjust,h.reverse,neg_eq_zero]
  by_cases e : onsite d a b = 0
  · simp [e]; ring
  rw [site_type d a b e]
  ring

private theorem site_dot (w : Waves m) (i : Site m) (a b : Fin 4) (d : ℝ) :
    onsite d a b * (wave w i a ⬝ᵥ RadiusBound.shift (wave w i b) 0) = onsite d a b := by
  by_cases h : onsite d a b = 0
  · simp [h]
  have e := site_type d a b h
  have hw : wave w i a = wave w i b := by
    unfold sign at e
    unfold wave Waves.basis
    split_ifs at e ⊢ <;> first | rfl | norm_num at e
  rw [hw,show RadiusBound.shift (wave w i b) 0 = wave w i b by ext; simp [RadiusBound.shift],
    wave_norm,mul_one]

private theorem adjusted (w : Waves m) (i : Site m) (d : ℝ)
    (h : (symbol K w i).IsSymm) :
    let U := symbol K w i
    symbol (adjust K d) w i =
      Recovery.block (U 0 1/2) (U 0 2/2) ((U 1 3-d)/2) (U 2 3/2) := by
  have val (a b : Fin 4) : symbol (adjust K d) w i a b =
      weight a b * symbol K w i a b + onsite d a b := by
    simp only [symbol,Matrix.of_apply,adjust,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,site_dot,Finset.mul_sum,mul_assoc]
  dsimp only
  ext a b
  rw [val]
  have cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +revert
  rcases cases a with rfl|rfl|rfl|rfl <;> rcases cases b with rfl|rfl|rfl|rfl <;>
    simp [weight,onsite,Recovery.block,Matrix.cons_val,h.apply 0 1,h.apply 0 2,
      h.apply 1 3,h.apply 2 3] <;> ring

/-- A uniform correction at displacement zero suffices at twice the rate. -/
theorem doubled (hm : 3 ≤ m) (hl : 0 < l) (hr : Local R K) (hc : Matched K)
    (hf : Feasible K l) : 2*l ∈ localStrictRates m R := by
  obtain ⟨w⟩ := waves_nonempty m
  have all : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, w.s i ≠ 0 →
      ModeTrial (w.s i) (2*l) (symbol (adjust K d) w i) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : w.s i = 0
    · simp [hi]
    obtain ⟨hs,hp⟩ := hf w i hi
    filter_upwards [perturb ((w.nonneg i).lt_of_ne (Ne.symm hi)) (w.range hm i hi).2 hl
      (Recovery.project hs hp)] with d hd
    intro _
    rw [adjusted w i d hs]
    exact hd
  obtain ⟨d,hd⟩ := all.exists
  exact ⟨by positivity,inferInstance,_,(hr.adjust d).matrix,
    w.of_action hm ((hc.adjust d).action w) hd⟩

end Physical

/-- The weak and strict classes admit the same physical radii. -/
theorem local_strict_iff_nonempty (hm : 3 ≤ m) :
    (localStrictRates m R).Nonempty ↔ (localWeakRates m R).Nonempty := by
  refine ⟨fun h => h.mono (local_subset _ _),?_⟩
  rintro ⟨l,hl,inst,B,hr,hs,hw⟩
  obtain ⟨K,hK,hc,hf⟩ := Physical.projected hm hr hs hw
  exact ⟨_,Physical.doubled hm hl hK hc hf⟩

/-- No extra sites are needed, even for a site-dependent weak input. -/
theorem local_strict_same_radius (hm : 3 ≤ m) (hw : l ∈ localWeakRates m R)
    (hL : l < L) : L ∈ localStrictRates m R :=
  local_strict_of_weak hw ((local_strict_iff_nonempty hm).mpr ⟨_,hw⟩) hL

theorem local_intervals_of_weak (hm : 3 ≤ m) (h : (localWeakRates m R).Nonempty) :
    localWeakRates m R = Set.Ici (sInf (localWeakRates m R)) ∧
    localStrictRates m R = Set.Ioi (sInf (localWeakRates m R)) :=
  ⟨local_weak_interval hm h,local_strict_interval hm ((local_strict_iff_nonempty hm).mpr h)⟩

theorem Sampled.radius_eq (hm : 3 ≤ m) : Sampled.weakRadius m = Sampled.strictRadius m := by
  unfold Sampled.weakRadius Sampled.strictRadius
  congr 1
  exact Set.ext fun _ => (local_strict_iff_nonempty hm).symm

end
end Mhd.Kyp.Hall.Model.Cycle
