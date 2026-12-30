import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableWindow

/-! # Moving a weak bisector point into the strict interval

Dilate only the unmarked sources about the observation X by a positive
factor t. Multiply their strengths by t² at the same time. Each source
makes the same field contribution at X, while the unmarked weight sum
at X is divided by t. If that sum is positive, points at either endpoint
of the allowed interval can therefore be made strict by arbitrarily
small perturbations preserving the bisector geometry.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableDilation

open Electrostatics Challenge Filter Topology Finset Ridge RidgeAxis RidgeAxisFrame
  RidgeStableLocal RidgeStableUpper RidgeStableWindow
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e X : Space} {b y t : ℝ}

/-- Move each unmarked position radially from X. -/
def moved (p : Fin n → Space) (i l : Fin n) (X : Space) (t : ℝ) (j : Fin n) :=
  if j ∈ rest i l then X + t • (p j - X) else p j

/-- The corresponding rescaling of strengths. -/
def scaled (q : Fin n → ℝ) (i l : Fin n) (t : ℝ) (j : Fin n) :=
  if j ∈ rest i l then t ^ 2 * q j else q j

/-- Jointly varying data. At t = 1 these are the original data. -/
def vary (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (X : Space) (t : ℝ) : Data n :=
  (moved p i l X t, scaled q i l t)

theorem limit (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (X : Space) :
    Tendsto (vary p q i l X) (𝓝 1) (𝓝 (p,q)) := by
  have hp : Tendsto (moved p i l X) (𝓝 1) (𝓝 p) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    by_cases hj : j ∈ rest i l
    · have c : Continuous (fun t : ℝ => X + t • (p j - X)) := by fun_prop
      simpa [moved,hj] using c.tendsto 1
    simp [moved,hj]
  have hq : Tendsto (scaled q i l) (𝓝 1) (𝓝 q) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    by_cases hj : j ∈ rest i l
    · have c : Continuous (fun t : ℝ => t ^ 2 * q j) := by fun_prop
      simpa [scaled,hj] using c.tendsto 1
    simp [scaled,hj]
  exact hp.prodMk_nhds hq

theorem plane (level : ∀ j, ⟪v, p j⟫ = b) (on : ⟪v, X⟫ = b) (i l : Fin n) (t : ℝ)
    (j : Fin n) : ⟪v, moved p i l X t j⟫ = b := by
  by_cases hj : j ∈ rest i l
  · simp [moved,hj,inner_add_right,real_inner_smul_right,inner_sub_right,level,on]
  simp [moved,hj,level]

private theorem radial {j : Fin n} (hj : j ∈ rest i l) (ht : 0 < t)
    (p : Fin n → Space) (X : Space) :
    X - moved p i l X t j = t • (X - p j) ∧
      dist X (moved p i l X t j) = t * dist X (p j) := by
  have eq : X - moved p i l X t j = t • (X - p j) := by
    rw [moved, if_pos hj]
    module
  exact ⟨eq,by rw [dist_eq_norm,eq,norm_smul,Real.norm_of_nonneg ht.le,dist_eq_norm]⟩

private theorem factor {j : Fin n} (hj : j ∈ rest i l) (ht : 0 < t)
    (p : Fin n → Space) (q : Fin n → ℝ) (X : Space) :
    weight (moved p i l X t) (scaled q i l t) X j = weight p q X j / t := by
  rw [weight, scaled, if_pos hj, (radial hj ht p X).2, mul_pow, weight, div_mul_eq_div_div]
  rw [show t ^ 3 = t ^ 2 * t from by ring, div_mul_eq_div_div,
    mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne'), div_right_comm]

theorem weight_sum (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (X : Space)
    (ht : 0 < t) :
    load (moved p i l X t) (scaled q i l t) i l X = load p q i l X / t := by
  rw [load, load, Finset.sum_div]
  exact sum_congr rfl fun j hj => factor hj ht p q X

/-- The field remains exactly zero and no active site reaches X. -/
theorem equilibrium (i l : Fin n) (ht : 0 < t) (h : X ∈ equilibria q p) :
    X ∈ equilibria (scaled q i l t) (moved p i l X t) := by
  have root := mem_iff.mp h
  refine mem_iff.mpr ⟨?_,?_⟩
  · intro j
    by_cases hj : j ∈ rest i l
    · apply dist_pos.mp
      rw [(radial hj ht p X).2]
      exact mul_pos ht (dist_pos.mpr (root.1 j))
    simpa [moved,hj] using root.1 j
  rw [← root.2, field, field]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ rest i l
  · rw [factor hj ht, (radial hj ht p X).1, smul_smul, div_mul_cancel₀ _ ht.ne']
  simp [weight, moved, scaled, hj]

variable (A : Axes p i l v e b)

theorem remains (sites : Bisected p i l) {j : Fin n} (hj : j ∈ rest i l) (y t : ℝ) :
    ∃ z, moved p i l (A.axis y) t j = A.axis z := by
  refine ⟨y + t * (A.z j - y), ?_⟩
  rw [moved, if_pos hj, ← A.site j (sites.rest hj)]
  unfold Axes.axis
  module

theorem bisected (sites : Bisected p i l) (y t : ℝ) :
    Bisected (moved p i l (A.axis y) t) i l := by
  intro j ji jl
  obtain ⟨z,hz⟩ := remains A sites (mem_rest.mpr ⟨ji,jl⟩) y t
  have eq := (A.mark_dist z).1.trans (A.mark_dist z).2.symm
  rw [hz]
  simp only [moved, mem_rest, ne_eq, not_true_eq_false, false_and, and_false, if_false]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp eq

private theorem enter {L W H : ℝ} {P : ℝ → Prop} (pos : 0 < W)
    (lo : L ≤ W) (hi : W ≤ H) (lt : L < H) (near : ∀ᶠ t in 𝓝 1, P t) :
    ∃ t : ℝ, 0 < t ∧ P t ∧ L < W / t ∧ W / t < H := by
  have hc : ContinuousAt (fun t : ℝ => W / t) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have good : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t := lt_mem_nhds zero_lt_one
  rcases lo.eq_or_lt with eq | less
  · have up : ∀ᶠ t in 𝓝 (1 : ℝ), W / t < H :=
      hc.eventually (gt_mem_nhds (by simpa [eq] using lt))
    obtain ⟨a,d,ad,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (good.and (near.and up))
    obtain ⟨t,ta,te⟩ := exists_between ad.1
    obtain ⟨ht,hp,hu⟩ := sub (show t ∈ Set.Ioo a d from ⟨ta,te.trans ad.2⟩)
    refine ⟨t,ht,hp,?_,hu⟩
    rw [eq, lt_div_iff₀ ht]
    exact mul_lt_of_lt_one_right pos te
  have down : ∀ᶠ t in 𝓝 (1 : ℝ), L < W / t :=
    hc.eventually (lt_mem_nhds (by simpa using less))
  obtain ⟨a,d,ad,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (good.and (near.and down))
  obtain ⟨t,te,td⟩ := exists_between ad.2
  obtain ⟨ht,hp,hl⟩ := sub (show t ∈ Set.Ioo a d from ⟨ad.1.trans te,td⟩)
  exact ⟨t,ht,hp,hl,(div_lt_self pos te).trans_le hi⟩

/-- Realize any weak point as a strict maximum in an arbitrarily prescribed
neighborhood of the original data while keeping both marks fixed. -/
theorem realize (same : q l = q i) (neg : q i < 0) (sites : Bisected p i l)
    (mass : 0 < load p q i l (A.axis y)) (h : Weak p q v b (A.axis y))
    {P : Data n → Prop} (near : ∀ᶠ d in 𝓝 (p,q), P d) :
    ∃ t : ℝ, 0 < t ∧ P (vary p q i l (A.axis y) t) ∧
      Maximum (moved p i l (A.axis y) t) (scaled q i l t) v b (A.axis y) := by
  obtain ⟨lo,hi⟩ := closed A same sites h
  obtain ⟨t,ht,hp,hl,hu⟩ := enter mass lo hi (gap A neg y)
    ((limit p q i l (A.axis y)).eventually near)
  rw [← weight_sum p q i l (A.axis y) ht] at hl hu
  refine ⟨t,ht,hp,strict A (by simp [moved,mem_rest]) (by simp [moved,mem_rest])
    (by simp [scaled,mem_rest,same]) (fun j hj => remains A sites hj _ _)
      (equilibrium i l ht h.eq) h.plane ?_ ?_⟩
  · simpa [scaled,mem_rest] using hl
  · simpa [scaled,mem_rest] using hu

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableDilation
