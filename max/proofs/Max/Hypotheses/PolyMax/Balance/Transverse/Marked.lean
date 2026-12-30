import Max.Hypotheses.PolyMax.Balance.PowerKernel

/-! # Marked zeros of a power sum

A marked zero is required to annihilate the first derivative too.
A single weighted Rolle step produces the usual interleaving zeros
as well as the marked parameters. The resulting interpolation test
uses the number of distinct slopes and allows repetitions in the data.
-/

namespace Max.Hypotheses.PolyMax.PowerKernel

open Finset

set_option autoImplicit false
noncomputable section

/-- The first derivative divided by the common nonzero factor `-β`. -/
def tangent (β a x : ℝ) := value β a x * a / (1 + a * x)

private theorem pivot {β x a b : ℝ} (pos : 0 < 1 + a * x) :
    (b - a) * value (β + 1) a x =
      b * value β a x - (1 + b * x) * tangent β a x := by
  unfold tangent value
  rw [show -(β + 1) = -β - 1 by ring, Real.rpow_sub_one pos.ne']
  field_simp
  ring

variable {ι : Type*} {β : ℝ}

/-- Each marked zero costs one further term in the distinct-zero bound. -/
theorem count_marked {a c : ι → ℝ} (inj : Function.Injective a) (hb : 0 < β)
    (I : Finset ι) (s u : Finset ℝ) (sub : u ⊆ s) (nz : ∃ i ∈ I, c i ≠ 0)
    (pos : ∀ x ∈ s, ∀ i ∈ I, 0 < 1 + a i * x)
    (roots : ∀ x ∈ s, ∑ i ∈ I, c i * value β (a i) x = 0)
    (marks : ∀ x ∈ u, ∑ i ∈ I, c i * tangent β (a i) x = 0) :
    s.card + u.card < I.card := by
  classical
  by_cases empty : u = ∅
  · simpa [empty] using count inj hb I s nz pos roots
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨j, hj, ne⟩ := nz
  let J := I.erase j
  let d (i : ι) := c i * (a j - a i)
  have nz' : ∃ i ∈ J, d i ≠ 0 := by
    by_contra! zero
    have h := roots x₀ (sub hx₀)
    rw [sum_eq_single_of_mem j hj] at h
    · exact (mul_ne_zero ne (Real.rpow_pos_of_pos (pos _ (sub hx₀) j hj) (-β)).ne') h
    intro i hi hne
    have eq := (mul_eq_zero.mp (zero i (mem_erase.mpr ⟨hne, hi⟩))).resolve_right
      (sub_ne_zero.mpr (inj.ne hne.symm))
    rw [eq, zero_mul]
  let Q (x : ℝ) := (∀ i ∈ J, 0 < 1 + a i * x) ∧
    ∑ i ∈ J, d i * value (β + 1) (a i) x = 0
  have less (t : Finset ℝ) (ht : ∀ x ∈ t, Q x) : t.card < J.card :=
    count inj (by positivity : 0 < β + 1) J t nz' (fun x hx => (ht x hx).1)
      (fun x hx => (ht x hx).2)
  have fin : {x | Q x}.Finite := by
    by_contra inf
    obtain ⟨t, h, size⟩ := Set.Infinite.exists_subset_card_eq inf J.card
    exact (less t fun _ hx => h hx).ne size
  let Z := fin.toFinset
  have eqI : insert j J = I := insert_erase hj
  have budget : Z.card < J.card := less _ fun _ h => fin.mem_toFinset.mp h
  have marked : u ⊆ Z ∩ s := by
    intro x hx
    have hs := sub hx
    refine mem_inter.mpr ⟨fin.mem_toFinset.mpr ⟨fun i hi =>
      pos x hs i (mem_of_mem_erase hi), ?_⟩, hs⟩
    calc
      _ = ∑ i ∈ I, d i * value (β + 1) (a i) x := by
        rw [← eqI, sum_insert (show j ∉ J by simp [J])]
        simp [d]
      _ = a j * (∑ i ∈ I, c i * value β (a i) x) -
          (1 + a j * x) * (∑ i ∈ I, c i * tangent β (a i) x) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        unfold d
        rw [mul_assoc, pivot (pos x hs i hi)]
        ring
      _ = 0 := by rw [roots x hs, marks x hx, mul_zero, mul_zero, sub_zero]
  have gaps : s.card ≤ (Z \ s).card + 1 := by
    apply card_le_of_interleaved
    intro x hx y hy lt gap
    have hp (t : ℝ) (ht : t ∈ Set.Icc x y) (i : ι) (hi : i ∈ I) : 0 < 1 + a i * t := by
      rcases le_total 0 (a i) with h | h
      · exact (pos x hx i hi).trans_le (by gcongr; exact ht.1)
      exact (pos y hy i hi).trans_le (add_le_add_right (mul_le_mul_of_nonpos_left ht.2 h) _)
    let f (t : ℝ) := (1 + a j * t) ^ β * ∑ i ∈ I, c i * value β (a i) t
    let g (t : ℝ) := β * (1 + a j * t) ^ (β - 1) *
      ∑ i ∈ J, d i * value (β + 1) (a i) t
    have der (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt f (g t) t := by
      have h := weighted_derivative (a := a) (x := t) c β (show j ∉ J by simp [J])
        (by rw [eqI]; exact hp t ht)
      rw [eqI] at h
      exact h
    obtain ⟨z, hz, zero⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := g) lt
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (by simp [f, roots x hx, roots y hy]) (fun t ht => der t (Set.Ioo_subset_Icc_self ht))
    have hpz := hp z (Set.Ioo_subset_Icc_self hz)
    have nzb := mul_pos hb (Real.rpow_pos_of_pos (hpz j hj) (β - 1))
    exact ⟨z, mem_sdiff.mpr ⟨fin.mem_toFinset.mpr
      ⟨fun i hi => hpz i (mem_of_mem_erase hi), (mul_eq_zero.mp zero).resolve_left nzb.ne'⟩,
      fun hs => gap z hs hz⟩, hz⟩
  have := card_le_card marked
  have := card_sdiff_add_card_inter Z s
  have : J.card + 1 = I.card := card_erase_add_one hj
  omega

/-- Tangent rows agree up to a fixed factor with the derivatives
of the sampled rows with respect to the parameter. -/
def tangentRow (β : ℝ) (D s : ι → ℝ) (t : ℝ) (i : ι) :=
  D i * tangent β (s i) t

/-- Interpolation with repeated slopes, column scalings and any
subset of first derivatives included as extra rows. -/
theorem mem_of_marked [Fintype ι] {D s : ι → ℝ} {T U : Finset ℝ}
    {W : Submodule ℝ (ι → ℝ)} (hb : 0 < β)
    (sub : U ⊆ T) (pos : ∀ t ∈ T, ∀ i, 0 < 1 + t * s i)
    (rows : ∀ t ∈ T, row β D s t ∈ W) (marks : ∀ t ∈ U, tangentRow β D s t ∈ W)
    (many : (univ.image s).card ≤ T.card + U.card) (f : ℝ → ℝ) :
    (fun i => D i * f (s i)) ∈ W := by
  classical
  by_contra out
  obtain ⟨L, ne, kill⟩ := Submodule.exists_le_ker_of_notMem out
  let S := univ.image s
  let V (a : ℝ) (i : ι) := if a = s i then D i else 0
  let c (a : ℝ) := L (V a)
  have eq (g : ℝ → ℝ) : ∑ a ∈ S, c a * g a = L (fun i => D i * g (s i)) := by
    have h : (fun i => D i * g (s i)) = ∑ a ∈ S, g a • V a := by
      funext i
      rw [Finset.sum_apply, sum_eq_single_of_mem (s i) (mem_image_of_mem s (mem_univ i))]
      · simp [V, mul_comm]
      intro a _ ha
      simp [V, ha]
    rw [h, map_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have nz : ∃ a ∈ S, c a ≠ 0 := by
    by_contra! zero
    apply ne
    rw [← eq]
    exact sum_eq_zero fun a ha => by rw [zero a ha, zero_mul]
  refine many.not_gt (count_marked (a := id) Function.injective_id hb S T U sub nz ?_ ?_ ?_)
  · intro t ht a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    rw [mul_comm]
    exact pos t ht i
  · intro t ht
    have h := eq (fun a => value β a t)
    simp only [value, mul_comm _ t] at h
    simpa only [value, id_eq, mul_comm _ t] using h.trans (show L (row β D s t) = 0 from
      kill (rows t ht))
  intro t ht
  exact (eq (fun a => tangent β a t)).trans (kill (marks t ht))

end
end Max.Hypotheses.PolyMax.PowerKernel
