import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Order.IntermediateValue

/-! # Parity of the orders of real analytic zeros in an interval

Endpoint values need not exist. We only prescribe the eventual signs
inside the interval. This includes one-sided limits at poles.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Signs

open Finset Filter Topology
open scoped ENat

set_option autoImplicit false

variable {f : ℝ → ℝ} {a b A B : ℝ}

private theorem constant_sign (lt : a < b) (cont : ContinuousOn f (Set.Ioo a b))
    (nz : ∀ t ∈ Set.Ioo a b, f t ≠ 0)
    (left : ∀ᶠ t in 𝓝[>] a, 0 < A * f t) (right : ∀ᶠ t in 𝓝[<] b, 0 < B * f t) :
    0 < A * B := by
  obtain ⟨u,hu,su⟩ := ((show ∀ᶠ t in 𝓝[>] a, t ∈ Set.Ioo a b from Ioo_mem_nhdsGT lt).and left).exists
  obtain ⟨v,hv,sv⟩ := ((show ∀ᶠ t in 𝓝[<] b, t ∈ Set.Ioo a b from Ioo_mem_nhdsLT lt).and right).exists
  have inter {x y} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
      (p : f x < 0) (q : 0 < f y) : False := by
    obtain ⟨z,hz,zero⟩ := isPreconnected_Ioo.intermediate_value hx hy cont
      (show (0 : ℝ) ∈ Set.Icc (f x) (f y) from ⟨p.le,q.le⟩)
    exact nz z hz zero
  rw [mul_pos_iff] at su sv ⊢
  rcases su with h | h <;> rcases sv with k | k
  · exact Or.inl ⟨h.1,k.1⟩
  · exact (inter hv hu k.2 h.2).elim
  · exact (inter hu hv h.2 k.2).elim
  · exact Or.inr ⟨h.1,k.1⟩

private theorem crossing {x : ℝ} {k : ℕ} (hf : AnalyticAt ℝ f x)
    (order : analyticOrderAt f x = (k : ℕ∞)) :
    ∃ c : ℝ, (∀ᶠ t in 𝓝[<] x, 0 < c * (-1)^k * f t) ∧ (∀ᶠ t in 𝓝[>] x, 0 < c * f t) := by
  obtain ⟨g,hg,nz,e⟩ := hf.analyticOrderAt_eq_natCast.mp order
  have pos : ∀ᶠ t in 𝓝 x, 0 < g x * g t :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hg.continuousAt) (mul_self_pos.mpr nz)
  refine ⟨g x,?_,?_⟩
  · filter_upwards [(pos.and e).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t h (lt : t < x)
    rw [h.2, smul_eq_mul, mul_comm ((t-x)^k), mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_sub]
    exact mul_pos h.1 (pow_pos (sub_pos.mpr lt) _)
  · filter_upwards [(pos.and e).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t h (lt : x < t)
    rw [h.2, smul_eq_mul, mul_left_comm]
    exact mul_pos (pow_pos (sub_pos.mpr lt) _) h.1

/-- A finite list of all zeros, with their orders and no repetition. -/
theorem parity {ι : Type*} (T : Finset ι) (x : ι → ℝ) (k : ι → ℕ)
    (lt : a < b) (hf : ∀ t ∈ Set.Ioo a b, AnalyticAt ℝ f t)
    (inj : Set.InjOn x T) (inside : ∀ i ∈ T, x i ∈ Set.Ioo a b)
    (cover : ∀ t ∈ Set.Ioo a b, f t = 0 → ∃ i ∈ T, x i = t)
    (order : ∀ i ∈ T, analyticOrderAt f (x i) = (k i : ℕ∞))
    (left : ∀ᶠ t in 𝓝[>] a, 0 < A * f t) (right : ∀ᶠ t in 𝓝[<] b, 0 < B * f t) :
    0 < A * B * (-1)^(∑ i ∈ T, k i) := by
  classical
  induction T using Finset.strongInductionOn generalizing a A with
  | _ T ih =>
    have cont : ContinuousOn f (Set.Ioo a b) := fun t ht =>
      (hf t ht).continuousAt.continuousWithinAt
    by_cases empty : T = ∅
    · have nz (t) (ht : t ∈ Set.Ioo a b) (z : f t = 0) : False := by
        simpa [empty] using cover t ht z
      simpa [empty] using constant_sign lt cont nz left right
    obtain ⟨i,hi,min⟩ := exists_min_image T x (nonempty_iff_ne_empty.mpr empty)
    obtain ⟨lo,up⟩ := inside i hi
    obtain ⟨c,lc,rc⟩ := crossing (hf _ (inside i hi)) (order i hi)
    have first : 0 < A * (c * (-1)^k i) := by
      have sub : Set.Ioo a (x i) ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl up.le
      refine constant_sign lo (cont.mono sub) ?_ left lc
      intro t ht hz
      obtain ⟨j,hj,rfl⟩ := cover t (sub ht) hz
      exact ht.2.not_ge (min j hj)
    have sub : Set.Ioo (x i) b ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo lo.le le_rfl
    have rest := ih (T.erase i) (erase_ssubset hi) up (fun _ ht => hf _ (sub ht))
      (inj.mono (coe_subset.mpr (erase_subset _ _))) (fun j hj => by
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        exact ⟨(min j hj).lt_of_ne (fun eq => ne (inj hj hi eq.symm)),(inside j hj).2⟩)
      (fun t ht hz => by
        obtain ⟨j,hj,rfl⟩ := cover t (sub ht) hz
        exact ⟨j,mem_erase.mpr ⟨fun e => ht.1.ne (congrArg x e.symm),hj⟩,rfl⟩)
      (fun j hj => order j (mem_erase.mp hj).2) rc
    rw [← sum_erase_add T k hi, pow_add]
    apply pos_of_mul_pos_left _ (sq_nonneg c)
    convert! mul_pos first rest using 1
    ring

end Max.Hypotheses.PolyMax.Meridian.Signs
