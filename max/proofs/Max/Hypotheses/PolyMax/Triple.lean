import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Profiles

/-! # Isolated equilibria on the common bisector of three sites -/

namespace Max.Hypotheses.PolyMax

open Max.Hypotheses.Electrostatics
open Module Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {a b c : Space}

private theorem bisector {x : Space} (h : dist x a = dist x b) :
    2 * inner ℝ (x - a) (b - a) = ‖b - a‖^2 := by
  have e := congrArg (fun r : ℝ => r ^ 2) h.symm
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right x b a, norm_sub_sq_real] at e
  linarith

private theorem bisector_line {o : Space} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hb : dist o a = dist o b) (hc : dist o a = dist o c) :
    ∃ e : Space, e ≠ 0 ∧ ∀ x : Space, dist x a = dist x b → dist x a = dist x c →
      ∃ t : ℝ, o + t • e = x := by
  have li : LinearIndependent ℝ ![b - a, c - a] := by
    refine (LinearIndependent.pair_iff' (sub_ne_zero.mpr ab.symm)).mpr ?_
    intro t h
    have e := bisector hc
    rw [← h, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at e
    have zero : t * (t - 1) * ‖b - a‖^2 = 0 := by
      linear_combination t * bisector hb - e
    have ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ab.symm))
    rcases mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right ne) with z | z
    · rw [z, zero_smul] at h
      exact ac (sub_eq_zero.mp h.symm).symm
    · rw [sub_eq_zero.mp z, one_smul] at h
      exact bc (sub_left_inj.mp h)
  let K := Submodule.span ℝ (Set.range ![b - a, c - a])
  have hk : finrank ℝ K = 2 := (finrank_span_eq_card li).trans (Fintype.card_fin 2)
  have hd : finrank ℝ Kᗮ = 1 := by
    have he := K.finrank_add_finrank_orthogonal
    have dim : finrank ℝ Space = 3 := by simp [Space]
    omega
  obtain ⟨e, he, all⟩ := finrank_eq_one_iff'.mp hd
  refine ⟨e.val, fun h => he (Subtype.ext h), ?_⟩
  intro x xb xc
  have orth (z : Space) (oz : dist o a = dist o z) (xz : dist x a = dist x z) :
      inner ℝ (x - o) (z - a) = 0 := by
    rw [← sub_sub_sub_cancel_right x o a, inner_sub_left]
    linarith [bisector oz, bisector xz]
  have hm : x - o ∈ Kᗮ := by
    refine (K.mem_orthogonal' _).mpr ?_
    intro w hw
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    rw [← hr, Fin.sum_univ_two, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp [orth b hb xb, orth c hc xc]
  obtain ⟨t, ht⟩ := all ⟨x - o, hm⟩
  exact ⟨t, by rw [show t • e.val = x - o from congrArg Subtype.val ht, add_sub_cancel]⟩

/-- A pointwise distance budget on the charge support suffices, even when
the reference points are unrelated to that support. -/
theorem triple_few_bound {K : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (S : Finset Space)
    (root : ∀ x ∈ S, Equilibrium p q x)
    (iso : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (few : ∀ x ∈ S, (Finset.univ.image (fun i => dist x (p i))).card ≤ K)
    (eq : ∀ x ∈ S, dist x a = dist x b ∧ dist x a = dist x c) :
    S.card ≤ 2*((K+1) * (6*(K+1)^2*2 + 1)) := by
  classical
  by_cases nonempty : S.Nonempty
  · obtain ⟨o, ho⟩ := nonempty
    obtain ⟨e, he, line⟩ := bisector_line ab ac bc (eq o ho).1 (eq o ho).2
    let γ := fun t : ℝ => o + t • e
    have cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have inj : Function.Injective γ := fun _ _ h =>
      smul_left_injective ℝ he (add_left_cancel h)
    have fit (x) (hx : x ∈ S) : ∃ t, γ t = x := line x (eq x hx).1 (eq x hx).2
    choose! t ht using fit
    have card : (S.image t).card = S.card := Finset.card_image_iff.mpr fun x hx y hy h =>
      (ht x hx).symm.trans ((congrArg γ h).trans (ht y hy))
    have mem (z) (hz : z ∈ S.image t) : γ z ∈ S := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      rwa [ht x hx]
    rw [← card]
    refine Slice.line_few_bound p q o e _ (fun z hz => root _ (mem z hz))
      ?_ (fun z hz => few _ (mem z hz))
    intro z hz
    have away : ∀ᶠ w in 𝓝 z, ∀ i, γ w ≠ p i := eventually_all.mpr fun i =>
      (cont.tendsto z).eventually_ne ((root _ (mem z hz)).1 i)
    have unique := (cont.tendsto z).eventually (iso _ (mem z hz))
    apply Eventually.frequently
    filter_upwards [away.filter_mono nhdsWithin_le_nhds,
      unique.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw h l
    exact ⟨hw, fun zf => (show z < w from l).ne' (inj (h ⟨hw,zf⟩))⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- Three distinct reference points need not belong to the charge support. -/
theorem triple_bound (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (S : Finset Space)
    (root : ∀ x ∈ S, Equilibrium p q x)
    (iso : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (eq : ∀ x ∈ S, dist x a = dist x b ∧ dist x a = dist x c) :
    S.card ≤ 2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*2 + 1)) := by
  exact triple_few_bound ab ac bc S root iso
    (fun _ _ => Finset.card_image_le.trans (le_of_eq Finset.card_univ)) eq

end
end Max.Hypotheses.PolyMax
