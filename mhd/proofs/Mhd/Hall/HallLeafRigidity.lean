import Mhd.Hall.HallLeafModes

/-! Vanishing of an alternating, translation-invariant bracket correction on the native leaf. -/
namespace Mhd.HallLeafModes
noncomputable section

abbrev Tri := X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ

private def Good (i j k : I) : Prop :=
  i.1 = j.1 ∧ (i.2.1 = j.2.1 ∨ i.1 ≠ k.1)
private instance (i j k : I) : Decidable (Good i j k) := by unfold Good; infer_instance

private theorem choose_pair (i j k : I) (h : shell i = shell j) (h' : shell j = shell k) :
    Good i j k ∨ Good j k i ∨ Good k i j := by decide +revert +kernel

private theorem choose_shifts (i j k : I) (h : Good i j k) :
    ∃ g t : Shift, wave k.1 g = 1 ∧ wave k.1 t = 2 ∧
      (i.2.1 = j.2.1 ∨ wave i.1 g = 0) ∧ (i.2.1 = j.2.1 ∨ wave i.1 t = 0) := by
  decide +revert +kernel

private theorem phase_sum (k : I) (g t : Shift) (hg : wave k.1 g = 1) (ht : wave k.1 t = 2) :
    single k + phaseImage g k + phaseImage t k = 0 := by
  rcases k with ⟨d,p,r⟩
  fin_cases r <;> simp [phaseImage, hg, ht] <;> abel

private theorem pair_fixed (D : Tri) (hs : ∀ a b c, D a b c = -D b a c)
    (i j : I) (g : Shift) (hd : i.1 = j.1) (hc : i.2.1 = j.2.1 ∨ wave i.1 g = 0)
    (z : X) : D (phaseImage g i) (phaseImage g j) z = D (single i) (single j) z := by
  obtain hp | hzero := hc
  · rcases i with ⟨d,p,r⟩
    rcases j with ⟨d',p',s⟩
    change d = d' at hd
    change p = p' at hp
    subst d'; subst p'
    have diag (a : X) : D a a z = 0 := by linarith [hs a a z]
    generalize ht : wave d g = t
    fin_cases r <;> fin_cases s <;> fin_cases t <;>
      simp [phaseImage, ht, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, diag] <;>
      linarith [hs (single (d,p,0)) (single (d,p,1)) z]
  · have hz : wave j.1 g = 0 := hd ▸ hzero
    simp [phaseImage, hzero, hz]

private theorem good_zero (D : Tri) (hs : ∀ a b c, D a b c = -D b a c)
    (hinv : ∀ g a b c, D (translate g a) (translate g b) (translate g c) = D a b c)
    {i j k : I} (h : Good i j k) : D (single i) (single j) (single k) = 0 := by
  obtain ⟨g,t,hg,ht,h₁,h₂⟩ := choose_shifts i j k h
  have inv (s : Shift) (hc : i.2.1 = j.2.1 ∨ wave i.1 s = 0) :
      D (single i) (single j) (phaseImage s k) = D (single i) (single j) (single k) := by
    have eq := hinv s (single i) (single j) (single k)
    simpa only [translate, columns_single, pair_fixed D hs i j s h.1 hc] using eq
  have e := congrArg (D (single i) (single j)) (phase_sum k g t hg ht)
  simp only [map_add, map_zero, inv g h₁, inv t h₂] at e
  linarith

/-- The flow and Casimir polarizations, together with translations, determine every coefficient. -/
theorem correction_zero (D : Tri)
    (skew : ∀ a b c, D a b c = -D a c b)
    (flow : ∀ a b, D a b a = 0)
    (casimir : ∀ a b, D a b (Q a) = 0)
    (invariant : ∀ g a b c, D (translate g a) (translate g b) (translate g c) = D a b c) :
    D = 0 := by
  have outer (a b c : X) : D a b c = -D c b a := by
    have h := flow (a+c) b
    simp only [map_add, LinearMap.add_apply, flow, zero_add, add_zero] at h
    linarith
  have front (a b c : X) : D a b c = -D b a c := by
    linarith [outer a b c, skew c b a, outer c a b]
  have cyclic (a b c : X) : D a b c = D b c a := by linarith [front a b c, skew b a c]
  have slide (a b c : X) : D a b (Q c) = D (Q a) b c := by
    have h := casimir (a+c) b
    simp only [map_add, LinearMap.add_apply, casimir, zero_add, add_zero] at h
    linarith [outer c b (Q a)]
  have cross (i j k : I) (h : shell i ≠ shell k) : D (single i) (single j) (single k) = 0 := by
    have e := (slide (single i) (single j) (Q (single k))).trans
      (slide (Q (single i)) (single j) (single k))
    rw [Q_squared, Q_squared] at e
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
    cases hi : shell i <;> cases hk : shell k <;> simp [hi, hk] at h
    all_goals
      norm_num [rate, hi, hk] at e
      linarith
  have basis_zero (i j k : I) : D (single i) (single j) (single k) = 0 := by
    by_cases hik : shell i = shell k
    · by_cases hjk : shell j = shell k
      · obtain h | h | h := choose_pair i j k (hik.trans hjk.symm) hjk
        · exact good_zero D front invariant h
        · rw [cyclic]
          exact good_zero D front invariant h
        · rw [← cyclic (single k)]
          exact good_zero D front invariant h
      · rw [skew, neg_eq_zero]
        exact cross i k j (fun h ↦ hjk (h.symm.trans hik))
    · exact cross i j k hik
  have expand (x : X) : x = ∑ i, x i • single i := by
    funext j
    simp [single, Pi.single_apply, Finset.sum_apply]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  change D x y z = 0
  rw [expand x, expand y, expand z]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, basis_zero,
    smul_zero, Finset.sum_const_zero]

end
end Mhd.HallLeafModes
