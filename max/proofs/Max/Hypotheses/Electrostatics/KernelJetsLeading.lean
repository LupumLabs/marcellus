import Max.Hypotheses.Electrostatics.KernelJetsDecic
import Max.Hypotheses.Electrostatics.KernelJetsPairLimit

/-! # An unbounded reduction to a normalized quartic

Averaging need not preserve a nonzero leading layer. Its disappearance
would give a strict single-layer test on the same outer set.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic

variable {i j : ℕ} {s : ℝ} {g h : Ambient → ℝ}

private theorem average_upper {b : ℝ} (hh : Band.Layer j h)
    (outer : ∀ u : UnitNode Ambient, xy u.val = 0 ∨ u.val 2 ^ 2 ≤ s →
      b ≤ g u.val + h u.val) :
    ∃ f : Ambient → ℝ, Band.Layer j f ∧ ∀ u : UnitNode Ambient,
      xy u.val = 0 ∨ u.val 2 ^ 2 ≤ s → 16*b ≤ (∑ k, g (node u k).val) + f u.val := by
  obtain ⟨f,hf,eq⟩ := orbit_layer hh
  refine ⟨f,hf,fun u hu => ?_⟩
  rw [eq, ← Finset.sum_add_distrib]
  have le (k : Bool × Orbit.Signs) : b ≤ g (node u k).val + h (node u k).val := by
    apply outer
    rcases hu with mer | belt
    · exact (support u k (s := s) (Or.inl mer)).imp_right Eq.le
    · exact Or.inr ((node_height u k).trans_le belt)
  simpa [Orbit.Signs] using Finset.sum_le_sum (s := Finset.univ) (fun k _ => le k)

/-- At any potential improvement the leading degree is four, and the
second degree is even and at least twelve. Indices are degrees minus one. -/
theorem StripPair.degrees (pair : StripPair i j s) (order : i ≤ j) (lo : threshold ≤ s) :
    i = 3 ∧ Even (j+1) ∧ 12 ≤ j+1 := by
  have high : 8 ≤ j := le_of_not_gt fun budget => no_pair_through_eight order budget lo pair
  obtain ⟨g,h,b,hg,hh,hb,sum,lead⟩ :=
    pair.mono (show 1/10 ≤ s by linarith [threshold_bounds.1])
  have even : Even (j+1) := by
    rw [Nat.even_iff]
    by_contra odd
    exact no_odd_summand (by omega) hh hg hb (fun u hu => by rw [add_comm]; exact sum u hu)
  have quartic : i = 3 := by
    rcases (show 5 ≤ i ∨ i % 2 = 0 ∨ i = 1 ∨ i = 3 by omega) with large | odd | rfl | eq
    · refine (no_single_layer hh hb (fun u hu => ?_)).elim
      simpa [high_leading_zero large hg (fun a ha => lead a (Or.inr ha)) u] using sum u hu
    · exact (no_odd_summand odd hg hh hb sum).elim
    · obtain ⟨A,pg⟩ := orbit_two hg
      obtain ⟨pole,axis,-⟩ := orbit_leading_signs (p := fun t _ => A * P₂ t)
        (by norm_num) pg lead
      have zero : A = 0 := by unfold P₂ at pole axis; linarith
      obtain ⟨f,hf,pos⟩ := average_upper hh sum
      exact (no_single_layer hf (by positivity : 0 < 16*b)
        (fun u hu => by simpa [pg, zero] using pos u hu)).elim
    · exact eq
  refine ⟨quartic, even, ?_⟩
  rw [Nat.even_iff] at even
  by_contra low
  obtain rfl : j = 9 := by omega
  subst i
  exact no_four_ten (by linarith [threshold_bounds.1]) pair

theorem pair_through_ten_iff (hs : 0 ≤ s) :
    (∃ i j, i ≤ j ∧ j < 10 ∧ StripPair i j s) ↔ s < threshold := by
  constructor
  · rintro ⟨i,j,order,budget,pair⟩
    by_contra! lo
    have := (pair.degrees order lo).2.2
    omega
  · exact fun below => ⟨3,5,by decide,by decide,below_threshold hs below⟩

private theorem coefficient_bound {A B : ℝ} (pos : 0 < A)
    (ends : ∀ q ∈ Set.Icc (0:ℝ) 1, 0 ≤ symFour A B threshold (longitude threshold q)) :
    |B/A| ≤ 19/500 := by
  let t := threshold
  have lo : 0.10479809 ≤ t := threshold_bounds.1
  have hi : t ≤ 0.10479810 := threshold_bounds.2
  have deficit : (35*t^2 - 30*t + 3)/8 ≤ 19/500 * (1-t)^2 := by
    linarith only [lo, pow_le_pow_left₀ (by linarith) hi 2]
  have h := mul_le_mul_of_nonneg_left deficit pos.le
  have mer := ends 1 (by norm_num)
  have diag := ends (1/2) (by norm_num)
  unfold symFour longitude at mer diag
  have sq : 0 < (1-t)^2 := sq_pos_of_pos (by linarith)
  rw [abs_le, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> apply le_of_mul_le_mul_right _ sq <;>
    unfold t at * <;> linarith only [h,mer,diag]

/-- Only the normalized leading coefficient and outer sign on the smaller
set are needed to exclude the upper degree. -/
theorem StripPair.normalized (pair : StripPair 3 j s) (lo : threshold ≤ s) :
    ∃ (B : ℝ) (f : Ambient → ℝ), |B| ≤ 19/500 ∧ Band.Layer j f ∧
      ∀ u : UnitNode Ambient, xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 1/10 →
        0 < P₄ (u.val 2) + B * R u.val + f u.val := by
  obtain ⟨g,h,b,hg,hh,hb,sum,lead⟩ := pair.mono lo
  obtain ⟨A,B,pg⟩ := orbit_four hg
  obtain ⟨f,hf,outer⟩ := average_upper hh sum
  have small : 1/10 ≤ threshold := by linarith [threshold_bounds.1]
  have pos (u : UnitNode Ambient) (hu : xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 1/10) :
      16*b ≤ symFour A B (u.val 2 ^ 2) (R u.val) + f u.val := by
    rw [← pg]
    exact outer u (hu.imp_right (·.trans small))
  have ha : 0 < A := by
    obtain ⟨pole,axis,diag⟩ := orbit_leading_signs (by linarith) pg lead
    unfold symFour at pole axis diag
    by_contra! hA
    have az : A = 0 := by linarith
    have bz : B = 0 := by linarith
    exact no_single_layer hf (by positivity : 0 < 16*b)
      (fun u hu => by simpa [symFour,az,bz] using pos u hu)
  refine ⟨B/A,A⁻¹ • f,coefficient_bound ha ?_,hf.smul _,fun u hu => ?_⟩
  · intro q hq
    obtain ⟨u,hz,hr,-⟩ := exists_longitude (by linarith : 0 ≤ threshold)
      (by linarith [threshold_bounds.2]) hq.1 hq.2
    have nonneg : 0 ≤ ∑ k, g (node u k).val :=
      Finset.sum_nonneg (fun k _ => lead _ (Or.inr ((node_height u k).trans hz).le))
    rwa [pg,hz,hr] at nonneg
  · have h := lt_of_lt_of_le (by positivity : 0 < 16*b) (pos u hu)
    rw [Pi.smul_apply, smul_eq_mul]
    unfold symFour at h
    unfold P₄
    field_simp
    linarith only [h]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
