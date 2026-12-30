import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Graph
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Monomial

/-! # Balanced spatial numerators with distinct inverse radii -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Distance

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ} {z : Point n}
  {h : Bounded (system p) D} {s : Finset (Fin n)} {M : ℝ}

/-- A spatial numerator normalized by one signed radius at each selected site. -/
def spatialQuotient (s : Finset (Fin n)) (P : Ambient → ℂ) (z : Point n) :=
  P (lift (z ∘ Sum.inl)) / ∏ i ∈ s, radii z i

private def repeatAt (s : Finset (Fin n)) (k i : Fin n) := if i ∈ s then k else i

private theorem repeat_eq (s : Finset (Fin n)) (k : Fin n) {r : Fin n → ℂ}
    (nz : ∀ i, r i ≠ 0) :
    monomial (repeatAt s k) r = r k ^ s.card / ∏ i ∈ s, r i := by
  rw [monomial,← prod_subset (subset_univ s) (fun i _ hi => by
    rw [repeatAt,if_neg hi,div_self (nz i)])]
  rw [prod_div_distrib]
  congr 1
  exact (prod_congr rfl fun i hi => by rw [repeatAt,if_pos hi]).trans (prod_const _)

private theorem spatial_factor (s : Finset (Fin n)) (P : Ambient → ℂ)
    (scale : ∀ (c : ℂ) X, P (c^2 • X) = c^s.card * P X)
    (k : Fin n) (nz : ∀ i, radii z i ≠ 0) :
    spatialQuotient s P z =
      P ((radii z k)⁻¹^2 • lift (z ∘ Sum.inl)) * monomial (repeatAt s k) (radii z) := by
  rw [spatialQuotient,scale,repeat_eq s k nz,inv_pow]
  have nk := pow_ne_zero s.card (nz k)
  rw [← mul_div_assoc,mul_comm _ (P _),mul_assoc,inv_mul_cancel₀ nk,mul_one]

/-- The representative can be chosen separately on each sign orbit.
Homogeneity bounds the remaining coefficient on one compact graph ball. -/
theorem spatial_test (m : Fractional.Geometry p M) (four : 4 ≤ n)
    (s : Finset (Fin n)) (P : Ambient → ℂ) (an : AnalyticOnNhd ℂ P Set.univ)
    (scale : ∀ (c : ℂ) X, P (c^2 • X) = c^s.card * P X) :
    Test p (spatialQuotient s P) := by
  have cont : Continuous P := continuous_iff_continuousAt.mpr fun x =>
    (an x (Set.mem_univ x)).continuousAt
  obtain ⟨C,bound⟩ := (isCompact_closedBall (0:Ambient) (M^100)).exists_bound_of_continuousOn
    cont.continuousOn
  refine Test.of_comparison (fun k => monomial_test m (repeatAt s k)) ?_
    (C := max C 0) (le_max_right _ _) ?_
  · intro b z hz
    have ar (i : Fin n) : AnalyticAt ℂ (fun w : Point n => radii w i) z :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord n => ℂ) (.inr i)).analyticAt z).inv
        (active hz i)
    exact ((an _ (Set.mem_univ _)).comp (analytic_graph z)).div
      (analyticAt_fun_prod _ fun i _ => ar i) (prod_ne_zero_iff.mpr fun i _ => nonzero hz i)
  intro b z hz
  obtain ⟨k,le⟩ := graph_bound (x := z ∘ Sum.inl) m.two m.size m.sites m.margin four
  have sq : Distance.square (z ∘ Sum.inl) (p k) = radii z k ^ 2 := (squares hz k).symm
  rw [sq,norm_pow] at le
  refine ⟨k,_,?_,spatial_factor s P scale k (nonzero hz),?_⟩
  · refine (bound _ ?_).trans (le_max_left _ _)
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_pow,norm_inv,inv_pow,
      inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr (nonzero hz k)) _),mul_comm]
    exact le
  intro u
  have nz (i) : radii (sign u z) i ≠ 0 := by
    rw [radii_sign]
    cases h : u i <;> simp [Path.flip,h,nonzero hz]
  rw [spatial_factor s P scale k nz]
  have same : (radii (sign u z) k)⁻¹^2 = (radii z k)⁻¹^2 := by
    rw [radii_sign]
    cases h : u k <;> simp [Path.flip,h]
  rw [same]
  rfl

theorem spatial_vanish (gp : General p) (four : 4 ≤ n) (ha : a ∈ locus h)
    (ne : s.Nonempty) (P : Ambient → ℂ) (an : AnalyticOnNhd ℂ P Set.univ)
    (scale : ∀ (c : ℂ) X, P (c^2 • X) = c^s.card * P X) :
    trace h (spatialQuotient s P) a = 0 := by
  obtain ⟨_,m⟩ := gp.geometry
  obtain ⟨j,hj⟩ := ne
  apply (spatial_test m four s P an scale).vanish ha (switch j)
  intro z _
  have odd : (∏ i ∈ s, radii (sign (switch j) z) i) = -∏ i ∈ s, radii z i := by
    rw [← mul_prod_erase _ _ hj,← mul_prod_erase _ (radii z) hj,radii_sign]
    have same : (∏ i ∈ s.erase j, Path.flip (switch j) (radii z) i) =
        ∏ i ∈ s.erase j, radii z i :=
      prod_congr rfl fun i hi => by simp [Path.flip,switch,(mem_erase.mp hi).1]
    rw [same]
    simp [Path.flip,switch]
  rw [spatialQuotient,spatialQuotient,odd,div_neg_eq_neg_div]
  rfl

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
