import Max.Hypotheses.Electrostatics.KernelJetsLeading
import Max.Hypotheses.Electrostatics.KernelJetsFourier
import Max.Hypotheses.Electrostatics.KernelJetsTailSeries
import Max.Hypotheses.Electrostatics.KernelJetsTailBounds

/-! # A finite reduction for two layers of unrestricted degree -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic

namespace Tail

open Polynomial Latitude.Circle.Legendre

private theorem normalized_eigen (j : ℕ) :
    ∃ p : ℝ[X], Eigen (j+1) p ∧ p.natDegree ≤ j+1 ∧ p.eval 1 = 1 := by
  let a : UnitNode Ambient := ⟨EuclideanSpace.single 0 1, by simp⟩
  have dim : Module.finrank ℝ Ambient = 3 := by simp [Ambient]
  obtain ⟨p,deg,lead,layer,-⟩ := Latitude.exists_monic_layer dim a j
  have eig := eigen_of_layer dim a j p layer
  have ne := pole_ne_zero eig (by intro h; simp [h] at lead)
  refine ⟨(p.eval 1)⁻¹ • p, ?_, (natDegree_smul_le _ _).trans deg, ?_⟩
  · apply eigen_of_layer dim a
    simpa only [eval_smul, Pi.smul_def] using layer.smul (p.eval 1)⁻¹
  · simp [ne]

theorem fixed_caps {n : ℕ} {p : ℝ[X]} (hn : 112 ≤ n)
    (hp : Eigen n p) (deg : p.natDegree ≤ n) (norm : p.eval 1 = 1) :
    CircleData n (fun x => p.eval x) (fourth n p) := by
  let r := 1 / ((n:ℝ)*(n+1))
  have hr : r ∈ Set.Icc (0:ℝ) (1/12656) := by
    have h : 112 ≤ (n:ℝ) := by exact_mod_cast hn
    exact ⟨by unfold r; positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩
  have eq (c : ℝ) : height n c = 1-c*r := by simp [height, r, div_eq_mul_inv]
  apply legendre_data (by omega) hp norm
  · have hc : (10:ℝ) ∈ Set.Icc 0 (43/2) := by norm_num
    obtain ⟨F,hF,f⟩ := series_zero hn hp norm deg (r := r) rfl hc
    obtain ⟨G,hG,g⟩ := series_fourth hn hp norm deg (r := r) rfl hc
    constructor <;> simp only [eq,f,g,neg_mul,one_mul]
    · exact (plus_bounds hr hF hG).1
    · exact (plus_bounds hr hF hG).2
  · have hc : (85/4:ℝ) ∈ Set.Icc 0 (43/2) := by norm_num
    obtain ⟨F,hF,f⟩ := series_zero hn hp norm deg (r := r) rfl hc
    obtain ⟨G,hG,g⟩ := series_fourth hn hp norm deg (r := r) rfl hc
    constructor <;> simp only [eq,f,g,neg_neg,one_mul]
    · exact (minus_bounds hr hF hG).1
    · exact (minus_bounds hr hF hG).2

/-- One meridian and the belt already force a negative value.
The upper harmonic need not have any symmetry. -/
theorem negative_of_layer {j : ℕ} {h : Ambient → ℝ} {B : ℝ}
    (hn : 112 ≤ j+1) (he : Even (j+1)) (hb : |B| ≤ 19/500) (hh : Band.Layer j h) :
    ∃ u : UnitNode Ambient, (u.val 0 = 0 ∨ u.val 2 ^ 2 ≤ 1/10) ∧
      P₄ (u.val 2) + B * R u.val + h u.val < 0 := by
  obtain ⟨p,eig,deg,norm⟩ := normalized_eigen j
  exact negative hn he hb (continuous_of_mem hh.1)
    (twoModes (by omega) hh eig deg norm) (fixed_caps hn eig deg norm)

end Tail

/-- Only fifty even upper degrees remain at the endpoint or above. -/
theorem StripPair.residual {i j : ℕ} {s : ℝ} (pair : StripPair i j s)
    (order : i ≤ j) (lo : threshold ≤ s) :
    i = 3 ∧ Even (j+1) ∧ 12 ≤ j+1 ∧ j+1 ≤ 110 := by
  obtain ⟨rfl,even,low⟩ := pair.degrees order lo
  refine ⟨rfl, even, low, ?_⟩
  by_contra! large
  obtain ⟨B,h,hb,hh,pos⟩ := pair.normalized lo
  have high : 112 ≤ j+1 := by rw [Nat.even_iff] at even; omega
  obtain ⟨u,site,neg⟩ := Tail.negative_of_layer high even hb hh
  exact neg.not_ge (pos u (site.imp_left (fun hx => by simp [xy,coord,hx]))).le

/-- The remaining obligations require only outer tests and bounded
quartic coefficients. The witnesses may depend on the upper degree. -/
theorem pair_iff_of_residual {s : ℝ} (hs : 0 ≤ s)
    (exclude : ∀ j : ℕ, Even (j+1) → 12 ≤ j+1 → j+1 ≤ 110 →
      ∀ (B : ℝ) (h : Ambient → ℝ), |B| ≤ 19/500 → Band.Layer j h →
        ∃ u : UnitNode Ambient, (xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 1/10) ∧
          P₄ (u.val 2) + B * R u.val + h u.val ≤ 0) :
    (∃ i j, i ≤ j ∧ StripPair i j s) ↔ s < threshold := by
  constructor
  · rintro ⟨i,j,order,pair⟩
    by_contra! lo
    obtain ⟨rfl,even,low,high⟩ := pair.residual order lo
    obtain ⟨B,h,hb,hh,pos⟩ := pair.normalized lo
    obtain ⟨u,site,bad⟩ := exclude j even low high B h hb hh
    exact bad.not_gt (pos u site)
  · exact fun below => ⟨3,5,by decide,below_threshold hs below⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
