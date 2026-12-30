import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Discriminant
import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Dense

/-! # Exact simple fibers on arbitrary infinite coordinate boxes -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space}

/-- Each label can be restricted independently to any infinite set
of complex strengths. -/
theorem full_product (gp : General p) (j : Fin n) {S : Fin n → Set ℂ}
    (inf : ∀ i, (S i).Infinite) : ∃ a, (∀ i, a i ∈ S i) ∧ Full p a := by
  obtain ⟨D,nz,good⟩ := full_polynomial gp j
  by_contra no
  apply nz
  apply MvPolynomial.funext_set S inf
  intro a ha
  rw [map_zero]
  by_contra ne
  exact no ⟨a,fun i => ha i (Set.mem_univ i), good a ne⟩

theorem full_real_product (gp : General p) (j : Fin n) {S : Fin n → Set ℝ}
    (inf : ∀ i, (S i).Infinite) : ∃ q : Fin n → ℝ, (∀ i, q i ∈ S i) ∧ Full p (fun i => q i) := by
  obtain ⟨a,ha,ok⟩ := full_product gp j (S := fun i => Complex.ofReal '' S i)
    (fun i => (inf i).image Complex.ofReal_injective.injOn)
  choose q hq eq using ha
  exact ⟨q,hq,by rw [funext eq]; exact ok⟩

theorem near_full_real (gp : General p) (j : Fin n) (q : Fin n → ℝ) :
    ∃ᶠ b in 𝓝 q, Full p (fun i => b i) := by
  intro h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha,ok⟩ := full_real_product gp j (S := fun i => Metric.ball (q i) r)
    (fun i => by rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith))
  exact sub (Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr ha)) ok

private theorem dense_pair {A : Type} [TopologicalSpace A] {R : (Fin n → Space) → A → Prop}
    (other : ∀ b, General b → ∀ a, ∃ᶠ c in 𝓝 a, R b c) :
    Dense {u : (Fin n → Space) × A | General u.1 ∧ R u.1 u.2} := by
  rintro ⟨p,a⟩
  rw [mem_closure_iff_frequently,nhds_prod_eq]
  intro h
  obtain ⟨U,hu,W,hw,sub⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨b,gp,hb⟩ := ((near p).and_eventually (eventually_mem_set.mpr hu)).exists
  obtain ⟨c,ok,hc⟩ := ((other b gp a).and_eventually (eventually_mem_set.mpr hw)).exists
  exact sub (a := (b,c)) ⟨hb,hc⟩ ⟨gp,ok⟩

theorem dense_full (j : Fin n) :
    Dense {u : (Fin n → Space) × (Fin n → ℂ) | General u.1 ∧ Full u.1 u.2} :=
  dense_pair fun _ gp a => near_full gp j a

theorem dense_full_real (j : Fin n) :
    Dense {u : (Fin n → Space) × (Fin n → ℝ) |
      General u.1 ∧ Full u.1 (fun i => u.2 i)} :=
  dense_pair fun _ gp q => near_full_real gp j q

end
end Max.Hypotheses.PolyMax.ComplexDegree
