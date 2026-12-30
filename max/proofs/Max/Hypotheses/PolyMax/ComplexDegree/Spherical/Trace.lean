import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Average
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Spatial

/-! # Exact trace of the spherical detector for arbitrary linear edge forms -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus ComplexRoots
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Annulus.Distance Lift

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (system p) D} {s : Finset (Fin n)}

abbrev Forms (n : ℕ) := Fin n → Fin n → Ambient →L[ℂ] ℂ

def entries (L : Forms n) (z : Point n) (i j : Fin n) :=
  L i j (lift (z ∘ Sum.inl)) / (radii z i * radii z j)

private def numerator (s : Finset (Fin n)) (L : Forms n) (X : Ambient) :=
  pairing s fun i j => L i j X

private theorem analytic (s : Finset (Fin n)) (L : Forms n) :
    AnalyticOnNhd ℂ (numerator s L) Set.univ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro X _
    change AnalyticAt ℂ (fun Y : Ambient => pairing s (fun i j => L i j Y)) X
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp only [pairing_empty]
      exact analyticAt_const
    simp only [pairing_step h]
    refine AnalyticAt.div_const (analyticAt_fun_sum _ fun j _ => ?_)
    exact ((L _ j).analyticAt _).mul
      (ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset (min'_mem s h))) X (Set.mem_univ _))

private theorem scale (s : Finset (Fin n)) (L : Forms n) (c : ℂ) (X : Ambient) :
    numerator s L (c^2 • X) = c^s.card * numerator s L X := by
  simpa only [numerator,map_smul,smul_eq_mul,prod_const,sq] using
    pairing_scale s (fun i j => L i j X) (fun _ => c)

private theorem factor (s : Finset (Fin n)) (L : Forms n) (z : Point n) :
    pairing s (entries L z) = Moments.spatialQuotient s (numerator s L) z := by
  unfold entries
  simp only [div_eq_inv_mul,mul_inv]
  rw [pairing_scale s (fun i j => L i j (lift (z ∘ Sum.inl))) (fun i => (radii z i)⁻¹),
    prod_inv_distrib,Moments.spatialQuotient,div_eq_inv_mul]
  rfl

theorem pairing_vanish (gp : General p) (four : 4 ≤ n) (ha : a ∈ Moments.locus h)
    (ne : s.Nonempty) (L : Forms n) :
    (∑ z ∈ h.fiber a, pairing s (entries L z)) = 0 := by
  simp_rw [factor]
  exact Moments.spatial_vanish gp four ha ne _ (analytic s L) (scale s L)

/-- No order of the sites or path through them is required. Every nonempty
subset drops out, including the full list when all labels are selected. -/
theorem total (gp : General p) (four : 4 ≤ n) (ha : a ∈ Moments.locus h)
    (s : Finset (Fin n)) (L : Forms n) :
    (∑ z ∈ h.fiber a, detector s (entries L z)) = (degree n:ℂ) / 2^s.card := by
  simp only [detector,← sum_div]
  rw [sum_comm,sum_eq_single ∅]
  · simp [generic_eq gp h ha.1]
  · exact fun t _ ne => pairing_vanish gp four ha (nonempty_iff_ne_empty.mpr ne) L
  · simp

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
