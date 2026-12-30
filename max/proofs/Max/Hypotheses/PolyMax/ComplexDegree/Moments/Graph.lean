import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Pairs
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Comparison
import Max.Hypotheses.PolyMax.Annulus.Distance.Geometry

/-! # Linear forms in the spatial graph along arbitrary paths -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Distance

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ} {z : Point n}
  {h : Bounded (system p) D} {s : Finset (Fin n)} {M : ℝ}

/-- The numerator may depend on all spatial coordinates and the bilinear square. -/
def graphEdge (e : Equiv.Perm (Fin n)) (L : Fin n → Ambient →L[ℂ] ℂ)
    (z : Point n) (i : Fin n) :=
  pair e (fun j => L j (lift (z ∘ Sum.inl))) (radii z) i

theorem analytic_graph (z : Point n) :
    AnalyticAt ℂ (fun w : Point n => lift (w ∘ Sum.inl)) z := by
  have coord (j : Fin 3) : AnalyticAt ℂ (fun w : Point n => w (.inl j)) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord n => ℂ) (.inl j)).analyticAt z
  exact analyticAt_const.prod ((analyticAt_pi_iff.mpr coord).prod
    (analyticAt_fun_sum _ fun j _ => (coord j).pow 2))

private theorem analytic_graphEdge (e : Equiv.Perm (Fin n)) (L : Fin n → Ambient →L[ℂ] ℂ)
    (hz : system p a z = 0) (i : Fin n) :
    AnalyticAt ℂ (fun w => graphEdge e L w i) z := by
  have an (i) : AnalyticAt ℂ (fun w : Point n => radii w i) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord n => ℂ) (.inr i)).analyticAt z).inv
      (active hz i)
  exact (((L i).analyticAt _).comp (analytic_graph z)).div ((an _).mul (an _))
    (mul_ne_zero (nonzero hz _) (nonzero hz _))

private def squaresAt (k : Fin n) (r : Fin n → ℂ) (_ : Fin n) := (r k)^2

private theorem squareTest (m : Fractional.Geometry p M) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (k : Fin n) :
    Test p (evaluate (Pair.numerator e s (squaresAt k))) := by
  refine (Pair.balanced e s _ ?_ ?_).test m
  · intro i r
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).analyticAt r).pow 2
  · intro i c r
    exact mul_pow c (r k) 2

private def coefficient (s : Finset (Fin n)) (L : Fin n → Ambient →L[ℂ] ℂ)
    (z : Point n) (k : Fin n) :=
  ∏ i ∈ s, L i (lift (z ∘ Sum.inl)) / (radii z k)^2

private theorem factorize (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (L : Fin n → Ambient →L[ℂ] ℂ) (k : Fin n) (nz : ∀ i, radii z i ≠ 0) :
    (∏ i ∈ s, graphEdge e L z i) =
      coefficient s L z k * evaluate (Pair.numerator e s (squaresAt k)) z := by
  rw [evaluate,Pair.identify _ _ _ nz,coefficient,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [graphEdge,pair,squaresAt]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (nz k))]

/-- No spatial growth is lost at complex infinity. One of the squared
radii dominates every graph coordinate, also on the whole sign orbit. -/
theorem graph_test (m : Fractional.Geometry p M) (four : 4 ≤ n)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (L : Fin n → Ambient →L[ℂ] ℂ) :
    Test p (fun z => ∏ i ∈ s, graphEdge e L z i) := by
  have mp : 0 < M := by linarith [m.two]
  refine Test.of_comparison (squareTest m e s)
    (fun _ _ hz => analyticAt_fun_prod _ fun i _ => analytic_graphEdge e L hz i)
    (C := ∏ i ∈ s, ‖L i‖ * M^100) (prod_nonneg fun i _ => by positivity) ?_
  intro a z hz
  obtain ⟨k,le⟩ := graph_bound (x := z ∘ Sum.inl) m.two m.size m.sites m.margin four
  have eq : Distance.square (z ∘ Sum.inl) (p k) = radii z k ^ 2 := (squares hz k).symm
  rw [eq] at le
  refine ⟨k,coefficient s L z k,?_,factorize e s L k (nonzero hz),?_⟩
  · rw [coefficient,norm_prod]
    refine prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero _ (nonzero hz k))),mul_assoc]
    exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left le (norm_nonneg _))
  intro u
  have nz (i) : radii (sign u z) i ≠ 0 := by
    rw [radii_sign]
    cases h : u i <;> simp [Path.flip,h,nonzero hz]
  have same : coefficient s L (sign u z) k = coefficient s L z k := by
    have spatial : sign u z ∘ Sum.inl = z ∘ Sum.inl := rfl
    rw [coefficient,coefficient,spatial,radii_sign]
    cases h : u k <;> simp [Path.flip,h]
  rw [factorize e s L k nz,same]

theorem graph_vanish (gp : General p) (four : 4 ≤ n) (ha : a ∈ locus h)
    (e : Equiv.Perm (Fin n)) (ne : s.Nonempty) (cut : s ≠ univ)
    (L : Fin n → Ambient →L[ℂ] ℂ) :
    (∑ z ∈ h.fiber a, ∏ i ∈ s, graphEdge e L z i) = 0 := by
  obtain ⟨_,m⟩ := gp.geometry
  obtain ⟨j,odd⟩ := Pair.odd e ne cut
  apply (graph_test m four e s L).vanish ha (switch j)
  intro z _
  simp only [graphEdge,radii_sign]
  exact odd _ _

theorem graph_sum (gp : General p) (four : 4 ≤ n) (ha : a ∈ locus h)
    (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (L : Fin n → Ambient →L[ℂ] ℂ) :
    (∑ z ∈ h.fiber a, ∏ i ∈ s, (1 + graphEdge e L z i)) = (degree n : ℂ) := by
  simp_rw [prod_one_add]
  rw [sum_comm,sum_eq_single ∅]
  · simp [generic_eq gp h ha.1]
  · intro u sub ne
    have proper : u ≠ univ := by
      rintro rfl
      exact cut (Subset.antisymm (subset_univ s) (mem_powerset.mp sub))
    exact graph_vanish gp four ha e (nonempty_iff_ne_empty.mpr ne) proper L
  · simp

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
