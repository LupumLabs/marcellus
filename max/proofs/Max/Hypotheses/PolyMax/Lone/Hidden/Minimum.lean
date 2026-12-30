import Max.Hypotheses.PolyMax.Lone.Hidden.Line

/-! # The minimum principle in a larger space

Space is embedded isometrically and linearly in a finite-dimensional
real inner product space, and the potential of the embedded sites is
taken at the points of that space. The potential minus a positive
multiple δ of the squared norm has no local minimum at a point that is
not a site (`Hidden.tilt_saddle`).

At such a minimum z the first condition of `Hidden.second` in every
direction says that W + 2δ times z is in the embedded space, with W the
sum of the weights at z. If W + 2δ is not zero, z is in the embedded
space, and the second condition summed over the images of three
orthonormal directions of space reads 0 ≤ -6δ. If W + 2δ is zero, the
second condition summed over an orthonormal basis of the larger space
reads 0 ≤ 3W = -6δ. `Hidden.trace_test` is the sum.

So over a compact set without sites no value of the potential is below
all its values on the frontier (`Hidden.min_frontier`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge Filter Topology Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {p : Fin n → Space} {q : Fin n → ℝ} {y z : V} {δ : ℝ}

omit [InnerProductSpace ℝ V] in
/-- The potential is continuous at a point that is not a site. -/
theorem continuousAt (hz : ∀ j, z ≠ a j) : ContinuousAt (Kelvin.potential a q) z := by
  have each (j : Fin n) : ContinuousAt (fun y => q j / dist y (a j)) z :=
    continuousAt_const.div (by fun_prop) (dist_ne_zero.mpr (hz j))
  exact tendsto_finsetSum _ fun j _ => each j

/-- Let the potential minus δ times the squared norm have a local minimum at a point z that
is not a site. Take finitely many unit vectors such that, for every site, the squared
components of the displacement from the site to z along them sum to the squared distance.
Then three times the sum W of the weights at z is at least the number of vectors times
W + 2δ. -/
theorem trace_test {ι : Type*} [Fintype ι] (v : ι → V) (unit : ∀ i, ‖v i‖ = 1)
    (hz : ∀ j, z ≠ a j) (full : ∀ j, ∑ i, ⟪z - a j, v i⟫ ^ 2 = dist z (a j) ^ 2)
    (least : IsLocalMin (fun y => Kelvin.potential a q y - δ * ‖y‖ ^ 2) z) :
    0 ≤ 3 * ∑ j, weight a q z j - Fintype.card ι * (∑ j, weight a q z j + 2 * δ) := by
  have inner (j : Fin n) :
      ∑ i, q j * ⟪z - a j, v i⟫ ^ 2 / dist z (a j) ^ 5 = weight a q z j := by
    have r := (dist_pos.mpr (hz j)).ne'
    rw [← sum_div,← mul_sum,full j,weight]
    field_simp
  have total : ∑ i, (3 * ∑ j, q j * ⟪z - a j, v i⟫ ^ 2 / dist z (a j) ^ 5 -
      ∑ j, weight a q z j - 2 * δ) =
      3 * ∑ j, weight a q z j - Fintype.card ι * (∑ j, weight a q z j + 2 * δ) := by
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_comm,sum_congr rfl fun j _ => inner j,
      sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    ring
  rw [← total]
  exact sum_nonneg fun i _ => (second hz least (unit i)).2

/-- The potential of the embedded sites minus a positive multiple of the squared norm has no
local minimum at a point of the larger space that is not a site. -/
theorem tilt_saddle [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (hz : ∀ j, z ≠ (e ∘ p) j)
    (hδ : 0 < δ) : ¬IsLocalMin (fun y => Kelvin.potential (e ∘ p) q y - δ * ‖y‖ ^ 2) z := by
  intro least
  obtain ⟨W,hW⟩ : ∃ W, ∑ j, weight (e ∘ p) q z j = W := ⟨_,rfl⟩
  have crit : ∑ j, weight (e ∘ p) q z j • (z - (e ∘ p) j) + (2 * δ) • z = 0 := by
    obtain ⟨x,hx⟩ : ∃ x, x = ∑ j, weight (e ∘ p) q z j • (z - (e ∘ p) j) + (2 * δ) • z :=
      ⟨_,rfl⟩
    rw [← hx]
    by_contra ne
    have nx : 0 < ‖x‖ := norm_pos_iff.mpr ne
    have unit : ‖(‖x‖⁻¹) • x‖ = 1 := by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ nx.ne']
    have h := (second hz least unit).1
    have expand (v : V) : ⟪x, v⟫ =
        ∑ j, weight (e ∘ p) q z j * ⟪z - (e ∘ p) j, v⟫ + 2 * δ * ⟪z, v⟫ := by
      rw [hx,inner_add_left,sum_inner,real_inner_smul_left]
      simp only [real_inner_smul_left]
    rw [← expand,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
    have size : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by
      field_simp
    linarith
  have lin : (W + 2 * δ) • z = e (∑ j, weight (e ∘ p) q z j • p j) := by
    have split : ∑ j, weight (e ∘ p) q z j • (z - (e ∘ p) j) =
        W • z - ∑ j, weight (e ∘ p) q z j • e (p j) := by
      simp only [smul_sub,sum_sub_distrib,← sum_smul,hW,Function.comp_apply]
    rw [split] at crit
    rw [map_sum]
    simp only [map_smul]
    calc (W + 2 * δ) • z
        = W • z - ∑ j, weight (e ∘ p) q z j • e (p j) + (2 * δ) • z +
          ∑ j, weight (e ∘ p) q z j • e (p j) := by
          rw [add_smul]
          abel
      _ = ∑ j, weight (e ∘ p) q z j • e (p j) := by rw [crit,zero_add]
  by_cases hs : W + 2 * δ = 0
  · have t := trace_test (stdOrthonormalBasis ℝ V)
      (fun i => (stdOrthonormalBasis ℝ V).orthonormal.1 i) hz (fun j => by
        have h := (stdOrthonormalBasis ℝ V).sum_sq_norm_inner_left (z - (e ∘ p) j)
        simpa only [Real.norm_eq_abs,sq_abs,dist_eq_norm] using h) least
    rw [hW,hs,mul_zero,sub_zero] at t
    linarith
  · obtain ⟨x,rfl⟩ : ∃ x, z = e x :=
      ⟨(W + 2 * δ)⁻¹ • ∑ j, weight (e ∘ p) q z j • p j,by
        rw [map_smul,← lin,inv_smul_smul₀ hs]⟩
    have t := trace_test (fun i : Fin 3 => e (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (fun i => by
        rw [e.norm_map]
        exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i) hz (fun j => by
        have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_norm_inner_left (x - p j)
        simp only [Real.norm_eq_abs,sq_abs] at h
        simp only [Function.comp_apply,← map_sub,e.inner_map_map,e.dist_map,dist_eq_norm]
        exact h) least
    rw [hW,Fintype.card_fin] at t
    push_cast at t
    linarith

/-- Over a compact set without sites, the potential of the embedded sites minus a positive
multiple of the squared norm is least at a point of the frontier. -/
theorem tilt_frontier [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) {K : Set V}
    (compact : IsCompact K) (away : ∀ z ∈ K, ∀ j, z ≠ (e ∘ p) j) (hδ : 0 < δ) (hy : y ∈ K) :
    ∃ z ∈ frontier K, Kelvin.potential (e ∘ p) q z - δ * ‖z‖ ^ 2 ≤
      Kelvin.potential (e ∘ p) q y - δ * ‖y‖ ^ 2 := by
  obtain ⟨m,hm,least⟩ := compact.exists_isMinOn
    (f := fun z => Kelvin.potential (e ∘ p) q z - δ * ‖z‖ ^ 2) ⟨y,hy⟩ fun z hz =>
    ((continuousAt (away z hz)).sub (by fun_prop)).continuousWithinAt
  refine ⟨m,⟨subset_closure hm,fun inner => ?_⟩,least hy⟩
  exact tilt_saddle e (away m hm) hδ (least.isLocalMin (mem_interior_iff_mem_nhds.mp inner))

/-- Minimum principle in the larger space. Over a compact set without sites, no value of the
potential of the embedded sites is below all its values on the frontier of the set. -/
theorem min_frontier [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) {K : Set V}
    (compact : IsCompact K) (away : ∀ z ∈ K, ∀ j, z ≠ (e ∘ p) j) (hy : y ∈ K) :
    ∃ z ∈ frontier K, Kelvin.potential (e ∘ p) q z ≤ Kelvin.potential (e ∘ p) q y := by
  obtain ⟨R,hR⟩ := compact.isBounded.exists_norm_le
  have edge : IsCompact (frontier K) :=
    compact.of_isClosed_subset isClosed_frontier compact.isClosed.frontier_subset
  obtain ⟨z₀,hz₀,-⟩ := tilt_frontier (q := q) e compact away one_pos hy
  obtain ⟨m,hm,least⟩ := edge.exists_isMinOn (f := Kelvin.potential (e ∘ p) q) ⟨z₀,hz₀⟩
    fun z hz => (continuousAt (away z (compact.isClosed.frontier_subset hz))).continuousWithinAt
  refine ⟨m,hm,le_of_forall_pos_lt_add fun ε hε => ?_⟩
  have pos : 0 < ε / (R ^ 2 + 1) := by positivity
  obtain ⟨z,hz,le⟩ := tilt_frontier (q := q) e compact away pos hy
  have size : ‖z‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) (hR z (compact.isClosed.frontier_subset hz)) 2
  have small : ε / (R ^ 2 + 1) * ‖z‖ ^ 2 < ε := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖z‖]
  have drop : 0 ≤ ε / (R ^ 2 + 1) * ‖y‖ ^ 2 := by positivity
  have low : Kelvin.potential (e ∘ p) q m ≤ Kelvin.potential (e ∘ p) q z := least hz
  linarith

end

end Max.Hypotheses.PolyMax.Lone.Hidden
