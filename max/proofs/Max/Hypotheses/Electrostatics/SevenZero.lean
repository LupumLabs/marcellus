import Max.Hypotheses.Electrostatics.CircleProfiles
import Max.Hypotheses.Electrostatics.SevenPencil
import Max.Hypotheses.Electrostatics.SevenSphere
import Max.Hypotheses.Electrostatics.TripleLocus

/-! # Finiteness at zero potential without a support sphere

In dimension three, seven distinct spanning sites with nonzero charges
cannot have infinitely many zero-potential exceptional points. In the
remaining low-rank case a proportional triple forces all such points onto
a line or circle. Both shapes require at least eight sites.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ}

private theorem fixed_ratio (hq : ∀ i, q i ≠ 0) {i j : ι}
    (same : ∀ w ∈ relations p, w i = 0 → w j = 0)
    {x y : V} (hx : Exceptional p q x) (zx : Kelvin.potential p q x = 0)
    (hy : Exceptional p q y) (zy : Kelvin.potential p q y = 0) :
    dist y (p j) ^ 2 = (dist x (p j) / dist x (p i)) ^ 2 * dist y (p i) ^ 2 := by
  let w := weight p q x i • weight p q y - weight p q y i • weight p q x
  have hw : w ∈ zeroRelations p := (zeroRelations p).sub_mem
    ((zeroRelations p).smul_mem _ (weight_mem hy zy))
    ((zeroRelations p).smul_mem _ (weight_mem hx zx))
  have mem : (fun k => (w k : ℂ)) ∈ relations p := by
    change (fun k => (w k : ℂ).re) ∈ zeroRelations p ∧ (fun k => (w k : ℂ).im) ∈ zeroRelations p
    exact ⟨hw, (zeroRelations p).zero_mem⟩
  have h : w j = 0 :=
    Complex.ofReal_eq_zero.mp (same _ mem (by simp [w, mul_comm]))
  have eq : weight p q y j / weight p q y i = weight p q x j / weight p q x i := by
    have nz {z} (hz : Exceptional p q z) : weight p q z i ≠ 0 :=
      div_ne_zero (hq i) (pow_ne_zero _ (dist_ne_zero.mpr (hz.1.1 i)))
    apply (div_eq_div_iff (nz hy) (nz hx)).mpr
    change weight p q x i * weight p q y j - weight p q y i * weight p q x j = 0 at h
    rw [mul_comm, mul_comm (weight p q x j)]
    exact sub_eq_zero.mp h
  have ratio := distance_ratio hq hx hy eq
  rw [← mul_pow]
  congr 1
  have dx (k) := dist_ne_zero.mpr (hx.1.1 k)
  field_simp [dx] at ratio ⊢
  exact ratio

/-- Every infinite seven-site exceptional set in three dimensions has
only finitely many points at zero potential. -/
theorem seven_zero_finite [FiniteDimensional ℝ V] (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) :
    Set.Finite {x | Exceptional p q x ∧ Kelvin.potential p q x = 0} := by
  let S := {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}
  suffices ¬ S.Infinite from by simpa using this
  intro inf
  obtain ⟨a, active, many⟩ := physical_reduction hq span inf
  have sparse := sparse_relations size hp
  have bound : Module.finrank ℂ (relations p) ≤ 3 := by
    rw [relations, finrank_complexify, ← finrank_affine size dim span]
    exact Submodule.finrank_mono (show zeroRelations p ≤ LinearMap.ker (moments p) from
      fun _ h => h.1)
  rcases bound.eq_or_lt with rank | small
  · exact finite_ratios size rank sparse active many
  obtain ⟨i, j, k, ij, ik, jk, triple⟩ := pencil_triple size (by omega) sparse active many
  obtain ⟨x, hx, zx⟩ := inf.nonempty
  obtain ⟨T, sub, shape⟩ := triple_locus dim (hp.ne ij) (hp.ne ik) (hp.ne jk) inf
    (fun _ hy => fixed_ratio hq (fun w hw h => (triple w hw h).1) hx zx hy.1 hy.2)
    (fun _ hy => fixed_ratio hq (fun w hw h => (triple w hw h).2) hx zx hy.1 hy.2)
  have hits : {x | x ∈ T ∧ Exceptional p q x}.Infinite :=
    inf.mono fun _ h => ⟨sub h, h.1⟩
  have cost : 8 ≤ Fintype.card ι :=
    shape.elim (fun line => line.eight_le hp hq span hits)
      (fun circle => circle.eight_le hp hq span hits)
  omega

end Max.Hypotheses.Electrostatics
