import Max.Hypotheses.Electrostatics.KernelPlaneBoundary

/-! # Axial bias and great-circle exclusion

Write aF as a sum of upward and downward shifts of F = (a − b) p².
The offset b cancels the unknown radial derivative of F. The remaining
slope has a sign and forces a one-sided concentration inequality.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Module Finset Real MeasureTheory SphereEnergy

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {f : V → ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r : ℝ}

namespace Plane

private theorem drift {R U D A B H N E S b : ℝ} (lo : 0 ≤ R) (hr : R ≤ 1)
    (offset : (1+R)*b = 2*H) (zero : U + D = 0)
    (constant : U + R*D = R*S - H*E) (weighted : A + R*B - H*N = R*S)
    (lap : A + U - B = 0) (slope : A + U + (B-D) - b*N ≤ 0) :
    R*(5-R)*(1+R)*(S-b*E) ≤ 3*H*(1-R)^2*E := by
  have h : (3+R)*U + 2*R*S ≤ 0 := by
    linear_combination (1+R)*slope - 2*weighted + (1-R)*lap + (1+R)*zero + N*offset
  have eq : (1-R)*U = R*S-H*E := by linear_combination constant - R*zero
  linear_combination (1+R)*(1-R)*h - (1+R)*(3+R)*eq - R*(5-R)*E*offset

variable {a p : V → ℝ} {j D : ℕ} {g u d : Fin (D+1) → V → ℝ}
  (dim : finrank ℝ V = 3) (ha : HarmonicLayer 1 a)
  (hg : ∀ i, HarmonicLayer i.val (g i)) (hu : ∀ i, HarmonicLayer (i.val+1) (u i))
  (hd : ∀ i, HarmonicLayer (i.val-1) (d i)) (hz : ∀ i, i.val = 0 → d i = 0)
  (split : ∀ i z, ‖z‖ = 1 → u i z + d i z = a z * g i z)
  {b : ℝ} (total : ∑ i, g i = (a - fun _ => b) * (p*p))

def avg (b : V → ℝ) := ⨍ z, b z.val ∂(volume : Measure V).toSphere

private theorem mean_zero {n : ℕ} (hn : n ≠ 0) (hf : HarmonicLayer n f) : avg f = 0 := by
  cases n with
  | zero => contradiction
  | succ n => simpa [avg, Band.pair] using (show Band.Layer n f from hf).2 _ (const_mem 1)

include hg hu hd split total in
private theorem area :
    (∑ i, avg (d i)) - b * ∑ i, avg (g i) = avg (fun z => ((a z-b)*p z)^2) := by
  have hi (i) : u i + d i ∈ space V (D+1) :=
    Submodule.add_mem _ (mono (by omega) (hu i).mem) (mono (by omega) (hd i).mem)
  have eq (i) : avg (d i) = areaMoment V (D+1) (restrict (hi i)) := by
    have hm : u i ∈ space V (D+1) := mono (by omega) (hu i).mem
    have hn : d i ∈ space V (D+1) := mono (by omega) (hd i).mem
    change avg (d i) = areaMoment V _ (restrict hm + restrict hn)
    rw [map_add]
    change avg (d i) = avg (u i) + avg (d i)
    rw [mean_zero (by omega) (hu i), zero_add]
  have hm (i) : g i ∈ space V (D+1) := mono (by omega) (hg i).mem
  have eq' (i) : avg (g i) = areaMoment V (D+1) (restrict (hm i)) := rfl
  simp only [eq, eq', ← map_sum, ← smul_eq_mul, ← map_smul, ← map_sub]
  apply average_congr
  refine Filter.Eventually.of_forall fun z => ?_
  change ((∑ i, restrict (hi i)) - b • ∑ i, restrict (hm i)).val ⟨z.val, by simp⟩ = _
  simp only [Submodule.coe_sub, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ i, (u i z.val + d i z.val)) - b * ∑ i, g i z.val = _
  rw [sum_add_distrib]
  exact square split total _ (by simp)

include hg total in
private theorem mean :
    ∑ i, avg (g i) = avg (fun z => (a z-b) * (p z)^2) := by
  have hm (i) : g i ∈ space V D := mono (by omega) (hg i).mem
  have eq (i) : avg (g i) = areaMoment V D (restrict (hm i)) := rfl
  simp only [eq, ← map_sum]
  apply average_congr
  refine Filter.Eventually.of_forall fun z => ?_
  change (∑ i, restrict (hm i)).val ⟨z.val, by simp⟩ = _
  simp only [Submodule.coe_sum, Finset.sum_apply]
  change ∑ i, g i z.val = _
  rw [← Finset.sum_apply, total]; simp [sq]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem weighted (A : Fin (D+1) → ℝ) :
    (∑ i, A i * evaluate x w (g i)) = ∑ k, w k * ∑ i, A i * g i (x k).val := by
  simp only [evaluate, mul_sum, mul_left_comm (w _)]
  rw [sum_comm]

include dim ha hg hu hd hz split total in
theorem concentration (mom : TwoRadius x y w v r (D+1)) (hp : p ∈ space V j)
    (outer : ∀ z ∈ Band.support x w, p z.val = 0)
    {c : ℝ} (inner : ∀ z ∈ Band.support y v, a z.val = c)
    (offset : (1+r^2)*b = 2*(r*c)) :
    r^2*(5-r^2)*(1+r^2)*avg (fun z => ((a z-b)*p z)^2) ≤
      3*(r*c)*(1-r^2)^2*avg (fun z => (a z-b)*(p z)^2) := by
  let U i := evaluate x w (u i)
  let L i := evaluate x w (d i)
  let G i := evaluate x w (g i)
  have balance (i : Fin (D+1)) :
      U i + r^2 * L i - r*c * G i = r^2 * avg (d i) - r*c * avg (g i) :=
    plane_balance mom (by omega) (hu i) (hd i) (hg i) (hz i)
      (fun z h => by rw [split i _ z.property, inner z h]) dim
  have linear (i : Fin (D+1)) :
      i.val * U i + r^2 * (i.val * L i) - r*c * (i.val * G i) = r^2 * avg (d i) := by
    rw [mul_left_comm (r^2), mul_left_comm (r*c), ← mul_add, ← mul_sub, balance i]
    by_cases h₀ : i.val = 0
    · rw [hz i h₀, h₀]; simp [avg]
    rw [mean_zero h₀ (hg i), mul_zero, sub_zero]
    by_cases h : i.val = 1
    · rw [h, Nat.cast_one, one_mul]
    rw [mean_zero (by omega) (hd i), mul_zero, mul_zero]
  have van (k) (hk : 0 < w k) : ∑ i, g i (x k).val = 0 := by
    rw [← Finset.sum_apply, total]
    simp [outer _ (active_node x mom.outer hk)]
  have gz : ∑ i, G i = 0 := by
    simp only [G, evaluate]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [← mul_sum]
    rcases (mom.outer k).eq_or_lt with e | hk
    · rw [← e, zero_mul]
    rw [van _ hk, mul_zero]
  rw [← area hg hu hd split total, ← mean hg total]
  refine drift (R := r^2) (sq_nonneg _) (by nlinarith [mom.radius.1, mom.radius.2]) offset
    (U := ∑ i, U i) (D := ∑ i, L i) (A := ∑ i, i.val * U i)
    (B := ∑ i, i.val * L i) (N := ∑ i, i.val * G i) ?_ ?_ ?_ ?_ ?_
  · simp only [U, L, evaluate]
    rw [sum_comm, sum_comm (f := fun i k => w k * d i (x k).val), ← sum_add_distrib]
    apply sum_eq_zero
    intro k _
    rw [← mul_sum, ← mul_sum, ← mul_add]
    rcases (mom.outer k).eq_or_lt with e | hk
    · rw [← e, zero_mul]
    have h := square split total _ (x k).property
    rw [van k hk, outer _ (active_node x mom.outer hk), mul_zero, mul_zero, sub_zero] at h
    rw [h]; ring
  · have h := sum_congr (s₁ := univ) rfl fun i _ => balance i
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, gz,
      mul_zero, sub_zero, ← mul_sum, ← mul_sum] at h
    exact h
  · simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => linear i
  · have eq := weighted (x := x) (w := w) (g := u) (fun i => (i.val:ℝ)+1)
    simp only [add_mul, one_mul, sum_add_distrib] at eq
    unfold U L
    rw [eq, weighted, ← sum_sub_distrib]
    apply sum_eq_zero
    intro k _
    rw [← mul_sub]
    rcases (mom.outer k).eq_or_lt with e | hk
    · rw [← e, zero_mul]
    have h := commutator dim ha hg hu hd hz split total hp (x k)
      (outer _ (active_node x mom.outer hk))
    simp only [add_mul, one_mul, sum_add_distrib, sum_sub_distrib] at h
    rw [h, mul_zero]
  · have left := weighted (x := x) (w := w) (g := u) (fun i => (i.val:ℝ)+1)
    have right := weighted (x := x) (w := w) (g := d) (fun i => (i.val:ℝ)-1)
    simp only [add_mul, one_mul, sum_add_distrib] at left
    simp only [sub_mul, one_mul, sum_sub_distrib] at right
    unfold U L G
    rw [left, right, weighted, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_nonpos
    intro k _
    rw [mul_left_comm b, ← mul_add, ← mul_sub]
    rcases (mom.outer k).eq_or_lt with e | hk
    · rw [← e, zero_mul]
    apply mul_nonpos_of_nonneg_of_nonpos hk.le
    simpa only [add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib] using
      slope dim hg hu hd hz split total (x k) (outer _ (active_node x mom.outer hk))

end Plane

variable {a p : V → ℝ} {j D : ℕ} {b c : ℝ}

/-- A necessary inequality for inner support on the latitude a = c. -/
theorem TwoRadius.latitude_concentration (mom : TwoRadius x y w v r D) (dim : finrank ℝ V = 3)
    (budget : 2*(j+1) ≤ D) (hp : p ∈ space V j)
    (outer : ∀ z ∈ Band.support x w, p z.val = 0)
    (ha : HarmonicLayer 1 a) (inner : ∀ z ∈ Band.support y v, a z.val = c)
    (offset : (1+r^2)*b = 2*(r*c)) :
    r^2*(5-r^2)*(1+r^2)*Plane.avg (fun z => ((a z-b)*p z)^2) ≤
      3*(r*c)*(1-r^2)^2*Plane.avg (fun z => (a z-b)*(p z)^2) := by
  have small : TwoRadius x y w v r (1+(j+j)+1) :=
    ⟨mom.radius, mom.outer, mom.inner, mom.mass, fun n h => mom.balance n (by omega)⟩
  have hb : (a - fun _ => b) ∈ space V 1 := Submodule.sub_mem _ ha.mem (const_mem b)
  obtain ⟨g,hg,total⟩ := decompose dim (mul_mem hb (mul_mem hp hp))
  choose u d hu hd hz split using fun i => plane_split dim ha (hg i)
  exact Plane.concentration dim ha hg hu hd hz split total small hp outer inner offset

/-- The physical offset and the axial first moment of p² must agree in sign. -/
theorem TwoRadius.latitude_bias (mom : TwoRadius x y w v r D) (dim : finrank ℝ V = 3)
    (budget : 2*(j+1) ≤ D) (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (outer : ∀ z ∈ Band.support x w, p z.val = 0)
    (ha : HarmonicLayer 1 a) (normal : ¬ ∀ z, ‖z‖ = 1 → a z = 0)
    (inner : ∀ z ∈ Band.support y v, a z.val = c) :
    0 < c * Plane.avg (fun z => a z * (p z)^2) := by
  let b := 2*(r*c)/(1+r^2)
  have offset : (1+r^2)*b = 2*(r*c) := mul_div_cancel₀ _ (by positivity)
  have hb : (a - fun _ => b) ∈ space V 1 := Submodule.sub_mem _ ha.mem (const_mem b)
  have nonzero : ¬ ∀ z, ‖z‖ = 1 → (a - fun _ : V => b) z = 0 := by
    intro h
    apply normal
    intro z hz
    have hz' := h (-z) (by simp [hz])
    have eq := h z hz
    simp only [Pi.sub_apply, ha.antipode z hz, pow_one] at hz' eq
    linarith
  have ne : restrict (mul_mem hb hp) ≠ 0 := by
    intro he
    exact active ((product_zero dim hb hp
      (fun z hz => congrFun (congrArg Subtype.val he) ⟨z,hz⟩)).resolve_left nonzero)
  have pos : 0 < Plane.avg (fun z => ((a z-b)*p z)^2) := by
    have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne)
    rw [← real_inner_self_eq_norm_sq, inner_restrict, Band.pair] at h
    simpa only [Plane.avg, Pi.mul_apply, Pi.sub_apply, sq] using h
  have hr := mom.radius.1
  have five : 0 < 5-r^2 := by nlinarith [mom.radius.2]
  have hpos := lt_of_lt_of_le (by positivity)
    (mom.latitude_concentration dim budget hp outer ha inner offset)
  have bias : 0 < c * Plane.avg (fun z => (a z-b)*(p z)^2) := by
    rw [show ∀ s : ℝ, 3*(r*c)*(1-r^2)^2*s = (3*r*(1-r^2)^2)*(c*s) by intro; ring] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  have cb : 0 ≤ c*b := by
    unfold b
    rw [← mul_div_assoc, show c*(2*(r*c)) = 2*r*c^2 by ring]
    positivity
  refine bias.trans_le ?_
  let q := mul_mem hp hp
  have h₁ := mul_mem ha.mem q
  have h₂ := mono (show j+j ≤ 1+(j+j) by omega) q
  have eq : Plane.avg (fun z => (a z-b)*(p z)^2) =
      Plane.avg (fun z => a z*(p z)^2) - b * Plane.avg (fun z => (p z)^2) := by
    simp only [sq, sub_mul]
    change areaMoment V _ (restrict h₁ - b • restrict h₂) =
      areaMoment V _ (restrict h₁) - b * areaMoment V _ (restrict h₂)
    rw [map_sub, map_smul, smul_eq_mul]
  rw [eq, mul_sub, ← mul_assoc c b]
  apply sub_le_self
  apply mul_nonneg cb
  rw [Plane.avg, average_eq, smul_eq_mul]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- An outer annihilator with one spare degree excludes every inner great circle. -/
theorem TwoRadius.no_great_circle (mom : TwoRadius x y w v r D) (dim : finrank ℝ V = 3)
    (budget : 2*(j+1) ≤ D) (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (outer : ∀ z ∈ Band.support x w, p z.val = 0)
    (ha : HarmonicLayer 1 a) (inner : ∀ z ∈ Band.support y v, a z.val = 0) :
    ∀ z, ‖z‖ = 1 → a z = 0 := by
  by_contra normal
  have h := mom.latitude_bias dim budget hp active outer ha normal inner
  simp at h

open scoped RealInnerProductSpace

/-- With one degree to spare, the inner directions span the ambient space. -/
theorem TwoRadius.three_inner (mom : TwoRadius x y w v r D) (dim : finrank ℝ V = 3)
    (budget : 2*(j+1) ≤ D) (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (outer : ∀ z ∈ Band.support x w, p z.val = 0) : 3 ≤ (Band.support y v).card := by
  let A : V →ₗ[ℝ] (Band.support y v → ℝ) := LinearMap.pi fun i => innerₗ V i.val.val
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun b hb => ?_
    by_contra ne
    let a : UnitNode V := ⟨NormedSpace.normalize b, NormedSpace.norm_normalize ne⟩
    have vanish (z) (hz : z ∈ Band.support y v) : ⟪a.val,z.val⟫ = 0 := by
      have h : ⟪z.val,b⟫ = 0 := congrFun hb ⟨z,hz⟩
      change ⟪‖b‖⁻¹ • b,z.val⟫ = 0
      rw [real_inner_smul_left, real_inner_comm, h, mul_zero]
    have zero := mom.no_great_circle dim budget hp active outer
      (a := fun z => ⟪a.val,z⟫) (Latitude.one dim a) vanish a.val a.property
    simp [a.property] at zero
  simpa only [dim, finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
