import Max.Hypotheses.PolyMax.Axial.Field
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Equality of spatial and axial orders

At an axial point all source displacements are multiples of one vector.
Homogeneity makes their order-`k` jets scalar multiples of the same
multilinear map. The scalar sum is the reciprocal sum with exponent `2+k`,
which also controls the `k`-th axial derivative.
-/

namespace Max.Hypotheses.PolyMax.Axial

open Electrostatics Finset Filter Topology
open scoped ContDiff ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {I : Finset ι} {a q : ι → ℝ} {m : ℕ} {t : ℝ}

theorem iterated_sum_eq_zero_iff (hm : 0 < m) (away : ∀ i ∈ I, t ≠ a i)
    (q : ι → ℝ) (k : ℕ) :
    iteratedDeriv k (reciprocalSum I a q m) t = 0 ↔ reciprocalSum I a q (m+k) t = 0 := by
  induction k generalizing m q with
  | zero => simp
  | succ k ih =>
    let c (i) := q i * -(m : ℝ)
    have near : ∀ᶠ s in 𝓝 t, ∀ i ∈ I, s ≠ a i :=
      (eventually_all_finset I).mpr fun i hi => isOpen_ne.mem_nhds (away i hi)
    have d : deriv (reciprocalSum I a q m) =ᶠ[𝓝 t] reciprocalSum I a c (m+1) :=
      near.mono fun _ h => (deriv_sum hm h q).deriv
    have factor : reciprocalSum I a c (m+k.succ) t =
        reciprocalSum I a q (m+k.succ) t * -(m : ℝ) := by
      rw [reciprocalSum, reciprocalSum, sum_mul]
      exact sum_congr rfl fun i _ => mul_right_comm _ _ _
    rw [iteratedDeriv_succ', d.iteratedDeriv_eq k, ih (Nat.succ_pos m),
      show m + 1 + k = m + k.succ by omega, factor, mul_eq_zero,
      or_iff_left (neg_ne_zero.mpr (by exact_mod_cast hm.ne'))]

private theorem local_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → Space} (L : E →L[ℝ] Space) (x : E) {k : ℕ}
    (hf : ContDiffAt ℝ k f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨s, mem, h⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U, sub, op, hx⟩ := mem_nhds_iff.mp mem
  have pre := op.preimage L.continuous
  have eq := L.iteratedFDerivWithin_comp_right (h.mono sub)
    op.uniqueDiffOn pre.uniqueDiffOn (x := x) hx (i := k) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k pre (show x ∈ L ⁻¹' U from hx),
    iteratedFDerivWithin_of_isOpen k op hx] at eq

variable {u o : Space}

private theorem smooth_source (hu : u ≠ 0) (k : ℕ) : ContDiffAt ℝ k source u :=
  (contDiffAt_const.div ((contDiffAt_id.norm ℝ hu).pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hu))).smul contDiffAt_id

/-- Homogeneity of every full source jet, including negative dilations. -/
theorem jet_source_smul (hu : u ≠ 0) {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    iteratedFDeriv ℝ k source (s • u) = kernel (2+k) s • iteratedFDeriv ℝ k source u := by
  let L := s⁻¹ • ContinuousLinearMap.id ℝ Space
  have lu : L (s • u) = u := inv_smul_smul₀ hs u
  have rep : source = fun y => kernel 2 s • (source ∘ L) y := by
    funext y
    change source y = kernel 2 s • source (s⁻¹ • y)
    rw [← source_smul, smul_inv_smul₀ hs]
  have sm : ContDiffAt ℝ k source (L (s • u)) := by rw [lu]; exact smooth_source hu k
  have fac : kernel (2+k) s = kernel 2 s * (s⁻¹)^k := by
    rw [kernel, kernel, pow_add, inv_pow]
    field_simp
  conv_lhs => rw [rep]
  rw [iteratedFDeriv_const_smul_apply' (sm.comp _ L.contDiff.contDiffAt),
    local_comp L _ sm, lu, fac, mul_smul]
  congr 1
  ext v : 1
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simpa [L] using (iteratedFDeriv ℝ k source u).map_smul_univ (fun _ => s⁻¹) v

variable [Fintype ι] {p : ι → Space}

private theorem smooth_terms {x : Space} (away : ∀ i, x ≠ p i) (q : ι → ℝ) (k : ℕ) :
    ∀ i ∈ univ, ContDiffAt ℝ k (fun y => q i • source (y - p i)) x :=
  fun i _ => ((smooth_source (sub_ne_zero.mpr (away i)) k).comp x
    (f := fun y => y - p i) (contDiffAt_id.sub contDiffAt_const)).const_smul _

omit [Fintype ι] in
private theorem off_sites (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (away : ∀ i, t ≠ a i) (i : ι) : point o u t ≠ p i := by
  rw [pos]
  exact (point_injective o hu).ne (away i)

/-- The full spatial jet is given by a scalar signed moment and one universal tensor. -/
theorem field_jet (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (away : ∀ i, t ≠ a i) (q : ι → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (field p q) (point o u t) =
      reciprocalSum univ a q (2+k) t • iteratedFDeriv ℝ k source u := by
  have off := off_sites pos hu away
  rw [funext (field_eq_source p q), iteratedFDeriv_fun_sum_apply (smooth_terms off q k),
    reciprocalSum, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  have h := (smooth_source (sub_ne_zero.mpr (off i)) k).comp (point o u t)
    (f := fun y => y - p i) (contDiffAt_id.sub contDiffAt_const)
  change ContDiffAt ℝ k (fun y => source (y - p i)) (point o u t) at h
  rw [iteratedFDeriv_const_smul_apply' h, iteratedFDeriv_comp_sub, pos,
    point, point, add_sub_add_left_eq_sub, ← sub_smul, jet_source_smul hu (sub_ne_zero.mpr (away i)),
    smul_smul]

/-- At every order the entire spatial jet vanishes precisely when the
corresponding scalar derivative along the axis does. -/
theorem jet_eq_zero_iff (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (away : ∀ i, t ≠ a i) (q : ι → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (field p q) (point o u t) = 0 ↔
      iteratedDeriv k (reciprocalSum univ a q 2) t = 0 := by
  have off (i) (_ : i ∈ univ) := away i
  constructor
  · intro hz
    let L := ContinuousLinearMap.toSpanSingleton ℝ u
    let f (v) := field p q (o + v)
    have sm : ContDiffAt ℝ k (field p q) (point o u t) := by
      rw [funext (field_eq_source p q)]
      exact ContDiffAt.sum (smooth_terms (off_sites pos hu away) q k)
    have hf : ContDiffAt ℝ k f (L t) :=
      sm.comp (L t) (f := fun y => o + y) (contDiffAt_const.add contDiffAt_id)
    have hv : iteratedFDeriv ℝ k f (L t) = 0 := by
      unfold f
      rw [iteratedFDeriv_comp_add_left]
      exact hz
    have zero : iteratedDeriv k (f ∘ L) t = 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, local_comp L t hf, hv]
      rfl
    have eq : (f ∘ L) = fun s => reciprocalSum univ a q 2 s • source u :=
      funext (field_on_line pos q)
    rw [eq, iteratedDeriv_smul_const (analytic_sum off q 2).contDiffAt, smul_eq_zero] at zero
    exact zero.resolve_right (source_ne_zero hu)
  · rw [iterated_sum_eq_zero_iff (by decide : 0 < 2) off, field_jet pos hu away]
    exact fun h => by rw [h, zero_smul]

theorem order_eq_iff (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    (away : ∀ i, t ≠ a i) (q : ι → ℝ) (k : ℕ) :
    analyticOrderAt (reciprocalSum univ a q 2) t = (k : ℕ∞) ↔
      (∀ j < k, iteratedFDeriv ℝ j (field p q) (point o u t) = 0) ∧
        iteratedFDeriv ℝ k (field p q) (point o u t) ≠ 0 := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analytic_sum (fun i _ => away i) q 2)]
  simp only [ne_eq, jet_eq_zero_iff pos hu away]

end
end Max.Hypotheses.PolyMax.Axial
