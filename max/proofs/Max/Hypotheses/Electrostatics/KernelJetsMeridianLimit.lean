import Max.Hypotheses.Electrostatics.KernelJetsOrbit
import Max.Hypotheses.Electrostatics.KernelJetsReproduce

/-! # A finite obstruction to every quartic plus sextic separator

The orbit annihilates both full harmonic layers, even without imposing
a symmetry on the proposed tests. No balance in degree two is claimed.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

private theorem cancel {ι : Type} [Fintype ι] (x : ι → UnitNode Ambient) (w : ι → ℝ)
    {n : ℕ} {f : Ambient → ℝ} (hf : Band.Layer n f)
    {P : ℝ → ℝ} (layer : ∀ a : UnitNode Ambient, Band.Layer n (fun z => P ⟪a.val,z⟫))
    {c : ℝ} (ne : c ≠ 0)
    (reproduce : ∀ a : UnitNode Ambient, Band.pair (fun z => P ⟪a.val,z⟫) f = f a.val / c)
    (zero : ∀ z : Ambient, ‖z‖ = 1 → ∑ i, w i * P ⟪(x i).val,z⟫ = 0) :
    ∑ i, w i * f (x i).val = 0 := by
  have sum : ∑ i, w i • restrict (layer (x i)).1 = 0 := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul]
    exact zero z.val z.property
  have h := congrArg (fun a => Band.pairing a (restrict hf.1)) sum
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply] at h
  change ∑ i, w i * Band.pair (fun z => P ⟪(x i).val,z⟫) f = 0 at h
  simp_rw [reproduce, ← mul_div_assoc] at h
  rw [← Finset.sum_div] at h
  exact (div_eq_zero_iff.mp h).resolve_right ne

/-- Already the single quartic xy(z² − 1/9) defeats strict outer
positivity in layers four and six. Existence of a represented rule
on this zero set remains a separate question. -/
theorem no_four_six {g h : Ambient → ℝ} (hg : Band.Layer 3 g) (hh : Band.Layer 5 h) :
    ∃ u : UnitNode Ambient, xy u.val * (u.val 2 ^ 2 - 1/9) = 0 ∧ g u.val + h u.val ≤ 0 := by
  obtain ⟨ι, inst, x, w, pos, total, site, m₄, m₆⟩ := orbit_witness
  have four := cancel x w hg P₄_layer (by norm_num : (9:ℝ) ≠ 0)
    (fun a => reproduce_four a hg) m₄
  have six := cancel x w hh P₆_layer (by norm_num : (13:ℝ) ≠ 0)
    (fun a => reproduce_six a hh) m₆
  by_contra! hpos
  have nonempty : (Finset.univ : Finset ι).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at total
    exact lt_irrefl _ total
  have strict : 0 < ∑ i, w i * (g (x i).val + h (x i).val) :=
    Finset.sum_pos (fun i _ => mul_pos (pos i)
      (hpos (x i) (mul_eq_zero.mpr ((site i).imp_right sub_eq_zero.mpr)))) nonempty
  simp only [mul_add, Finset.sum_add_distrib, four, six, add_zero, lt_self_iff_false] at strict

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
