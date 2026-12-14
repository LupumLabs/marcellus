import Max.Hypotheses.Electrostatics.KernelPlanes
import Max.Hypotheses.Electrostatics.KernelJets
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Complementary exclusion through total degree two -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false

open Finset Module NormedSpace
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r : ℝ} {D m j : ℕ} {p : V → ℝ}

omit [InnerProductSpace ℝ V] in
private theorem absent (hw : ∀ i, 0 ≤ w i) (hx : ¬ (Band.support x w).Nonempty) :
    w = 0 := by
  ext i
  exact le_antisymm (le_of_not_gt fun hi => hx ⟨_, active_node x hw hi⟩) (hw i)

private theorem positive_degree {s : Finset (UnitNode V)} (hs : s.Nonempty) (hp : p ∈ space V j)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zero : ∀ i : s, p i.val.val = 0) : 0 < j := by
  obtain ⟨z, hz⟩ := hs
  by_contra! h
  rw [show j = 0 by omega, space, pow_zero] at hp
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hp
  exact active fun _ _ => zero ⟨z, hz⟩

variable [FiniteDimensional ℝ V]

private theorem as_plane {s : Finset (UnitNode V)} (hs : s.Nonempty) (hp : p ∈ space V 1)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zero : ∀ i : s, p i.val.val = 0) :
    ∃ (a : UnitNode V) (c : ℝ), ∀ z ∈ s, ⟪a.val,z.val⟫ = c := by
  rw [space_one] at hp
  obtain ⟨d,l,hl⟩ := mem_affine.mp hp
  let n := (InnerProductSpace.toDual ℝ V).symm l.toContinuousLinearMap
  have eq (z : V) : p z = d + ⟪n,z⟫ := by
    unfold n
    rw [hl, InnerProductSpace.toDual_symm_apply]
    rfl
  have ne : n ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := hs
    have hd : d = 0 := by simpa [eq, h] using zero ⟨z,hz⟩
    exact active fun x _ => by simp [eq, h, hd]
  refine ⟨⟨normalize n, norm_normalize ne⟩, ‖n‖⁻¹ * (-d), fun z hz => ?_⟩
  change ⟪‖n‖⁻¹ • n,z.val⟫ = _
  rw [real_inner_smul_left, show ⟪n,z.val⟫ = -d from by
    have h : p z.val = 0 := zero ⟨z,hz⟩
    rw [eq] at h
    linarith]

variable [MeasurableSpace V] [BorelSpace V]

private theorem single (dim : finrank ℝ V = 3) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1)
    (bal : ∀ n < D, ∀ f, Band.Layer n f → evaluate x w f = 0)
    (le : 2*j ≤ D) (hp : p ∈ space V j) (zero : ∀ i : Band.support x w, p i.val.val = 0) :
    ∀ z, ‖z‖ = 1 → p z = 0 := by
  have band : Band.Vanishes (fun i => (x i).val) w 0 D := fun n _ hn f hf => bal n hn f hf
  apply Band.unisolvent dim (fun i => (x i).property) (mass ▸ one_ne_zero) band
    (show 0 + 2*j ≤ D by omega) _ hp
  intro z
  obtain ⟨i, hi, eq⟩ := Planes.supported_positive _ hw z.property
  change p z.val = 0
  rw [← eq]
  exact zero ⟨_,active_node x hw hi⟩

/-- Count only active directions, including when a shell is empty. -/
theorem TwoRadius.no_complementary_low (mom : TwoRadius x y w v r D)
    (dim : finrank ℝ V = 3) (budget : 2*m ≤ D) (low : m ≤ 2) :
    NoComplementaryAnnihilators (fun i : Band.support x w => i.val)
      (fun i : Band.support y v => i.val) m := by
  intro j d le p hp active zero g hg zeros
  have mass := mom.mass
  by_cases hx : (Band.support x w).Nonempty
  case neg =>
    have hw := absent mom.outer hx
    simp only [hw, Pi.zero_apply, sum_const_zero, zero_add] at mass
    refine single dim mom.inner mass (D := D) ?_ (by omega) hg zeros
    intro n hn f hf
    have h := mom.balance n hn f hf
    rw [show evaluate x w f = 0 by simp [hw, evaluate], zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ mom.radius.1.ne')
  by_cases hy : (Band.support y v).Nonempty
  case neg =>
    have hv := absent mom.inner hy
    simp only [hv, Pi.zero_apply, sum_const_zero, add_zero] at mass
    exfalso
    apply active
    refine single dim mom.outer mass (D := D) ?_ (by omega) hp zero
    intro n hn f hf
    simpa [hv, evaluate] using mom.balance n hn f hf
  by_contra act
  have jp := positive_degree hx hp active zero
  have dp := positive_degree hy hg act zeros
  obtain ⟨a, c, outer⟩ := as_plane hx (mono (by omega) hp) active zero
  obtain ⟨b, e, inner⟩ := as_plane hy (mono (by omega) hg) act zeros
  exact mom.no_planes dim (by omega) outer inner

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
