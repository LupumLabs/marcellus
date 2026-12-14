import Max.Hypotheses.Electrostatics.KernelJets
import Max.Hypotheses.Electrostatics.KernelSquareReflection
import Max.Hypotheses.Electrostatics.KernelTwoRadius

/-! # Complementary annihilator exclusion near a common radius

First prove that the two active supports together determine every
degree-m restriction. This suffices for both the two-ideal criterion
and first-jet detection, even without using derivatives.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Module Finset Real MeasureTheory SphereEnergy

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m : ℕ} {f : V → ℝ} {t : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ}

variable (dim : finrank ℝ V = 3)
include dim

theorem Rule.joint_detection (rule : Rule x y w v T (2*m)) (rad : Radial T r m)
    (layers : Multipliers T r (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (near : 16*((m:ℝ)+1)*(-log r) ≤ 7) (hf : f ∈ space V m)
    (zx : ∀ i, f (x i).val = 0) (zy : ∀ i, f (y i).val = 0) :
    ∀ z, ‖z‖ = 1 → f z = 0 := by
  let t := -log r
  have ht : 0 ≤ t := neg_nonneg.mpr (log_nonpos rad.radius.1.le rad.radius.2)
  have er : r = exp (-t) := by unfold t; rw [neg_neg, exp_log rad.radius.1]
  have le : 4*((m:ℝ)+1)*t ≤ 7/4 := by unfold t; linarith
  have small : 2 * exp (-t/2) * coshTail (4*((m:ℝ)+1)*t) < 1 := by
    have lt := mul_lt_mul_of_pos_left (coshTail_lt_half (by positivity) le)
      (by positivity : 0 < 2 * exp (-t/2))
    linarith only [lt, exp_le_one_iff.mpr (show -t/2 ≤ 0 by linarith)]
  rw [er] at rad layers
  have bound := square_reflection dim rad layers rule hw hv hf zx zy
  have eq : restrict hf = 0 := by
    by_contra ne
    rw [← mul_assoc] at bound
    exact (mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr ne)) small).not_ge bound
  exact fun z hz => congrFun (congrArg Subtype.val eq) ⟨z,hz⟩

namespace TwoRadius

variable (mom : TwoRadius x y w v r (2*m))
include mom

theorem joint_detection (near : 16*((m:ℝ)+1)*(-log r) ≤ 7) (hf : f ∈ space V m)
    (zx : ∀ z ∈ Band.support x w, f z.val = 0) (zy : ∀ z ∈ Band.support y v, f z.val = 0) :
    ∀ z, ‖z‖ = 1 → f z = 0 := by
  obtain ⟨T,rad,layers⟩ := exists_radial dim mom.radius m
  obtain ⟨a,ha,outer⟩ := (mom.rule dim rad.one layers).merge_outer mom.outer
  obtain ⟨b,hb,merged⟩ := outer.merge mom.inner
  exact merged.joint_detection dim rad layers (fun i => (ha i).le) (fun i => (hb i).le)
    near hf (fun z => zx _ z.property) (fun z => zy _ z.property)

theorem no_complementary (near : 16*((m:ℝ)+1)*(-log r) ≤ 7) :
    NoComplementaryAnnihilators (fun i : Band.support x w => i.val)
      (fun i : Band.support y v => i.val) m := by
  intro j d budget p hp active zx g hg zy
  have h := mom.joint_detection dim near (mono budget (mul_mem hp hg))
    (fun z hz => by rw [Pi.mul_apply, zx ⟨z,hz⟩, zero_mul])
    (fun z hz => by rw [Pi.mul_apply, zy ⟨z,hz⟩, mul_zero])
  exact (product_zero dim hp hg h).resolve_left active

theorem complementary_support (near : 16*((m:ℝ)+1)*(-log r) ≤ 7)
    {j : ℕ} (hj : j ≤ m) (hf : f ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → f z = 0)
    (zero : ∀ z ∈ Band.support x w, f z.val = 0) :
    (m-j+1)^2 ≤ (Band.support y v).card := by
  simpa only [Fintype.card_coe] using complementary_bound dim hj hf active
    (fun i => zero _ i.property) (mom.no_complementary dim near)

theorem value_detection (near : 16*((m:ℝ)+1)*(-log r) ≤ 7) :
    Function.Injective ((sample (fun i : Band.support y v => i.val) m).domRestrict
      (sample (fun i : Band.support x w => i.val) m).ker) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨⟨_,f,hf,rfl⟩,h⟩ values
  have hx := LinearMap.mem_ker.mp h
  have z := mom.joint_detection dim near hf (fun i hi => congrFun hx ⟨i,hi⟩)
    (fun i hi => congrFun values ⟨i,hi⟩)
  exact Subtype.ext (Subtype.ext (funext fun i => z _ i.property))

theorem joint_rank (near : 16*((m:ℝ)+1)*(-log r) ≤ 7) :
    (m+1)^2 ≤ finrank ℝ (outerGram x w m).range + (Band.support y v).card := by
  haveI := (restrictions_dimension dim m).1
  have bound := LinearMap.finrank_le_finrank_of_injective (mom.value_detection dim near)
  rw [finrank_pi, Fintype.card_coe] at bound
  have total := (sample (fun i : Band.support x w => i.val) m).finrank_range_add_finrank_ker
  rw [restrictions_finrank dim] at total
  rw [outerGram_rank dim x mom.outer, sampleRank, ← total]
  exact Nat.add_le_add_left bound _

theorem jet_detection (near : 16*((m:ℝ)+1)*(-log r) ≤ 7) :
    Function.Injective ((firstJet (fun i : Band.support y v => i.val) m).domRestrict
      (sample (fun i : Band.support x w => i.val) m).ker) := by
  intro u v eq
  apply mom.value_detection dim near
  exact funext fun i => congrArg Prod.fst (congrFun eq i)

end TwoRadius
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
