import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailNative
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TerminalShellCoercivity
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields

/-! Reconstruct a native representative of each realizable terminal load
from five compatible traces and a cell-bubble remainder in the physical metric. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeShellRightInverse

noncomputable section
open Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Traces := EuclideanSpace ℝ (Fin 5)
abbrev loads (S Z : Submodule ℝ H) [S.HasOrthogonalProjection] :=
  Z.map S.starProjection.toLinearMap
abbrev invisible (S Z : Submodule ℝ H) := Z ⊓ Sᗮ

/-- The extraction and extension use the same five ordinary top trace amplitudes.
Coverage is required on the zero-trace remainder after selecting the extension. -/
structure LiftData (S Z B : Submodule ℝ H) [S.HasOrthogonalProjection] (a L η : ℝ) where
  bubble_native : B ≤ Z
  read : H →ₗ[ℝ] Traces
  extend : Traces →ₗ[ℝ] H
  extend_native : ∀ α, extend α ∈ Z
  read_extend : ∀ α, read (S.starProjection (extend α)) = α
  extraction : ∀ y ∈ loads S Z, ‖read y‖^2 ≤ η*‖y‖^2
  trace_energy : ∀ α, ‖extend α‖^2 ≤ L*‖α‖^2
  bubble_energy : ∀ b ∈ B, a*‖b‖^2 ≤ ‖S.starProjection b‖^2
  cover : ∀ y ∈ loads S Z, read y = 0 → y ∈ loads S B

def liftCost (a L η : ℝ) := 1+(Real.sqrt (a⁻¹-1)+Real.sqrt (L*η/a))^2

/-- Exact orthogonal accounting of the observed and discarded components. -/
theorem reconstruction (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (b t y : H) {a L η : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (load : S.starProjection (b+t) = y) (bubble : a*‖b‖^2 ≤ ‖S.starProjection b‖^2)
    (trace : ‖t‖^2 ≤ (L*η)*‖y‖^2) : ‖b+t‖^2 ≤ liftCost a L η*‖y‖^2 := by
  let r := Real.sqrt (a⁻¹-1)
  have hr0 : 0 ≤ a⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ ha).mpr ha1)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = a⁻¹-1 := Real.sq_sqrt hr0
  have hb : ‖Sᗮ.starProjection b‖ ≤ r*‖S.starProjection b‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hr2,sub_mul,one_mul,← div_eq_inv_mul]
    have h := (le_div_iff₀ ha).mpr (by linarith only [bubble] : ‖b‖^2*a ≤ ‖S.starProjection b‖^2)
    linarith only [h,S.norm_sq_eq_add_norm_sq_starProjection b]
  have ht : ‖t‖ ≤ Real.sqrt (L*η)*‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt (mul_nonneg hL hη)]
  have htri : ‖S.starProjection b‖ ≤ ‖y‖+‖S.starProjection t‖ := by
    rw [map_add] at load
    have he : S.starProjection b = y-S.starProjection t := eq_sub_of_add_eq load
    rw [he]
    exact norm_sub_le .. 
  have hs : r*‖S.starProjection t‖+‖Sᗮ.starProjection t‖ ≤ Real.sqrt a⁻¹*‖t‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr ha.le),S.norm_sq_eq_add_norm_sq_starProjection t,
      show a⁻¹ = r^2+1 by linarith only [hr2]]
    nlinarith only [sq_nonneg (r*‖Sᗮ.starProjection t‖ - ‖S.starProjection t‖)]
  have hh : ‖Sᗮ.starProjection (b+t)‖ ≤ (r+Real.sqrt (L*η/a))*‖y‖ := by
    rw [map_add]
    calc
      _ ≤ ‖Sᗮ.starProjection b‖+‖Sᗮ.starProjection t‖ := norm_add_le ..
      _ ≤ r*‖y‖ + (r*‖S.starProjection t‖+‖Sᗮ.starProjection t‖) := by
        linarith only [hb,mul_le_mul_of_nonneg_left htri hr]
      _ ≤ r*‖y‖+Real.sqrt a⁻¹*(Real.sqrt (L*η)*‖y‖) := by
        linarith only [hs,mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg a⁻¹)]
      _ = _ := by rw [div_eq_mul_inv,Real.sqrt_mul (mul_nonneg hL hη)]; ring
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow] at h2
  rw [S.norm_sq_eq_add_norm_sq_starProjection (b+t),load,liftCost,add_mul,one_mul]
  exact add_le_add_right h2 _

/-- Each realizable load has a native representative satisfying the stated norm
bound. A new trace profile may introduce new bubble content. -/
theorem LiftData.representative {S Z B : Submodule ℝ H} [S.HasOrthogonalProjection]
    {a L η : ℝ} (d : LiftData S Z B a L η) (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (y : H) (hy : y ∈ loads S Z) :
    ∃ z ∈ Z, S.starProjection z = y ∧ ‖z‖^2 ≤ liftCost a L η*‖y‖^2 := by
  let t := d.extend (d.read y)
  have ht : t ∈ Z := d.extend_native _
  have htload : S.starProjection t ∈ loads S Z := ⟨t,ht,rfl⟩
  obtain ⟨b,hb,he⟩ := d.cover _ ((loads S Z).sub_mem hy htload)
    (by rw [map_sub,show d.read (S.starProjection t) = d.read y from d.read_extend _,sub_self])
  have hload : S.starProjection (b+t) = y := by
    change S.starProjection b = y-S.starProjection t at he
    rw [map_add,he,sub_add_cancel]
  refine ⟨b+t,Z.add_mem (d.bubble_native hb) ht,hload,
    reconstruction S b t y ha ha1 hL hη hload (d.bubble_energy b hb) ?_⟩
  exact (d.trace_energy _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (d.extraction y hy) hL)

/-- A native vector keeps the same shell load exactly under additions from the
old native kernel. -/
theorem same_load_iff (S Z : Submodule ℝ H) [S.HasOrthogonalProjection] {x z : H}
    (hx : x ∈ Z) (hz : z ∈ Z) : S.starProjection x = S.starProjection z ↔ x-z ∈ invisible S Z := by
  constructor
  · intro h
    exact ⟨Z.sub_mem hx hz,S.starProjection_apply_eq_zero_iff.mp (by rw [map_sub,h,sub_self])⟩
  · intro h
    exact sub_eq_zero.mp ((map_sub S.starProjection x z).symm.trans (S.starProjection_apply_eq_zero_iff.mpr h.2))

/-- The old-orthogonal correction is native, preserves the load and minimizes
the squared physical norm of its entire native fiber. -/
theorem minimal_lift (S Z : Submodule ℝ H) [S.HasOrthogonalProjection]
    [(invisible S Z).HasOrthogonalProjection] {x : H} (hx : x ∈ Z) :
    let v := (invisible S Z)ᗮ.starProjection x
    v ∈ Z ⊓ (invisible S Z)ᗮ ∧ S.starProjection v = S.starProjection x ∧
    ∀ z ∈ Z, S.starProjection z = S.starProjection x → ‖z‖^2 = ‖v‖^2+‖z-v‖^2 := by
  let O := invisible S Z
  let v := Oᗮ.starProjection x
  have hv : v ∈ Oᗮ := Oᗮ.starProjection_apply_mem _
  have ho : O.starProjection x ∈ O := O.starProjection_apply_mem _
  have hvZ : v ∈ Z := by
    change Oᗮ.starProjection x ∈ Z
    rw [O.starProjection_orthogonal_val]
    exact Z.sub_mem hx ho.1
  have hl : S.starProjection v = S.starProjection x := by
    change S.starProjection (Oᗮ.starProjection x) = _
    rw [O.starProjection_orthogonal_val,map_sub,S.starProjection_apply_eq_zero_iff.mpr ho.2,sub_zero]
  refine ⟨⟨hvZ,hv⟩,hl,?_⟩
  intro z hz hload
  have hdiff := (same_load_iff S Z hz hvZ).mp (hload.trans hl.symm)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v (z-v)
    (Submodule.inner_left_of_mem_orthogonal hdiff hv)
  simpa only [add_sub_cancel,pow_two] using h

/-- An old-orthogonal field is shortest in its fiber. -/
theorem canonical_floor (S Z : Submodule ℝ H) [S.HasOrthogonalProjection] {C : ℝ}
    (represent : ∀ y ∈ loads S Z, ∃ z ∈ Z, S.starProjection z = y ∧ ‖z‖^2 ≤ C*‖y‖^2)
    (x : H) (hx : x ∈ Z ⊓ (invisible S Z)ᗮ) : ‖x‖^2 ≤ C*‖S.starProjection x‖^2 := by
  obtain ⟨z,hz,he,hn⟩ := represent _ ⟨x,hx.1,rfl⟩
  have hd := (same_load_iff S Z hz hx.1).mp he
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (z-x)
    (Submodule.inner_left_of_mem_orthogonal hd hx.2)
  rw [add_sub_cancel] at hh
  apply le_trans _ hn
  nlinarith only [hh,sq_nonneg ‖z-x‖]

/-- A floor on the canonical old-orthogonal quotient and the existence of one
sufficiently short representative for each load are equivalent tests. -/
theorem canonical_iff (S Z : Submodule ℝ H) [S.HasOrthogonalProjection]
    [(invisible S Z).HasOrthogonalProjection] (C : ℝ) :
    (∀ x ∈ Z ⊓ (invisible S Z)ᗮ, ‖x‖^2 ≤ C*‖S.starProjection x‖^2) ↔
      ∀ y ∈ loads S Z, ∃ z ∈ Z, S.starProjection z = y ∧ ‖z‖^2 ≤ C*‖y‖^2 := by
  constructor
  · rintro floor _ ⟨x,hx,rfl⟩
    obtain ⟨hv,he,_⟩ := minimal_lift S Z hx
    refine ⟨_,hv.1,he,?_⟩
    change ‖(invisible S Z)ᗮ.starProjection x‖^2 ≤ C*‖S.starProjection x‖^2
    rw [← he]
    exact floor _ hv
  · exact canonical_floor S Z

/-- Finite native shell images are the complement in the shell of the complete
native-orthogonal constraint. This identifies the domain of the adjoint bound. -/
theorem loads_eq (S Z : Submodule ℝ H) [S.HasOrthogonalProjection] [(loads S Z).HasOrthogonalProjection] :
    loads S Z = S ⊓ (S ⊓ Zᗮ)ᗮ := by
  let M := loads S Z
  have hMS : M ≤ S := by rintro _ ⟨z,_,rfl⟩; exact S.starProjection_apply_mem _
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨S.starProjection_apply_mem _,?_⟩
    intro c hc
    change inner ℝ c (S.starProjection z) = 0
    rw [← S.inner_starProjection_left_eq_right,S.starProjection_eq_self_iff.mpr hc.1]
    exact Submodule.inner_left_of_mem_orthogonal hz hc.2
  · intro s hs
    let e := Mᗮ.starProjection s
    have heS : e ∈ S := by
      change Mᗮ.starProjection s ∈ S
      rw [M.starProjection_orthogonal_val]
      exact S.sub_mem hs.1 (hMS (M.starProjection_apply_mem _))
    have heZ : e ∈ Zᗮ := by
      intro z hz
      change inner ℝ z e = 0
      rw [← S.starProjection_eq_self_iff.mpr heS,← S.inner_starProjection_left_eq_right]
      exact Submodule.inner_right_of_mem_orthogonal (show S.starProjection z ∈ M from ⟨z,hz,rfl⟩)
        (Mᗮ.starProjection_apply_mem _)
    have h0 := Submodule.inner_right_of_mem_orthogonal (show e ∈ S ⊓ Zᗮ from ⟨heS,heZ⟩) hs.2
    change inner ℝ (Mᗮ.starProjection s) s = 0 at h0
    have hi := Mᗮ.inner_starProjection_left_eq_right s (Mᗮ.starProjection s)
    rw [Mᗮ.starProjection_eq_self_iff.mpr (Mᗮ.starProjection_apply_mem _)] at hi
    have hzeroRight : inner ℝ s (Mᗮ.starProjection s) = 0 := (real_inner_comm _ _).trans h0
    rw [hzeroRight] at hi
    have hzero := inner_self_eq_zero.mp hi
    have eq := M.starProjection_add_starProjection_orthogonal s
    rw [hzero,add_zero] at eq
    exact eq ▸ M.starProjection_apply_mem s

/-- The same inverse cost bounds the squared native projection from below on
the shell-orthogonal complement of the constrained shell. -/
theorem adjoint_floor (S Z : Submodule ℝ H) [S.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
    [(loads S Z).HasOrthogonalProjection] {C : ℝ} (hC : 0 < C)
    (represent : ∀ y ∈ loads S Z, ∃ z ∈ Z, S.starProjection z = y ∧ ‖z‖^2 ≤ C*‖y‖^2)
    (s : H) (hs : s ∈ S ⊓ (S ⊓ Zᗮ)ᗮ) : C⁻¹*‖s‖^2 ≤ ‖Z.starProjection s‖^2 := by
  obtain ⟨z,hz,he,hn⟩ := represent _ ((loads_eq S Z).symm ▸ hs)
  have hpair : inner ℝ z (Z.starProjection s) = ‖s‖^2 := by
    rw [← Z.inner_starProjection_left_eq_right,Z.starProjection_eq_self_iff.mpr hz,
      ← S.starProjection_eq_self_iff.mpr hs.1,← S.inner_starProjection_left_eq_right,he,real_inner_self_eq_norm_sq,S.starProjection_eq_self_iff.mpr hs.1]
  have h := real_inner_le_norm z (Z.starProjection s)
  rw [hpair] at h
  have hsq := pow_le_pow_left₀ (sq_nonneg ‖s‖) h 2
  rw [mul_pow] at hsq
  have hm := hsq.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg ‖Z.starProjection s‖))
  by_cases h0 : s = 0
  · simp [h0]
  have hs2 : 0 < ‖s‖^2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hC).mpr
  apply le_of_mul_le_mul_left (a := ‖s‖^2) _ hs2
  nlinarith only [hm]

/-- A linear bounded right inverse into the old-orthogonal native subspace.
An arbitrary algebraic section is projected along the actual native kernel;
the resulting value has the norm estimate of the shortest representative. -/
theorem LiftData.linear_inverse {S Z B : Submodule ℝ H} [S.HasOrthogonalProjection]
    [(invisible S Z).HasOrthogonalProjection] {a L η : ℝ} (d : LiftData S Z B a L η)
    (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 ≤ L) (hη : 0 ≤ η) :
    ∃ R : loads S Z →ₗ[ℝ] H, ∀ y, R y ∈ Z ⊓ (invisible S Z)ᗮ ∧
      S.starProjection (R y) = (y : H) ∧ ‖R y‖^2 ≤ liftCost a L η*‖y‖^2 := by
  let F : Z →ₗ[ℝ] loads S Z := (S.starProjection.toLinearMap.comp Z.subtype).codRestrict (loads S Z)
    (fun z => ⟨z,z.property,rfl⟩)
  have sur : Function.Surjective F := by
    rintro ⟨y,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨G,hG⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let R := (invisible S Z)ᗮ.starProjection.toLinearMap.comp (Z.subtype.comp G)
  refine ⟨R,?_⟩
  intro y
  have hload : S.starProjection (G y : H) = (y : H) :=
    congrArg (fun z : loads S Z => (z : H)) (LinearMap.congr_fun hG y)
  obtain ⟨hv,he,_⟩ := minimal_lift S Z (G y).property
  have hR : S.starProjection (R y) = (y : H) := he.trans hload
  refine ⟨hv,hR,?_⟩
  have hh := canonical_floor S Z (d.representative ha ha1 hL hη) (R y) hv
  rwa [hR] at hh

/-- A nonzero old native makes the norm of representatives of a fixed shell
load arbitrarily large. The load and native membership are preserved exactly. -/
theorem unbounded_representatives (S Z : Submodule ℝ H) [S.HasOrthogonalProjection]
    {z o : H} (hz : z ∈ Z) (ho : o ∈ invisible S Z) (hne : o ≠ 0) (T : ℝ) :
    ∃ w ∈ Z, S.starProjection w = S.starProjection z ∧ T < ‖w‖ := by
  let r := (max T 0+‖z‖+1)/‖o‖
  have hn := norm_pos_iff.mpr hne
  have hr : 0 ≤ r := by dsimp [r]; positivity
  refine ⟨z+r • o,Z.add_mem hz (Z.smul_mem r ho.1),?_,?_⟩
  · rw [map_add,map_smul,S.starProjection_apply_eq_zero_iff.mpr ho.2,smul_zero,add_zero]
  · have h := norm_sub_le (z+r • o) z
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at h
    have he : r*‖o‖ = max T 0 + ‖z‖+1 := div_mul_cancel₀ _ hn.ne'
    rw [he] at h
    linarith only [h,le_max_left T 0]

/-- Exact comparison with a rational cost target by checking the sign before
squaring the two radicals. -/
theorem radical_cost_lt {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (margin : 0 < C-1-A-B) (sq : 4*A*B < (C-1-A-B)^2) :
    1+(Real.sqrt A + Real.sqrt B)^2 < C := by
  have hc : 2*Real.sqrt A*Real.sqrt B < C-1-A-B := by
    apply lt_of_pow_lt_pow_left₀ 2 margin.le
    rwa [mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB,show (2:ℝ)^2 = 4 by norm_num]
  nlinarith only [hc,Real.sq_sqrt hA,Real.sq_sqrt hB]

theorem uniform_cost {a L η : ℝ} (ha : 7/18 ≤ a)
    (hL : L ∈ Set.Icc 0 (91/10)) (hη : η ∈ Set.Icc 0 (567/1000)) :
    liftCost a L η < 25 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hA : a⁻¹-1 ≤ 11/7 := by
    have h := (inv_le_inv₀ ha0 (by norm_num : (0:ℝ)<7/18)).2 ha
    norm_num at h
    linarith
  have hB : L*η/a ≤ 66339/5000 := by
    apply (div_le_iff₀ ha0).mpr
    have h := mul_le_mul hL.2 hη.2 hη.1 (by norm_num)
    linarith only [h,ha]
  have hC : 1+(Real.sqrt (11/7:ℝ)+Real.sqrt (66339/5000:ℝ))^2 < 25 :=
    radical_cost_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply lt_of_le_of_lt _ hC
  unfold liftCost
  gcongr

/-- The canonical linear section is continuous. Outward scalar bounds on the
bubble floor, Gram and extraction give an operator norm strictly below five. -/
theorem LiftData.inverse_norm_lt_five {S Z B : Submodule ℝ H} [S.HasOrthogonalProjection]
    [(invisible S Z).HasOrthogonalProjection] {a L η : ℝ} (d : LiftData S Z B a L η)
    (ha : 7/18 ≤ a) (ha1 : a ≤ 1) (hL : L ∈ Set.Icc 0 (91/10)) (hη : η ∈ Set.Icc 0 (567/1000)) :
    ∃ R : loads S Z →L[ℝ] H, ‖R‖ < 5 ∧ ∀ y,
      R y ∈ Z ⊓ (invisible S Z)ᗮ ∧ S.starProjection (R y) = (y : H) := by
  obtain ⟨F,hF⟩ := d.linear_inverse (lt_of_lt_of_le (by norm_num) ha) ha1 hL.1 hη.1
  have hC : 0 ≤ liftCost a L η := by unfold liftCost; positivity
  have hb (y) : ‖F y‖ ≤ Real.sqrt (liftCost a L η)*‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hC]
    exact (hF y).2.2
  let R := F.mkContinuous (Real.sqrt (liftCost a L η)) hb
  refine ⟨R,(ContinuousLinearMap.opNorm_le_bound R (Real.sqrt_nonneg _) hb).trans_lt ?_,
    fun y => ⟨(hF y).1,(hF y).2.1⟩⟩
  apply (Real.sqrt_lt' (by norm_num)).mpr
  simpa only [show (5:ℝ)^2 = 25 by norm_num] using uniform_cost ha hL hη

def bubbleFraction (p : ℕ) : ℝ := (2*(p:ℝ)-3)/(4*(p:ℝ)-2)

theorem tail_constants {p : ℕ} (hp : 5 ≤ p) :
    7/18 ≤ bubbleFraction p ∧ bubbleFraction p ≤ 1 ∧
    0 ≤ 4*(2*(p:ℝ)-1)*(567/1000:ℝ)^2 - 567/1000 - (2*(p:ℝ)+1) := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < 4*(p:ℝ)-2 := by linarith
  unfold bubbleFraction
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  constructor
  · linarith
  constructor <;> linarith

open Polynomial MeasureTheory

/-- Either endpoint of a real polynomial is controlled by mass and derivative
mass on the entire reference interval. The rational discriminant is sufficient
for every polynomial degree. -/
theorem endpoint_energy (q : ℝ[X]) (east : Bool) {K m η : ℝ}
    (hm : 0 < m) (hη : 0 < η) (discriminant : 1 ≤ (η*m)*(η*K-1)) :
    (q.eval (if east then 1 else 0))^2 ≤ η*(K*DegreeEdgeTraceRepair.coarsePair q q +
      m*DegreeEdgeTraceRepair.coarsePair q.derivative q.derivative) := by
  let c : ℝ := if east then 0 else 1
  let u (s : ℝ) := q.eval s
  let v (s : ℝ) := q.derivative.eval s
  have hu : Continuous u := q.continuous
  have hv : Continuous v := q.derivative.continuous
  have hder (s : ℝ) : HasDerivAt (fun t => (t-c)*(u t)^2) (u s^2+2*(s-c)*u s*v s) s := by
    let P := (X-C c)*q^2
    have hf : (fun t => (t-c)*u t^2) = fun t => P.eval t := by
      funext t
      simp [P,u]
    rw [hf,show u s^2+2*(s-c)*u s*v s = P.derivative.eval s by
      simp [P,u,v,derivative_mul,derivative_pow]; ring]
    exact P.hasDerivAt s
  have hcont : Continuous (fun s : ℝ => u s^2+2*(s-c)*u s*v s) := by fun_prop
  have hcontR : Continuous (fun s : ℝ => η*(K*(u s*u s)+m*(v s*v s))) := by fun_prop
  have hval : (∫ s in (0:ℝ)..1, u s^2+2*(s-c)*u s*v s) = (q.eval (if east then 1 else 0))^2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (hcont.intervalIntegrable (μ := volume) 0 1)]
    cases east <;> simp [u,c]
  rw [← hval]
  calc
    _ ≤ ∫ s in (0:ℝ)..1, η*(K*(u s*u s)+m*(v s*v s)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _) (hcontR.intervalIntegrable _ _)
      intro s hs
      have h4 : (s-c)^2 ≤ 1 := by
        have hc0 : -1 ≤ s-c := by cases east <;> simp [c] <;> linarith [hs.1,hs.2]
        have hc1 : s-c ≤ 1 := by cases east <;> simp [c] <;> linarith [hs.1,hs.2]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hc1) (show 0 ≤ 1+(s-c) by linarith)]
      have hpos := mul_nonneg (sub_nonneg.mpr (h4.trans discriminant)) (sq_nonneg (u s))
      apply le_of_mul_le_mul_left (a := η*m) _ (mul_pos hη hm)
      nlinarith only [hpos,sq_nonneg ((η*m)*v s-(s-c)*u s)]
    _ = _ := by
      have cu : Continuous (fun s : ℝ => K*(u s*u s)) := by fun_prop
      have cv : Continuous (fun s : ℝ => m*(v s*v s)) := by fun_prop
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        (cu.intervalIntegrable (μ := volume) _ _) (cv.intervalIntegrable (μ := volume) _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      rfl

/-- All high orders admit the same outward endpoint constant in the exact
two-row physical energy with K=4(2p-1) and m=1/(2p+1). -/
theorem endpoint_eta {p : ℕ} (hp : 5 ≤ p) (q : ℝ[X]) (east : Bool) :
    (q.eval (if east then 1 else 0))^2 ≤ (567/1000:ℝ)*
      (4*(2*(p:ℝ)-1)*DegreeEdgeTraceRepair.coarsePair q q +
        (1/(2*(p:ℝ)+1))*DegreeEdgeTraceRepair.coarsePair q.derivative q.derivative) := by
  apply endpoint_energy q east (by positivity) (by norm_num)
  have hd : 0 < 2*(p:ℝ)+1 := by positivity
  have h := (tail_constants hp).2.2
  field_simp
  linarith only [h]

namespace FiveCell
open RangeCertificate SelectedBand TerminalShellCoercivity
open SelectedBand.FiveCell (trial operator)
open TerminalShellCoercivity.FiveCell (terminal constrained)
open RectangularSweep.RT0Weak (weakKernel)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeSpace k) := Submodule.finiteDimensional_inf_left _ _
local instance (k : ℕ) : FiniteDimensional ℝ (terminal k) := Submodule.finiteDimensional_inf_left _ _

/-- On the original patch the kernel of the terminal projection inside the
native space is precisely the preceding native space. -/
theorem invisible_eq_old (k : ℕ) : invisible (terminal k) (nativeSpace k) = nativeSpace (k-1) := by
  ext x
  have hle : trial (k-1) ≤ trial k := SelectedBand.FiveCell.trial_mono (by omega)
  have hq := DegreeEdgeTransport.quotient_projection (trial k) (trial (k-1)) hle x
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨?_,hx.2⟩
    have hz := (terminal k).starProjection_apply_eq_zero_iff.mpr he
    rw [hq,(trial k).starProjection_eq_self_iff.mpr hx.1,sub_eq_zero] at hz
    exact (trial (k-1)).starProjection_eq_self_iff.mp hz.symm
  · intro hx
    refine ⟨⟨hle hx.1,hx.2⟩,?_⟩
    apply (terminal k).starProjection_apply_eq_zero_iff.mp
    rw [hq,(trial k).starProjection_eq_self_iff.mpr (hle hx.1),
      (trial (k-1)).starProjection_eq_self_iff.mpr hx.1,sub_self]

theorem constrained_eq (k : ℕ) : constrained k = terminal k ⊓ (nativeSpace k)ᗮ := by
  ext x
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · exact fun h => ⟨h.1,h.1.1,h.2⟩

abbrev Floor (k : ℕ) (σ : ℝ) := ∀ s ∈ terminal k, s ∈ (constrained k)ᗮ →
    σ*‖s‖^2 ≤ ‖(nativeSpace k).starProjection s‖^2

abbrev Geometry (k : ℕ) (B : Submodule ℝ PatchField) (a L η : ℝ) :=
  LiftData (terminal k) (nativeSpace k) B a L η

theorem Geometry.floor {k : ℕ} {B : Submodule ℝ PatchField} {a L η : ℝ}
    (d : Geometry k B a L η) (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 ≤ L) (hη : 0 ≤ η) :
    Floor k (liftCost a L η)⁻¹ := by
  intro s hs hc
  rw [constrained_eq] at hc
  exact adjoint_floor (terminal k) (nativeSpace k) (by unfold liftCost; positivity)
    (d.representative ha ha1 hL hη) s ⟨hs,hc⟩

/-- For p=k+1 at least five, the stated physical construction suffices for the
one-twenty-fifth squared singular floor. -/
theorem tail_floor {k : ℕ} (hk : 4 ≤ k) {B : Submodule ℝ PatchField}
    (d : Geometry k B (bubbleFraction (k+1)) (91/10) (567/1000)) : Floor k (1/25) := by
  obtain ⟨ha,ha1,_⟩ := tail_constants (p := k+1) (by omega)
  have hc := uniform_cost ha (show (91/10:ℝ) ∈ Set.Icc 0 (91/10) by norm_num)
    (show (567/1000:ℝ) ∈ Set.Icc 0 (567/1000) by norm_num)
  have hc0 : 0 < liftCost (bubbleFraction (k+1)) (91/10) (567/1000) := by unfold liftCost; positivity
  have hs := d.floor (lt_of_lt_of_le (by norm_num) ha) ha1 (by norm_num) (by norm_num)
  intro s h h'
  apply le_trans _ (hs s h h')
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (by simpa only [one_div] using (inv_le_inv₀ (by norm_num : (0:ℝ)<25) hc0).mpr hc.le)

/-- The finite prefix and the high-degree geometry are independent obligations. -/
theorem all_orders (initial : ∀ k, 1 ≤ k → k ≤ 3 → Floor k (1/25))
    (high : ∀ k, 4 ≤ k → ∃ B, Nonempty (Geometry k B (bubbleFraction (k+1)) (91/10) (567/1000))) :
    ∀ k, 1 ≤ k → Floor k (1/25) := by
  intro k hk
  by_cases hs : k ≤ 3
  · exact initial k hk hs
  obtain ⟨_,⟨d⟩⟩ := high k (by omega)
  exact tail_floor (by omega) d

/-- Band ceiling and constrained-shell weak floor are still required. -/
theorem selected_constrained {k : ℕ} {β γ δ : ℝ} (hγ : 0 ≤ γ) (gap : γ < δ) (hδ : δ ≤ 1)
    (weak : ∀ s ∈ constrained k, δ*‖s‖^2 ≤ ‖weakKernelᗮ.starProjection s‖^2)
    (native : Floor k (1/25)) {u : nativeQuotient k} (hu : u ∈ space (operator k) β γ) :
    ‖DegreeEdgeTransport.band (trial (k-1)) (trial k) (u : PatchField)‖^2 ≤
      (1-(1-angleConstant γ δ^2)/25)*‖u‖^2 := by
  simpa only [div_eq_inv_mul,one_div,mul_one] using
    TerminalShellCoercivity.FiveCell.selected_constrained_sq hγ gap hδ
      (by norm_num : (0:ℝ) ≤ 1/25) (by norm_num : (1/25:ℝ) ≤ 1) weak native hu

open RectangularSweep (Cell)
open SelectedBand.WitnessFields (raiseSlot)

/-- Select complete tangential rows in both velocity components. A vertical
face reads the last y index; a horizontal face reads the last x index. -/
def readsRow {k : ℕ} (vertical : Cell → Bool) (s : Slot k) : Bool :=
  match s.2 with
  | .inl (i,j) => if vertical s.1 then decide (j = Fin.last k) else decide (i = Fin.last (k+1))
  | .inr (i,j) => if vertical s.1 then decide (j = Fin.last (k+1)) else decide (i = Fin.last k)

/-- The extracting cells in sweep order are C, K00, K10, K11, K01. The
coarse east and both vertical equal interfaces use vertical faces. -/
def extractingVertical : Cell → Bool := ![true,true,false,true,false]

private theorem raised_not_read (k : ℕ) (vertical : Cell → Bool) (s : Slot k) :
    readsRow vertical (raiseSlot (Nat.le_succ k) s) = false := by
  rcases s with ⟨c,⟨i,j⟩|⟨i,j⟩⟩
  all_goals
    have hi := i.isLt
    have hj := j.isLt
    cases h : vertical c <;> simp [readsRow,raiseSlot,h,Fin.ext_iff] <;> omega

private theorem inner_slot {k : ℕ} (x : Slot k → ℝ) (s : Slot k) :
    inner ℝ (evaluate k x) (basisField s) = (slotMass s : ℝ)*x s := by
  have hs : evaluate k (Pi.single s 1) = basisField s := by
    simp [evaluate,Fintype.linearCombination_apply_single]
  rw [← hs,evaluate_inner,massPair,dotProduct_single_one]

/-- All five assigned row pairs are paid for once by the actual terminal
projection of the field. Every normal index and each selected tensor corner
is included, with the original area and both component caps. -/
theorem complete_rows_le (k : ℕ) (vertical : Cell → Bool) (x : Slot (k+1) → ℝ) :
    (∑ s, if readsRow vertical s then (slotMass s : ℝ)*(x s)^2 else 0) ≤
      ‖(terminal (k+1)).starProjection (evaluate (k+1) x)‖^2 := by
  let m : Slot (k+1) → ℝ := fun s => if readsRow vertical s then x s else 0
  let v := evaluate (k+1) m
  have old (s : Slot k) : inner ℝ v (basisField s) = 0 := by
    have he : basisField (raiseSlot (Nat.le_succ k) s) = basisField s := by
      rcases s with ⟨c,⟨i,j⟩|⟨i,j⟩⟩ <;> rfl
    rw [← he,show inner ℝ v _ = _ from inner_slot m _,show m (raiseSlot (Nat.le_succ k) s) = 0 by
      simp [m,raised_not_read],mul_zero]
  have hv : v ∈ terminal (k+1) := by
    refine ⟨⟨m,rfl⟩,?_⟩
    change v ∈ (trial k)ᗮ
    rintro _ ⟨z,rfl⟩
    rw [real_inner_comm,show evaluate k z = ∑ s, z s • basisField s from Fintype.linearCombination_apply ..,
      inner_sum]
    simp only [real_inner_smul_right,old,mul_zero,Finset.sum_const_zero]
  have hsame : inner ℝ (evaluate (k+1) x) v = inner ℝ v v := by
    dsimp only [v]
    rw [evaluate_inner,evaluate_inner,massPair,massPair,dotProduct,dotProduct]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : readsRow vertical s <;> simp [m,h]
  have hmass : (∑ s, if readsRow vertical s then (slotMass s : ℝ)*(x s)^2 else 0) = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,show inner ℝ v v = _ from evaluate_inner m m,massPair,dotProduct]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : readsRow vertical s <;> simp [m,h,pow_two,mul_assoc]
  let y := (terminal (k+1)).starProjection (evaluate (k+1) x)
  have hin : inner ℝ y v = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← hsame]
    rw [show inner ℝ y v = _ from (terminal (k+1)).inner_starProjection_left_eq_right _ v,
      (terminal (k+1)).starProjection_eq_self_iff.mpr hv]
  rw [hmass]
  have hh := norm_sub_sq_real y v
  nlinarith only [hh,hin,sq_nonneg ‖y-v‖]

open GradientTailGeometry (leg axialX axialY tracePoly top top_trace top_derivative)
open DegreeEdgeTraceRepair (coarsePair)
open RectangularSweep.Reflection (square)

/-- The high end is chosen at C east, K00 east and K10 north. At K11 west
and K01 south the selected interface is the low end. -/
def extractingHigh : Cell → Bool := ![true,true,true,false,false]

/-- Face order in the five-by-five trace Gram: coarse, lower vertical, upper
vertical, left horizontal, right horizontal. Coordinates of traceRead use the
corresponding sweep cell, so the trace extension applies this permutation. -/
def faceCell : Fin 5 ≃ Cell where
  toFun := ![0,1,3,4,2]
  invFun := ![0,1,4,2,3]
  left_inv := by decide
  right_inv := by decide

theorem faceCell_orientation : ∀ f : Fin 5,
    (extractingVertical (faceCell f),extractingHigh (faceCell f)) =
      (![true,true,true,false,false] f, ![true,true,false,false,true] f) := by decide

private def firstRow {k : ℕ} (x : Slot k → ℝ) (c : Cell) (vertical : Bool) (i : Fin (k+2)) :=
  if vertical then x (c,.inl (i,Fin.last k)) else x (c,.inr (Fin.last k,i))

private def secondRow {k : ℕ} (x : Slot k → ℝ) (c : Cell) (vertical : Bool) (i : Fin (k+1)) :=
  if vertical then x (c,.inr (i,Fin.last (k+1))) else x (c,.inl (Fin.last (k+1),i))

def axisPoly {n : ℕ} (a : Fin n → ℝ) : ℝ[X] := ∑ i, a i • leg i

private theorem axis_energy {n : ℕ} (u : Fin n → ℝ) :
    coarsePair (axisPoly u) (axisPoly u) = ∑ i, (u i)^2/(2*(i:ℝ)+1) := by
  have low {i j : ℕ} (h : j < i) : coarsePair (leg i) (leg j) = 0 := by
    have hd : DegreeEdgeTraceRepair.mode j ∈ degreeLT ℝ i := by
      apply mem_degreeLT.mpr
      refine lt_of_le_of_lt degree_le_natDegree ?_
      simpa using h
    simp [GradientTailGeometry.leg,DegreeEdgeTraceRepair.mode_orthogonal i hd]
  have gram (i j : Fin n) : coarsePair (leg i) (leg j) = if i=j then 1/(2*(i:ℝ)+1) else 0 := by
    rcases lt_trichotomy i j with h|rfl|h
    · rw [if_neg h.ne,DegreeEdgeTraceRepair.coarsePair_comm,low h]
    · rw [if_pos rfl]
      simp only [GradientTailGeometry.leg,map_smul,LinearMap.smul_apply,smul_eq_mul,DegreeEdgeTraceRepair.mode_mass]
      rw [← mul_assoc,← sq,pow_right_comm]; norm_num
    · rw [if_neg h.ne',low h]
  simp only [axisPoly,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,gram,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_ite,div_eq_mul_inv,pow_two,mul_assoc]

private def rowEnergy {k : ℕ} (x : Slot k → ℝ) (c : Cell) (v : Bool) :=
  (square c).side^2*(coarsePair (axisPoly (firstRow x c v)) (axisPoly (firstRow x c v))/(2*(k:ℝ)+1) +
    coarsePair (axisPoly (secondRow x c v)) (axisPoly (secondRow x c v))/(2*((k+1:ℕ):ℝ)+1))

private theorem mask_energy {k : ℕ} (x : Slot k → ℝ) (v : Cell → Bool) :
    (∑ s, if readsRow v s then (slotMass s : ℝ)*(x s)^2 else 0) = ∑ c, rowEnergy x c (v c) := by
  have harea c : (↑(if c=0 then (1:ℚ) else 1/4) : ℝ) = (square c).side^2 := by
    fin_cases c <;> norm_num [square]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,rowEnergy,axis_energy,axis_energy]
  have weight (d : Component k) : (slotMass (c,d):ℝ) = (square c).side^2*
      (2*((degrees d).1:ℝ)+1)⁻¹*(2*((degrees d).2:ℝ)+1)⁻¹ := by
    simp only [slotMass,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,harea]
    rw [div_eq_mul_inv,mul_inv_rev]
    ring
  cases h : v c <;>
    simp [readsRow,h,weight,degrees,firstRow,secondRow,Finset.sum_ite_irrel,
      div_eq_mul_inv,mul_add,Finset.mul_sum,Finset.sum_mul,Fin.val_last]
  case false => rw [add_comm]; apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  case true => apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private def swap {k : ℕ} (x : Slot k → ℝ) (s : Slot k) :=
  match s.2 with
  | .inl (i,j) => x (s.1,.inr (j,i))
  | .inr (i,j) => x (s.1,.inl (j,i))

private theorem div_swap {k : ℕ} (x : Slot k → ℝ) (hd : GradientTailGeometry.DivergenceFree x) :
    GradientTailGeometry.DivergenceFree (swap x) := by
  intro c s
  apply Polynomial.funext
  intro t
  have h := congrArg (fun q : ℝ[X] => q.eval s) (hd c t)
  simp only [eval_add,eval_zero,tracePoly,axialX,axialY,derivative_sum,derivative_smul,
    eval_finsetSum,eval_smul,smul_eq_mul,Finset.sum_mul,swap] at h ⊢
  convert h using 1
  rw [add_comm]
  apply congrArg₂ (·+·)
  all_goals
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem vertical_div {k : ℕ} {x : Slot k → ℝ} (h : GradientTailGeometry.DivergenceFree x) (c : Cell) :
    axialY x c (Fin.last (k+1)) = (-(1:ℝ)/(2*(2*(k:ℝ)+1))) • (axialX x c (Fin.last k)).derivative := by
  apply Polynomial.funext
  intro s
  have hd := congrArg (top k) (h c s)
  have hadd q r : top k (q+r) = top k q + top k r := by
    simp [top,DegreeEdgeTraceRepair.topCoefficient,add_div,mul_add]
  have hz : top k 0 = 0 := by simp [top,DegreeEdgeTraceRepair.topCoefficient]
  rw [hadd,top_trace,top_derivative,top_trace,hz] at hd
  rw [eval_smul,smul_eq_mul]
  field_simp [show 2*(k:ℝ)+1 ≠ 0 by positivity]
  linarith only [hd]

/-- Scalar top mode reconstructed from the first terminal velocity row. For a
horizontal face the second velocity component is minus the scalar x derivative. -/
def traceProfile {k : ℕ} (x : Slot k → ℝ) (c : Cell) (v : Bool) : ℝ[X] :=
  ((if v then (square c).side else -(square c).side)/(2*(2*(k:ℝ)+1))) • axisPoly (firstRow x c v)

private theorem row_as_profile {k : ℕ} (x : Slot k → ℝ) (hd : GradientTailGeometry.DivergenceFree x)
    (c : Cell) (v : Bool) :
    rowEnergy x c v =
      4*(2*(k:ℝ)+1)*coarsePair (traceProfile x c v) (traceProfile x c v) +
      (1/(2*((k+1:ℕ):ℝ)+1))*coarsePair (traceProfile x c v).derivative (traceProfile x c v).derivative := by
  have hD : axisPoly (secondRow x c v) = (-(1:ℝ)/(2*(2*(k:ℝ)+1))) •
      (axisPoly (firstRow x c v)).derivative := by
    cases v
    · exact vertical_div (div_swap x hd) c
    · exact vertical_div hd c
  rw [rowEnergy,hD]
  simp only [traceProfile,map_smul,LinearMap.smul_apply,smul_eq_mul]
  cases v <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    field_simp [show 2*(k:ℝ)+1 ≠ 0 by positivity,show 2*((k+1:ℕ):ℝ)+1 ≠ 0 by positivity] <;> ring

/-- On an actual native field the five extracted scalar amplitudes satisfy the
physical shell bound. Choosing either endpoint and choosing the orientation
separately on each cell preserves the estimate. -/
private theorem native_extraction_with {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (bound : ∀ (q : ℝ[X]) (east : Bool), (q.eval (if east then 1 else 0))^2 ≤ η*
      (4*(2*((n+2:ℕ):ℝ)-1)*coarsePair q q + (1/(2*((n+2:ℕ):ℝ)+1))*coarsePair q.derivative q.derivative))
    (x : Slot (n+1) → ℝ)
    (hw : evaluate (n+1) x ∈ weakKernel) (v high : Cell → Bool) :
    (∑ c, ((traceProfile x c (v c)).eval (if high c then 1 else 0))^2) ≤
    η*‖(terminal (n+1)).starProjection (evaluate (n+1) x)‖^2 := by
  have hd := GradientTailNative.divergence_of_weak x hw
  have rows := complete_rows_le n v x
  rw [mask_energy] at rows
  apply le_trans _ (mul_le_mul_of_nonneg_left rows hη)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [row_as_profile x hd]
  have hh := bound (traceProfile x c (v c)) (high c)
  have hn : 2*((n+2:ℕ):ℝ)-1 = 2*((n+1:ℕ):ℝ)+1 := by push_cast; ring
  rwa [hn] at hh

theorem native_extraction {n : ℕ} (hp : 5 ≤ n+2) (x : Slot (n+1) → ℝ)
    (hw : evaluate (n+1) x ∈ weakKernel) (v high : Cell → Bool) :
    (∑ c, ((traceProfile x c (v c)).eval (if high c then 1 else 0))^2) ≤
      (567/1000:ℝ)*‖(terminal (n+1)).starProjection (evaluate (n+1) x)‖^2 :=
  native_extraction_with (by norm_num) (endpoint_eta hp) x hw v high

private def firstSlot (k : ℕ) (c : Cell) (v : Bool) (i : Fin (k+2)) : Slot k :=
  if v then (c,.inl (i,Fin.last k)) else (c,.inr (Fin.last k,i))

private def faceRead (k : ℕ) (c : Cell) (v high : Bool) : PatchField →ₗ[ℝ] ℝ :=
  ((if v then (square c).side else -(square c).side)/(2*(2*(k:ℝ)+1))) •
    ∑ i : Fin (k+2), ((leg i).eval (if high then 1 else 0)/(slotMass (firstSlot k c v i):ℝ)) •
      (innerSL ℝ (basisField (firstSlot k c v i))).toLinearMap

/-- Five physical top-trace observations in sweep-cell order. Each observation
is assembled from the inner products with the full first terminal row. -/
def traceRead (k : ℕ) : PatchField →ₗ[ℝ] Traces :=
  (WithLp.linearEquiv 2 ℝ (Cell → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun c => faceRead k c (extractingVertical c) (extractingHigh c))

private theorem firstSlot_terminal (n : ℕ) (c : Cell) (i : Fin ((n+1)+2)) :
    basisField (firstSlot (n+1) c (extractingVertical c) i) ∈ terminal (n+1) := by
  let s := firstSlot (n+1) c (extractingVertical c) i
  have hs : readsRow extractingVertical s = true := by
    dsimp [s,firstSlot]
    cases hv : extractingVertical c <;> simp [readsRow,hv]
  refine ⟨⟨Pi.single s 1,by simp [evaluate,Fintype.linearCombination_apply_single,s]⟩,?_⟩
  change basisField s ∈ (trial n)ᗮ
  rintro _ ⟨x,rfl⟩
  rw [show evaluate n x = ∑ j, x j • basisField j from Fintype.linearCombination_apply ..,sum_inner]
  apply Finset.sum_eq_zero
  intro j _
  have hraise : basisField (raiseSlot (Nat.le_succ n) j) = basisField j := by
    rcases j with ⟨d,⟨u,t⟩|⟨u,t⟩⟩ <;> rfl
  have hne : raiseSlot (Nat.le_succ n) j ≠ s := by
    intro h
    rw [← h,raised_not_read] at hs
    contradiction
  rw [real_inner_smul_left,← hraise,basisField_gram,if_neg hne,mul_zero]

private theorem read_evaluate (n : ℕ) (x : Slot (n+1) → ℝ) (c : Cell) :
    traceRead (n+1) ((terminal (n+1)).starProjection (evaluate (n+1) x)) c =
      (traceProfile x c (extractingVertical c)).eval (if extractingHigh c then 1 else 0) := by
  let v := extractingVertical c
  let high := extractingHigh c
  change faceRead (n+1) c v high ((terminal (n+1)).starProjection (evaluate (n+1) x)) = _
  simp only [faceRead,LinearMap.smul_apply,LinearMap.sum_apply,ContinuousLinearMap.coe_coe,
    innerSL_apply_apply,smul_eq_mul,traceProfile,axisPoly,eval_smul,eval_finsetSum]
  apply congrArg (fun z : ℝ => ((if v then (square c).side else -(square c).side)/(2*(2*((n+1:ℕ):ℝ)+1)))*z)
  apply Finset.sum_congr rfl
  intro i _
  let s := firstSlot (n+1) c v i
  have hl : inner ℝ (basisField s) ((terminal (n+1)).starProjection (evaluate (n+1) x)) =
      (slotMass s:ℝ)*x s := by
    rw [← (terminal (n+1)).inner_starProjection_left_eq_right,
      (terminal (n+1)).starProjection_eq_self_iff.mpr (firstSlot_terminal n c i)]
    exact (real_inner_comm _ _).trans (inner_slot x s)
  have hr : firstRow x c v i = x s := by cases hv : v <;> simp [s,firstSlot,firstRow,hv]
  rw [hl,hr]
  let val := (leg i).eval (if high then 1 else 0)
  change val/(slotMass s:ℝ)*((slotMass s:ℝ)*x s) = x s*val
  rw [← mul_assoc,div_mul_cancel₀ _ (show (slotMass s:ℝ) ≠ 0 by exact_mod_cast (slotMass_pos s).ne'),mul_comm]


/-- The extraction premise in the five-coordinate lift now follows for every
realizable native shell load on the intact five cells. -/
private theorem extraction_on_loads_with {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (bound : ∀ (q : ℝ[X]) (east : Bool), (q.eval (if east then 1 else 0))^2 ≤ η*
      (4*(2*((n+2:ℕ):ℝ)-1)*coarsePair q q + (1/(2*((n+2:ℕ):ℝ)+1))*coarsePair q.derivative q.derivative))
    (y : PatchField)
    (hy : y ∈ loads (terminal (n+1)) (nativeSpace (n+1))) :
    ‖traceRead (n+1) y‖^2 ≤ η*‖y‖^2 := by
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨x,hx⟩ := hz.1
  have hw : evaluate (n+1) x ∈ weakKernel := hx ▸ hz.2
  rw [← hx,EuclideanSpace.real_norm_sq_eq]
  change (∑ c, (traceRead (n+1) ((terminal (n+1)).starProjection (evaluate (n+1) x)) c)^2) ≤ _
  simp_rw [read_evaluate]
  exact native_extraction_with hη bound x hw extractingVertical extractingHigh

theorem extraction_on_loads {n : ℕ} (hp : 5 ≤ n+2) (y : PatchField)
    (hy : y ∈ loads (terminal (n+1)) (nativeSpace (n+1))) :
    ‖traceRead (n+1) y‖^2 ≤ (567/1000:ℝ)*‖y‖^2 :=
  extraction_on_loads_with (by norm_num) (endpoint_eta hp) y hy

private theorem extraction_at_degree {k : ℕ} (degree : k+1=321) (y : PatchField)
    (hy : y ∈ loads (terminal k) (nativeSpace k)) :
    ‖traceRead k y‖^2 ≤ (50097446947/100000000000:ℝ)*‖y‖^2 := by
  cases k with
  | zero => omega
  | succ n =>
    refine extraction_on_loads_with (n := n) (η := 50097446947/100000000000) (by norm_num) ?_ y hy
    intro q east
    rw [show n+2=321 from degree]
    apply endpoint_energy q east <;> norm_num

/-- The tighter outward value applies to the same physical five readouts at k=320. -/
theorem order320_extraction (y : PatchField) (hy : y ∈ loads (terminal 320) (nativeSpace 320)) :
    ‖traceRead 320 y‖^2 ≤ (50097446947/100000000000:ℝ)*‖y‖^2 :=
  extraction_at_degree (k := 320) (by decide) y hy

/-- Exact scalar comparison for the higher-quality order-320 trace lifts. The
operator-level certificate still requires their matched extension and Gram. -/
theorem order320_cost :
    liftCost (639/1282) (226291910077/40000000000) (50097446947/100000000000) <
      (4007591/50000000:ℝ)⁻¹ := by
  unfold liftCost
  apply radical_cost_lt <;> norm_num

/-- To finish the high-degree native floor, use the actual physical readout and
supply matched trace lifts, their norm bound, and coercive bubble coverage. -/
theorem floor_of_lifts {n : ℕ} (hp : 5 ≤ n+2) {B : Submodule ℝ PatchField}
    (hb : B ≤ nativeSpace (n+1)) (extend : Traces →ₗ[ℝ] PatchField)
    (hn : ∀ α, extend α ∈ nativeSpace (n+1))
    (hread : ∀ α, traceRead (n+1) ((terminal (n+1)).starProjection (extend α)) = α)
    (he : ∀ α, ‖extend α‖^2 ≤ (91/10:ℝ)*‖α‖^2)
    (bubble : ∀ b ∈ B, bubbleFraction (n+2)*‖b‖^2 ≤ ‖(terminal (n+1)).starProjection b‖^2)
    (cover : ∀ y ∈ loads (terminal (n+1)) (nativeSpace (n+1)), traceRead (n+1) y = 0 →
      y ∈ loads (terminal (n+1)) B) : Floor (n+1) (1/25) :=
  tail_floor (by omega) ⟨hb,traceRead (n+1),extend,hn,hread,extraction_on_loads hp,he,bubble,cover⟩

end FiveCell

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeShellRightInverse
