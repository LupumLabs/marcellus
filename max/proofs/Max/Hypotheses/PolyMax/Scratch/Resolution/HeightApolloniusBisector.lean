import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPolar

/-! # Simultaneous separation of one quadratic numerator

For each competing normalized profile, one observation distinguishes
its leading coefficient from the target's in an inverted chart.
Differences of these coefficients are affine in the line origin.
Varying that origin inside the inverted plane separates all of them
at once, and a direction in the plane makes the target quadratic even.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBisector

open HeightApolloniusForm HeightApolloniusProfiles HeightApolloniusPolar
open HeightApolloniusTransfer Filter Topology Module Submodule
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {A : Form} {x b p : Space} {S : Set Space}
  {s : Finset ι} {q : ι → Space}

private theorem affine (u z p a : Space) (t : ℝ) :
    ‖u+t • (z-u)-p‖^2 - ‖u+t • (z-u)-a‖^2 =
      (1-t)*(‖u-p‖^2-‖u-a‖^2) + t*(‖z-p‖^2-‖z-a‖^2) := by
  rw [norm_sub_sq_real _ p,norm_sub_sq_real _ a,norm_sub_sq_real u p,
    norm_sub_sq_real u a,norm_sub_sq_real z p,norm_sub_sq_real z a]
  simp only [inner_add_left,real_inner_smul_left,inner_sub_left]
  ring

theorem avoid (hb : Flat A x b) (bp : b ≠ p) (start : ‖b-p‖^2 ≠ ‖b‖^2)
    (other : ∀ j ∈ s, ∃ z, Flat A x z ∧ ‖z-p‖^2 ≠ ‖z-q j‖^2) :
    ∃ u, Flat A x u ∧ u ≠ p ∧ ‖u-p‖^2 ≠ ‖u‖^2 ∧
      ∀ j ∈ s, ‖u-p‖^2 ≠ ‖u-q j‖^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨b,hb,bp,start,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨u,hu,up,live,old⟩ := ih fun k hk => other k (Finset.mem_insert_of_mem hk)
    by_cases hit : ‖u-p‖^2 = ‖u-q j‖^2
    · obtain ⟨z,hz,sep⟩ := other j (Finset.mem_insert_self ..)
      let f (t : ℝ) := u+t • (z-u)
      have cont : Continuous f := by unfold f; fun_prop
      have fresh : ∀ᶠ t in 𝓝 (0:ℝ), f t ≠ p :=
        cont.continuousAt.eventually_ne (by simpa [f])
      have den : ∀ᶠ t in 𝓝 (0:ℝ), ‖f t-p‖^2 - ‖f t‖^2 ≠ 0 :=
        (show Continuous fun t => ‖f t-p‖^2 - ‖f t‖^2 by
          fun_prop).continuousAt.eventually_ne
          (by simpa [f,sub_ne_zero] using live)
      have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k ∈ s, ‖f t-p‖^2 - ‖f t-q k‖^2 ≠ 0 := by
        refine (Finset.eventually_all s).mpr fun k hk => ?_
        exact (show Continuous fun t => ‖f t-p‖^2 - ‖f t-q k‖^2 by
          fun_prop).continuousAt.eventually_ne (by simpa [f] using sub_ne_zero.mpr (old k hk))
      obtain ⟨t,⟨ht,hd,hk⟩,tn⟩ := ((fresh.and (den.and keep)).filter_mono
        (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and eventually_mem_nhdsWithin).exists
      refine ⟨f t,?_,ht,sub_ne_zero.mp hd,fun k h => ?_⟩
      · unfold HeightApolloniusPolar.Flat at hu hz ⊢
        simp [f,inner_add_right,real_inner_smul_right,inner_sub_right,hu,hz]
      rcases Finset.mem_insert.mp h with rfl|h
      · apply sub_ne_zero.mp
        rw [show f t = _ from rfl,affine,hit,sub_self,mul_zero,zero_add]
        exact mul_ne_zero tn (sub_ne_zero.mpr sep)
      exact sub_ne_zero.mp (hk k h)
    exact ⟨u,hu,up,live,fun k hk => (Finset.mem_insert.mp hk).elim
      (fun eq => by subst k; exact hit) (old k)⟩

theorem perpendicular (a b : Space) :
    ∃ v : Space, v ≠ 0 ∧ ⟪a,v⟫ = 0 ∧ ⟪b,v⟫ = 0 := by
  let K := span ℝ (Set.range ![a,b])
  have le : finrank ℝ K ≤ 2 := by
    apply (finrank_span_le_card (R := ℝ) _).trans
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le _).trans_eq (Fintype.card_fin _)
  have dim := K.finrank_add_finrank_orthogonal
  have total : finrank ℝ Space = 3 := by simp [Space]
  haveI : Nontrivial Kᗮ := finrank_pos_iff.mp (by omega : 0 < finrank ℝ Kᗮ)
  obtain ⟨v,hn⟩ := exists_ne (0 : Kᗮ)
  have h := (K.mem_orthogonal v).mp v.property
  exact ⟨v,fun e => hn (Submodule.coe_eq_zero.mp e),h a (subset_span ⟨0,rfl⟩),
    h b (subset_span ⟨1,rfl⟩)⟩

theorem choose (hx : x ∈ S) (shell : Holds S A) (off : ∀ y ∈ S, y ≠ p)
    (start : profile S x p ≠ 1) (other : ∀ j ∈ s, x ≠ q j)
    (sep : ∀ j ∈ s, profile S x p ≠ profile S x (q j)) :
    ∃ u, Flat A x u ∧ u ≠ inv (p-x) ∧ ‖u-inv (p-x)‖^2 ≠ ‖u‖^2 ∧
      ∀ j ∈ s, ‖u-inv (p-x)‖^2 ≠ ‖u-inv (q j-x)‖^2 := by
  have xp := off x hx
  have aux (y : S) (yx : y.val ≠ x) :
      Flat A x (inv (y.val-x)) ∧ ‖inv (y.val-x)‖^2 ≠ 0 := by
    have ne := mt (inv_zero _).mp (sub_ne_zero.mpr yx)
    exact ⟨plane (shell x hx) (shell y y.property) yx,
      pow_ne_zero _ (norm_ne_zero_iff.mpr ne)⟩
  obtain ⟨y,hy⟩ := Function.ne_iff.mp start
  change dist y.val p / dist x p ≠ 1 at hy
  have yx : y.val ≠ x := fun e => hy (by rw [e,div_self (dist_ne_zero.mpr xp)])
  obtain ⟨flat,nz⟩ := aux y yx
  refine avoid (q := fun j => inv (q j-x)) flat (image_ne (off y y.property)) ?_ ?_
  · rw [leading xp yx]
    intro h
    apply hy
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    exact mul_left_cancel₀ nz (by rwa [one_pow,mul_one])
  intro j h
  have xq := other j h
  obtain ⟨z,hz⟩ := Function.ne_iff.mp (sep j h)
  change dist z.val p / dist x p ≠ dist z.val (q j) / dist x (q j) at hz
  have zx : z.val ≠ x := fun e => hz (by
    rw [e,div_self (dist_ne_zero.mpr xp),div_self (dist_ne_zero.mpr xq)])
  obtain ⟨fz,nn⟩ := aux z zx
  refine ⟨_,fz,?_⟩
  rw [leading xp zx,leading xq zx]
  exact fun e => hz ((sq_eq_sq₀ (by positivity) (by positivity)).mp (mul_left_cancel₀ nn e))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBisector
