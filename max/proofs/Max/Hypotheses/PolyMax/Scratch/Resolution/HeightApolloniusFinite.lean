import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCurve

/-! # One degree-two chart including a prescribed finite sample

Choose an unoccupied base point on the inverted line. The reciprocal
line parameter now sends zero to the pivot and every occupied point
has a finite parameter with nonzero denominator. No point is charged
separately. The geometric assertion does not use the equations of
electrostatics.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFinite

open HeightApolloniusForm HeightApolloniusLine HeightApolloniusCurve Curve Polynomial

set_option autoImplicit false
noncomputable section

variable {A B : Form} {x y u w : Space} {t : ℝ} {S : Set Space}

theorem rescale (ne : t ≠ 0) (v : Space) : t • inv (t • v) = inv v := by
  rw [inv_eq,inv_eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,smul_smul,smul_smul]
  congr 1
  rw [mul_inv,← mul_assoc]
  field_simp

theorem avoid (x u : Space) (nw : w ≠ 0) (fin : S.Finite) :
    ∃ a : ℝ, ∀ y ∈ S, inv (y-x) ≠ u + a • w := by
  have inj : Function.Injective (fun a : ℝ => u + a • w) := fun _ _ h =>
    smul_left_injective ℝ nw (add_left_cancel h)
  obtain ⟨a,ha⟩ := ((fin.image fun y => inv (y-x)).preimage inj.injOn).exists_notMem
  exact ⟨a,fun y hy h => ha ⟨y,hy,h⟩⟩

theorem through (nw : w ≠ 0) (miss : inv (y-x) ≠ u)
    (along : y ≠ x → ∃ s : ℝ, inv (y-x) = u+s • w) :
    y ∈ chart (num x w u X) (den w u) := by
  by_cases ne : y = x
  · subst y
    have nz : w + (0:ℝ) • u ≠ 0 := by simpa using nw
    simpa using member x X nz
  obtain ⟨s,hs⟩ := along ne
  have sn : s ≠ 0 := fun h => miss (by simpa [h] using hs)
  have h : w+s⁻¹ • u = s⁻¹ • inv (y-x) := by
    rw [hs,smul_add,inv_smul_smul₀ sn,add_comm]
  have nz : w+s⁻¹ • u ≠ 0 := by
    rw [h]
    exact smul_ne_zero (inv_ne_zero sn) (mt (inv_zero _).mp (sub_ne_zero.mpr ne))
  simpa only [eval_X,h,rescale (inv_ne_zero sn),involutive,add_sub_cancel] using member x X nz

theorem cover (sep : Distinct A B) (fin : S.Finite) (ha : ∀ x ∈ S, value A x = 0)
    (hb : ∀ x ∈ S, value B x = 0) :
    ∃ (a : Coordinates) (b : ℝ[X]), (∀ j, (a j).natDegree ≤ 2) ∧ b.natDegree ≤ 2 ∧
      S ⊆ chart a b := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨fun _ => 0,1,by simp,by simp,Set.empty_subset _⟩
  obtain ⟨u,w,nw,all⟩ := line sep (ha x hx) (hb x hx)
  obtain ⟨a,miss⟩ := avoid x u nw fin
  refine ⟨num x w (u+a • w) X,den w (u+a • w),num_degree _ _ _ (by simp),
    den_degree _ _,fun y hy => through nw (miss y hy) fun ne => ?_⟩
  obtain ⟨s,h⟩ := all y (ha y hy) (hb y hy) ne
  exact ⟨s-a,by rw [h,add_assoc,← add_smul,add_sub_cancel]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFinite
