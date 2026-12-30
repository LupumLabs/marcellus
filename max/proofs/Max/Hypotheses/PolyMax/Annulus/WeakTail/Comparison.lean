import Max.Hypotheses.PolyMax.Annulus.WeakTail.Geometry

/-! # Testing a small background against the core alone -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakTail

open Finset Metric Electrostatics WeakCore Conditioned.WeakSite
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o i : Fin n} {M : ℝ}
  {T : Finset (Fin n)} {x : Space}

private theorem estimate {D Q : ℝ} (big : 8 ≤ M) (high : 8*M ≤ D) (pos : 0 < Q) :
    Q/D^4 + M*((Q/D^24)/(1/(2*M))^2) ≤ Q/D := by
  have pm : 0 < M := by linarith
  have pd : 1 ≤ D := by linarith
  have hd : 0 < D := by linarith
  have rest : M*((Q/D^24)/(1/(2*M))^2) ≤ Q/D^4 := by
    have c : 4*M^3 ≤ D^20 := calc
      _ ≤ (8*M)^3 := by linarith [show 0 < M^3 by positivity]
      _ ≤ D^3 := by gcongr
      _ ≤ D^20 := pow_le_pow_right₀ pd (by decide)
    field_simp
    linarith
  refine (add_le_add le_rfl rest).trans ?_
  have two : 2 ≤ D^3 := (show 2 ≤ D by linarith).trans (le_self_pow₀ pd (by decide))
  field_simp
  linarith

private theorem tail_sum {D : ℝ} (scale : Scale p o M) (pd : 0 < D)
    (bound : ∀ j, j ∉ T → D^24 * |q j| ≤ |q o|) (hx : x ∈ patch p M i) :
    ‖∑ j ∈ univ.erase i \ T, source (q j) (x-p j)‖ ≤
      M * ((|q o|/D^24)/(1/(2*M))^2) := by
  have pm := scale.pos
  let B := (|q o|/D^24)/(1/(2*M))^2
  refine (norm_sum_le_of_le _ (n := fun _ => B) ?_).trans ?_
  · intro j hj
    obtain ⟨mem,out⟩ := mem_sdiff.mp hj
    have ne := (mem_erase.mp mem).1
    rw [norm_source _ (sub_ne_zero.mpr (other scale hx ne)),← dist_eq_norm]
    have mag : |q j| ≤ |q o|/D^24 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact bound j out
    have far := away scale hx ne
    unfold B
    exact div_le_div₀ (by positivity) mag (by positivity)
      (pow_le_pow_left₀ (by positivity) far.le 2)
  rw [sum_const,nsmul_eq_mul]
  have card : ((univ.erase i \ T).card:ℝ) ≤ M :=
    le_trans (by exact_mod_cast ((univ.erase i \ T).card_le_univ.trans_eq
      (Fintype.card_fin n))) scale.size
  exact mul_le_mul_of_nonneg_right card (by unfold B; positivity)

private theorem core_field (T : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ)
    (x : Space) : field (p ∘ labels T) (q ∘ labels T) x =
    ∑ i ∈ T, source (q i) (x - p i) := by
  rw [← T.sum_coe_sort]
  simp only [field,weight,dist_eq_norm,Function.comp_apply]
  exact T.equivFin.symm.sum_comp (fun i => source (q i.val) (x-p i.val))

/-- Every failure of the background criterion witnesses a small value
for one and the same normalized core field. -/
theorem small (scale : Scale p o M) (gap : Gap q o T (base M)) (out : i ∉ T)
    (hx : x ∈ patch p M i)
    (tiny : ‖target p q i x‖ < |q o|/(depth T.card M)^4) :
    Probe.Small (p ∘ labels T) (|q o|⁻¹ • (q ∘ labels T)) M
      (radius T.card (M^14000)) x := by
  refine ⟨inside scale hx,fun j => other (j := labels T j) scale hx
    (fun e => out (e ▸ labels_mem T j)),?_⟩
  have pos := abs_pos.mpr gap.active
  have eq := field_dilate (p ∘ labels T) (q ∘ labels T) x (a := 1) zero_lt_one |q o|⁻¹
  rw [one_smul,one_smul,one_pow,div_one,core_field] at eq
  rw [eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_abs,inv_mul_le_iff₀ pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left (depth_radius _ scale.large) pos.le)
  have keep : T ⊆ univ.erase i := fun j hj => mem_erase.mpr
    ⟨fun e => out (e ▸ hj),mem_univ _⟩
  let f (j) := source (q j) (x-p j)
  have sub : ∑ j ∈ T, f j = (∑ j ∈ univ.erase i, f j) - ∑ j ∈ univ.erase i \ T, f j :=
    eq_sub_iff_add_eq.mpr (by rw [add_comm,sum_sdiff keep])
  change ‖∑ j ∈ T, f j‖ ≤ _
  rw [sub,mul_one_div]
  rw [target,norm_neg] at tiny
  exact (norm_sub_le _ _).trans ((add_le_add tiny.le (tail_sum scale
    (depth_pos T.card scale.large) (T := T) (fun _ => weak gap) hx)).trans
    (estimate scale.large (depth_ge _ scale.large) pos))

end
end Max.Hypotheses.PolyMax.Annulus.WeakTail
