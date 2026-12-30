import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldOrdinary

/-! # Sufficiency of the three intrinsic fold conditions

This also supplies a physical replay method. Only the spatial Jacobian,
one directional derivative of it and the signed projection of the
varying source are needed. No determinant in seven variables is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCriterion

open Electrostatics Challenge Folds Prepared FoldTangent FoldOrdinary FoldHeight

set_option autoImplicit false
noncomputable section

open FoldDetRate
open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {u : ℝ}

theorem first (crit : Critical (line p q i u) x v)
    (rank : Axis p (line p q i u).2 x v) (proj : radial p i x v ≠ 0)
    {a b : Space} {s : ℝ} (eq : D p q i u x v (s,a,b) = 0) :
    s = 0 ∧ ∃ c : ℝ, a = c • v := by
  have sm := FoldTangent.smooth p q i
  have k := system_force sm crit.root.1 v (s,a,b)
  change forcePart (D p q i u x v (s,a,b)) =
    fderiv ℝ (force (line p q i)) (u,x) (s,a) at k
  rw [eq,map_zero] at k
  have h := PolarRegular.projection crit s a
  rw [← k,inner_zero_left,real_inner_comm v (Polar.ray p i x)] at h
  have zero := (mul_eq_zero.mp h.symm).resolve_right proj
  rw [zero,force_fixed sm crit.root.1] at k
  exact ⟨zero,rank a (by simpa only [line,Generic.sites] using k.symm)⟩

theorem kernel (crit : Critical (line p q i u) x v)
    (rank : Axis p (line p q i u).2 x v) (proj : radial p i x v ≠ 0)
    (nonflat : cubic p (line p q i u).2 x v ≠ 0)
    (w : State) (eq : D p q i u x v w = 0) : w = 0 := by
  obtain ⟨s,a,b⟩ := w
  obtain ⟨rfl,c,rfl⟩ := first crit rank proj eq
  rw [fixed crit,Prod.mk_eq_zero,Prod.mk_eq_zero] at eq
  obtain ⟨len,_,last⟩ := eq
  have h := congrArg (fun y => ⟪v,y⟫) last
  simp only [inner_add_right,inner_zero_right,← jacobian_symm _ _ crit.root.1,crit.ker,
    inner_zero_left,add_zero,second,map_smul,_root_.smul_apply,real_inner_smul_right] at h
  have vanish : c = 0 := (mul_eq_zero.mp h).resolve_right (by
    simpa only [line,Generic.sites,cubic] using nonflat)
  rw [vanish,zero_smul] at last ⊢
  have kb : jacobian p (line p q i u).2 x b = 0 := by
    simpa only [line,Generic.sites,second,map_zero,_root_.zero_apply,zero_add] using last
  obtain ⟨r,rfl⟩ := rank b kb
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,crit.unit,mul_one] at len
  rw [show r = 0 by linarith,zero_smul]
  rfl

theorem iff (crit : Critical (line p q i u) x v) :
    Fold (line p q i) u x v ↔ Axis p (line p q i u).2 x v ∧ radial p i x v ≠ 0 ∧
      cubic p (line p q i u).2 x v ≠ 0 := by
  constructor
  · exact fun h => ⟨axis crit h,transverse crit h,nonzero crit h⟩
  rintro ⟨rank,proj,c⟩
  have inj : Function.Injective (D p q i u x v) := by
    intro a b e
    exact sub_eq_zero.mp (kernel crit rank proj c (a-b) (by rw [map_sub,e,sub_self]))
  exact ⟨inj,(LinearMap.injective_iff_surjective
    (f := (D p q i u x v).toLinearMap)).mp inj⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCriterion
