import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldTangent

/-! # Intrinsic tests for an ordinary physical fold

On a single moving-charge line, invertibility of the augmented
linearization requires a one-dimensional kernel, a nonzero
projection of the single-source field and a nonzero axial cubic.
The necessary conditions use the same fixed-strength spatial derivative.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldOrdinary

open Electrostatics Challenge Folds Prepared FoldHeight FoldTangent FoldDetRate

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {u : ℝ}

def Axis (p : Fin n → Space) (q : Fin n → ℝ) (x v : Space) :=
  ∀ w, jacobian p q x w = 0 → ∃ c : ℝ, w = c • v

theorem axis (crit : Critical (line p q i u) x v) (fold : Fold (line p q i) u x v) :
    Axis p (line p q i u).2 x v := by
  have ker : jacobian p (line p q i u).2 x v = 0 := by
    simpa only [line,Generic.sites] using crit.ker
  intro w hw
  let b := w - ⟪v,w⟫ • v
  have perp : ⟪v,b⟫ = 0 := by
    simp [b,inner_sub_right,real_inner_smul_right,crit.unit]
  have kb : jacobian p (line p q i u).2 x b = 0 := by simp [b,hw,ker]
  have di : D p q i u x v (0,0,b) = 0 := by
    rw [fixed crit,perp]
    simp only [line,Generic.sites] at kb ⊢
    simpa [second] using kb
  have eq : ((0:ℝ),(0:Space),b) = 0 := fold.1 (di.trans (map_zero _).symm)
  exact ⟨⟪v,w⟫,sub_eq_zero.mp (congrArg (fun a : State => a.2.2) eq)⟩

theorem solve (crit : Critical (line p q i u) x v) (fold : Fold (line p q i) u x v)
    {y : Space} (hy : ⟪v,y⟫ = 0) :
    ∃ b, ⟪v,b⟫ = 0 ∧ jacobian (line p q i u).1 (line p q i u).2 x b = y := by
  obtain ⟨⟨d,w⟩,eq⟩ := fold.onto_force (FoldTangent.smooth ..) crit.root.1 y
  have h := PolarRegular.projection crit d w
  rw [eq,real_inner_comm v y,hy,real_inner_comm v (Polar.ray p i x)] at h
  have zero := (mul_eq_zero.mp h.symm).resolve_right (transverse crit fold)
  rw [zero,force_fixed (FoldTangent.smooth ..) crit.root.1] at eq
  refine ⟨w - ⟪v,w⟫ • v,?_,?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,crit.unit,mul_one,
      sub_self]
  rw [map_sub,map_smul,crit.ker,smul_zero,sub_zero,eq]

theorem nonzero (crit : Critical (line p q i u) x v) (fold : Fold (line p q i) u x v) :
    cubic p (line p q i u).2 x v ≠ 0 := by
  intro zero
  have h : ⟪v,-second (line p q i u).1 (line p q i u).2 x v v⟫ = 0 := by
    rw [inner_neg_right]
    simpa only [line,Generic.sites,second,cubic,neg_eq_zero] using zero
  obtain ⟨b,perp,solve⟩ := solve crit fold h
  have di : D p q i u x v (0,v,b) = 0 := by
    rw [fixed crit,perp,crit.ker,solve,add_neg_cancel,mul_zero]
    rfl
  have eq : ((0:ℝ),v,b) = 0 := fold.1 (di.trans (map_zero _).symm)
  exact crit.ne (congrArg (fun a : State => a.2.1) eq)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldOrdinary
