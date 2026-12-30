import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftPivot

/-! # Positive-half-space degree estimates for the shifted atoms

The radial code has n summands with linear denominators. A node
and its signed amplitude each cost at most 16n degrees, with every
denominator nonvanishing throughout the positive half-space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCost

open Finset RayRationalFrame RayShiftFrame RayShiftNodes RayShiftMoment RayShiftPivot
open RayRationalBuild RayRationalCost
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}
  {β : ℝ} {a : Key n}

theorem base (i : Fin n) : Build (half p f) (H p f i) 1 :=
  (fixed (D p f i)).add ((fixed (5/2)).mul t)

theorem component (i : Fin n) (k : Fin 3) : Build (half p f) (axis p f i k) 1 :=
  (fixed ((p i - p f.1) k)).div (base i) (fun _ hx => (positive hx i).ne')

theorem anchor (k : Fin 3) :
    Build (half p f) (RayShiftAnchor.anchor p q f k) (n*4) := by
  have h := RayRationalBuild.sum fun i =>
    ((fixed (q i)).mul (RayRationalCost.shift (p i) k)).div
      ((base (p := p) (f := f) i).pow 3) (fun _ hx => pow_ne_zero _ (positive hx i).ne')
  rw [Fintype.card_fin] at h
  exact h

variable [NeZero n]

theorem code (i : Fin n) : Build (half p f) (radial p f i) n := by
  have part (j : Fin n) : Build (half p f)
      (fun y => RayShiftRadial.part (D p f i) (D p f j) (height p f y)) 1 :=
    (fixed (D p f i)).div ((fixed (D p f i + D p f j)).add t) fun _ hy =>
      (add_pos_of_nonneg_of_pos (add_nonneg (d0 ..) (d0 ..)) hy).ne'
  have h := RayRationalBuild.sum part
  rw [Fintype.card_fin,mul_one] at h
  exact h.div (fixed (n:ℝ)) (fun _ _ => Nat.cast_ne_zero.mpr (NeZero.ne n))

theorem quartic (β : ℝ) (i : Fin n) :
    Build (half p f) (factor p f β i) (n+3) := by
  have h := (fixed (33/32)).add ((fixed β).mul ((code (p := p) (f := f) i).add
    ((fixed β).mul ((component i 0).add
      ((fixed β).mul ((component i 1).add ((fixed β).mul (component i 2))))))))
  exact h.raise (by omega)

theorem denominator (β : ℝ) (i : Fin n) :
    Build (half p f) (span p f β i) (n+4) :=
  (quartic β i).mul (base i)

omit [NeZero n] in
theorem end_sq (b : Bool) (i : Fin n) :
    Build (half p f) (fun y => RayShiftMove.endAt p f b i y ^ 2) 6 := by
  cases b
  · exact ((base i).pow 2).raise (by decide)
  change Build _ (fun y => dist y (p i)^2) _
  simp_rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  have h := RayRationalBuild.sum fun k => (RayRationalCost.shift (p := p) (f := f) (p i) k).pow 2
  rw [Fintype.card_fin] at h
  exact h

theorem defect (sm : Small β) (l : Token n) :
    Build (half p f) (node p f β l) (16*n) := by
  obtain ⟨i,b⟩ := l
  have lo := NeZero.pos n
  obtain ⟨Q,deg,ok⟩ := ((fixed 1).sub ((end_sq (p := p) (f := f) b i).div
    ((denominator β i).pow 2) (fun _ hx => pow_ne_zero _ (spos hx sm i).ne'))).raise
      (show 0 + (6 + (n+4)*2) ≤ 16*n by omega)
  refine ⟨Q,deg,fun y hy => ⟨(ok y hy).1,(ok y hy).2.trans ?_⟩⟩
  have hp := positive hy i
  have cp := fpos hy sm i
  cases b <;> simp only [node,rate,RayShiftMove.endAt,span,Bool.false_eq_true,if_false,
    if_true,div_pow,mul_pow] <;> field_simp

theorem amplitude (sm : Small β) (k : Fin 3) (l : Token n) :
    Build (half p f) (coeff p q f β k l) (16*n) := by
  have lo := NeZero.pos n
  exact ((fixed (if l.2 then 1 else -1)).mul (((fixed (q l.1)).mul
    (RayRationalCost.shift (p l.1) k)).div ((denominator β l.1).pow 3)
      (fun _ hx => pow_ne_zero _ (spos hx sm l.1).ne'))).raise (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCost
