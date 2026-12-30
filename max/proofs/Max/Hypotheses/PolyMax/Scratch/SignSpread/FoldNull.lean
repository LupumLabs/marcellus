import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldLink

/-! # A kernel direction for the four rows lifts to a kernel direction

The scalar multipliers are allowed to vary. Their derivatives
disappear because both physical tests vanish at the centre.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldNull

open Challenge Folds FoldScale FoldControl FoldLink EventModel EventZeros Filter Topology

set_option autoImplicit false
noncomputable section


variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x b u : Space}

private theorem factor {f a g : Space → ℝ} {L : Space →L[ℝ] ℝ}
    (h : HasFDerivAt f L 0) (eq : f =ᶠ[𝓝 0] fun v => a v * g v)
    (da : DifferentiableAt ℝ a 0) (dg : DifferentiableAt ℝ g 0)
    (z : g 0 = 0) (kernel : fderiv ℝ g 0 u = 0) : L u = 0 := by
  rw [h.unique ((da.hasFDerivAt.fun_mul dg.hasFDerivAt).congr_of_eventuallyEq eq)]
  rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,kernel,z,smul_zero,zero_smul,add_zero]

def Null (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x u : Space) :=
  (∀ a, fderiv ℝ (value p q i x a) 0 u = 0) ∧ fderiv ℝ (volume p q i x) 0 u = 0

theorem base (p : Fin n → Space) (x : Space) : point p x 0 = x := by
  rw [point,smul_zero,add_zero]

theorem diff (p : Fin n → Space) (x : Space) :
    HasFDerivAt (point p x) (Resolution.SplitScale.gap p x • ContinuousLinearMap.id ℝ Space) 0 :=
  ((hasFDerivAt_id (𝕜 := ℝ) (0 : Space)).const_smul (Resolution.SplitScale.gap p x)).const_add x

theorem lift {L : Space →L[ℝ] State} (live : q i ≠ 0) (z : Vanishing p q i x)
    (ne : FoldSection.col p q i b x ≠ 0) (kernel : Null p q i x u)
    (h : HasFDerivAt (testAt p q i b ∘ point p x) L 0) : L u = 0 := by
  obtain ⟨_,_,control⟩ := FoldControl.uniform
  have cert := control z.1 live
  have dp := (diff p x).differentiableAt
  have cont : Tendsto (point p x) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,base] using dp.continuousAt
  have off : ∀ᶠ v in 𝓝 0, ∀ j, point p x v ≠ p j :=
    eventually_all.mpr fun j => cont.eventually (continuousAt_id.eventually_ne (z.1 j))
  have nz := cont.eventually ((FoldLift.smooth z.1 q i b).continuousAt.eventually_ne ne)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have eq : (fun v => ((testAt p q i b ∘ point p x) v).1) =ᶠ[𝓝 0] fun _ => 0 :=
      nz.mono fun _ hv => first_eq hv
    have same := h.fst.unique ((hasFDerivAt_const (0:ℝ) (0:Space)).congr_of_eventuallyEq eq)
    exact DFunLike.congr_fun same u
  · ext a
    have da : DifferentiableAt ℝ (up p i ∘ point p x) 0 :=
      DifferentiableAt.comp 0 (by rw [base]; exact smooth_up z.1 i) dp
    have zf : value p q i x a 0 = 0 := by rw [value,base]; exact z.2.1 a
    have proj := (EuclideanSpace.proj a : Space →L[ℝ] ℝ).hasFDerivAt.comp 0 h.snd.fst
    exact factor proj (off.mono fun _ hv => second_eq hv q i b a)
      da (cert.force a).diff zf (kernel.1 a)
  ext a
  have da : DifferentiableAt ℝ (tilt p q i b a ∘ point p x) 0 :=
    DifferentiableAt.comp 0 (by rw [base]; exact smooth_tilt z.1 ne a) dp
  have zd : volume p q i x 0 = 0 := by rw [volume,entries,base]; exact z.2.2
  have proj := (EuclideanSpace.proj a : Space →L[ℝ] ℝ).hasFDerivAt.comp 0 h.snd.snd
  exact factor proj (off.mono fun _ hv => third_eq hv q i b a)
    da cert.det.diff zd kernel.2

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldNull
