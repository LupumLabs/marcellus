import Max.Hypotheses.PolyMax.Sheet.Relative.Graph
import Max.Hypotheses.PolyMax.Sheet.Soft.Local

/-! # Differential along the relative-distance graph

Spatial projection recovers every tangent vector. Along the graph, all
rows except the three force rows vanish identically. At a zero, the
differential of the common denominator makes no contribution.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Relative

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Signs n} {t : ℝ} {x : Space}

/-- Spatial projection omitting the squared-norm coordinate. -/
def project (j : Fin n) : Point j →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun z := WithLp.toLp 2 fun k => z.1 (some k)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

/-- Place three coordinates in the force rows and set all other rows to zero. -/
def embed (j : Fin n) : Space →L[ℝ] (Spatial ⊕ Ratio j → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun x := Sum.elim (fun a => a.elim 0 (fun k => x k)) (fun _ => 0)
    map_add' := by
      intro a b
      funext i
      rcases i with (_ | k) | i <;> simp
    map_smul' := by
      intro a b
      funext i
      rcases i with (_ | k) | i <;> simp }

theorem embed_injective (j : Fin n) : Function.Injective (embed j) := by
  intro x y eq
  ext k
  exact congrFun eq (.inl (some k))

theorem differentiable_system (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    Differentiable ℝ (system p q j t) := by
  have hd (i : Fin n) : Differentiable ℝ (fun z => D p j t z i) := by
    unfold D
    fun_prop
  have hv (i : Fin n) : Differentiable ℝ (fun z => v j z i) := by
    by_cases h : i = j
    · simp only [v, dif_pos h]
      exact differentiable_const _
    simp only [v,dif_neg h]
    fun_prop
  apply differentiable_pi.mpr
  rintro ((_ | k) | i)
  · simp only [system_norm]
    fun_prop
  · simp only [system_force]
    fun_prop
  · simp only [system_ratio]
    fun_prop

private theorem smooth_radial (ht : 0 < t) (p : Fin n → Space) (x : Space) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y => Real.sqrt (Soft.square p t y i)) x := by
  have sq : ContDiffAt ℝ 1 (fun y => Soft.square p t y i) x :=
    (Soft.smooth_square p i).comp x (f := fun y => (t,y))
      (contDiffAt_const.prodMk contDiffAt_id)
  exact sq.sqrt (Soft.square_pos p ht.ne' x i).ne'

theorem differentiable_lift (ht : 0 < t) (p : Fin n → Space) (j : Fin n)
    (s : Signs n) (x : Space) : DifferentiableAt ℝ (lift p j t s) x := by
  unfold lift
  apply DifferentiableAt.prodMk
  · refine differentiableAt_pi.mpr ?_
    rintro (_ | k)
    · exact ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).differentiableAt
    exact (EuclideanSpace.proj k : Space →L[ℝ] ℝ).differentiableAt
  · refine differentiableAt_pi.mpr fun i => ?_
    let r (k : Fin n) (y : Space) := Real.sqrt (Soft.square p t y k)
    have nz : r i.val x ≠ 0 := (radial_pos ht p x i.val).ne'
    have hd (k) : ContDiffAt ℝ 1 (r k) x := smooth_radial ht p x k
    have num : ContDiffAt ℝ 1 (fun y => polarity (s i.val) * r j y) x :=
      contDiffAt_const.mul (hd j)
    exact (num.div (hd i.val) nz).differentiableAt one_ne_zero

theorem project_tangent (ht : 0 < t) (p : Fin n → Space) (j : Fin n)
    (s : Signs n) (x u : Space) :
    project j (fderiv ℝ (lift p j t s) x u) = u := by
  have eq : project j ∘ lift p j t s = id := by
    funext x
    ext k
    rfl
  have d := (project j).hasFDerivAt.comp x (differentiable_lift ht p j s x).hasFDerivAt
  rw [eq] at d
  exact DFunLike.congr_fun (d.unique (hasFDerivAt_id x)) u

private theorem graph (ht : 0 < t) (hs : s j = true) (p : Fin n → Space) (q : Fin n → ℝ) :
    system p q j t ∘ lift p j t s =
      embed j ∘ ((fun x => Real.sqrt (Soft.square p t x j) ^ 3) •
        Soft.soft p (charges q s) j t) := by
  funext x a
  rcases a with (_ | k) | i
  · exact graph_norm _ _ _ _ _ _
  · exact graph_force ht hs p q x k
  · exact graph_ratio ht _ _ _ _ i

theorem tangent (ht : 0 < t) (hs : s j = true) (root : Soft.soft p (charges q s) j t x = 0)
    (u : Space) :
    fderiv ℝ (system p q j t) (lift p j t s x) (fderiv ℝ (lift p j t s) x u) =
      embed j ((Real.sqrt (Soft.square p t x j) ^ 3) •
        fderiv ℝ (Soft.soft p (charges q s) j t) x u) := by
  have left := ((differentiable_system p q j t _).hasFDerivAt).comp x
    (differentiable_lift ht p j s x).hasFDerivAt
  rw [graph ht hs] at left
  have scaled := (((smooth_radial ht p x j).pow 3).differentiableAt one_ne_zero).hasFDerivAt.smul
    (Soft.differentiable p (charges q s) j ht.ne' x).hasFDerivAt
  rw [root,ContinuousLinearMap.smulRight_zero,add_zero] at scaled
  have right := (embed j).hasFDerivAt.comp x scaled
  exact DFunLike.congr_fun (left.unique right) u

end
end Max.Hypotheses.PolyMax.Sheet.Relative
