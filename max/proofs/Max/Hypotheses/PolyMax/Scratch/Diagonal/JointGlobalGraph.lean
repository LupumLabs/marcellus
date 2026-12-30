import Max.Hypotheses.PolyMax.Bidegree
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalSmooth

/-! # Regularity passes to an auxiliary scalar graph

The distinguished equation is a nonvanishing multiple of the
displacement from the graph. On the graph the remaining equations
are a nonvanishing multiple of the spatial equations. These two
identities are needed only locally.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalGraph

open Electrostatics Filter Topology
set_option autoImplicit false
noncomputable section

abbrev Z := Bidegree.Point (Fin 3) Unit
abbrev Y := Option (Fin 3) → ℝ

def read : Z →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun z := WithLp.toLp 2 z.1
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def graph (r : Space → ℝ) (x : Space) : Z := (x.ofLp,fun _ => r x)

def axis : Y →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap {
    toFun y := (0,fun _ => y none)
    map_add' := by intro a b; ext i <;> simp
    map_smul' := by intro a b; ext i <;> simp }

def row : Space →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun x i := i.elim 0 fun k => x k
    map_add' := by intro a b; ext i; cases i <;> simp
    map_smul' := by intro a b; ext i; cases i <;> simp }

variable {r : Space → ℝ} {F : Z → Y} {x : Space} {a : Z → ℝ} {v : Z}
  {b : Space → ℝ} {g : Space → Space}

theorem recover (r : Space → ℝ) (x : Space) : read (graph r x) = x := rfl

theorem inj (r : Space → ℝ) : Function.Injective (graph r) :=
  Function.LeftInverse.injective (recover r)

theorem diff (dr : DifferentiableAt ℝ r x) : DifferentiableAt ℝ (graph r) x := by
  refine DifferentiableAt.prodMk (differentiableAt_pi.mpr fun i => ?_)
    (differentiableAt_pi.mpr fun _ => dr)
  exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiableAt

theorem tangent (dr : DifferentiableAt ℝ r x) (df : DifferentiableAt ℝ F (graph r x))
    (da : DifferentiableAt ℝ a (graph r x)) (nz : a (graph r x) ≠ 0)
    (split : ∀ᶠ z in 𝓝 (graph r x), a z • (z - graph r (read z)) = axis (F z))
    (kill : fderiv ℝ F (graph r x) v = 0) :
    v = fderiv ℝ (graph r) x (read v) := by
  have d := (diff dr).hasFDerivAt.comp (graph r x) read.hasFDerivAt
  have h := da.hasFDerivAt.fun_smul ((hasFDerivAt_id (graph r x)).fun_sub d)
  have zero : id (graph r x) - (graph r ∘ read) (graph r x) = 0 := sub_self _
  rw [zero,ContinuousLinearMap.smulRight_zero,add_zero] at h
  have eq := (h.congr_of_eventuallyEq (Filter.EventuallyEq.symm split)).unique
    (axis.hasFDerivAt.comp _ df.hasFDerivAt)
  have step := DFunLike.congr_fun eq v
  simp only [smul_apply,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    kill,map_zero,smul_eq_zero,nz,false_or,sub_eq_zero] at step
  exact step

theorem simple (dr : DifferentiableAt ℝ r x) (df : DifferentiableAt ℝ F (graph r x))
    (da : DifferentiableAt ℝ a (graph r x)) (za : a (graph r x) ≠ 0)
    (split : ∀ᶠ z in 𝓝 (graph r x), a z • (z - graph r (read z)) = axis (F z))
    (db : DifferentiableAt ℝ b x) (zb : b x ≠ 0)
    (eq : ∀ᶠ y in 𝓝 x, F (graph r y) = row (b y • g y))
    (dg : DifferentiableAt ℝ g x) (root : g x = 0)
    (reg : Function.Bijective (fderiv ℝ g x)) :
    Function.Bijective (fderiv ℝ F (graph r x)) := by
  have h := db.hasFDerivAt.fun_smul dg.hasFDerivAt
  rw [root,ContinuousLinearMap.smulRight_zero,add_zero] at h
  have left := df.hasFDerivAt.comp x (diff dr).hasFDerivAt
  have right := row.hasFDerivAt.comp x h
  have same := (left.congr_of_eventuallyEq (Filter.EventuallyEq.symm eq)).unique right
  have kernel : Function.Injective (fderiv ℝ F (graph r x)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro u hu
    have h := tangent dr df da za split hu
    have id := DFunLike.congr_fun same (read u)
    simp only [ContinuousLinearMap.comp_apply,← h,hu] at id
    have zero : b x • (fderiv ℝ g x (read u)) = 0 := by
      ext k
      exact congrFun id.symm (some k)
    have vanish := (smul_eq_zero.mp zero).resolve_left zb
    have base := reg.1 (vanish.trans (map_zero _).symm)
    rwa [base,map_zero] at h
  refine ⟨kernel,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ F (graph r x)).toLinearMap) ?_).mp kernel⟩
  simp [Z,Bidegree.Point,Y,Module.finrank_prod]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalGraph
