import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallDegree
import Max.Hypotheses.PolyMax.Bidegree

/-! # Regular fiber bound on the graph of squared radius

Use one quadratic equation for the graph. Each squared distance is
affine in these four variables. The regularity needed by the Bézout
bound passes from the restricted spatial map to the graph system.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallLift

open Electrostatics Bidegree JointWallDegree
set_option autoImplicit false
noncomputable section

abbrev Idx := Option (Fin 3)
abbrev Z := Point Idx Empty
abbrev Y := Idx → ℝ
abbrev Block (d : ℕ) := level Idx Empty (d,0)

def graph (x : Space) : Z := (fun i => i.elim (‖x‖^2) fun k => x k,0)

def read : Z →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun z := WithLp.toLp 2 fun k => z.1 (some k)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def axis : Y →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap {
    toFun z := (fun i => i.elim (z none) (fun _ => 0),0)
    map_add' := by intro a b; ext i <;> cases i <;> simp
    map_smul' := by intro a b; ext i <;> cases i <;> simp }

def row : Space →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun x i := i.elim 0 fun k => x k
    map_add' := by intro a b; ext i; cases i <;> simp
    map_smul' := by intro a b; ext i; cases i <;> simp }

theorem graph_smooth : ContDiff ℝ 2 graph := by
  refine ContDiff.prodMk (contDiff_pi.mpr ?_) contDiff_const
  rintro (_|k)
  · exact contDiff_id.norm_sq ℝ
  exact (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff

theorem recover (x : Space) : read (graph x) = x := rfl

theorem graph_inj : Function.Injective graph := Function.LeftInverse.injective recover

def system (P : Z → Fin 3 → ℝ) (b : Space) (z : Z) : Y :=
  fun i => i.elim (z.1 none - ∑ k : Fin 3, z.1 (some k)^2) fun k => P z k - b k

def degrees (d : ℕ) (i : Idx) : Degree := (i.elim 2 (fun _ => d),0)

variable {g : Space → Space} {P : Z → Fin 3 → ℝ} {d : ℕ}

theorem degree (small : ∀ k, (fun z => P z k) ∈ Block d) (b : Space) (i : Idx) :
    (fun z => system P b z i) ∈ level Idx Empty (degrees d i) := by
  rcases i with _|k
  · refine (Block 2).sub_mem (Bidegree.mono (a := (1,0)) (by decide) (left_mem none)) ?_
    change (fun z : Z => ∑ k : Fin 3, z.1 (some k)^2) ∈ Block 2
    have sq (k : Fin 3) (_ : k ∈ Finset.univ) :
        (fun z : Z => z.1 (some k)^2) ∈ Block 2 := by
      have h := Bidegree.pow (left_mem (β := Empty) (α := Idx) (some k)) 2
      rw [show 2 • ((1,0) : Degree) = (2,0) by decide] at h
      exact h
    convert (Block 2).sum_mem sq using 1
    ext z
    rw [Finset.sum_apply]
  exact (Block d).sub_mem (small k) (constant _ _)

theorem cost (d : ℕ) : budget (degrees d) (Fintype.card Idx) = 2*d^3 := by
  rw [budget,Fintype.prod_option]
  simp only [Idx,Fintype.card_option,Fintype.card_fin,degrees,Option.elim_none,
    Option.elim_some,factor,map_zero,add_zero,Finset.prod_const,Finset.card_univ,mul_pow]
  rw [show Polynomial.C 2 * Polynomial.X * (Polynomial.C d ^ 3 * Polynomial.X ^ 3) =
    Polynomial.C (2*d^3) * Polynomial.X ^ 4 by rw [map_mul,map_pow]; ring]
  rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl]

theorem square (x : Space) : ‖x‖^2 = ∑ k : Fin 3, x k ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem along (eq : ∀ x k, P (graph x) k = g x k) (b : Space) :
    system P b ∘ graph = row ∘ (fun x => g x - b) := by
  ext x i
  rcases i with _|k
  · change ‖x‖^2 - ∑ k : Fin 3, x k ^ 2 = 0
    rw [square,sub_self]
  exact congrArg (· - b k) (eq x k)

theorem decompose (P : Z → Fin 3 → ℝ) (b : Space) :
    (graph ∘ read) + (axis ∘ system P b) = id := by
  funext z
  apply Prod.ext
  · ext i
    rcases i with _|k
    · change ‖read z‖^2 + (z.1 none - ∑ k : Fin 3, z.1 (some k)^2) = z.1 none
      rw [square]
      exact add_sub_cancel _ _
    exact add_zero _
  exact Subsingleton.elim ..

theorem simple (small : ∀ k, (fun z => P z k) ∈ Block d)
    (eq : ∀ x k, P (graph x) k = g x k) (smooth : Differentiable ℝ g) (b x : Space)
    (reg : Function.Bijective (fderiv ℝ g x)) :
    Function.Bijective (fderiv ℝ (system P b) (graph x)) := by
  have h := (show ContDiff ℝ 1 (system P b) from
    contDiff_pi.mpr fun i => Bidegree.smooth (degree small b i)).differentiable one_ne_zero
  have gh := graph_smooth.differentiable (by norm_num)
  have split := ((gh (read (graph x))).hasFDerivAt.comp (graph x) read.hasFDerivAt).add
    (axis.hasFDerivAt.comp (graph x) (h (graph x)).hasFDerivAt)
  rw [decompose,recover] at split
  have left := (h (graph x)).hasFDerivAt.comp x (gh x).hasFDerivAt
  rw [along eq b] at left
  have right := row.hasFDerivAt.comp x ((smooth x).sub_const b).hasFDerivAt
  rw [fderiv_sub_const] at right
  have inj : Function.Injective (fderiv ℝ (system P b) (graph x)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro u hu
    have lift := DFunLike.congr_fun (split.unique (hasFDerivAt_id (graph x))) u
    simp only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,hu,map_zero,add_zero] at lift
    have prod := DFunLike.congr_fun (left.unique right) (read u)
    simp only [ContinuousLinearMap.comp_apply,lift,hu] at prod
    have zero : fderiv ℝ g x (read u) = 0 := by
      ext k
      exact congrFun prod.symm (some k)
    have low : read u = 0 := reg.1 (zero.trans (map_zero _).symm)
    rw [low,map_zero] at lift
    exact lift.symm
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (system P b) (graph x)).toLinearMap) ?_).mp inj⟩
  simp [Z,Point,Y,Module.finrank_prod]

theorem cap (small : ∀ k, (fun z => P z k) ∈ Block d)
    (eq : ∀ x k, P (graph x) k = g x k) (smooth : Differentiable ℝ g) :
    Cap g (2*d^3) := by
  intro b t good
  have h := Bidegree.bound (F := system P b) (x := fun x : t => graph x.val)
    (degrees d) (by simp) (degree small b)
    (graph_inj.comp Subtype.val_injective) (fun x => by
      simpa only [Function.comp_apply,(good x.val x.property).1,sub_self,map_zero] using
        congrFun (along eq b) x.val)
    (fun x => simple small eq smooth b _ (good x.val x.property).2)
  rwa [Fintype.card_coe,cost] at h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallLift
