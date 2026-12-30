import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePlane
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGeneric
import Max.Hypotheses.PolyMax.SignSpread.GenericField

/-! # Equilibrium and three coplanar increments as a square system

The unknowns are the observation and a free, nonzero plane normal.
The last three equations omit the donor multipliers, recovered for
nonzero charges at application time. Rescaling the normal makes
every common zero singular in these six variables.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTriple

open Electrostatics Conditioned.WeakSite Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev State := Space × (Fin 3 → ℝ)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {j : Fin n} {i : Fin 3 ↪ Fin n} {e : Fin 3 → ℝ}

def atom (p : Fin n → Space) (x : Space) (k : Fin n) := source 1 (x-p k)

def test (j : Fin n) (i : Fin 3 ↪ Fin n) (a : Path.P n × State) : State :=
  (∑ k, a.1.2 k • atom a.1.1 a.2.1 k,fun h =>
    ⟪atom a.1.1 a.2.1 j - atom a.1.1 a.2.1 (i h),WithLp.toLp 2 a.2.2⟫)

theorem physical (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    ∑ k, q k • atom p x k = field p q x := by
  simp only [atom,source,smul_smul,field,weight,dist_eq_norm,mul_one_div]

theorem projected (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j k : Fin n) :
    RayPruneProjectionAtom.delta p q x e j k = q k * ⟪atom p x j - atom p x k,e⟫ := by
  simp only [atom,source,RayPruneProjectionAtom.delta,RayPruneProjectionAtom.axial,
    inner_sub_left,real_inner_smul_left,dist_eq_norm,mul_one,div_eq_inv_mul]

theorem smooth (j : Fin n) (i : Fin 3 ↪ Fin n) (q : Fin n → ℝ) (e : Fin 3 → ℝ)
    (off : ∀ k, x ≠ p k) : ContDiffAt ℝ 1 (test j i) ((p,q),x,e) := by
  let a : Path.P n × State := ((p,q),x,e)
  have smoothK (k : Fin n) :
      ContDiffAt ℝ 1 (fun b : Path.P n × State => atom b.1.1 b.2.1 k) a := by
    have d : ContDiffAt ℝ 1 (fun b : Path.P n × State => b.2.1 - b.1.1 k) a := by fun_prop
    exact (contDiffAt_const.div ((d.norm ℝ (sub_ne_zero.mpr (off k))).pow 3)
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off k))))).smul d
  have normal : ContDiffAt ℝ 1 (fun b : Path.P n × State =>
      (WithLp.toLp 2 b.2.2 : Space)) a := by
    rw [contDiffAt_piLp]
    intro k
    exact (show ContDiffAt ℝ 1 (fun b : Path.P n × State => b.2.2 k) a by fun_prop)
  unfold test
  apply ContDiffAt.prodMk
  · apply ContDiffAt.sum
    intro k _
    exact (show ContDiffAt ℝ 1 (fun b : Path.P n × State => b.1.2 k) a by
      fun_prop).smul (smoothK k)
  rw [contDiffAt_pi]
  exact fun h => ((smoothK j).sub (smoothK (i h))).inner ℝ normal

theorem singular (off : ∀ k, x ≠ p k) (ne : e ≠ 0)
    (zero : test j i ((p,q),x,e) = 0) :
    ¬ Function.Injective (fderiv ℝ (fun u => test j i ((p,q),u)) (x,e)) := by
  let f := fun u => test j i ((p,q),u)
  have df : DifferentiableAt ℝ f (x,e) :=
    ((smooth j i q e off).differentiableAt one_ne_zero).comp (x,e)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have line : HasDerivAt (fun t : ℝ => (x,e+t • e)) ((0:Space),e) 0 := by
    simpa using (hasDerivAt_const (x := (0:ℝ)) x).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add e)
  have dz : HasFDerivAt f (fderiv ℝ f (x,e)) (x,e+(0:ℝ) • e) := by
    simpa using df.hasFDerivAt
  have con : f ∘ (fun t : ℝ => (x,e+t • e)) = fun _ => 0 := by
    funext t
    apply Prod.ext
    · have first := congrArg Prod.fst zero
      exact first
    ext k
    have er := congrFun (congrArg Prod.snd zero) k
    change ⟪atom p x j - atom p x (i k),WithLp.toLp 2 e⟫ = 0 at er
    change ⟪atom p x j - atom p x (i k),WithLp.toLp 2 (e+t • e)⟫ = 0
    rw [WithLp.toLp_add,WithLp.toLp_smul,inner_add_right,real_inner_smul_right,er]
    ring
  have d := dz.comp_hasDerivAt 0 line
  rw [con] at d
  intro inj
  have ker := d.unique (hasDerivAt_const (x := (0:ℝ)) (0:State))
  exact ne (congrArg Prod.snd (inj (ker.trans (map_zero _).symm)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTriple
