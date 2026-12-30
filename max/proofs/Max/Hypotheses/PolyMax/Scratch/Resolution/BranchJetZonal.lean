import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMeasure
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatModel

/-! # A physical quartic primitive with a bad equatorial test

The four sites ±e₂, ±2e₂ have charges −16/3, −16/3, 128/3, 128/3.
At zero the field vanishes through order two. Its third-order primitive
is 35z⁴−30z²‖x‖²+3‖x‖⁴, obtained from the actual Coulomb derivatives.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetZonal

open MvPolynomial Finset Electrostatics BranchJetPrimitive BranchJetTensor
open HeightAdaptivePower HeightAdaptiveExtract HeightAdaptiveOrder
open BranchFlatModel (label basis offset)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {a : Fin n → Space} {c u : Space}

theorem radial_form [NeZero n] (away : ∀ i, c ≠ a i) (q : Fin n → ℝ)
    (k : ℕ) (one : ‖u‖ = 1) :
    eval u (form a q c 1 k) = -radial (direction a c) (weight a q c 1 k) (k+1) u := by
  obtain ⟨F,rfl⟩ := Angular.Frame.through one
  have line : HeightAdaptiveAxial.curve a q c F.u = HeightAdaptiveLine.line a q c F.u F := by
    funext t
    exact real_inner_comm _ _
  have eq := angular away one q 1 k
  rw [coefficient,line,← HeightAdaptiveLine.derivative away,
    ← HeightAdaptiveVector.component away,PiLp.inner_apply] at eq
  simp only [Real.inner_apply,HeightAdaptiveVector.vector] at eq
  simp only [form,map_mul,eval_C,map_sum,eval_X,physical away]
  rw [eq]
  field_simp

theorem polar (v : Space) : ∃ e : Space, ‖e‖ = 1 ∧ v = ‖v‖ • e := by
  by_cases z : v = 0
  · exact ⟨basis 2,BranchFlatModel.unit _,by simp [z]⟩
  exact ⟨NormedSpace.normalize v,NormedSpace.norm_normalize z,
    (NormedSpace.norm_smul_normalize v).symm⟩

def p (i : Fin 4) := BranchFlatModel.p (label (2,i))
def q : Fin 4 → ℝ := ![-16/3,-16/3,128/3,128/3]

theorem distinct : Function.Injective p := fun _ _ eq =>
  congrArg Prod.snd (label.injective (BranchFlatModel.distinct eq))

theorem active (i : Fin 4) : q i ≠ 0 := by fin_cases i <;> norm_num [q]

theorem off (i : Fin 4) : 0 ≠ p i := BranchFlatModel.off _

theorem distance (i : Fin 4) : dist 0 (p i) = |offset i| := BranchFlatModel.distance 2 i
theorem move (i : Fin 4) : 0-p i = offset i • basis 2 := BranchFlatModel.displacement 2 i

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

theorem root : Equilibrium p q 0 := by
  refine ⟨off,?_⟩
  simp only [field,Electrostatics.weight,distance,move]
  norm_num [q,Fin.sum_univ_four,offset,smul_smul]

theorem direction_eq (i : Fin 4) : direction p 0 i = (|offset i|⁻¹ * offset i) • basis 2 := by
  rw [direction,NormedSpace.normalize,← dist_eq_norm,distance,move,smul_smul]

theorem test (one : ‖u‖ = 1) :
    eval u (form p q 0 1 1) = 0 ∧ eval u (form p q 0 1 2) = 0 ∧
    eval u (form p q 0 1 3) = 35*(u 2)^4 - 30*(u 2)^2 + 3 := by
  simp only [radial_form off q _ one,radial,HeightAdaptivePower.weight,direction_eq,distance,
    real_inner_smul_left]
  norm_num [q,offset,basis,Fin.sum_univ_four,poly,EuclideanSpace.inner_single_left]
  constructor <;> ring

theorem vanished (h : k = 1 ∨ k = 2) : form p q 0 1 k = 0 := by
  apply MvPolynomial.funext
  intro x
  let v : Space := WithLp.toLp 2 x
  obtain ⟨e,one,eq⟩ := polar v
  have z : eval e (form p q 0 1 k) = 0 := by
    rcases h with rfl | rfl
    · exact (test one).1
    exact (test one).2.1
  have sub : x = ‖v‖ • e.ofLp := congrArg WithLp.ofLp eq
  rw [sub,BranchFormShear.scale (BranchJetPrimitive.homogeneous ..),z,mul_zero,map_zero]

theorem formula (v : Space) : eval v (form p q 0 1 3) =
    35*(v 2)^4-30*(v 2)^2*‖v‖^2+3*‖v‖^4 := by
  obtain ⟨e,one,eq⟩ := polar v
  have sub : v.ofLp = ‖v‖ • e.ofLp := congrArg WithLp.ofLp eq
  change eval v.ofLp _ = _
  rw [sub,BranchFormShear.scale (BranchJetPrimitive.homogeneous ..),(test one).2.2]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetZonal
