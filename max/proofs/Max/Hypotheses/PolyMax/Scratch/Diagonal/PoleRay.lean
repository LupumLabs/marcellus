import Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleCriterion
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Collision

/-! # A genuine mixed pole near every second active site

For distinct labels j and l, approach p_l on the ray away from p_j.
The residue after flipping j has order t^(-6), with leading coefficient
2 q_j q_l^2 / ‖p_l−p_j‖^8. The coefficient is nonzero whenever those
two strengths are active, regardless of all other signs. Only a short
open interval off the sites is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleRay

open Finset Coordinates PoleResidue PoleCriterion Filter Topology
open Collision (approach tends pos)
set_option autoImplicit false
noncomputable section

theorem scale {a : Space} (ha : a ≠ 0) {t : ℝ} (ht : 0 < t) :
    t^3 • atom (t • a) = atom a := by
  have h := norm_pos_iff.mpr ha
  ext i j
  simp only [Matrix.smul_apply,atom,Matrix.of_apply,smul_eq_mul,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht,PiLp.smul_apply]
  field_simp

theorem principal (a : Space) (q : ℝ) :
    q • atom a = (q/‖a‖^3) • 1 + (-3*q/‖a‖^5) • PoleUpdate.outer a := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,atom,
    Matrix.of_apply,PoleUpdate.outer]
  ring

theorem value {a : Space} (ha : a ≠ 0) (q b : ℝ) :
    q / (2*‖a‖^4) * PoleUpdate.gain (b • atom a) ((2:ℝ) • a) =
      2*q*b^2/‖a‖^8 := by
  have h := norm_pos_iff.mpr ha
  rw [principal,PoleUpdate.vector,PoleUpdate.parallel,PoleUpdate.scalar]
  field_simp

variable {I : Type*} {p : I → Space} {q : I → ℝ} {j l : I}

def ray (p : I → Space) (j l : I) (t : ℝ) := p l + t • (p l-p j)

theorem towards (p : I → Space) (j l : I) :
    Tendsto (ray p j l) approach (𝓝 (p l)) := by
  unfold ray
  simpa using (tendsto_const_nhds (x := p l)).add (tends.smul_const (p l-p j))

variable [Fintype I]

theorem off (inj : Function.Injective p) (ne : l ≠ j) :
    ∀ᶠ t in approach, ∀ i, ray p j l t ≠ p i := by
  apply eventually_all.mpr
  intro i
  by_cases e : i = l
  · subst i
    filter_upwards [pos] with t ht
    intro eq
    exact smul_ne_zero ht.ne' (sub_ne_zero.mpr (inj.ne ne))
      (add_left_cancel (eq.trans (add_zero _).symm))
  exact (towards p j l).eventually_ne (inj.ne (Ne.symm e))

variable [DecidableEq I]

theorem rescale (inj : Function.Injective p) (ne : l ≠ j) (q : I → ℝ) :
    Tendsto (fun t => t^3 • background p q j (ray p j l t))
      approach (𝓝 (q l • atom (p l-p j))) := by
  let L (i : I) := if i = l then q l • atom (p l-p j) else 0
  have h (i : I) : Tendsto (fun t => t^3 • (q i • atom (ray p j l t-p i)))
      approach (𝓝 (L i)) := by
    by_cases e : i = l
    · subst i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [pos] with t ht
      rw [ray,add_sub_cancel_left,smul_comm,scale (sub_ne_zero.mpr (inj.ne ne)) ht]
      simp [L]
    have a := (atom_cont (sub_ne_zero.mpr (inj.ne (Ne.symm e)))).tendsto.comp
      ((towards p j l).sub_const (p i))
    simpa only [L,if_neg e,zero_pow (by decide : 3 ≠ 0),zero_smul,Function.comp_def]
      using (tends.pow 3).smul (a.const_smul (q i))
  have whole := tendsto_finsetSum (univ.erase j) (fun i _ => h i)
  simpa only [background,Finset.smul_sum,L,sum_ite_eq',show l ∈ univ.erase j from
      mem_erase.mpr ⟨ne,mem_univ l⟩,if_true]
    using whole

theorem limit (inj : Function.Injective p) (ne : l ≠ j) (q : I → ℝ) :
    Tendsto (fun t => t^6 * residue p q j (ray p j l t))
      approach (𝓝 (2*q j*(q l)^2/‖p l-p j‖^8)) := by
  let a := p l-p j
  have ha : a ≠ 0 := sub_ne_zero.mpr (inj.ne ne)
  have shift := (towards p j l).sub_const (p j)
  have norm := norm_ne_zero_iff.mpr ha
  have f := (tendsto_const_nhds (x := q j)).div ((shift.norm.pow 4).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ norm))
  have g := (rescale inj ne q).prodMk_nhds (shift.const_smul (2:ℝ))
  have b := (PoleUpdate.continuous.continuousAt
    (x := (q l • atom a,(2:ℝ) • a))).tendsto.comp g
  rw [← value ha]
  refine (f.mul b).congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,Pi.div_apply,residue,PoleUpdate.matrix]
  ring

theorem live (inj : Function.Injective p) (ne : l ≠ j) (hj : q j ≠ 0) (hl : q l ≠ 0) :
    ∀ᶠ t in approach, (∀ i, ray p j l t ≠ p i) ∧ residue p q j (ray p j l t) ≠ 0 := by
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne))
  filter_upwards [off inj ne,(limit inj ne q).eventually_ne (by positivity :
    2*q j*(q l)^2/‖p l-p j‖^8 ≠ 0)] with t sites nz
  exact ⟨sites,right_ne_zero_of_mul nz⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleRay
