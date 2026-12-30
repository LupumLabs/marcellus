import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteApproach
import Max.Hypotheses.PolyMax.SignSpread.Pole

/-! # A moving receiver still gives a single pole outlet

Use the signed square root of the disappearing strength and the
whole strength vector as independent arguments of the local implicit
equation. Thus the background is allowed to change during the merge.
At the pole the nonzero rest field and the identity spatial derivative
give local uniqueness for all sufficiently late times.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOutlet

open Electrostatics Conditioned.WeakSite SignSpread Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n} {x : Space}

def recover (p : Fin n → Space) (i : Fin n) (a : ℝ × (Fin n → ℝ)) (y : Space) :=
  Pole.equation p a.2 i a.1 (y - p i)

theorem rest (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    Pole.bg p q i (x-p i) =
      ∑ j ∈ Finset.univ.erase i, (q j / dist x (p j)^3) • (x - p j) := by
  rw [Pole.bg,add_sub_cancel]

theorem balance (h : Equilibrium p q x) (i : Fin n) :
    source (q i) (x-p i) = -Pole.bg p q i (x-p i) := by
  rw [eq_neg_iff_add_eq_zero,source,rest,← dist_eq_norm]
  have eq := h.2
  rw [field,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at eq
  exact eq

theorem solves (h : Equilibrium p q x) (active : q i ≠ 0) :
    recover p i (Pole.sigma (q i),q) x = 0 := by
  rw [recover,Pole.equation,← Pole.recover,← balance h,
    inverse_source active (sub_ne_zero.mpr (h.1 i)),sub_self]

private theorem residual (clear : field p Q (p i) ≠ 0) : Pole.bg p Q i (p i - p i) ≠ 0 := by
  rw [rest]
  rw [field,← Finset.add_sum_erase _ _ (Finset.mem_univ i),sub_self,smul_zero,
    zero_add] at clear
  exact clear

theorem smooth (hp : Function.Injective p) (clear : field p Q (p i) ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (recover p i)) ((0,Q),p i) := by
  let A := (ℝ × (Fin n → ℝ)) × Space
  let u : A := ((0,Q),p i)
  let g (z : A) := -Pole.bg p z.1.2 i (z.2-p i)
  have cg : ContDiffAt ℝ 1 g u := by
    apply ContDiffAt.neg
    simp only [rest]
    apply ContDiffAt.sum
    intro k hk
    have off : u.2 ≠ p k := hp.ne (Finset.mem_erase.mp hk).1.symm
    have cq : ContDiffAt ℝ 1 (fun z : A => z.1.2 k) u := by fun_prop
    have d : ContDiffAt ℝ 1 (fun z : A => dist z.2 (p k)) u :=
      contDiffAt_snd.dist ℝ contDiffAt_const off
    exact (cq.div (d.pow 3) (pow_ne_zero _ (dist_ne_zero.mpr off))).smul
      (contDiffAt_snd.sub contDiffAt_const)
  have ne : g u ≠ 0 := neg_ne_zero.mpr (residual clear)
  have h : ContDiffAt ℝ 1 (fun z : A => |(1:ℝ)| / ‖g z‖) u :=
    contDiffAt_const.div (cg.norm ℝ ne) (norm_ne_zero_iff.mpr ne)
  have pos : 0 < |(1:ℝ)| / ‖g u‖ := div_pos (by simp) (norm_pos_iff.mpr ne)
  have ca : ContDiffAt ℝ 1 (fun z : A => z.1.1) u := by fun_prop
  exact (contDiffAt_snd.sub contDiffAt_const).sub
    (ca.smul ((((h.sqrt pos.ne').pow 3).div_const _).smul cg))

theorem graph (hp : Function.Injective p) (clear : field p Q (p i) ≠ 0) :
    ∃ U ∈ 𝓝 (p i), ∀ᶠ a : ℝ × (Fin n → ℝ) in 𝓝 (0,Q),
      {y ∈ U | recover p i a y = 0}.encard ≤ 1 := by
  have eq : recover p i (0,Q) = fun y => y - p i := by
    funext y
    simp [recover,Pole.equation]
  have zero : recover p i (0,Q) (p i) = 0 := by simp [eq]
  have bij : Function.Bijective (fderiv ℝ (recover p i (0,Q)) (p i)) := by
    rw [eq]
    erw [((hasFDerivAt_id (𝕜 := ℝ) (p i)).sub_const (p i)).fderiv]
    exact Function.bijective_id
  obtain ⟨g,_,_,_,uniq⟩ := JetPersistence.persistence_unique_at (smooth hp clear) zero bij
  obtain ⟨V,hv,U,hu,sub⟩ := mem_nhds_prod_iff.mp uniq
  refine ⟨U,hu,?_⟩
  filter_upwards [hv] with a ha
  apply encard_le_one_iff.mpr
  intro y z hy hz
  exact ((sub (a := (a,y)) ⟨ha,hy.1⟩).mp hy.2).symm.trans
    ((sub (a := (a,z)) ⟨ha,hz.1⟩).mp hz.2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOutlet
