import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Tests

/-! # Vanishing in the affine chart forces a circle

If a particular squared distance takes infinitely many values, it
can tend to zero on the complex sheet without projective rescaling.
Every gap in the corresponding contact section then tends to zero
at the same scale. Closedness of a finite-dimensional trace space
gives an exact common affine zero, ruling out collinear sections.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Resonance

open Freezing EuclideanGeometry Filter Topology Set MvPolynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι → Space} {q : ι → ℝ}
  {A : Finset ι} {j : ι}

variable (e : OrthonormalBasis κ ℝ Space)

private def trace (p : ι → Space) (A : Finset ι) :
    (Key κ → ℂ) →ₗ[ℂ] ℂ × (A → ℂ) where
  toFun r := (r none,fun i => gap e r (p i))
  map_add' r s := by
    refine Prod.ext rfl ?_
    funext i
    simp only [gap,Pi.add_apply,Prod.snd_add,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' a r := Prod.ext rfl (funext fun i => gap_smul e r (p i) a)

omit [Fintype ι] in
private theorem sphere_of_trace {R : ℕ → Key κ → ℂ}
    (unit : ∀ n, R n none = 1)
    (lim : ∀ i ∈ A, Tendsto (fun n => gap e (R n) (p i)) atTop (𝓝 0)) :
    Cospherical (p '' (A : Set ι)) := by
  rcases A.eq_empty_or_nonempty with empty|⟨i,hi⟩
  · simp [empty,cospherical_empty]
  have hit : ((1 : ℂ), (0 : A → ℂ)) ∈ LinearMap.range (trace e p A) := by
    apply (LinearMap.range (trace e p A)).closed_of_finiteDimensional.mem_of_tendsto
      (f := fun n => trace e p A (R n)) (b := atTop)
    · have h₁ : Tendsto (fun n => R n none) atTop (𝓝 1) := by
        simp only [unit]; exact tendsto_const_nhds
      exact h₁.prodMk_nhds (tendsto_pi_nhds.mpr fun k => lim k k.property)
    exact Eventually.of_forall fun n => ⟨_,rfl⟩
  obtain ⟨r,eq⟩ := hit
  have a : r none = 1 := congrArg Prod.fst eq
  let c := ∑ k, (r (some (some k))).re • e k
  have rad (k) (hk : k ∈ A) : dist (p k) c ^2 = ‖c‖^2 - (r (some none)).re := by
    have h : gap e r (p k) = 0 := congrFun (congrArg Prod.snd eq) ⟨k,hk⟩
    have eq' : ‖p k‖^2 + (r (some none)).re - 2 * ⟪c,p k⟫ = 0 := by
      simpa [gap,a,c,sum_inner,real_inner_smul_left,Complex.re_sum,-Complex.ofReal_pow]
        using congrArg Complex.re h
    rw [dist_comm,dist_eq_norm,norm_sub_sq_real]
    linarith
  refine ⟨c,dist (p i) c,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((rad _ hk).trans (rad _ hi).symm)

omit [Fintype ι] in
private theorem genuine (hp : Function.Injective p) (four : 4 ≤ A.card) (r : Round p A)
    (s : Cospherical (p '' (A : Set ι))) : Concyclic (p '' (A : Set ι)) := by
  rcases r with line|circle
  · obtain ⟨i,hi,k,hk,l,hl,ik,il,kl⟩ := Finset.two_lt_card.mp (by omega : 2 < A.card)
    have ai := s.affineIndependent_of_mem_of_ne (mem_image_of_mem p hi)
      (mem_image_of_mem p hk) (mem_image_of_mem p hl) (hp.ne ik) (hp.ne il) (hp.ne kl)
    exact False.elim (affineIndependent_iff_not_collinear_set.mp ai (line.subset
      (by simp [insert_subset_iff,mem_image_of_mem p hi,mem_image_of_mem p hk,
        mem_image_of_mem p hl])))
  exact circle

private theorem contact {r : ℕ → Key κ → ℂ} {u : ℕ → ι → ℂ}
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sol : ∀ n, Sheet e p q (r n) (u n))
    (lim : Tendsto (fun n => gap e (r n) (p j)) atTop (𝓝 0)) :
    ∃ A, j ∈ A ∧ ChargedRound p q A ∧ Concyclic (p '' (A : Set ι)) := by
  classical
  haveI : Nonempty ι := ⟨j⟩
  choose a Z na seq nz using fun n => (sol n).normalize hq
  let R (n) := a n • r n
  have ne (n) (i) : gap e (R n) (p i) ≠ 0 := by
    rw [show R n = a n • r n from rfl,gap_smul]
    exact mul_ne_zero (na n) ((sol n).ne hq i)
  obtain ⟨φ,y,z,inc,hr,hz,state⟩ := State.extract (R := R) seq
  have zero : gap e y (p j) = 0 := by
    have small := (hr.apply_nhds none).mul (lim.comp inc.tendsto_atTop)
    rw [mul_zero] at small
    have conv : Tendsto (fun n => gap e (R (φ n)) (p j)) atTop (𝓝 (gap e y (p j))) :=
      (show Continuous (fun v => gap e v (p j)) by unfold gap; fun_prop).continuousAt.tendsto.comp hr
    apply tendsto_nhds_unique conv
    exact small.congr' (Eventually.of_forall fun n => by
      simp only [R,Function.comp_apply,Pi.smul_apply,smul_eq_mul,(sol _).1.unit,mul_one,gap_smul])
  let A := Finset.univ.filter fun i => gap e y (p i) = 0
  have mem (i) : i ∈ A ↔ gap e y (p i) = 0 := by simp [A]
  have hj := (mem j).mpr zero
  obtain ⟨charged,active⟩ := state.charged hp hq (fun n => seq (φ n)) (fun n => nz (φ n))
    (fun n => ne (φ n)) hz mem ⟨j,hj⟩
  refine ⟨A,hj,charged,genuine hp charged.four charged.round
    (sphere_of_trace e (R := r ∘ φ) (fun n => (sol _).1.unit) ?_)⟩
  intro i hi
  have den := mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hq j)))
    (pow_ne_zero 2 (active i hi))
  have rat := (((hz.apply_nhds j).pow 2).const_mul ((q i : ℂ)^2)).div
    (((hz.apply_nhds i).pow 2).const_mul ((q j : ℂ)^2)) den
  have small := rat.mul (lim.comp inc.tendsto_atTop)
  rw [mul_zero] at small
  apply small.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,Pi.div_apply]
  rw [← (seq (φ n)).ratio hq (nz _) (ne _ j),gap_smul,gap_smul,
    mul_div_mul_left _ _ (na _),div_mul_cancel₀ _ ((sol _).ne hq j)]

/-- A varying complex distance on the affine chart detects an actual
charged circle through the marked site, even if there are many rich lines. -/
theorem circle_of_infinite_gap (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | ∃ r u, Sheet e p q r u ∧ gap e r (p j) = x}.Infinite) :
    ∃ A, j ∈ A ∧ ChargedRound p q A ∧ Concyclic (p '' (A : Set ι)) := by
  have many : {x | ∃ r u, Lift e p (fun i => (q i : ℂ)^2) 2 3 r u ∧
      Cuts p True True r u ∧ gap e r (p j) = x}.Infinite := by
    simpa only [Sheet,and_assoc,Set.Infinite] using inf
  have cof := projective_test_cofinite e (distance e (p j)) 1 (fun r _ => gap e r (p j))
    (fun r u _ _ => by rw [map_one,eval_distance,div_one]; exact ⟨one_ne_zero,rfl⟩) many
  have step (n : ℕ) : ∃ r u, Sheet e p q r u ∧ ‖gap e r (p j)‖ < 1 / (n + 1 : ℝ) := by
    obtain ⟨x,hx,out⟩ := (infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds _
      (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))).exists_notMem_finite cof
    rw [Metric.mem_ball,dist_zero_right] at hx
    obtain ⟨r,u,lift,cuts,rfl⟩ := Set.notMem_compl_iff.mp out
    exact ⟨r,u,⟨lift,cuts⟩,hx⟩
  choose r u sol small using step
  refine contact e hp hq sol (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (small n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end
end Max.Hypotheses.PolyMax.MarkedSite.Resonance
