import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Dual

/-! # Contact extraction on an additional algebraic surface

The cut can be any closed homogeneous polynomial zero set. Projecting
a varying ratio gives arbitrarily small nonzero values. Normalization
and the common scale lemma give a charged contact on that very cut,
containing the numerator site but missing the denominator site.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Electrostatics Freezing Set Filter Topology MvPolynomial

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (e : OrthonormalBasis κ ℝ Space) {p : ι → Space} {q : ι → ℝ}
  {i j : ι} {C : Set (Key κ → ℂ)}

/-- Only the zero set needs to be stable under nonzero complex scaling. -/
structure Cut (C : Set (Key κ → ℂ)) : Prop where
  algebraic : ∃ D : MvPolynomial (Key κ) ℂ, ∀ r, eval r D = 0 ↔ r ∈ C
  closed : IsClosed C
  scale : ∀ a : ℂ, a ≠ 0 → ∀ r ∈ C, a • r ∈ C

private theorem contact (h : Cut C) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {r : ℕ → Key κ → ℂ} {u : ℕ → ι → ℂ}
    (sol : ∀ n, Sheet e p q (r n) (u n)) (cut : ∀ n, r n ∈ C)
    (lim : Tendsto (fun n => gap e (r n) (p i) / gap e (r n) (p j)) atTop (𝓝 0)) :
    ∃ y ∈ C, y ≠ 0 ∧ Null y ∧ ∃ A, ChargedRound p q A ∧ i ∈ A ∧ j ∉ A ∧
      ∀ k, k ∈ A ↔ gap e y (p k) = 0 := by
  classical
  haveI : Nonempty ι := ⟨i⟩
  choose a Z na seq nz using fun n => (sol n).normalize hq
  let R (n) := a n • r n
  have ne (n) (k) : gap e (R n) (p k) ≠ 0 := by
    rw [show R n = a n • r n from rfl,gap_smul]
    exact mul_ne_zero (na n) ((sol n).ne hq k)
  obtain ⟨φ,y,z,inc,hr,hz,state⟩ := State.extract (R := R) seq
  have inC := h.closed.mem_of_tendsto hr
    (Eventually.of_forall fun n => h.scale _ (na (φ n)) _ (cut _))
  have conv (k) : Tendsto (fun n => gap e (R (φ n)) (p k)) atTop (𝓝 (gap e y (p k))) :=
    (show Continuous (fun v => gap e v (p k)) by unfold gap; fun_prop).continuousAt.tendsto.comp hr
  have rat : Tendsto (fun n => gap e (R (φ n)) (p i) / gap e (R (φ n)) (p j)) atTop (𝓝 0) :=
    (lim.comp inc.tendsto_atTop).congr' (Eventually.of_forall fun n => by
      simp only [R,Function.comp_apply,gap_smul,mul_div_mul_left _ _ (na _)])
  have zero : gap e y (p i) = 0 := by
    have small := rat.mul (conv j)
    rw [zero_mul] at small
    exact tendsto_nhds_unique (conv i) (small.congr' (Eventually.of_forall fun n =>
      div_mul_cancel₀ _ (ne _ _)))
  let A := Finset.univ.filter fun k => gap e y (p k) = 0
  have mem (k) : k ∈ A ↔ gap e y (p k) = 0 := by simp [A]
  have hit := (mem i).mpr zero
  obtain ⟨charged,active⟩ := state.charged hp hq (fun n => seq (φ n)) (fun n => nz (φ n))
    (fun n => ne (φ n)) hz mem ⟨i,hit⟩
  refine ⟨y,inC,norm_ne_zero_iff.mp (state.unit.trans_ne one_ne_zero),state.null,A,charged,
    hit,fun hj => ?_,mem⟩
  have unit (k) := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hq k))
  have den := mul_ne_zero (unit j) (pow_ne_zero 2 (active i hit))
  have nonzero := div_ne_zero (mul_ne_zero (unit i) (pow_ne_zero 2 (active j hj))) den
  have ratio := (((hz.apply_nhds j).pow 2).const_mul ((q i : ℂ)^2)).div
    (((hz.apply_nhds i).pow 2).const_mul ((q j : ℂ)^2)) den
  exact nonzero (tendsto_nhds_unique ratio (rat.congr' (Eventually.of_forall fun n =>
    (seq (φ n)).ratio hq (nz _) (ne _ j))))

/-- A varying ratio detects a charged section with a projective
contact on the specified cut. The physical samples may be arbitrary. -/
theorem contact_of_ratio (h : Cut C) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {S : Set Space} (ex : ∀ x ∈ S, Exceptional p q x ∧ Kelvin.potential p q x = 0)
    (cut : ∀ x ∈ S, encode e (x,‖x‖^2) ∈ C)
    (inf : ((fun x => dist x (p i)^2 / dist x (p j)^2) '' S).Infinite) :
    ∃ y ∈ C, y ≠ 0 ∧ Null y ∧ ∃ A, ChargedRound p q A ∧ i ∈ A ∧ j ∉ A ∧
      ∀ k, k ∈ A ↔ gap e y (p k) = 0 := by
  obtain ⟨D,eq⟩ := h.algebraic
  have many : {x | ∃ r u, Lift e p (fun k => (q k : ℂ)^2) 2 3 r u ∧
      Cuts p True True r u ∧ r ∈ C ∧ gap e r (p i) / gap e r (p j) = x}.Infinite := by
    refine (inf.image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have sol := physical e (ex x hx).1 (ex x hx).2
    exact ⟨_,_,sol.1,sol.2,cut x hx,by rw [real_gap,real_gap,Complex.ofReal_div]⟩
  have cof := projective_test_cofinite_on e (rename Sum.inl D)
    (distance e (p i)) (distance e (p j)) (fun r _ => r ∈ C)
    (fun r u => by rw [eval_rename]; exact eq r)
    (fun r _ => gap e r (p i) / gap e r (p j)) (fun r u sol _ _ => by
      rw [eval_distance,eval_distance]
      exact ⟨sol.gap_ne (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq j))) (by decide),rfl⟩) many
  have step (n : ℕ) : ∃ r u, Sheet e p q r u ∧ r ∈ C ∧
      ‖gap e r (p i) / gap e r (p j)‖ < 1 / (n + 1 : ℝ) := by
    obtain ⟨x,hx,out⟩ := (infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds _
      (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))).exists_notMem_finite cof
    rw [Metric.mem_ball,dist_zero_right] at hx
    obtain ⟨r,u,lift,cuts,hit,rfl⟩ := Set.notMem_compl_iff.mp out
    exact ⟨r,u,⟨lift,cuts⟩,hit,hx⟩
  choose r u sol onC small using step
  refine contact e h hp hq sol onC (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (small n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
