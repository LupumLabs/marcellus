import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Cancel
import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Support

/-! # Homogeneous products on the complex zero-level locus

A Laurent monomial can have a pole only if the denominator uses more
sites of some charged section than the numerator does, counting
multiplicity. A spare degree may be used on any coordinate of the
distance form itself.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Freezing

open Filter Topology MvPolynomial

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : OrthonormalBasis κ ℝ Space} {p : ι → Space} {q : ι → ℝ}
  {r : Key κ → ℂ} {z : ι → ℂ} {R : ℕ → Key κ → ℂ} {Z : ℕ → ι → ℂ}
  {α β : ι → ℕ}

/-- The section inequalities are homogeneous and independent of a
particular equilibrium. -/
def Dominates (p : ι → Space) (q : ι → ℝ) (α β : ι → ℕ) : Prop :=
  ∀ A, ChargedRound p q A → ∑ i ∈ A, β i ≤ ∑ i ∈ A, α i

def form (e : OrthonormalBasis κ ℝ Space) (p : ι → Space)
    (α : ι → ℕ) (r : Key κ → ℂ) : ℂ := monomial α (fun i => gap e r (p i))

private theorem State.quotient (h : State e p q r z)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (seq : ∀ n, State e p q (R n) (Z n)) (nz : ∀ n i, Z n i ≠ 0)
    (ne : ∀ n i, gap e (R n) (p i) ≠ 0)
    (hr : Tendsto R atTop (𝓝 r)) (hz : Tendsto Z atTop (𝓝 z))
    (dom : Dominates p q α β) :
    ∃ c, Tendsto (fun n => form e p α (R n) / form e p β (R n)) atTop (𝓝 c) := by
  classical
  let G (n) (i) := gap e (R n) (p i)
  have conv (i) : Tendsto (fun n => G n i) atTop (𝓝 (gap e r (p i))) :=
    (show Continuous (fun y => gap e y (p i)) by unfold gap; fun_prop).continuousAt.tendsto.comp hr
  let A := Finset.univ.filter fun i => gap e r (p i) = 0
  have mem (i) : i ∈ A ↔ gap e r (p i) = 0 := by simp [A]
  have outside (i) (hi : i ∉ A) : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun n => G n i) atTop (𝓝 c) :=
    ⟨_,mt (mem i).mpr hi,conv i⟩
  rcases A.eq_empty_or_nonempty with empty|hit
  · exact quotient_limit α β (by simp [empty]) outside (tendsto_const_nhds (x := (1:ℂ)))
      (fun _ => one_ne_zero) (by simp [empty])
  obtain ⟨charged,active⟩ := h.charged hp hq seq nz ne hz mem hit
  obtain ⟨j,hj⟩ := hit
  refine quotient_limit α β (dom A charged) outside (conv j) (fun n => ne n j) ?_
  intro i hi
  have unit (k) : (q k : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq k))
  have den := mul_ne_zero (unit j) (pow_ne_zero 2 (active i hi))
  have lim := (((hz.apply_nhds j).pow 2).const_mul ((q i : ℂ)^2)).div
    (((hz.apply_nhds i).pow 2).const_mul ((q j : ℂ)^2)) den
  exact ⟨_,div_ne_zero (mul_ne_zero (unit i) (pow_ne_zero 2 (active j hj))) den,
    lim.congr' (Eventually.of_forall fun n => ((seq n).ratio hq (nz n) (ne n j)).symm)⟩

private theorem scale (s : Key κ) (k : ℕ) (deg : k + ∑ i, α i = ∑ i, β i)
    {a : ℂ} (ha : a ≠ 0) :
    (a • r) s ^ k * (form e p α (a • r) / form e p β (a • r)) =
      r s ^ k * (form e p α r / form e p β r) := by
  simp only [Pi.smul_apply,smul_eq_mul,form,mul_pow,gap_smul,monomial_scale,← deg,pow_add]
  rw [← mul_div_assoc,← mul_div_assoc]
  rw [mul_mul_mul_comm, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ha))]

private theorem unbounded {T : (Key κ → ℂ) → ℂ}
    (cof : {x | ∃ r u, Sheet e p q r u ∧ T r = x}ᶜ.Finite)
    (n : ℕ) : ∃ r u, Sheet e p q r u ∧ (n : ℝ) < ‖T r‖ := by
  by_contra! bounded
  have sub : {x | ∃ r u, Sheet e p q r u ∧ T r = x} ⊆ Metric.closedBall 0 (n : ℝ) := by
    rintro _ ⟨r,u,h,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bounded r u h
  have fin := cof.subset (Set.compl_subset_compl_of_subset sub)
  have all := (isCompact_closedBall (0 : ℂ) n).union fin.isCompact
  rw [Set.union_compl_self] at all
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) ⟨all⟩

theorem finite_form [Nonempty ι] (e : OrthonormalBasis κ ℝ Space)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (dom : Dominates p q α β) (s : Key κ) (k : ℕ) (deg : k + ∑ i, α i = ∑ i, β i) :
    {x | ∃ r u, Sheet e p q r u ∧ r s ^ k * (form e p α r / form e p β r) = x}.Finite := by
  let T (r : Key κ → ℂ) := r s ^ k * (form e p α r / form e p β r)
  let P (m : ι → ℕ) : MvPolynomial (Idx ι κ) ℂ := ∏ i, distance e (p i) ^ m i
  have val (m) (r) (u) : eval (Sum.elim r u) (P m) = form e p m r := by
    simp only [P,map_prod,map_pow,eval_distance]
    rfl
  by_contra inf
  have cof : {x | ∃ r u, Sheet e p q r u ∧ T r = x}ᶜ.Finite := by
    have aux : {x | ∃ r u, Lift e p (fun i => (q i : ℂ)^2) 2 3 r u ∧
        Cuts p True True r u ∧ T r = x}.Infinite := by
      simpa only [Sheet,and_assoc,T,Set.Infinite] using inf
    have result := projective_test_cofinite e (X (.inl s) ^ k * P α) (P β)
      (fun r _ => T r) (by
        intro r u sol cuts
        have h : Sheet e p q r u := ⟨sol,cuts⟩
        rw [map_mul,map_pow,eval_X,val,val]
        exact ⟨monomial_ne β (h.ne hq),(mul_div_assoc ..)⟩) aux
    simpa only [Sheet,and_assoc] using result
  choose r u sol big using fun n => unbounded cof n
  choose a Z na seq nz using fun n => (sol n).normalize hq
  let R (n) := a n • r n
  have ne (n) (i) : gap e (R n) (p i) ≠ 0 := by
    rw [show R n = a n • r n from rfl,gap_smul]
    exact mul_ne_zero (na n) ((sol n).ne hq i)
  obtain ⟨φ,y,z,inc,hr,hz,h⟩ := State.extract (R := R) seq
  obtain ⟨c,lim⟩ := h.quotient hp hq (fun n => seq (φ n)) (fun n => nz (φ n))
    (fun n => ne (φ n)) hr hz dom
  have bound := (((hr.apply_nhds s).pow k).mul lim).norm
  obtain ⟨n,less,more⟩ := (bound.eventually (gt_mem_nhds (lt_add_one _)) |>.and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp inc.tendsto_atTop).eventually
      (eventually_ge_atTop (‖y s ^ k * c‖ + 1)))).exists
  change ‖R (φ n) s ^ k * (form e p α (R (φ n)) / form e p β (R (φ n)))‖ < _ at less
  unfold R at less
  rw [scale s k deg (na _)] at less
  exact (not_lt_of_ge more) ((big (φ n)).trans less)

end
end Max.Hypotheses.PolyMax.MarkedSite.Freezing
