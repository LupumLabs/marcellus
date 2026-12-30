import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionDerivative

/-! # An arbitrarily large lower Lipschitz bound at the split pole

Compare two observations through their measured field values. The
independent radius adds nothing to the product distance. Equal
measurements force equal positions. This gives both a cap on the
zero fiber and a way to test regularity without a derivative formula
for the norm at zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionOne

open Electrostatics Challenge.Record FusionData FusionSolve FusionDerivative Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open scoped NNReal

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}

def lift (a : Data n) (i : Fin n) (x b : Space) : Point n :=
  (a,x-a.1 i,‖x-a.1 i‖,b)

theorem length (a : Data n) (i : Fin n) (x y b d : Space) :
    ‖lift a i x b - lift a i y d‖ = max ‖x-y‖ ‖b-d‖ := by
  rw [Prod.norm_def]
  simp only [lift,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
  rw [max_eq_right (norm_nonneg _),Prod.norm_def]
  change max ‖x-a.1 i-(y-a.1 i)‖ ‖(‖x-a.1 i‖ - ‖y-a.1 i‖,b-d)‖ = _
  rw [Prod.norm_def,Real.norm_eq_abs,← max_assoc,max_eq_left (abs_norm_sub_norm_le _ _),
    sub_sub_sub_cancel_right]

theorem compare (hp : Function.Injective p) (live : q i ≠ 0) (K : ℝ) :
    ∃ U ∈ 𝓝 (p i), ∃ B ∈ 𝓝 (0:Space), ∀ᶠ a in 𝓝 (base p q),
      ∀ x ∈ U, ∀ y ∈ U, ∀ b ∈ B, ∀ d ∈ B,
        chart i (lift a i x b) = chart i (lift a i y d) → K * ‖x-y‖ ≤ ‖b-d‖ := by
  let k := -q i/2
  have pos : 0 < |k| := abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr live) (by norm_num))
  let M := 2 + |K|
  have gt : 1 < M := by unfold M; linarith [abs_nonneg K]
  have mp : 0 < M := by linarith
  let c : ℝ≥0 := ⟨|k| / M,(div_pos pos mp).le⟩
  obtain ⟨V,hv,app⟩ := (derivative hp q i).approximates_deriv_on_nhds
    (c := c) (Or.inr (show 0 < |k| / M from div_pos pos mp))
  have loc : ContinuousAt (fun z : Data n × Space × Space => lift z.1 i z.2.1 z.2.2)
      (base p q,p i,0) := by
    unfold lift
    fun_prop
  have near : ∀ᶠ z in 𝓝 (base p q,p i,(0:Space)), lift z.1 i z.2.1 z.2.2 ∈ V :=
    loc.eventually (by simpa [lift,base,FusionDerivative.center] using hv)
  obtain ⟨A,ha,T,ht,sub⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨U,hu,B,hb,inc⟩ := mem_nhds_prod_iff.mp ht
  refine ⟨U,hu,B,hb,?_⟩
  filter_upwards [ha] with a h
  intro x ux y uy b bb d bd eq
  have hx' : lift a i x b ∈ V := sub (show (a,x,b) ∈ A ×ˢ T from ⟨h,inc ⟨ux,bb⟩⟩)
  have hy' : lift a i y d ∈ V := sub (show (a,y,d) ∈ A ×ˢ T from ⟨h,inc ⟨uy,bd⟩⟩)
  have le := app _ hx' _ hy'
  have lin : axis n (lift a i x b - lift a i y d) = x-y := sub_sub_sub_cancel_right _ _ _
  rw [eq,sub_self,zero_sub,norm_neg,smul_apply,lin,norm_smul,Real.norm_eq_abs,length] at le
  change |k| * ‖x-y‖ ≤ |k| / M * max ‖x-y‖ ‖b-d‖ at le
  rw [div_mul_eq_mul_div,le_div_iff₀ mp,mul_assoc,mul_le_mul_iff_right₀ pos,
    mul_comm,le_max_iff] at le
  rcases le with h|h
  · by_cases same : x = y
    · simp [same]
    exact ((lt_mul_of_one_lt_left (norm_pos_iff.mpr (sub_ne_zero.mpr same)) gt).not_ge h).elim
  · exact (mul_le_mul_of_nonneg_right (by unfold M; linarith [le_abs_self K] : K ≤ M)
      (norm_nonneg _)).trans h

theorem one (hp : Function.Injective p) (live : q i ≠ 0) :
    ∃ U ∈ 𝓝 (p i), ∀ᶠ a in 𝓝 (base p q), {x | x ∈ U ∧ Hit a i x}.Subsingleton := by
  obtain ⟨U,hu,_,hb,app⟩ := compare hp live 1
  refine ⟨U,hu,?_⟩
  filter_upwards [app] with a h
  rintro x ⟨ux,hx⟩ y ⟨uy,hy⟩
  have b := mem_of_mem_nhds hb
  simpa [sub_eq_zero] using h x ux y uy _ b _ b ((solve hx).trans (solve hy).symm)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionOne
