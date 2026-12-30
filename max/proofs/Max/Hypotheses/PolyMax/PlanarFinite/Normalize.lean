import Max.Hypotheses.PolyMax.PlanarFinite.Boundary

/-! # Mapping a complex solution into the compact boundary model -/

namespace Max.Hypotheses.PolyMax.PlanarFinite.Boundary

open Set

set_option autoImplicit false
noncomputable section

private theorem unit_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {x : V} (hx : x ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ ‖c • x‖ = 1 := by
  have pos := norm_pos_iff.mpr hx
  refine ⟨(‖x‖ : ℂ)⁻¹, inv_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'),?_⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,inv_mul_cancel₀ pos.ne']

/-- After scaling w by α and both force lists by β, the extra factor
in the power equations is independent of the site. -/
private theorem term_eq {k l : ℕ} (hl : k < 2*l) (α β u z w : ℂ) :
    term k l (β * (u*z)) (β * (u*(α*w))) z (α*w) =
      β^k * α^l * (u^k * z^l * w^l) := by
  let s := k-k/2
  let t := k/2
  have st : s+t = k := by unfold s t; omega
  have sl : s+(l-s) = l := by unfold s; omega
  have tl : t+(l-t) = l := by unfold t; omega
  calc
    _ = β^(s+t) * α^(t+(l-t)) * (u^(s+t) * z^(s+(l-s)) * w^(t+(l-t))) := by
      change (β * (u*z))^s * (β * (u*(α*w)))^t * z^(l-s) * (α*w)^(l-t) = _
      simp only [pow_add,mul_pow]
      ring
    _ = _ := by rw [st,sl,tl]

variable {ι : Type*} [Fintype ι] {a b c u : ι → ℂ} {k l : ℕ} {j : ι} {z w : ℂ}

private theorem rescale (h : Lift a b c k l z w u) (hl : k < 2*l) (j : ι) (α β : ℂ) :
    Contact a b c k l j z (α • (w,(1:ℂ)))
      (fun i => β * (u i * (z-a i))) (fun i => β * (u i * (α * (w-b i)))) := by
  have eq (i) : gap (α • (w,(1:ℂ))) (b i) = α*(w-b i) := by
    simp [gap,mul_sub]
  refine ⟨?_,?_,fun i => ?_,fun i => ?_⟩
  · rw [← Finset.mul_sum,h.first,mul_zero]
  · simp only [mul_left_comm (u _) α,← Finset.mul_sum,h.second,mul_zero]
  · rw [eq]; ring
  · rw [eq,eq,term_eq hl,term_eq hl,h.power,h.power]
    ring

theorem contains (h : Lift a b c k l z w u) (act : c j ≠ 0) (hk : 0 < k) (hl : k < 2*l) :
    z ∈ envelope a b c k l j := by
  obtain ⟨α,_,hv⟩ := unit_scale (show (w,(1:ℂ)) ≠ 0 from fun e =>
    one_ne_zero (congrArg Prod.snd e))
  let v := (fun i => u i * (z-a i),fun i => u i * (α * (w-b i)))
  have live : v ≠ 0 := by
    intro eq
    have zero : u j * (z-a j) = 0 := congrFun (congrArg Prod.fst eq) j
    apply act
    rw [← h.power]
    rcases mul_eq_zero.mp zero with e|e
    · rw [e,zero_pow hk.ne',zero_mul,zero_mul]
    · rw [e,zero_pow (by omega : l ≠ 0),mul_zero,zero_mul]
  obtain ⟨β,_,hu⟩ := unit_scale live
  let d : Frame ι := (⟨α • (w,(1:ℂ)), by rw [Metric.mem_sphere,dist_zero_right,hv]⟩,
    ⟨β • v,by rw [Metric.mem_sphere,dist_zero_right,hu]⟩)
  exact ⟨(z,d),rescale h hl j α β,rfl⟩

end
end Max.Hypotheses.PolyMax.PlanarFinite.Boundary
