import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipole

/-! # Four ordinary charges from a balanced dipole

The two negative labels are fixed at a and b. A positive charge of strength one
stays at c. The fourth site moves off b onto the side prescribed by the dipole
direction. The theorem ensures this moving site is off the observations.
The application checks the remaining fixed labels and injectivity separately.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleMove

open Jet Filter Topology SmallDipole
set_option autoImplicit false
noncomputable section

def points (a b c d : V) : Fin 4 → V := ![a,b,c,d]

def weights (t : ℝ) (u : W) : Fin 4 → ℝ :=
  ![t⁻¹ * u.1.1,t⁻¹ * (u.1.2 - 1),1,t⁻¹]

variable {x y a b c n : V} {w : W} {U : Set Two}

theorem load_eq (t : ℝ) (u : W) :
    paired (points a b c (b + u.2)) x y (weights t u) =
      t⁻¹ • step x y a b u + source x y c := by
  rw [paired_eq,Fin.sum_univ_four]
  simp [points,weights,step,smul_sub,smul_add,sub_smul,mul_smul]
  abel

theorem grad_eq {t : ℝ} (ht : 0 < t) {u : W}
    (eq : field x y a b u + t • grad (source x y c) = 0) :
    grad (paired (points a b c (b + u.2)) x y (weights t u)) = 0 := by
  rw [load_eq,map_add,map_smul]
  have he := congrArg (fun z => t⁻¹ • z) eq
  simpa only [field,smul_add,inv_smul_smul₀ ht.ne',smul_zero] using he

private theorem dot_add (n b a u : V) :
    dot n (b + u - a) = dot n (b - a) + dot n u := by
  simp only [dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem dot_pos {t : ℝ} (ht : 0 < t) {u : V}
    (h : 0 < dot n (t⁻¹ • u)) : 0 < dot n u := by
  apply pos_of_mul_pos_right _ (inv_pos.mpr ht).le
  rwa [show t⁻¹ * dot n u = dot n (t⁻¹ • u) by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring]

/-- Every open condition on the balanced jet can be achieved with ordinary sources. -/
theorem realize (bx : b ≠ x) (by' : b ≠ y)
    (inj : Function.Injective (fun u => grad (linear x y a b u)))
    (balance : grad (linear x y a b w + source x y c) = 0)
    (ha : w.1.1 < 0) (axis : dot n (b - a) = 0) (up : 0 < dot n w.2)
    (op : IsOpen U) (mem : linear x y a b w + source x y c ∈ U) :
    ∃ (d : V) (q : Fin 4 → ℝ), d ≠ x ∧ d ≠ y ∧ 0 < dot n (d - a) ∧
      q 0 < 0 ∧ q 1 < 0 ∧ 0 < q 2 ∧ 0 < q 3 ∧
      grad (paired (points a b c d) x y q) = 0 ∧ paired (points a b c d) x y q ∈ U := by
  obtain ⟨g,zero,hd,he⟩ := curve bx by' inj balance
  have l : Tendsto (fun t => t⁻¹ • g t) (𝓝[>] 0) (𝓝 w) := by
    simpa only [zero_add,zero,sub_zero] using hd.tendsto_slope_zero_right
  have l₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero] using hd.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have moved : Tendsto (fun t => b + (g t).2) (𝓝[>] 0) (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add l₀.snd_nhds
  have hβ := l₀.fst_nhds.snd_nhds.eventually (gt_mem_nhds (by simp : (0 : W).1.2 < 1))
  have hα := l.fst_nhds.fst_nhds.eventually (gt_mem_nhds ha)
  have hp := ((show Continuous (dot n) by unfold dot; fun_prop).continuousAt.tendsto.comp
    l.snd_nhds).eventually (lt_mem_nhds up)
  have hu := (limit (a := a) (c := c) bx by' zero hd).eventually (op.eventually_mem mem)
  have all : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ b + (g t).2 ≠ x ∧ b + (g t).2 ≠ y ∧
      0 < dot n (b + (g t).2 - a) ∧ (weights t (g t)) 0 < 0 ∧ (weights t (g t)) 1 < 0 ∧
      grad (paired (points a b c (b + (g t).2)) x y (weights t (g t))) = 0 ∧
      paired (points a b c (b + (g t).2)) x y (weights t (g t)) ∈ U := by
    filter_upwards [self_mem_nhdsWithin,moved.eventually_ne bx,moved.eventually_ne by',
      hp,hα,hβ,he.filter_mono nhdsWithin_le_nhds,hu] with t ht h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have pos : 0 < t := ht
    refine ⟨pos,h₁,h₂,?_,h₄,mul_neg_of_pos_of_neg (inv_pos.mpr pos) (sub_neg.mpr h₅),
      grad_eq pos h₆,?_⟩
    · rw [dot_add,axis,zero_add]
      exact dot_pos pos h₃
    rwa [load_eq]
  obtain ⟨t,ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := all.exists
  exact ⟨_,_,h₁,h₂,h₃,h₄,h₅,one_pos,inv_pos.mpr ht,h₆,h₇⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleMove
