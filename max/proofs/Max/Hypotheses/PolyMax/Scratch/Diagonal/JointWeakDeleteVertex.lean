import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCofactor

/-! # Maximizing the normal in finitely many simultaneous strips

Allow independent widths for each label, including zero. A farthest
point of a nonempty bounded intersection of the strips must hit
at least three constraints. Parallel or repeated constraints are
allowed in this step.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteVertex

open Set Filter Topology JointWeakDeleteCofactor
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {v : Fin n → Space} {b : Fin n → ℝ} {T : Finset (Fin n)}

def box (v : Fin n → Space) (b : Fin n → ℝ) (T : Finset (Fin n)) :=
  {w : Space | ∀ i ∈ T, |⟪v i,w⟫| ≤ b i}

def tight (v : Fin n → Space) (b : Fin n → ℝ) (T : Finset (Fin n)) (w : Space) :=
  T.filter fun i => |⟪v i,w⟫| = b i

theorem compact (i : Fin 3 ↪ Fin n) (mem : ∀ a, i a ∈ T)
    (nz : (rows (v ∘ i)).det ≠ 0) : IsCompact (box v b T) := by
  let D := (rows (v ∘ i)).det
  let f (p : Fin 3 → ℝ) := D⁻¹ • solve (v ∘ i) p
  have ct : Continuous f := by unfold f solve; fun_prop
  have closed : IsClosed (box v b T) := by
    change IsClosed {w : Space | ∀ i ∈ T, |⟪v i,w⟫| ≤ b i}
    simp only [setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  refine (isCompact_Icc (a := -(b ∘ i)) (b := b ∘ i) |>.image ct).of_isClosed_subset
    closed ?_
  intro w hw
  refine ⟨fun a => ⟪v (i a),w⟫,?_,?_⟩
  · exact ⟨fun a => (abs_le.mp (hw _ (mem a))).1,fun a => (abs_le.mp (hw _ (mem a))).2⟩
  exact (congrArg (D⁻¹ • ·) (restore (v ∘ i) w)).trans (inv_smul_smul₀ nz w)

theorem kernel (v : Fin n → Space) (low : T.card < 3) :
    ∃ d : Space, d ≠ 0 ∧ ∀ i ∈ T, ⟪v i,d⟫ = 0 := by
  let A : Space →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun w i => ⟪v i,w⟫
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [real_inner_smul_right] }
  have nonzero : A.ker ≠ ⊥ := by
    intro eq
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq)
    rw [Module.finrank_pi,Fintype.card_coe,finrank_euclideanSpace_fin] at h
    exact low.not_ge h
  obtain ⟨d,h,nz⟩ := (Submodule.ne_bot_iff _).mp nonzero
  exact ⟨d,nz,fun i hi => congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩⟩

theorem perturb {w d : Space} (hw : w ∈ box v b T)
    (flat : ∀ i ∈ tight v b T w, ⟪v i,d⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, w + t • d ∈ box v b T := by
  refine T.eventually_all.mpr fun i hi => ?_
  rcases (hw i hi).eq_or_lt with eq|lt
  · have h := flat i (Finset.mem_filter.mpr ⟨hi,eq⟩)
    exact Eventually.of_forall fun t => by simp [inner_add_right,real_inner_smul_right,h,eq]
  have ct : Continuous (fun t : ℝ => |⟪v i,w+t • d⟫|) := by fun_prop
  exact (ct.continuousAt.eventually (gt_mem_nhds (by simpa using lt :
    |⟪v i,w+(0:ℝ) • d⟫| < b i))).mono fun _ h => le_of_lt h

theorem active {w : Space} (hw : w ∈ box v b T) (best : IsMaxOn norm (box v b T) w) :
    3 ≤ (tight v b T w).card := by
  by_contra! low
  obtain ⟨d,nz,flat⟩ := kernel v low
  have plus := perturb hw flat
  have minus := perturb (d := -d) hw (fun i hi => by rw [inner_neg_right,flat i hi,neg_zero])
  obtain ⟨t,⟨up,dn⟩,ht⟩ := (((plus.and minus).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0)).exists
  rw [smul_neg,← sub_eq_add_neg] at dn
  have add := pow_le_pow_left₀ (norm_nonneg _) (best up) 2
  have sub := pow_le_pow_left₀ (norm_nonneg _) (best dn) 2
  have pos := sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero (ne_of_gt ht) nz))
  linarith only [add,sub,pos,parallelogram_law_with_norm ℝ w (t • d)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteVertex
