import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveSelection

/-! # A simultaneous obstruction to transverse interpolation

On a common physical chart, fix B proposed transverse functions. For
axial cutoff m, their products with the two lists of axial powers give
at most B(2m−1) independent constraints. The zero power is needed only
once. If there are more rows, one signed array annihilates all the
constraints with every mixed moment bounded by one. Some moment then
has absolute value greater than one half.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualRows

open HeightLaurentCost HeightLaurentRank BranchFlatMoment Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z u : ι → ℝ}
  {m B : ℕ} {f : Fin B → ι → ℝ}

def width (m : ℕ) := m + (m-1)

def Kills (v : ι → Space) (z u : ι → ℝ) (m : ℕ) (f : Fin B → ι → ℝ) :=
  ∀ j, Kill v z (fun i => u i * f j i) m

theorem annihilate (v : ι → Space) (z : ι → ℝ) (f : Fin B → ι → ℝ)
    (many : B*width m < Fintype.card ι) : ∃ u, u ≠ 0 ∧ Kills v z u m f := by
  let J := Fin m ⊕ Fin (m-1)
  let a : J → ι → ℝ := Sum.elim (fun k i => v i 0 ^ k.val) (fun k i => z i ^ (k.val+1))
  let T : (ι → ℝ) →ₗ[ℝ] (Fin B × J → ℝ) :=
    { toFun := fun u j => ∑ i, u i * f j.1 i * a j.2 i
      map_add' := by intro u w; ext j; simp [add_mul,sum_add_distrib]
      map_smul' := by intro b u; ext j; simp [mul_sum,mul_assoc] }
  have ne : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi,Fintype.card_prod,J,Fintype.card_sum,Fintype.card_fin,width]
      using many
  obtain ⟨w,h,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have eq := LinearMap.mem_ker.mp h
  refine ⟨w,nz,fun j k hk => ⟨congrFun eq (j,.inl ⟨k,hk⟩),?_⟩⟩
  cases k with
  | zero =>
    have h0 : ∑ i, w i * f j i * v i 0 ^ 0 = 0 := congrFun eq (j,.inl ⟨0,hk⟩)
    simpa using h0
  | succ k => exact congrFun eq (j,.inr ⟨k,by omega⟩)

theorem scale (h : Kills v z u m f) (M : ℝ) : Kills v z (fun i => M * u i) m f := by
  intro j k hk
  simpa only [mul_zero,mul_sum,mul_assoc] using
    And.intro (congrArg (M * ·) (h j k hk).1) (congrArg (M * ·) (h j k hk).2)

theorem moment_scale (v : ι → Space) (z u : ι → ℝ) (M : ℝ) (k : ℕ) (d : Index) :
    |moment v (fun i => M*u i*z i^k) d| = |M| * |moment v (fun i => u i*z i^k) d| := by
  simp only [moment,mul_assoc,← mul_sum,abs_mul]

theorem normalized (inj : Function.Injective v) (box : UnitBox v) (small : ∀ i, |z i| ≤ 1)
    (f : Fin B → ι → ℝ) (many : B*width m < Fintype.card ι) :
    ∃ u, Kills v z u m f ∧ Test v z u 1 ∧
      ∃ k d, 1/2 < |moment v (fun i => u i * z i^k) d| := by
  obtain ⟨w,nz,kill⟩ := annihilate v z f many
  let S := Set.range fun d : ℕ × Index => |moment v (fun i => w i * z i^d.1) d.2|
  have bd : BddAbove S := ⟨_,Set.forall_mem_range.mpr
    (fun d => HeightLaurentCost.bounded box small w d.1 d.2)⟩
  let M := sSup S
  have all : Test v z w M := fun k d => le_csSup bd (Set.mem_range_self (k,d))
  have pos : 0 < M := by
    by_contra! no
    exact nz (separate inj (fun d => abs_nonpos_iff.mp ((all.base d).trans no)))
  refine ⟨_,scale kill M⁻¹,fun k d => ?_,?_⟩
  · rw [moment_scale,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    exact all k d
  by_contra! fail
  have low : M ≤ M/2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨k,d⟩,rfl⟩
    have le := fail k d
    rw [moment_scale,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos] at le
    exact le.trans_eq (by ring)
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualRows
