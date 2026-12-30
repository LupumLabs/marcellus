import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSource
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixData

/-! # Selecting separated directions with a nonzero transverse response

The zeroth direction is fixed at the first basis vector. The others
are chosen distinct near the second. Their limiting first-coordinate
moment therefore vanishes, leaving the nonzero zeroth amplitude.
All chosen first coordinates are positive, separating antipodes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDirections

open BranchPairsMoments BranchPairsSource BranchArcSystem Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

structure Good (u : Idx m → Space) : Prop where
  unit : ∀ i, ‖u i‖ = 1
  plane : ∀ i, ⟪Z,u i⟫ = 0
  left : ∀ i, 0 < u i 0
  inj : Function.Injective u
  strong : ∑ i, source 0 i * (u i 0)^2 ≠ 0

def stereo (b : ℝ) : Space := !₂[2*b/(1+b^2),(1-b^2)/(1+b^2),0]

theorem unit (b : ℝ) : ‖stereo b‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq]
  simp [stereo,Fin.sum_univ_three,Matrix.cons_val_two]
  field_simp
  ring

theorem recover (b : ℝ) : stereo b 0 / (1 + stereo b 1) = b := by
  have e : 1 + stereo b 1 = 2/(1+b^2) := by
    simp [stereo]
    field_simp
    ring
  rw [e]
  simp [stereo]
  field_simp

def coord (s : ℝ) (i : Idx m) := if i = 0 then (1:ℝ) else s * node i

theorem distinct (m : ℕ) : ∀ᶠ s in 𝓝[>] (0:ℝ), Function.Injective (coord (m := m) s) := by
  have h : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : Idx m, s * node i ≠ 1 := by
    apply eventually_all.mpr
    intro i
    exact (continuousAt_id.mul continuousAt_const).eventually_ne (by simp)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs pos
  intro i j eq
  unfold coord at eq
  have nz : s ≠ 0 := (show 0 < s from pos).ne'
  split_ifs at eq with a b b
  · exact a.trans b.symm
  · exact (hs j eq.symm).elim
  · exact (hs i eq).elim
  exact inj _ (mul_left_cancel₀ nz eq)

theorem choose (m : ℕ) : ∃ u : Idx m → Space, Good u := by
  let f := fun s : ℝ => ∑ i : Idx m, source 0 i * (stereo (coord s i) 0)^2
  have c : ContinuousAt f 0 := by
    have each (i : Idx m) : ContinuousAt (fun s => stereo (coord s i) 0) 0 := by
      simp only [stereo,Matrix.cons_val_zero]
      unfold coord
      split <;> fun_prop (disch := positivity)
    unfold f
    fun_prop
  have live : f 0 ≠ 0 := by
    unfold f
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · norm_num [coord,stereo]
      exact active _
    intro i _ hi
    simp [coord,hi,stereo]
  obtain ⟨s,sp,inj,ok⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    ((distinct m).and ((c.eventually_ne live).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨fun i => stereo (coord s i),fun i => unit _,?_,?_,?_,ok⟩
  · intro i
    simp [Z,BranchCircleData.e,EuclideanSpace.inner_single_left,stereo,Matrix.cons_val_two]
  · intro i
    have p : 0 < s := sp
    have b : 0 < coord s i := by
      by_cases hi : i = 0
      · simp [coord,hi]
      have v : 0 < i.val := Nat.pos_of_ne_zero fun e => hi (Fin.ext e)
      simp only [coord,if_neg hi,node]
      positivity
    simp only [stereo,Matrix.cons_val_zero]
    positivity
  intro i j eq
  apply inj
  change stereo (coord s i) = stereo (coord s j) at eq
  rw [← recover (coord s i),← recover (coord s j),eq]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDirections
