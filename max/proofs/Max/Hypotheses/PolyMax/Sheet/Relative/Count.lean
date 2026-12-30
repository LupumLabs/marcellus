import Max.Hypotheses.PolyMax.Bidegree
import Max.Hypotheses.PolyMax.Sheet.Relative.Budget

/-! # Bidegrees of the softened distance-ratio system -/

namespace Max.Hypotheses.PolyMax.Sheet.Relative

open Bidegree

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n} {t : ℝ}

private abbrev block (j : Fin n) := level Spatial (Ratio j)

private theorem sum {ι : Type} [Fintype ι] {d : Degree} (f : ι → Point j → ℝ)
    (h : ∀ i, f i ∈ block j d) : (fun z => ∑ i, f i z) ∈ block j d := by
  simpa only [← Finset.sum_apply] using ((block j d).sum_mem (t := Finset.univ) fun i _ => h i)

private theorem scale {d : Degree} {f : Point j → ℝ} (c : ℝ) (h : f ∈ block j d) :
    (fun z => c * f z) ∈ block j d := (block j d).smul_mem c h

private theorem scale_right {d : Degree} {f : Point j → ℝ} (h : f ∈ block j d) (c : ℝ) :
    (fun z => f z * c) ∈ block j d := by
  simpa only [mul_comm c] using scale c h

/-- Each squared softened distance is affine in the spatial block. -/
theorem square_row (i : Fin n) :
    (fun z => D p j t z i) ∈ block j (1,0) := by
  refine Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (left_mem none) (constant _ _)) (constant _ _)) ?_
  exact scale 2 (sum (fun k z => z.1 (some k) * p i k)
    fun k => scale_right (left_mem _) _)

private theorem ratio (i : Fin n) : (fun z => v j z i) ∈ block j (0,1) := by
  by_cases h : i = j
  · simpa [v,h] using (constant (α := Spatial) (β := Ratio j) 1 (0,1))
  simp only [v,dif_neg h]
  exact right_mem (α := Spatial) (β := Ratio j) ⟨i,h⟩

/-- A power of any ratio, including the constant anchor ratio. -/
theorem power {d : ℕ} (i : Fin n) : (fun z => v j z i ^ d) ∈ block j (0,d) := by
  have h := Bidegree.pow (ratio (j := j) i) d
  rw [show d • ((0,1) : Degree) = (0,d) by ext <;> simp] at h
  exact h

private theorem separate {f g : Point j → ℝ} {k : ℕ} (hf : f ∈ block j (0,k))
    (hg : g ∈ block j (1,0)) : (fun z => f z * g z) ∈ block j (1,k) := by
  have h := Bidegree.mul hf hg
  rw [show ((0,k) : Degree) + (1,0) = (1,k) by simp] at h
  exact h

theorem system_degrees (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ)
    (i : Spatial ⊕ Ratio j) : (fun z => system p q j t z i) ∈ block j (degrees j i) := by
  rcases i with (_|k)|i
  · simp only [system_norm,degrees]
    refine Submodule.sub_mem _ (mono (a := (1,0)) (by decide) (left_mem none)) ?_
    refine sum (fun k z => z.1 (some k)^2) fun k => ?_
    have h := Bidegree.pow (left_mem (β := Ratio j) (some k)) 2
    rw [show 2 • ((1,0) : Degree) = (2,0) by decide] at h
    exact h
  · simp only [system_force,degrees]
    refine Submodule.sub_mem _ ?_ (mono (a := (1,0)) (by decide) ?_)
    · refine sum (fun i z => q i * v j z i ^ 3 * (z.1 (some k) - p i k)) fun i => ?_
      exact separate (scale (q i) (power (j := j) (d := 3) i))
        (Submodule.sub_mem (block j (1,0)) (left_mem (some k)) (constant _ _))
    exact scale_right (scale t (Submodule.sub_mem _ (square_row (p := p) (t := t) j)
      (constant (t^2) _))) _
  simp only [system_ratio,degrees]
  refine Submodule.sub_mem _ ?_ (mono (a := (1,0)) (by decide) (square_row j))
  have h := Bidegree.pow (right_mem (α := Spatial) i) 2
  rw [show 2 • ((0,1) : Degree) = (0,2) by decide] at h
  exact separate h (square_row (p := p) (j := j) (t := t) i.val)

theorem count {J : Type*} [Fintype J] {z : J → Point j} (inj : Function.Injective z)
    (roots : ∀ k, system p q j t (z k) = 0)
    (simple : ∀ k, Function.Bijective (fderiv ℝ (system p q j t) (z k))) :
    Fintype.card J ≤ Bidegree.budget (degrees j) 4 := by
  have h := Bidegree.bound (degrees j) Fintype.card_sum (system_degrees p q j t) inj roots simple
  simpa only [Spatial,Fintype.card_option,Fintype.card_fin] using h

end
end Max.Hypotheses.PolyMax.Sheet.Relative
