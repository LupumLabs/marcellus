import Max.Hypotheses.PolyMax.Challenge.Axial
import Max.Hypotheses.PolyMax.Challenge.Path.Endpoints

/-! # All counts below the number of sites

Place the sites and the prescribed equilibria at disjoint integer
coordinates on one axis. Every equilibrium is nondegenerate. The
first nonzero moment has index n−1−k for k prescribed points.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Axial

open Electrostatics Meridian Interpolation Annihilation Layers Set Path

set_option autoImplicit false
noncomputable section

variable {n k : ℕ}

def line (a : Fin n → ℤ) : Fin n → Space := fun i => axis ↑(a i)

theorem line_injective {a : Fin n → ℤ} (ha : Function.Injective a) :
    Function.Injective (line a) := by
  intro i j same
  apply ha
  have eq : (a i : ℝ) = ↑(a j) := congrArg (fun y : Space => y 0) same
  exact_mod_cast eq

private theorem integral (a : Fin n → ℤ) : ∃ A, latticeSite ∘ A = line a := by
  refine ⟨fun i => ![a i,0,0],?_⟩
  ext i j
  fin_cases j <;> simp [latticeSite,line,axis]

theorem prescribe {a : Fin n → ℤ} {u : Fin k → ℤ}
    (ha : Function.Injective a) (hu : Function.Injective u)
    (disj : ∀ i j, u i ≠ a j) (size : k < n) :
    ∃ C : Certificate n k, C.Valid ∧ sites C = line a ∧
      equilibria (charges C) (sites C) = range (line u) ∧
      AtCount (sites C,charges C) k ∧
      (∀ d < n-k-1, moment (fun i => ↑(a i)) (charges C) d = 0) ∧
      moment (fun i => ↑(a i)) (charges C) (n-k-1) ≠ 0 := by
  let b (j) := (a j : ℚ)
  let v (i) := (u i : ℚ)
  have hb : Function.Injective b := Int.cast_injective.comp ha
  have hv : Function.Injective v := Int.cast_injective.comp hu
  obtain ⟨w,sol⟩ := solve hb hv (fun i j h => disj i j (Int.cast_injective h)) size
  let q (i) := (w i : ℝ)
  have real : (fun j => (b j : ℝ)) = (fun j => (a j : ℝ)) := by funext j; simp [b]
  rw [real] at sol
  have roots : equilibria q (line a) = range (line u) := by
    ext y
    rw [mem_iff]
    change Equilibrium (axis ∘ fun i => ↑(a i)) (fun i => (w i : ℝ)) y ↔ _
    rw [sol.roots,mem_range]
    refine exists_congr fun i => ?_
    rw [orbit]
    simp only [v,line,Rat.cast_intCast,eq_comm]
  have card : (equilibria q (line a)).encard = k := by
    rw [roots,← (finite_range _).cast_ncard_eq,ncard_range_of_injective (line_injective hu)]
    simp
  have reg : ∀ x, Equilibrium (line a) q x → Nondegenerate (line a) q x := simple sol
  obtain ⟨A,pos⟩ := integral a
  obtain ⟨C,valid,sitesC,chargesC⟩ := Gluing.valid_at (a := A) (w := w) (by omega)
    (pos.symm ▸ line_injective ha) sol.nonzero (pos.symm ▸ reg) (pos.symm ▸ card)
  have ep : sites C = line a := by rw [sites,sitesC,pos]
  have eq : charges C = q := by funext i; simp [charges,chargesC,q]
  exact ⟨C,valid,ep,by rw [ep,eq,roots],by rw [ep,eq]; exact ⟨reg,card⟩,
    by rw [eq]; exact sol.moments,by rw [eq]; exact sol.active⟩

/-- Fixed sites 0,…,n−1 and roots −1,…,−k already suffice. -/
theorem below (size : k < n) :
    ∃ C : Certificate n k, C.Valid ∧ AtCount (sites C,charges C) k ∧
      ((∑ i, charges C i) = 0 ↔ k+1 < n) ∧
      (k+2 < n → ∑ i, charges C i • sites C i = 0) := by
  let a (i : Fin n) : ℤ := i.val
  let u (i : Fin k) : ℤ := -((i.val : ℤ) + 1)
  have ha : Function.Injective a := by intro i j h; apply Fin.ext; unfold a at h; omega
  have hu : Function.Injective u := by intro i j h; apply Fin.ext; unfold u at h; omega
  obtain ⟨C,valid,pos,_,count,zeros,first⟩ :=
    prescribe ha hu (fun i j => by unfold u a; omega) size
  refine ⟨C,valid,count,?_,fun h => ?_⟩
  · by_cases h : k+1 < n
    · simpa [h,moment] using zeros 0 (by omega)
    rw [show n-k-1 = 0 by omega] at first
    simpa [h,moment] using first
  have eq := zeros 1 (by omega)
  simp only [moment,pow_one] at eq
  rw [pos]
  simp only [line,axis_smul (a _ : ℝ),smul_smul,← Finset.sum_smul,eq,zero_smul]

end
end Max.Hypotheses.PolyMax.Challenge.Axial
