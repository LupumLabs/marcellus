import Max.Hypotheses.PolyMax.ComplexDegree.Cut.Basic

/-! # Independent square and cube choices at fixed position -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Cut

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {j : Fin n} {x : V} {u v w : Fin n → ℂ}

def target (p : Fin n → Space) (s : Finset (Fin n)) (x : V) (w : Fin n → ℂ) (i : Fin n) : ℂ :=
  if i ∈ s then w i else (quad x (p i))⁻¹

def normalize (s : Finset (Fin n)) (j : Fin n) (u : Fin n → ℂ) (i : Fin n) : ℂ :=
  if i ∈ s then u i / u j else u i

def raw (s : Finset (Fin n)) (j : Fin n) (v : Fin n → ℂ) (i : Fin n) : ℂ :=
  if i ∈ s then v i * v j else v i

theorem norm_raw (weak : j ∉ s) (nz : v j ≠ 0) :
    normalize s j (raw s j v) = v := by
  funext i
  by_cases hi : i ∈ s <;> simp [normalize, raw, hi, weak, nz]

theorem raw_norm (nz : u j ≠ 0) (weak : j ∉ s) : raw s j (normalize s j u) = u := by
  funext i
  by_cases hi : i ∈ s <;> simp [normalize, raw, hi, weak, nz]

theorem target_ne (gp : General p) (weak : j ∉ s) (lo : 2 ≤ s.card)
    (h : Contact p j s x w) (i) : target p s x w i ≠ 0 := by
  by_cases hi : i ∈ s
  · rw [target, if_pos hi]
    exact h.nz gp weak lo i hi
  rw [target, if_neg hi]
  exact inv_ne_zero (h.clear gp weak lo hi)

/-- The normalized inverse distances have independent powers. -/
def Powers (p : Fin n → Space) (s : Finset (Fin n)) (x : V)
    (w v : Fin n → ℂ) : Prop :=
  ∀ i, v i ^ (if i ∈ s then 3 else 2 : ℕ) = target p s x w i

theorem Powers.nz (gp : General p) (weak : j ∉ s) (lo : 2 ≤ s.card)
    (h : Contact p j s x w) (hv : Powers p s x w v) (i) : v i ≠ 0 := by
  intro e
  have z := hv i
  apply target_ne gp weak lo h i
  rw [← z, e]
  split <;> norm_num

theorem Powers.solution (gp : General p) (weak : j ∉ s) (lo : 2 ≤ s.card)
    (h : Contact p j s x w) (hv : Powers p s x w v) :
    Solution p j s x (raw s j v) := by
  have nz := hv.nz gp weak lo h
  refine ⟨⟨h.null, ?_⟩, fun i hi => ?_, fun i => ?_⟩
  · have eq (i) (hi : i ∈ s) : ratio j (raw s j v) i = w i := by
      have a := hv i
      rw [target, if_pos hi, if_pos hi] at a
      rw [ratio, raw, if_pos hi, raw, if_neg weak, mul_pow, a,
        mul_div_cancel_right₀ _ (pow_ne_zero _ (nz j))]
    rw [Finset.sum_congr rfl (g := fun i => w i • arm p x i)
      (fun i hi => by rw [eq i hi])]
    exact h.balance
  · have a := hv i
    rw [target, if_neg hi, if_neg hi] at a
    rw [raw, if_neg hi, a, inv_mul_cancel₀ (h.clear gp weak lo hi)]
  · unfold raw
    split
    · exact mul_ne_zero (nz _) (nz _)
    · exact nz _

theorem Solution.powers (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 3)
    (h : Contact p j s x w) (hu : Solution p j s x u) :
    Powers p s x w (normalize s j u) := by
  intro i
  by_cases hi : i ∈ s
  · rw [target, if_pos hi, normalize, if_pos hi, if_pos hi, div_pow]
    exact hu.contact.unique gp lo (by omega) h i hi
  rw [target, if_neg hi, normalize, if_neg hi, if_neg hi]
  exact eq_inv_of_mul_eq_one_left (hu.outside i hi)

end Cut

end
end Max.Hypotheses.PolyMax.ComplexDegree
