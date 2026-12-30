import Max.Hypotheses.PolyMax.Scratch.Diagonal.Principal

/-! # The full family of sign pairs survives the collision limit

After division of the multiplier by t, only the sign at the pivot may
differ between two surviving labels. The resulting two-by-two blocks
are strictly diagonally dominant, including the off-diagonal term.
Thus no spacing condition on a subset of the Boolean cube is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PairBlocks

open Finset Signs Coordinates Collision Filter Topology
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Space} {q : I → ℝ} {j : I}

def rest (p : I → Space) (j : I) (s u : Finset I) :=
  ∏ i ∈ univ.erase j, (side p j i s + side p j i u)

def pair (p : I → Space) (q : I → ℝ) (j : I) (s u : Finset I) :=
  rest p j s u * q j ^ 3 * (if sign s j = sign u j then -729/1024 else 245/1024)

theorem weight (p : I → Space) (j : I) (s u : Finset I) :
    Tendsto (fun t => Weight.joint p (atRay p j s t) (atRay p j u (2*t)) / t)
      approach (𝓝 ((sign s j + 2*sign u j)*rest p j s u)) := by
  have h (i : I) := (side_limit p j i s 1).add (side_limit p j i u 2)
  simp only [one_mul] at h
  have lim := (tendsto_finsetProd (univ.erase j) (fun i _ => h i)).const_mul
    (sign s j + 2*sign u j)
  refine lim.congr' ?_
  filter_upwards [pos] with t ht
  rw [Weight.joint,← mul_prod_erase _ _ (mem_univ j),origin p j s ht,
    origin p j u (by positivity : 0 < 2*t)]
  field_simp

theorem limit (inj : Function.Injective p) (q : I → ℝ) (j : I) (s u : Finset I) :
    Tendsto (fun t => t^8 * SignedKernel.value p q (atRay p j s t) (atRay p j u (2*t)))
      approach (𝓝 (pair p q j s u)) := by
  have h := (weight p j s u).mul (Principal.limit inj q j s u)
  have eq : (sign s j + 2*sign u j)*rest p j s u *
      (q j • Principal.base (sign s j) (sign u j)).det = pair p q j s u := by
    rw [Matrix.det_smul,Fintype.card_fin,pair,
      ← Principal.constant (Principal.values s j) (Principal.values u j)]
    ring
  rw [eq] at h
  refine h.congr' ?_
  filter_upwards [pos] with t ht
  rw [Matrix.det_smul,Fintype.card_fin,SignedKernel.value]
  field_simp

omit [Fintype I] in
theorem sign_eq (s u : Finset I) (i : I) :
    sign s i = sign u i ↔ (i ∈ s ↔ i ∈ u) := by
  by_cases a : i ∈ s <;> by_cases b : i ∈ u <;> norm_num [sign,a,b]

def flip (j : I) (s : Finset I) := if j ∈ s then s.erase j else insert j s

omit [Fintype I] in
theorem different (s : Finset I) (j : I) : sign s j ≠ sign (flip j s) j := by
  rw [Ne,sign_eq]
  by_cases h : j ∈ s <;> simp [flip,h]

omit [Fintype I] in
theorem same (s : Finset I) {i j : I} (ne : i ≠ j) : i ∈ flip j s ↔ i ∈ s := by
  by_cases h : j ∈ s <;> simp [flip,h,ne]

theorem preserve (p : I → Space) (j : I) (s : Finset I) :
    rest p j s (flip j s) = rest p j s s := by
  refine prod_congr rfl fun i hi => ?_
  unfold side
  rw [(sign_eq _ _ i).mpr (same s (mem_erase.mp hi).1)]

theorem vanishes (p : I → Space) (q : I → ℝ) (j : I) {s u : Finset I}
    (ne : u ≠ s) (other : u ≠ flip j s) : pair p q j s u = 0 := by
  have ex : ∃ i, i ≠ j ∧ sign s i ≠ sign u i := by
    by_contra! h
    by_cases e : j ∈ u ↔ j ∈ s
    · apply ne
      ext i
      by_cases equal : i = j
      · exact equal ▸ e
      exact ((sign_eq _ _ i).mp (h i equal)).symm
    apply other
    ext i
    by_cases equal : i = j
    · subst i
      by_cases a : j ∈ u <;> by_cases b : j ∈ s <;> simp_all [flip]
    exact ((sign_eq _ _ i).mp (h i equal)).symm.trans (same s equal).symm
  obtain ⟨i,hi,h⟩ := ex
  have eq : sign u i = -sign s i := by
    rcases Principal.values s i with a|a <;>
      rcases Principal.values u i with b|b <;> simp_all
  rw [pair,rest,prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ i⟩)
    (by simp [side,eq]),zero_mul,zero_mul]

theorem nonsingular (inj : Function.Injective p) (charge : q j ≠ 0) :
    (Matrix.of (pair p q j)).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro s
  have f := different s j
  have ne : flip j s ≠ s := fun e => f (by rw [e])
  have live : rest p j s s ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (side_live inj (mem_erase.mp hi).1 s)
  simp only [Matrix.of_apply,Real.norm_eq_abs]
  rw [sum_eq_single (flip j s)]
  · rw [pair,pair,preserve,if_pos rfl,if_neg f,abs_mul,abs_mul (rest p j s s * q j ^ 3)]
    exact mul_lt_mul_of_pos_left (by norm_num) (abs_pos.mpr
      (mul_ne_zero live (pow_ne_zero _ charge)))
  · intro u hu different
    rw [vanishes p q j (mem_erase.mp hu).1 different,abs_zero]
  exact fun h => False.elim (h (mem_erase.mpr ⟨ne,mem_univ _⟩))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PairBlocks
