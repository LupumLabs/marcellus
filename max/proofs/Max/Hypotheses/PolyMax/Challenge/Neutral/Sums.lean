import Max.Hypotheses.PolyMax.Challenge.Strengths

/-! # Avoiding all short charge relations except neutrality

Subtract the total from one charge. A collision of two sums after
this operation lifts to a collision before it, at twice the budget.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Neutral

open Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {n h : ℕ} {q : Fin n → ℝ}

/-- Equal bounded sums have coefficient vectors differing by a constant. -/
def Independent (h : ℕ) (q : Fin n → ℝ) : Prop :=
  ∀ a b : Fin n → Fin (h+1), (∑ i, (a i).val * q i) = ∑ i, (b i).val * q i →
    ∀ i j, (a i).val + (b j).val = (b i).val + (a j).val

theorem Independent.smul (d : Independent h q) {t : ℝ} (ht : t ≠ 0) :
    Independent h (t • q) := by
  intro a b eq
  apply d a b
  apply mul_left_cancel₀ ht
  simpa only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm] using eq

/-- Omitting any one label removes the exceptional relation. -/
theorem Independent.delete {q : Fin (n+1) → ℝ} (d : Independent h q) (j : Fin (n+1)) :
    DistinctSums h (q ∘ j.succAbove) := by
  intro a b eq
  let A : Fin (n+1) → Fin (h+1) := j.insertNth (0 : Fin (h+1)) a
  let B : Fin (n+1) → Fin (h+1) := j.insertNth (0 : Fin (h+1)) b
  have lifted : ∑ i, (A i).val * q i = ∑ i, (B i).val * q i := by
    rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_succAbove (fun i => (B i).val * q i) j]
    simpa [A,B,Function.comp_def] using eq
  funext i
  exact Fin.ext (by simpa [A,B] using d _ _ lifted (j.succAbove i) j)

private def correct (j : Fin n) (r : Fin n → ℝ) (i : Fin n) :=
  r i - if i = j then ∑ k, r k else 0

private theorem eval (j : Fin n) (r : Fin n → ℝ) (a : Fin n → Fin (h+1)) :
    ∑ i, (a i).val * correct j r i = (∑ i, (a i).val * r i) - (a j).val * ∑ i, r i := by
  simp [correct,mul_sub,mul_ite,sum_sub_distrib]

private theorem independent (j : Fin n) {r : Fin n → ℝ} (d : DistinctSums (h+h) r) :
    Independent h (correct j r) := by
  intro a b eq
  rw [eval,eval] at eq
  let plus (u v : Fin n → Fin (h+1)) (i : Fin n) : Fin (h+h+1) :=
    ⟨(u i).val + (v j).val,by omega⟩
  have equal : plus a b = plus b a := by
    apply d
    simp only [plus,Nat.cast_add,add_mul,sum_add_distrib,← mul_sum]
    linarith
  intro i k
  have a₁ : (a i).val + (b j).val = (b i).val + (a j).val := congrArg Fin.val (congrFun equal i)
  have a₂ : (a k).val + (b j).val = (b k).val + (a j).val := congrArg Fin.val (congrFun equal k)
  omega

theorem frequently_rational (hn : 0 < n) (mass : ∑ i, q i = 0) (h : ℕ) :
    ∃ᶠ r in 𝓝 q, (∑ i, r i) = 0 ∧ Independent h r ∧
      ∃ u : Fin n → ℚ, (fun i => (u i : ℝ)) = r := by
  let j : Fin n := ⟨0,hn⟩
  have ct : Continuous (correct j) := by
    apply continuous_pi
    intro i
    unfold correct
    split_ifs <;> fun_prop
  have fix : correct j q = q := by funext i; simp [correct,mass]
  have tend : Tendsto (correct j) (𝓝 q) (𝓝 q) := by simpa only [fix] using ct.tendsto q
  apply tend.frequently
  refine (DistinctSums.frequently_rational q (h+h)).mono ?_
  rintro r ⟨d,u,rfl⟩
  refine ⟨by simp [correct,sum_sub_distrib],independent j d,
    fun i => u i - if i = j then ∑ k, u k else 0,?_⟩
  funext i
  by_cases eq : i = j <;> simp [correct,eq]

end
end Max.Hypotheses.PolyMax.Challenge.Neutral
