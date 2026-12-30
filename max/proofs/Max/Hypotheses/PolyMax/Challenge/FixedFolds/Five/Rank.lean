import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Linear

/-! # Four additional rows at five sites -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {D : Input n →L[ℝ] Reading n} {H : Fin n → EndSpace}
  {c : Fin n → PairRows} {p : Sites n} {q : Fin n → ℝ} {x v : Space}

private theorem augment (j : Fin n)
    (last : ∀ h i, (D (freeze h)).2.2 i = H i (h i))
    (rank : ∀ i, Function.Surjective (rows (c i) ∘ H i))
    (free : Function.Surjective (fun u => (D u).2.2 j)) :
    ∃ k, Function.Surjective (fun u => aug c j k (D u).2.2) := by
  obtain ⟨w,ne,zero⟩ := spare (rows (c j))
  obtain ⟨k,hk⟩ := pick ne
  obtain ⟨u,hu⟩ := free w
  let A := (ContinuousLinearMap.snd ℝ Signal (Sites n)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Signal × Sites n)).comp D)
  refine ⟨k,stack (L := (aug c j k).comp A) ?_ ?_⟩
  · intro y
    choose h hh using fun i => rank i (y i)
    refine ⟨freeze h,?_⟩
    funext i
    change rows (c i) ((D (freeze h)).2.2 i) = y i
    rw [last]
    exact hh i
  choose h hh using fun i => rank i (-rows (c i) ((D u).2.2 i))
  let b (i : Fin n) := if i = j then (0 : Space) else h i
  have eq (i : Fin n) : (D (u+freeze b)).2.2 i = (D u).2.2 i + H i (b i) := by
    rw [map_add,← last]
    rfl
  have jo : (D (u+freeze b)).2.2 j = w := by rw [eq]; simp [b,hu]
  refine ⟨u+freeze b,?_,?_⟩
  · change coord k ((D (u+freeze b)).2.2 j) ≠ 0
    rwa [jo]
  funext i
  change rows (c i) ((D (u+freeze b)).2.2 i) = 0
  by_cases e : i = j
  · subst i
    rwa [jo]
  rw [eq,map_add,show b i = h i from if_neg e]
  exact add_eq_zero_iff_eq_neg.mpr (by simpa using congrArg Neg.neg (hh i).symm)

private theorem third (hn : 3 ≤ n) (a i : Fin n) : ∃ j, j ≠ a ∧ j ≠ i := by
  have h : ({a,i} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (Finset.card_insert_le _ _).trans_lt (by simp; omega)
  obtain ⟨j,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨j,by simpa using out⟩

def speed {n : ℕ} (i : Fin n) (w : Space) : Input n :=
  freeze (-(Pi.single i w : Sites n))

private theorem silent (last : ∀ h i, (D (freeze h)).2.2 i = H i (h i))
    {i j : Fin n} (ne : j ≠ i) (k : Fin 3) {w : Space} (zero : rows (c i) (H i w) = 0) :
    aug c j k (D (speed i w)).2.2 = 0 := by
  apply Prod.ext
  · change coord k ((D (freeze _)).2.2 j) = 0
    rw [last,Pi.neg_apply,Pi.single_eq_of_ne ne,neg_zero,map_zero,map_zero]
  funext l
  change rows (c l) ((D (freeze _)).2.2 l) = 0
  rw [last,Pi.neg_apply,map_neg,map_neg]
  by_cases eq : l = i
  · subst l
    rw [Pi.single_eq_same,zero,neg_zero]
  rw [Pi.single_eq_of_ne eq,map_zero,map_zero,neg_zero]

/-- Two independent physical signals survive the two-row constraints.
Restore the full gradient at a different site using the auxiliary variables. -/
theorem rank (hn : 3 ≤ n) (span : affineSpan ℝ (Set.range p) = ⊤)
    (away : ∀ i, x ≠ p i) (hq : ∀ i, q i ≠ 0) (hv : v ≠ 0)
    (last : ∀ h i, (D (freeze h)).2.2 i = H i (h i))
    (pair : ∀ i w, (D (speed i w)).2.1 = q i • signal (x-p i) v w)
    (rank : ∀ i, ∃ c, Function.Surjective (rows c ∘ H i))
    (free : ∀ j, Function.Surjective (fun u => (D u).2.2 j))
    (norm : ∃ u, (D u).1 ≠ 0 ∧ (D u).2 = 0) :
    ∃ code, Function.Surjective ((lens code).comp D) := by
  choose c onto using rank
  choose w ne zero using fun i => spare ((rows (c i)).comp (H i))
  let a : Fin n := ⟨0,by omega⟩
  let u i := speed i (w i)
  let Y i := (D (u i)).2.1
  have yi (i) : Y i = q i • signal (x-p i) v (w i) := pair i (w i)
  have nz : Y a ≠ 0 := by
    rw [yi]
    exact smul_ne_zero (hq a) (fun e => action_ne (sub_ne_zero.mpr (away a))
      (ne a) (congrArg Prod.fst e))
  obtain ⟨r,hr⟩ := pick_part nz
  let t i := part r (Y i) / part r (Y a)
  obtain ⟨i,ind⟩ : ∃ i, Y i - t i • Y a ≠ 0 := by
    by_contra! bad
    exact not_proportional span away hq hv ne (Y a) t
      (fun i => (yi i).symm.trans (sub_eq_zero.mp (bad i)))
  obtain ⟨s,hs⟩ := pick_part ind
  obtain ⟨j,ja,ji⟩ := third hn a i
  obtain ⟨k,surj⟩ := augment j last onto (free j)
  have ha := silent (c := c) last ja k (w := w a) (zero a)
  have hi := silent (c := c) last ji k (w := w i) (zero i)
  refine ⟨(c,j,k,r,s),stack_lens surj ⟨u a,hr,ha⟩ ⟨u i - t i • u a,?_,?_,?_⟩ norm⟩
  · rw [map_sub,map_smul]
    exact hs
  · rw [map_sub,map_smul]
    change part r (Y i - t i • Y a) = 0
    rw [map_sub,map_smul,smul_eq_mul,show t i = part r (Y i) / part r (Y a) from rfl,div_mul_cancel₀ _ hr,sub_self]
  rw [map_sub,map_smul]
  change aug c j k ((D (speed i _)).2.2 - t i • (D (speed a _)).2.2) = 0
  rw [map_sub,map_smul,hi,ha,smul_zero,sub_zero]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
