import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Euler

/-! # Extracting independent scalar equations -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open ContinuousLinearMap

abbrev Reading (n : ℕ) := ℝ × Signal × Sites n
abbrev Base (n : ℕ) := Fin n → ℝ × ℝ
abbrev Aug (n : ℕ) := ℝ × Base n
abbrev Selected (n : ℕ) := ℝ × ℝ × ℝ × Aug n

abbrev Index := Fin 3 ⊕ Fin 3

def part : Index → Signal →L[ℝ] ℝ
  | .inl k => (coord k).comp (fst ℝ Space Space)
  | .inr k => (coord k).comp (snd ℝ Space Space)

theorem pick {u : Space} (ne : u ≠ 0) : ∃ k : Fin 3, coord k u ≠ 0 := by
  by_contra! h
  apply ne
  ext i
  exact (coord_eq i _).symm.trans (h i)

theorem pick_part {u : Signal} (ne : u ≠ 0) : ∃ i, part i u ≠ 0 := by
  by_cases h : u.1 = 0
  · obtain ⟨k,hk⟩ := pick (u := u.2) (fun e => ne (Prod.ext h e))
    exact ⟨.inr k,hk⟩
  obtain ⟨k,hk⟩ := pick h
  exact ⟨.inl k,hk⟩

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem stack {L : E →L[ℝ] ℝ × V}
    (onto : Function.Surjective (fun y => (L y).2))
    (extra : ∃ y, (L y).1 ≠ 0 ∧ (L y).2 = 0) : Function.Surjective L := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := onto b
  obtain ⟨y,ne,zero⟩ := extra
  refine ⟨x + ((a-(L x).1)/(L y).1) • y,?_⟩
  rw [map_add,map_smul]
  apply Prod.ext <;> simp [hx,zero,ne]

theorem spare (T : Space →L[ℝ] ℝ × ℝ) : ∃ w, w ≠ 0 ∧ T w = 0 := by
  by_contra! h
  have inj : Function.Injective T := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr fun w hw => by_contra fun hn => h w hn hw)
  have dim := LinearMap.finrank_le_finrank_of_injective (f := T.toLinearMap) inj
  norm_num [Space,Module.finrank_prod] at dim

variable {n : ℕ}

abbrev Code (n : ℕ) := (Fin n → PairRows) × Fin n × Fin 3 × Index × Index

def base (c : Fin n → PairRows) : Sites n →L[ℝ] Base n :=
  pi fun i => (rows (c i)).comp (proj i)

def aug (c : Fin n → PairRows) (j : Fin n) (k : Fin 3) : Sites n →L[ℝ] Aug n :=
  ((coord k).comp (proj j)).prod (base c)

def lens (code : Code n) : Reading n →L[ℝ] Selected n :=
  let (c,j,k,r,s) := code
  let L := (fst ℝ Signal (Sites n)).comp (snd ℝ ℝ (Signal × Sites n))
  let M := (snd ℝ Signal (Sites n)).comp (snd ℝ ℝ (Signal × Sites n))
  (fst ℝ ℝ (Signal × Sites n)).prod <|
    ((part s).comp L).prod <| ((part r).comp L).prod ((aug c j k).comp M)

/-- One normalization, two physical components and the augmented
family of stationary-site equations. -/
theorem stack_lens {D : E →L[ℝ] Reading n} {c : Fin n → PairRows} {j : Fin n}
    {k : Fin 3} {r s : Index} (onto : Function.Surjective (fun u => aug c j k (D u).2.2))
    (first : ∃ u, part r (D u).2.1 ≠ 0 ∧ aug c j k (D u).2.2 = 0)
    (second : ∃ u, part s (D u).2.1 ≠ 0 ∧ part r (D u).2.1 = 0 ∧ aug c j k (D u).2.2 = 0)
    (norm : ∃ u, (D u).1 ≠ 0 ∧ (D u).2 = 0) :
    Function.Surjective ((lens (c,j,k,r,s)).comp D) := by
  let A := (lens (c,j,k,r,s)).comp D
  let B := (snd ℝ ℝ (ℝ × ℝ × Aug n)).comp A
  let C := (snd ℝ ℝ (ℝ × Aug n)).comp B
  have hC : Function.Surjective C := stack onto first
  have hB : Function.Surjective B := by
    obtain ⟨u,h,a,b⟩ := second
    exact stack hC ⟨u,h,Prod.ext a b⟩
  obtain ⟨u,h,e⟩ := norm
  refine stack hB ⟨u,h,?_⟩
  change (part s (D u).2.1,part r (D u).2.1,aug c j k (D u).2.2) = 0
  simp [e]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
