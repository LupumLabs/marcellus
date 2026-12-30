import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Rows

/-! # Two transverse components at each site -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open ContinuousLinearMap

abbrev Sites (n : ℕ) := Fin n → Space

/-- A center and a unit vector followed by two further spatial variables. -/
abbrev Block := Space × Space × Space × Space
abbrev Input (n : ℕ) := Sites n × ℝ × Block
abbrev Response (n : ℕ) := ℝ × Space × Sites n
abbrev Output (n : ℕ) := ℝ × ℝ × (Fin n → ℝ × ℝ)

def project {n : ℕ} (c : Fin n → PairRows) (k : Fin 3) : Response n →L[ℝ] Output n :=
  (fst ℝ ℝ (Space × Sites n)).prod <|
    (((coord k).comp (fst ℝ Space (Sites n))).prod
      (pi (fun i => (rows (c i)).comp ((proj i).comp (snd ℝ Space (Sites n)))))).comp
        (snd ℝ ℝ (Space × Sites n))

theorem project_apply {n : ℕ} (c : Fin n → PairRows) (k : Fin 3) (u : Response n) :
    project c k u = (u.1,coord k u.2.1,fun i => rows (c i) (u.2.2 i)) := rfl

private theorem third_direction (T : Space →L[ℝ] ℝ × ℝ) : ∃ w, w ≠ 0 ∧ T w = 0 := by
  by_contra! h
  have inj : Function.Injective T := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    fun w hw => by_contra fun hne => h w hne hw)
  have dim := LinearMap.finrank_le_finrank_of_injective (f := T.toLinearMap) inj
  norm_num [Space,Module.finrank_prod] at dim

private theorem onto_real {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : E →L[ℝ] ℝ × V} (first : ∃ x, (L x).1 ≠ 0)
    (rest : ∀ w, ∃ x, L x = (0,w)) : Function.Surjective L := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := first
  let y := (a / (L x).1) • x
  obtain ⟨z,hz⟩ := rest (b - (L y).2)
  refine ⟨y + z,?_⟩
  rw [map_add,hz,Prod.mk_add_mk,add_sub_cancel]
  apply Prod.ext
  · simp [y,hx]
  rfl

variable {n : ℕ}

def freeze (h : Sites n) : Input n := (h,0)

theorem project_rank (j : Fin n) {D : Input n →L[ℝ] Response n}
    (first : ∃ u, (D u).1 ≠ 0) (fixed : ∀ h, (D (freeze h)).1 = 0)
    (active : ∀ w, w ≠ 0 → (D (freeze (Pi.single j w))).2.1 ≠ 0)
    {H : Fin n → EndSpace} (last : ∀ h i, (D (freeze h)).2.2 i = H i (h i))
    (rank : ∀ i, ∃ c, Function.Surjective (rows c ∘ H i)) :
    ∃ (c : Fin n → PairRows) (k : Fin 3), Function.Surjective ((project c k).comp D) := by
  choose c onto using rank
  obtain ⟨w,ne,zero⟩ := third_direction ((rows (c j)).comp (H j))
  let b := freeze (Pi.single j w)
  obtain ⟨k,hk⟩ : ∃ k, coord k (D b).2.1 ≠ 0 := by
    by_contra! h
    apply active w ne
    ext i
    exact (coord_eq i _).symm.trans (h i)
  refine ⟨c,k,onto_real first ?_⟩
  let A := (project c k).comp D
  have hb : A b = (0,coord k (D b).2.1,0) := by
    change project c k (D (freeze _)) = _
    rw [project_apply,fixed]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change rows (c i) ((D (freeze (Pi.single j w))).2.2 i) = 0
    rw [last]
    by_cases he : i = j
    · subst i
      rw [Pi.single_eq_same]
      exact zero
    rw [Pi.single_eq_of_ne he,map_zero,map_zero]
  rintro ⟨r,y⟩
  choose h hh using fun i => onto i (y i)
  let a := freeze h
  have ha : A a = (0,(A a).2.1,y) := by
    change project c k (D (freeze h)) = _
    rw [project_apply,fixed]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact funext fun i => by
      change rows (c i) ((D (freeze h)).2.2 i) = y i
      rw [last]
      exact hh i
  let r' := (r-(A a).2.1) / coord k (D b).2.1
  refine ⟨a + r' • b,?_⟩
  change A (a + r' • b) = _
  rw [map_add,map_smul,hb,ha]
  simp [Prod.smul_mk,Prod.mk_add_mk,r',hk]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
