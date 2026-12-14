import Max.Arithmetic.FareyPaths
import Max.Arithmetic.FourLogFareyDominance
import Max.Arithmetic.FourLogFareyMinimum

/-!. The line count depends on the bit lengths of the relation
coordinates. It is independent of the numerical exponent cap. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogDescent FourLogMinors FourLogProducer FourLogSeed
open FourLogReplay FourLogWordCuts FourLogPinned QuadraticCrossings

set_option autoImplicit false

variable {c m : Vector4} {h : Fin 4 → ℕ} {E : ℕ} {l : Line} {r : Lift} {k j : ℤ}

open FourLogReduction

def strips : Line := ⟨Node.strip 0, ⟨1, 0, 1, 0⟩⟩

theorem strips_eval (i : ℤ) : strips.eval i = Node.strip i := by
  simp [strips, Line.eval, Node.strip, add_comm]

/-- One line for every integer strip together, then both children along
each row's path. Paths may overlap. Zero-weight rows remain relevant. -/
def cover (c m : Vector4) : List Line :=
  strips :: (List.finRange 4).flatMap fun i => paths (c i) (m i)

theorem cover_length (c m : Vector4) :
    (cover c m).length ≤ 1 + 16 * (supNorm c).log2 := by
  have each (i : Fin 4) : (paths (c i) (m i)).length ≤ 4 * (supNorm c).log2 := by
    have le : (c i).natAbs ≤ supNorm c :=
      Finset.le_sup (f := fun j => (c j).natAbs) (Finset.mem_univ i)
    apply (paths_length_log2 _ _).trans
    apply Nat.mul_le_mul_left
    by_cases zero : (c i).natAbs = 0
    · simp [zero]
    · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le zero).trans le)
  have bound := FourLogHeightCuts.flatMap_length (List.finRange 4)
    (fun i => paths (c i) (m i)) each
  simp only [cover, List.length_cons, List.length_finRange] at bound ⊢
  omega

theorem cover_unimodular (hl : l ∈ cover c m) : l.Unimodular := by
  rcases List.mem_cons.mp hl with rfl | hp
  · intro k
    simp [strips_eval, Node.strip]
  · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hp
    exact paths_unimodular hm

theorem represented {n : Node} (hr : n.Representative c m) :
    Represents (cover c m) n := by
  rcases hr with ⟨k, rfl⟩ | ⟨p, hp, ⟨i, hi⟩, child⟩
  · exact ⟨strips, List.mem_cons_self, k, strips_eval k⟩
  have rep : Represents (paths (c i) (m i)) n := by
    rcases child with rfl | rfl
    · exact (paths_cover hp hi).1
    · exact (paths_cover hp hi).2
  obtain ⟨u, hu, rest⟩ := rep
  exact ⟨u, List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
    ⟨i, List.mem_finRange i, hu⟩)), rest⟩

variable {p q : Vector4} (s : Seed p q c)

include s in
private lemma norm_pos : 0 < supNorm c := by
  by_contra! he
  have zero : ∀ i, c i = 0 := by
    intro i
    have le : (c i).natAbs ≤ supNorm c := Finset.le_sup (f := fun j => (c j).natAbs)
      (Finset.mem_univ i)
    omega
  have basis := s.basis
  simp [content, minor, zero] at basis

theorem representative_bound {n : Node} (hn : n.Adj) (hr : n.Representative c s.mate) :
    n.Bounded (supNorm c) := by
  rcases hr with ⟨k, rfl⟩ | ⟨z, hz, ⟨i, hi⟩, child⟩
  · have := norm_pos s
    simp only [Node.Bounded, Node.strip]
    omega
  · have le : (c i).natAbs ≤ supNorm c := Finset.le_sup (f := fun j => (c j).natAbs)
      (Finset.mem_univ i)
    have sum := Node.sum_le hz hi
    obtain ⟨hb, he, _⟩ := hz
    rcases child with rfl | rfl <;> simp only [Node.Bounded, Node.left, Node.right] <;> omega

theorem representative {t : Terms} (ht : WordFits p q c h E t) :
    ∃ v : Node, v.Adj ∧ v.Representative c s.mate ∧ v.Bounded (min E (supNorm c)) ∧
      ∃ r, Ready h (v.terms c s.mate r) ∧ (v.terms c s.mate r).product h ≤ t.product h := by
  obtain ⟨n, hn, r, rfl⟩ := normalize s ht.1.1
  obtain ⟨v, hv, rep, ready, hb, he, low⟩ := dominate hn ht.2
  obtain ⟨⟨_, b⟩, _, e⟩ := (Node.bounded_iff hn c s.mate r).mpr ht.1.2
  obtain ⟨⟨b0, b'⟩, e0, e'⟩ := representative_bound s hv rep
  exact ⟨v, hv, rep, ⟨⟨b0, by omega⟩, e0, by omega⟩, r, ready, low⟩

include s in
/-- Capping at the relation norm preserves even machine feasibility,
including vanishing weights and the two nonzero exponent constraint. -/
theorem cap_iff {J : ℕ} :
    WordFeasible p q c h E J ↔ WordFeasible p q c h (min E (supNorm c)) J := by
  constructor
  · rintro ⟨t, ht, hj⟩
    obtain ⟨v, hv, _, hb, r, ok, le⟩ := representative s ht
    exact ⟨_, ⟨⟨Node.candidate s hv r, (Node.bounded_iff hv _ _ _).mp hb⟩, ok⟩, le.trans hj⟩
  · rintro ⟨t, ⟨⟨ht, he⟩, ok⟩, hj⟩
    exact ⟨t, ⟨⟨ht, he.trans (min_le_left _ _)⟩, ok⟩, hj⟩

def minimum (h : Fin 4 → ℕ) (E : ℕ) : Option Terms :=
  let cap := min E (supNorm c)
  least h (cover c s.mate) fun l => l.minimum c s.mate h cap

theorem minimum_spec (h : Fin 4 → ℕ) (E : ℕ) :
    Minimum h (WordFits p q c h E) (minimum s h E) := by
  apply least_spec
  · intro l hl t eq
    have valid := cover_unimodular hl
    obtain ⟨r, k, hb, ok, rfl⟩ := (Line.minimum_spec valid).sound _ eq
    have hn : (l.eval k).Adj := ⟨hb.1.1, hb.2.1, valid k⟩
    exact ⟨⟨Node.candidate s hn r, ((Node.bounded_iff hn _ _ _).mp hb).trans
      (min_le_left _ _)⟩, ok⟩
  · intro t ht
    obtain ⟨v, hv, rep, hb, r, ok, le⟩ := representative s ht
    obtain ⟨l, hl, k, rfl⟩ := represented rep
    obtain ⟨u, eq, low⟩ :=
      (Line.minimum_spec (c := c) (m := s.mate) (h := h) (E := min E (supNorm c))
        (cover_unimodular hl)).covers _ ⟨r, k, hb, ok, rfl⟩
    exact ⟨l, hl, u, eq, low.trans le⟩

/-- Reuse the decisions made before exponent enumeration. A zero pair
limit routes every unresolved query to the complete compressed cover. -/
def solve (h : Fin 4 → ℕ) (E J : ℕ) : Option Terms :=
  match s.searchWords h E J 0 with
  | .infeasible => none
  | .found t => some t
  | .limit => (minimum s h E).filter fun t => t.product h ≤ J

theorem solve_spec (h : Fin 4 → ℕ) (E J : ℕ) :
    match solve s h E J with
    | some t => WordOptimum p q c h E t ∧ t.product h ≤ J
    | none => ¬ WordFeasible p q c h E J := by
  have fast := s.searchWords_spec h E J 0
  unfold solve
  cases eq : s.searchWords h E J 0 <;> rw [eq] at fast
  case infeasible => exact fast
  case found => exact fast
  case limit =>
    have best := minimum_spec s h E
    cases hm : minimum s h E with
    | none =>
      rintro ⟨u, hu, _⟩
      obtain ⟨t, ht, _⟩ := best.covers u hu
      rw [hm] at ht
      contradiction
    | some t =>
      have opt : WordOptimum p q c h E t := by
        refine ⟨best.sound _ hm, fun u hu => ?_⟩
        obtain ⟨v, hv, le⟩ := best.covers u hu
        rwa [Option.some.inj (hm.symm.trans hv)]
      by_cases hj : t.product h ≤ J
      · simpa [Option.filter, hj] using opt
      · simp only [Option.filter, decide_eq_true_eq, if_neg hj]
        rintro ⟨u, hu, hle⟩
        exact hj ((opt.minimum u hu).trans hle)

theorem solve_iff (h : Fin 4 → ℕ) (E J : ℕ) :
    (∃ t, solve s h E J = some t) ↔ WordFeasible p q c h E J := by
  have spec := solve_spec s h E J
  cases eq : solve s h E J <;> rw [eq] at spec
  · exact iff_of_false (by simp) spec
  · exact iff_of_true ⟨_, rfl⟩ ⟨_, spec.1.fits, spec.2⟩

end Max.Arithmetic.Farey
