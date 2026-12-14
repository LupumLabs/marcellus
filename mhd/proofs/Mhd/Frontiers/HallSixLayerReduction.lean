import Mhd.Frontiers.HallSixLayerTerminal

/-! Existence of unrestricted storage reduces to the distinct modal rates.
Compression can only remove nonnegative terms from the Gram penalty. Assembly
requires just one storage for each distinct rate, including at contrast zero. -/

namespace Mhd.HallSixLayer

noncomputable section

/-- Symmetry is required for every pair of arguments. Together with live
range it forces linearity on the live space. -/
structure Feasible (strict : Bool) (c l : ℝ) (A : State → State) : Prop where
  image : ∀ q, OnLive q → OnLive (A q)
  symm : ∀ q p, OnLive q → OnLive p → pair q (A p) = pair (A q) p
  bounds : ∀ q, OnLive q → q ≠ 0 →
    1/2 * pair q q < pair q (A q) ∧ pair q (A q) < 2 * pair q q
  weak : ∀ q, OnLive q → 0 ≤ terminal c l q (A q)
  strong : strict = true → ∀ q, OnLive q → q ≠ 0 → 0 < terminal c l q (A q)

structure Feasible4 (strict : Bool) (r l : ℝ) (U : Vec → Vec) : Prop where
  symm : ∀ x y, dotProduct x (U y) = dotProduct (U x) y
  bounds : ∀ x, x ≠ 0 →
    1/2 * dotProduct x x < dotProduct x (U x) ∧ dotProduct x (U x) < 2 * dotProduct x x
  weak : ∀ x, 0 ≤ terminal4 r l x (U x)
  strong : strict = true → ∀ x, x ≠ 0 → 0 < terminal4 r l x (U x)

variable {strict : Bool} {r c l : ℝ} {A : State → State} {U : Vec → Vec}

/-- Recover the actual four by four matrix from the bilinear symmetry test. -/
theorem Feasible4.matrix (h : Feasible4 strict r l U) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, B i j = B j i) ∧
      ∀ x, U x = B.mulVec x := by
  let e : Fin 4 → Vec := fun i j => if j = i then 1 else 0
  have hv (i : Fin 4) (x : Vec) : U x i = dotProduct (U (e i)) x := by
    rw [← h.symm]
    simp [dotProduct, e]
  refine ⟨Matrix.of (fun i => U (e i)), ?_, fun x => funext (fun i => hv i x)⟩
  intro i j
  change U (e i) j = U (e j) i
  rw [hv j]
  simp [dotProduct, e]

def embed (k : Fin 4) (x : Vec) : State :=
  fromModes (fun j => if j = k then x else 0)

def compress (A : State → State) (k : Fin 4) (x : Vec) : Vec :=
  toModes (A (embed k x)) k

theorem embed_live (k : Fin 4) (x : Vec) : OnLive (embed k x) := ofModes_live _

theorem embed_mode (k : Fin 4) (x : Vec) : toModes (embed k x) k = x := by
  simp [embed, to_from]

theorem pair_embed (q : State) (k : Fin 4) (x : Vec) :
    pair q (embed k x) = dotProduct (toModes q k) x := by
  rw [pair_modes _ _ (embed_live _ _)]
  simp [embed, to_from, apply_ite (dotProduct _), dotProduct_zero]

theorem embed_pair (q : State) (k : Fin 4) (x : Vec) :
    pair (embed k x) q = dotProduct x (toModes q k) := by
  rw [dotProduct_comm, ← pair_embed]
  exact Finset.sum_congr rfl (fun _ _ => dotProduct_comm _ _)

/-- The live-space tests already imply linearity, even though an arbitrary
full-space extension enters the definition as a function. -/
theorem Feasible.linear (h : Feasible strict c l A) (a b : ℝ) {q p : State}
    (hq : OnLive q) (hp : OnLive p) :
    A (a • q + b • p) = a • A q + b • A p := by
  have hu : OnLive (a • q + b • p) :=
    fun i => ((hq i).smul _).add ((hp i).smul _)
  have hv : OnLive (a • A q + b • A p) :=
    fun i => ((h.image _ hq i).smul _).add ((h.image _ hp i).smul _)
  have hd (u v w : State) : pair u (a • v + b • w) = a * pair u v + b * pair u w := by
    simp [pair, dotProduct_add, dotProduct_smul, Finset.sum_add_distrib, Finset.mul_sum]
  have he (k : Fin 4) (x : Vec) :
      dotProduct x (toModes (A (a • q + b • p)) k) =
      dotProduct x (toModes (a • A q + b • A p) k) := by
    rw [← embed_pair, ← embed_pair, h.symm _ _ (embed_live _ _) hu,
      hd, hd, h.symm _ _ (embed_live _ _) hq, h.symm _ _ (embed_live _ _) hp]
  rw [← from_to (h.image _ hu), ← from_to hv]
  apply congrArg fromModes
  funext k i
  simpa [dotProduct] using he k (fun j => if j = i then 1 else 0)

theorem embed_ne (k : Fin 4) {x : Vec} (hx : x ≠ 0) : embed k x ≠ 0 := by
  intro h
  have he := embed_mode k x
  rw [h, show toModes 0 = 0 by simpa using toModes_smul 0 (0 : State)] at he
  exact hx he.symm

private theorem terminal_zero (r l : ℝ) (y : Vec) : terminal4 r l 0 y ≤ 0 := by
  have hg : modalG r l 0 = 0 := by funext i; fin_cases i <;> simp [modalG]
  rw [terminal4, hg, zero_dotProduct, dotProduct_zero, mul_zero, add_zero, zero_sub]
  apply neg_nonpos.mpr
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

/-- On an isolated input mode, all other output modes contribute only a
negative square. This applies to arbitrary storage, even with mode coupling. -/
theorem compression_ineq (c l : ℝ) (k : Fin 4) (x : Vec) {p : State} (hp : OnLive p) :
    terminal c l (embed k x) p ≤ terminal4 (multiplier c k) l x (toModes p k) := by
  rw [terminal_modes _ _ (embed_live _ _) hp, embed, to_from]
  calc
    _ ≤ ∑ j : Fin 4, if j = k then terminal4 (multiplier c j) l x (toModes p j) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j = k
      · simp [h]
      · simpa [h] using terminal_zero (multiplier c j) l (toModes p j)
    _ = _ := by simp

theorem Feasible.compress (h : Feasible strict c l A) (k : Fin 4) :
    Feasible4 strict (multiplier c k) l (HallSixLayer.compress A k) where
  symm x y := by
    simpa only [embed_pair, pair_embed, HallSixLayer.compress] using
      h.symm _ _ (embed_live k x) (embed_live k y)
  bounds x hx := by
    simpa only [embed_pair, embed_mode, HallSixLayer.compress] using
      h.bounds _ (embed_live k x) (embed_ne k hx)
  weak x := (h.weak _ (embed_live k x)).trans
    (compression_ineq c l k x (h.image _ (embed_live k x)))
  strong hs x hx := (h.strong hs _ (embed_live k x) (embed_ne k hx)).trans_le
    (compression_ineq c l k x (h.image _ (embed_live k x)))

private theorem has_mode {q : State} (hq : OnLive q) (hne : q ≠ 0) :
    ∃ k, toModes q k ≠ 0 := by
  by_contra! h
  have hz : toModes q = 0 := funext h
  have h0 : toModes 0 = 0 := by simpa using toModes_smul 0 (0 : State)
  have hl : OnLive 0 := by intro i; simp [Live]
  exact hne (by rw [← from_to hq, hz, ← h0, from_to hl])

theorem assemble {B : Fin 4 → Vec → Vec}
    (h : ∀ k, Feasible4 strict (multiplier c k) l (B k)) :
    Feasible strict c l (pullback B) where
  image _ _ := ofModes_live _
  symm q p _ hp := by
    unfold pullback
    rw [pair_modes _ _ (ofModes_live _), pair_modes _ _ hp, to_from, to_from]
    exact Finset.sum_congr rfl (fun k _ => (h k).symm _ _)
  bounds q hq hne := by
    obtain ⟨k, hk⟩ := has_mode hq hne
    unfold pullback
    rw [pair_modes _ _ hq, pair_modes _ _ (ofModes_live _), to_from, Finset.mul_sum,
      Finset.mul_sum]
    have hb := (h k).bounds _ hk
    constructor
    · apply Finset.sum_lt_sum _ ⟨k, Finset.mem_univ _, hb.1⟩
      intro j _
      by_cases hj : toModes q j = 0
      · simp [hj]
      · exact ((h j).bounds _ hj).1.le
    · apply Finset.sum_lt_sum _ ⟨k, Finset.mem_univ _, hb.2⟩
      intro j _
      by_cases hj : toModes q j = 0
      · simp [hj]
      · exact ((h j).bounds _ hj).2.le
  weak q hq := by
    rw [terminal_pullback _ _ _ hq]
    exact Finset.sum_nonneg (fun k _ => (h k).weak _)
  strong hs q hq hne := by
    obtain ⟨k, hk⟩ := has_mode hq hne
    rw [terminal_pullback _ _ _ hq]
    exact Finset.sum_pos' (fun j _ => (h j).weak _) ⟨k, Finset.mem_univ _, (h k).strong hs _ hk⟩

/-- One matrix is selected per rate, so a collision yields a common pullback. -/
def byRate (c : ℝ) (U V : Vec → Vec) (j : Fin 4) : Vec → Vec :=
  if multiplier c j = 1 then U else V

theorem separate_iff (strict : Bool) (c l : ℝ) :
    (∃ A, Feasible strict c l A) ↔
      (∃ U, Feasible4 strict 1 l U) ∧ (∃ V, Feasible4 strict (1 + 2*c/3) l V) := by
  constructor
  · rintro ⟨A, h⟩
    exact ⟨⟨_, h.compress 0⟩, ⟨_, h.compress 2⟩⟩
  · rintro ⟨⟨U, hu⟩, ⟨V, hv⟩⟩
    refine ⟨pullback (byRate c U V), assemble ?_⟩
    intro j
    unfold byRate
    split
    · next hj => rw [hj]; exact hu
    · next hj =>
        have hr : multiplier c j = 1 + 2*c/3 := by
          fin_cases j <;> first | rfl | exact (hj rfl).elim
        rw [hr]
        exact hv

theorem common_iff (strict : Bool) (c l : ℝ) (U : Vec → Vec) :
    Feasible strict c l (pullback (fun _ => U)) ↔
      Feasible4 strict 1 l U ∧ Feasible4 strict (1 + 2*c/3) l U := by
  constructor
  · intro h
    have hc (k : Fin 4) : compress (pullback (fun _ => U)) k = U := by
      funext x
      rw [compress, pullback, to_from, embed_mode]
    exact ⟨hc 0 ▸ h.compress 0, hc 2 ▸ h.compress 2⟩
  · rintro ⟨h, h'⟩
    apply assemble
    intro k
    fin_cases k
    · exact h
    · exact h
    · exact h'
    · exact h'

end
end Mhd.HallSixLayer
