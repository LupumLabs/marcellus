import Mathlib

/-! The nine-cell patch in exact rational normals: the unit cube `C0 = [0,1]³` and the eight half
cubes of `[1,2] × [0,1]²`. Four half cubes meet the hanging face `x = 1`. A field carries one
constant positive coordinate normal per face, as in the lowest-order Raviart-Thomas space. The
squared mismatch of a cell of side `h` is `h³` times the sum over the three axes of
`(f² + f l + l²) / 3`, with `f, l` the low and high normals on that axis. This is the exact
rational model of the cell mass; its identity with a Lebesgue integral is not proved here. Words
over `65536` appear only in `Kernel`, as a transcription in `ℤ`; no Rust kernel exists for this
patch. -/

namespace Navier.HangingFaceFlux.NineCell

/-- Cell `0` is `C0`. Cell `1 + a + 2 b + 4 c` is the half cube with lower corner
`(1 + a / 2, b / 2, c / 2)`. -/
abbrev Cell := Fin 9

/-- Face `2 k + e` lies on axis `k` (`x, y, z`), at the low end for `e = 0`. -/
abbrev Face := Fin 6

/-- Positive coordinate normals on the six faces of every cell. -/
abbrev Field := Cell → Face → ℚ

def coarse : Cell := 0

theorem fine_lt (a b c : Fin 2) : 1 + a.val + 2 * b.val + 4 * c.val < 9 := by
  have := a.isLt; have := b.isLt; have := c.isLt; omega

theorem lo_lt (k : Fin 3) : 2 * k.val < 6 := by have := k.isLt; omega

theorem hi_lt (k : Fin 3) : 2 * k.val + 1 < 6 := by have := k.isLt; omega

def fine (a b c : Fin 2) : Cell := ⟨1 + a + 2 * b + 4 * c, fine_lt a b c⟩

def lo (k : Fin 3) : Face := ⟨2 * k, lo_lt k⟩

def hi (k : Fin 3) : Face := ⟨2 * k + 1, hi_lt k⟩

/-- Physical side length. -/
def side (K : Cell) : ℚ := if K = coarse then 1 else 1 / 2

/-! ## Mass, divergence and coordinates -/

/-- The bilinear form of one axis, `(f² + f l + l²) / 3` on the diagonal. -/
def axisForm (f l f' l' : ℚ) : ℚ := (2 * f * f' + f * l' + l * f' + 2 * l * l') / 6

def bil (f g : Face → ℚ) : ℚ := ∑ k : Fin 3, axisForm (f (lo k)) (f (hi k)) (g (lo k)) (g (hi k))

/-- Inner product over the nine cells, each counted once and weighted by its volume
`side K ^ 3`. -/
def inner (u v : Field) : ℚ := ∑ K, side K ^ 3 * bil (u K) (v K)

/-- Squared mismatch of a field (the difference of a target and a candidate). -/
def normSq (u : Field) : ℚ := inner u u

/-- Net outward normal sum; the integrated divergence is `side K ^ 2 * net u K`. -/
def net (u : Field) (K : Cell) : ℚ := ∑ k : Fin 3, (u K (hi k) - u K (lo k))

theorem inner_comm (u v : Field) : inner u v = inner v u := by
  unfold inner bil axisForm
  congr 1; funext K; congr 1; congr 1; funext k; ring

theorem inner_add_left (u u' v : Field) : inner (u + u') v = inner u v + inner u' v := by
  simp only [inner, bil, axisForm, ← Finset.sum_add_distrib, Pi.add_apply]
  congr 1; funext K; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; congr 1; funext k; ring

theorem inner_smul_left (t : ℚ) (u v : Field) : inner (t • u) v = t * inner u v := by
  simp only [inner, bil, axisForm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  congr 1; funext K; congr 1; funext k; ring

theorem inner_sub_left (u u' v : Field) : inner (u - u') v = inner u v - inner u' v := by
  rw [sub_eq_add_neg, inner_add_left, neg_eq_neg_one_mul, show (-1 * u' : Field) = (-1 : ℚ) • u'
    from by funext K f; simp, inner_smul_left]; ring

theorem axisForm_self (f l : ℚ) : axisForm f l f l = (f ^ 2 + f * l + l ^ 2) / 3 := by
  unfold axisForm; ring

theorem normSq_nonneg (u : Field) : 0 ≤ normSq u := by
  unfold normSq inner bil
  apply Finset.sum_nonneg; intro K _
  have hs : 0 ≤ side K ^ 3 := by unfold side; split_ifs <;> norm_num
  apply mul_nonneg hs; apply Finset.sum_nonneg; intro k _
  rw [axisForm_self]
  nlinarith [sq_nonneg (u K (lo k) + u K (hi k)), sq_nonneg (u K (lo k)), sq_nonneg (u K (hi k))]

/-- Expansion along one direction. -/
theorem normSq_add_smul (u v : Field) (t : ℚ) :
    normSq (u + t • v) = normSq u + 2 * t * inner u v + t ^ 2 * normSq v := by
  simp only [normSq, inner, bil, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [axisForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- If `g` is orthogonal to `n`, the mismatch of `g + n` is at least that of `g`. -/
theorem normSq_le_of_orthogonal {g n : Field} (h : inner g n = 0) : normSq g ≤ normSq (g + n) := by
  have e := normSq_add_smul g n 1
  rw [one_smul] at e
  rw [e, h]; nlinarith [normSq_nonneg n]

/-! ## Constraints -/

/-- The twelve faces shared by two half cubes: the low cell with its high face on axis `k`, and the
cell across with its low face. -/
def shared : Fin 12 → (Cell × Face) × (Cell × Face) :=
  ![((fine 0 0 0, hi 0), (fine 1 0 0, lo 0)), ((fine 0 1 0, hi 0), (fine 1 1 0, lo 0)),
    ((fine 0 0 1, hi 0), (fine 1 0 1, lo 0)), ((fine 0 1 1, hi 0), (fine 1 1 1, lo 0)),
    ((fine 0 0 0, hi 1), (fine 0 1 0, lo 1)), ((fine 1 0 0, hi 1), (fine 1 1 0, lo 1)),
    ((fine 0 0 1, hi 1), (fine 0 1 1, lo 1)), ((fine 1 0 1, hi 1), (fine 1 1 1, lo 1)),
    ((fine 0 0 0, hi 2), (fine 0 0 1, lo 2)), ((fine 1 0 0, hi 2), (fine 1 0 1, lo 2)),
    ((fine 0 1 0, hi 2), (fine 0 1 1, lo 2)), ((fine 1 1 0, hi 2), (fine 1 1 1, lo 2))]

/-- Normal continuity on the twelve faces inside the block of half cubes. -/
def FineTied (u : Field) : Prop :=
  ∀ i, u (shared i).1.1 (shared i).1.2 = u (shared i).2.1 (shared i).2.2

/-- Weak conformity on the hanging face: the coarse face flux (area one) equals the sum of the four
fine face fluxes (area `1/4` each). -/
def WeakTie (u : Field) : Prop :=
  4 * u coarse (hi 0) = ∑ b : Fin 2, ∑ c : Fin 2, u (fine 0 b c) (lo 0)

/-- Native conformity: each of the four fine normals equals the coarse normal. -/
def NativeTie (u : Field) : Prop := ∀ b c, u (fine 0 b c) (lo 0) = u coarse (hi 0)

/-- The twenty-five faces on the boundary of `[0,2] × [0,1]²`. -/
def exterior : Fin 25 → Cell × Face :=
  ![(coarse, lo 0), (coarse, lo 1), (coarse, hi 1), (coarse, lo 2), (coarse, hi 2),
    (fine 0 0 0, lo 1), (fine 0 0 0, lo 2), (fine 1 0 0, hi 0), (fine 1 0 0, lo 1),
    (fine 1 0 0, lo 2), (fine 0 1 0, hi 1), (fine 0 1 0, lo 2), (fine 1 1 0, hi 0),
    (fine 1 1 0, hi 1), (fine 1 1 0, lo 2), (fine 0 0 1, lo 1), (fine 0 0 1, hi 2),
    (fine 1 0 1, hi 0), (fine 1 0 1, lo 1), (fine 1 0 1, hi 2), (fine 0 1 1, hi 1),
    (fine 0 1 1, hi 2), (fine 1 1 1, hi 0), (fine 1 1 1, hi 1), (fine 1 1 1, hi 2)]

/-- The boundary faces by rule: every coarse face but `x = 1`, and on the half cube `(a, b, c)` the
face of axis `k` at the end given by its `k`-th bit, except the hanging face. -/
def OnBoundary (K : Cell) (f : Face) : Prop :=
  (K = coarse ∧ f ≠ hi 0) ∨
    ∃ a b c : Fin 2, K = fine a b c ∧ (a = 1 ∧ f = hi 0 ∨
      f = (if b = 0 then lo 1 else hi 1) ∨ f = (if c = 0 then lo 2 else hi 2))

instance (K : Cell) (f : Face) : Decidable (OnBoundary K f) := by unfold OnBoundary; infer_instance

/-- The table `exterior` lists the boundary faces, each once. -/
theorem exterior_spec : (∀ K f, OnBoundary K f ↔ ∃ i, exterior i = (K, f)) ∧
    Function.Injective exterior := by
  refine ⟨by decide +kernel, ?_⟩
  intro i j h
  revert i j; decide +kernel

/-- Zero normals on the boundary of the patch. -/
def Closed (u : Field) : Prop := ∀ i, u (exterior i).1 (exterior i).2 = 0

/-- Zero divergence on all nine cells. -/
def Sourceless (u : Field) : Prop := ∀ K, net u K = 0

instance (u : Field) : Decidable (FineTied u) := by unfold FineTied; infer_instance
instance (u : Field) : Decidable (WeakTie u) := by unfold WeakTie; infer_instance
instance (u : Field) : Decidable (NativeTie u) := by unfold NativeTie; infer_instance
instance (u : Field) : Decidable (Closed u) := by unfold Closed; infer_instance
instance (u : Field) : Decidable (Sourceless u) := by unfold Sourceless; infer_instance

/-! ## The spaces -/

def weakSpace : Submodule ℚ Field where
  carrier := {u | FineTied u ∧ WeakTie u}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨fun i => by simp [hu i, hv i], ?_⟩
    simp only [WeakTie, Pi.add_apply, Finset.sum_add_distrib] at *; linarith
  zero_mem' := ⟨fun _ => rfl, by simp [WeakTie]⟩
  smul_mem' := by
    rintro t u ⟨hu, hu'⟩
    refine ⟨fun i => by simp [hu i], ?_⟩
    simp only [WeakTie, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *; rw [← hu']; ring

def nativeSpace : Submodule ℚ Field where
  carrier := {u | FineTied u ∧ NativeTie u}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨fun i => by simp [hu i, hv i], fun b c => by simp [hu' b c, hv' b c]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' := by
    rintro t u ⟨hu, hu'⟩
    exact ⟨fun i => by simp [hu i], fun b c => by simp [hu' b c]⟩

/-- Homogeneous data: zero divergence on every cell and zero boundary normals. -/
def homogeneous : Submodule ℚ Field where
  carrier := {u | Sourceless u ∧ Closed u}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨fun K => ?_, fun i => by simp [hu' i, hv' i]⟩
    have h1 := hu K; have h2 := hv K
    simp only [net, Pi.add_apply] at h1 h2 ⊢
    calc _ = ∑ k : Fin 3, ((u K (hi k) - u K (lo k)) + (v K (hi k) - v K (lo k))) := by
          congr 1; funext k; ring
      _ = 0 := by rw [Finset.sum_add_distrib, h1, h2, add_zero]
  zero_mem' := ⟨fun K => by simp [net], fun _ => rfl⟩
  smul_mem' := by
    rintro t u ⟨hu, hu'⟩
    refine ⟨fun K => ?_, fun i => by simp [hu' i]⟩
    have h1 := hu K
    simp only [net, Pi.smul_apply, smul_eq_mul] at *
    rw [← mul_zero t, ← h1, Finset.mul_sum]; congr 1; funext k; ring

def weakKernel : Submodule ℚ Field := weakSpace ⊓ homogeneous

def nativeKernel : Submodule ℚ Field := nativeSpace ⊓ homogeneous

theorem nativeTie_weakTie {u : Field} (h : NativeTie u) : WeakTie u := by
  rw [WeakTie, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h 0 0, h 0 1, h 1 0, h 1 1]
  ring

theorem nativeSpace_le_weakSpace : nativeSpace ≤ weakSpace :=
  fun _ hu => ⟨hu.1, nativeTie_weakTie hu.2⟩

theorem nativeKernel_le_weakKernel : nativeKernel ≤ weakKernel :=
  inf_le_inf_right _ nativeSpace_le_weakSpace

/-! ## The hanging-face defect and its modes -/

/-- Fine normal minus coarse normal on the hanging subface `(b, c)`. -/
def defect (u : Field) (b c : Fin 2) : ℚ := u (fine 0 b c) (lo 0) - u coarse (hi 0)

def sgn (b : Fin 2) : ℚ := if b = 0 then 1 else -1

/-- The sum-zero patterns on the four subfaces: the dipoles `σ_b`, `σ_c` and the quadrupole
`σ_b σ_c`. -/
def pattern : Fin 3 → Fin 2 → Fin 2 → ℚ :=
  ![fun b _ => sgn b, fun _ c => sgn c, fun b c => sgn b * sgn c]

/-- Mode amplitudes: the averages of the defect against the three patterns. -/
def amplitude (u : Field) (m : Fin 3) : ℚ := (∑ b, ∑ c, pattern m b c * defect u b c) / 4

end Navier.HangingFaceFlux.NineCell
