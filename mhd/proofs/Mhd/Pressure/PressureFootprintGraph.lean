import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pressure inversion on complete weighted footprint components

The rows of `B` are physical cells and its columns are connected components of
footprints. The pressure matrix and the component overlap graph arise by eliminating
opposite diagonal blocks of the same system. The graph has fewer coordinates when
there are fewer footprint components than physical cells. A common positive physical
scale can be divided out of the load before the solve.
-/

namespace Mhd.PressureFootprintGraph

open Matrix

variable {v c : Type*} [Fintype v] [Fintype c] [DecidableEq v] [DecidableEq c]

/-- Row totals. The row totals of the transpose give the component masses. -/
def degree (B : Matrix v c ℝ) (i : v) : ℝ := ∑ a, B i a

def mass (B : Matrix v c ℝ) : Matrix v v ℝ := diagonal (degree B)

/-- The only reciprocals used in elimination are individual diagonal entries. -/
noncomputable def inverseMass (B : Matrix v c ℝ) : Matrix v v ℝ :=
  diagonal fun i ↦ (degree B i)⁻¹

omit [DecidableEq c] in
theorem inverseMass_eq_inv {B : Matrix v c ℝ} (hd : ∀ i, 0 < degree B i) :
    inverseMass B = (mass B)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [mass, inverseMass, diagonal_mul_diagonal]
  simpa only [diagonal_one] using congrArg diagonal
    (funext fun i ↦ mul_inv_cancel₀ (hd i).ne')

structure Covered (B : Matrix v c ℝ) : Prop where
  nonnegative : ∀ i a, 0 ≤ B i a
  cell : ∀ i, 0 < degree B i
  component : ∀ a, 0 < degree Bᵀ a

omit [DecidableEq v] [DecidableEq c] in
theorem Covered.transpose {B : Matrix v c ℝ} (h : Covered B) : Covered Bᵀ :=
  ⟨fun a i ↦ h.nonnegative i a, h.component, by simpa only [transpose_transpose] using h.cell⟩

noncomputable def physical (B : Matrix v c ℝ) : Matrix v v ℝ :=
  mass B - B * inverseMass Bᵀ * Bᵀ

noncomputable def overlap (B : Matrix v c ℝ) : Matrix c c ℝ :=
  Bᵀ * inverseMass B * B

noncomputable def graph (B : Matrix v c ℝ) : Matrix c c ℝ := mass Bᵀ - overlap B

theorem physical_eq_transposed_graph (B : Matrix v c ℝ) : physical B = graph Bᵀ := by
  simp only [physical, graph, overlap, transpose_transpose]

noncomputable def rhs (B : Matrix v c ℝ) (g : v → ℝ) : c → ℝ :=
  Bᵀ *ᵥ (inverseMass B *ᵥ g)

noncomputable def recover (B : Matrix v c ℝ) (g : v → ℝ) (t : c → ℝ) : v → ℝ :=
  inverseMass B *ᵥ (g + B *ᵥ t)

/-- The two membership equations before either diagonal elimination. -/
structure Block (B : Matrix v c ℝ) (g p : v → ℝ) (t : c → ℝ) : Prop where
  cell : mass B *ᵥ p = g + B *ᵥ t
  component : mass Bᵀ *ᵥ t = Bᵀ *ᵥ p

omit [DecidableEq c] in
private theorem solve_mass_iff (B : Matrix v c ℝ) (hd : ∀ i, 0 < degree B i)
    (x f : v → ℝ) : mass B *ᵥ x = f ↔ x = inverseMass B *ᵥ f := by
  constructor
  · rintro rfl
    funext i
    simp [mass, inverseMass, mulVec_diagonal, (hd i).ne']
  · rintro rfl
    funext i
    simp [mass, inverseMass, mulVec_diagonal, (hd i).ne']

/-- Eliminating the component variable leaves the physical variance matrix. -/
theorem block_iff_physical {B : Matrix v c ℝ} (h : Covered B) (g p : v → ℝ) (t : c → ℝ) :
    Block B g p t ↔ physical B *ᵥ p = g ∧ t = inverseMass Bᵀ *ᵥ (Bᵀ *ᵥ p) := by
  have eqn : physical B *ᵥ p = g ↔
      mass B *ᵥ p = g + B *ᵥ (inverseMass Bᵀ *ᵥ (Bᵀ *ᵥ p)) := by
    rw [physical, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_iff_eq_add]
  constructor
  · intro hb
    have ht := (solve_mass_iff Bᵀ h.component _ _).mp hb.component
    exact ⟨eqn.mpr (ht ▸ hb.cell), ht⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨eqn.mp hp, (solve_mass_iff Bᵀ h.component _ _).mpr rfl⟩

/-- Eliminating the physical variable instead gives the component overlap
graph and a diagonal reconstruction of the pressure. -/
theorem block_iff_graph {B : Matrix v c ℝ} (h : Covered B) (g p : v → ℝ) (t : c → ℝ) :
    Block B g p t ↔ graph B *ᵥ t = rhs B g ∧ p = recover B g t := by
  have eqn : graph B *ᵥ t = rhs B g ↔ mass Bᵀ *ᵥ t = Bᵀ *ᵥ recover B g t := by
    simp only [graph, overlap, rhs, recover, sub_mulVec, ← mulVec_mulVec, mulVec_add,
      sub_eq_iff_eq_add]
  constructor
  · intro hb
    have hp : p = recover B g t := (solve_mass_iff B h.cell _ _).mp hb.cell
    exact ⟨eqn.mpr (hp ▸ hb.component), hp⟩
  · rintro ⟨ht, rfl⟩
    exact ⟨(solve_mass_iff B h.cell _ _).mpr rfl, eqn.mp ht⟩

omit [DecidableEq c] in
/-- The physical and component loads have exactly the same total. -/
theorem rhs_total {B : Matrix v c ℝ} (h : Covered B) (g : v → ℝ) :
    ∑ a, rhs B g a = ∑ i, g i := by
  simp only [rhs, mulVec, dotProduct, transpose_apply] at *
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ a, B i a * (inverseMass B *ᵥ g) i) = g i
  rw [← Finset.sum_mul]
  change degree B i * (inverseMass B *ᵥ g) i = g i
  simp [inverseMass, mulVec_diagonal, (h.cell i).ne']

omit [Fintype v] [DecidableEq v] [DecidableEq c] in
private theorem mulVec_constant (B : Matrix v c ℝ) (a : ℝ) :
    B *ᵥ (fun _ ↦ a) = fun i ↦ degree B i * a := by
  funext i
  simp only [mulVec, dotProduct, degree, Finset.sum_mul]

private theorem constant_block (B : Matrix v c ℝ) (a : ℝ) :
    Block B 0 (fun _ ↦ a) (fun _ ↦ a) := by
  constructor
  · rw [mulVec_constant B]
    funext i
    simp [mass, mulVec_diagonal]
  · rw [mulVec_constant Bᵀ]
    funext i
    simp [mass, mulVec_diagonal]

theorem physical_constant {B : Matrix v c ℝ} (h : Covered B) (a : ℝ) :
    physical B *ᵥ (fun _ ↦ a) = 0 :=
  ((block_iff_physical h _ _ _).mp (constant_block B a)).1

theorem graph_constant {B : Matrix v c ℝ} (h : Covered B) (a : ℝ) :
    graph B *ᵥ (fun _ ↦ a) = 0 := by
  simpa only [rhs, mulVec_zero] using ((block_iff_graph h _ _ _).mp (constant_block B a)).1

/-- A shift of the component potential shifts the recovered pressure by the
same scalar, independent of varying physical coverage. -/
theorem recover_shift {B : Matrix v c ℝ} (h : Covered B) (g : v → ℝ) (t : c → ℝ) (a : ℝ) :
    recover B g (t + fun _ ↦ a) = recover B g t + fun _ ↦ a := by
  have hz := ((block_iff_graph h _ _ _).mp (constant_block B a)).2
  simp only [recover, zero_add] at hz
  simp only [recover, mulVec_add, add_assoc, ← hz]

noncomputable def recenter (p : v → ℝ) : v → ℝ :=
  p - fun _ ↦ (∑ i, p i) / (Fintype.card v : ℝ)

omit [DecidableEq v] in
theorem recenter_total [Nonempty v] (p : v → ℝ) : ∑ i, recenter p i = 0 := by
  have hn : (Fintype.card v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [recenter, Finset.sum_sub_distrib]
  field_simp
  ring

omit [DecidableEq v] in
theorem recenter_shift [Nonempty v] (p : v → ℝ) (a : ℝ) :
    recenter (p + fun _ ↦ a) = recenter p := by
  have hn : (Fintype.card v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  funext i
  simp [recenter, Finset.sum_add_distrib]
  field_simp
  ring

/-- Any checked solution of the coarse graph recovers an exact mean-zero
physical pressure. This implication allows disconnected memberships. -/
theorem recover_recentered [Nonempty v] {B : Matrix v c ℝ} (h : Covered B) (g : v → ℝ)
    (t : c → ℝ) (ht : graph B *ᵥ t = rhs B g) :
    physical B *ᵥ recenter (recover B g t) = g ∧
      (∑ i, recenter (recover B g t) i) = 0 := by
  have hp := ((block_iff_physical h _ _ _).mp ((block_iff_graph h _ _ _).mpr ⟨ht, rfl⟩)).1
  exact ⟨by rw [recenter, mulVec_sub, physical_constant h, sub_zero, hp], recenter_total _⟩

/-- Physical inverse work splits into diagonal fine work and component
exchange work. Recentring preserves work for compatible physical loads. -/
theorem inverse_work {B : Matrix v c ℝ} (g : v → ℝ) (hg : ∑ i, g i = 0) (t : c → ℝ)
    (ht : graph B *ᵥ t = rhs B g) :
    g ⬝ᵥ recenter (recover B g t) =
      g ⬝ᵥ (inverseMass B *ᵥ g) + t ⬝ᵥ (graph B *ᵥ t) := by
  have gauge (a : ℝ) : g ⬝ᵥ (fun _ ↦ a) = 0 := by
    simp only [dotProduct, ← Finset.sum_mul, hg, zero_mul]
  have symmetry : (inverseMass B)ᵀ = inverseMass B := diagonal_transpose _
  rw [recenter, dotProduct_sub, gauge, sub_zero, recover, mulVec_add, dotProduct_add, ht]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, symmetry, dotProduct_mulVec, ← mulVec_transpose,
    dotProduct_comm, rhs]

omit [DecidableEq c] in
/-- An overlap weight sums the membership products on shared cells, each
discounted by that cell's total coverage. Diagonal entries are allowed. -/
theorem overlap_apply (B : Matrix v c ℝ) (a b : c) :
    overlap B a b = ∑ i, B i a * (degree B i)⁻¹ * B i b := by
  rw [overlap, mul_apply]
  simp only [inverseMass, mul_diagonal, transpose_apply]

omit [DecidableEq c] in
theorem overlap_nonneg {B : Matrix v c ℝ} (h : Covered B) (a b : c) : 0 ≤ overlap B a b := by
  rw [overlap_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (h.nonnegative i a) (inv_nonneg.mpr (h.cell i).le)) (h.nonnegative i b)

omit [DecidableEq c] in
theorem overlap_pos_iff {B : Matrix v c ℝ} (h : Covered B) (a b : c) :
    0 < overlap B a b ↔ ∃ i, 0 < B i a ∧ 0 < B i b := by
  rw [overlap_apply, Finset.sum_pos_iff_of_nonneg (fun i _ ↦
    mul_nonneg (mul_nonneg (h.nonnegative i a) (inv_nonneg.mpr (h.cell i).le)) (h.nonnegative i b))]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, lt_of_not_ge fun hn ↦ ?_, lt_of_not_ge fun hn ↦ ?_⟩
    · have e : B i a = 0 := le_antisymm hn (h.nonnegative i a)
      simp [e] at hi
    · have e : B i b = 0 := le_antisymm hn (h.nonnegative i b)
      simp [e] at hi
  · rintro ⟨i, ha, hb⟩
    exact ⟨i, mul_pos (mul_pos ha (inv_pos.mpr (h.cell i))) hb⟩

omit [DecidableEq c] in
theorem overlap_symm (B : Matrix v c ℝ) (a b : c) : overlap B a b = overlap B b a := by
  rw [overlap_apply, overlap_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq c] in
theorem overlap_degree {B : Matrix v c ℝ} (h : Covered B) (a : c) :
    degree (overlap B) a = degree Bᵀ a := by
  simp only [degree, overlap_apply, transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  change B i a * (degree B i)⁻¹ * degree B i = B i a
  simp [(h.cell i).ne']

theorem graph_apply {B : Matrix v c ℝ} (h : Covered B) (t : c → ℝ) (a : c) :
    (graph B *ᵥ t) a = ∑ b, overlap B a b * (t a - t b) := by
  rw [graph, sub_mulVec, Pi.sub_apply, mass, mulVec_diagonal, ← overlap_degree h]
  simp only [degree, mulVec, dotProduct, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]

/-- Both orientations occur in the sum. A weak overlap contributes in direct
proportion to its weight, and singleton self-pairs contribute zero. -/
theorem twice_graph_energy {B : Matrix v c ℝ} (h : Covered B) (t : c → ℝ) :
    2 * (t ⬝ᵥ (graph B *ᵥ t)) = ∑ a, ∑ b, overlap B a b * (t a - t b)^2 := by
  let f (a b : c) := t a * (overlap B a b * (t a - t b))
  have energy : t ⬝ᵥ (graph B *ᵥ t) = ∑ a, ∑ b, f a b := by
    simp only [dotProduct, graph_apply h, Finset.mul_sum, f]
  have flip : (∑ a, ∑ b, f b a) = ∑ a, ∑ b, f a b := Finset.sum_comm
  calc 2 * (t ⬝ᵥ (graph B *ᵥ t)) = (∑ a, ∑ b, f a b) + ∑ a, ∑ b, f b a := by
         rw [energy, flip]; ring
       _ = _ := by
         rw [← Finset.sum_add_distrib]
         apply Finset.sum_congr rfl
         intro a _
         rw [← Finset.sum_add_distrib]
         apply Finset.sum_congr rfl
         intro b _
         dsimp only [f]
         rw [overlap_symm B b a]
         ring

theorem graph_energy_nonneg {B : Matrix v c ℝ} (h : Covered B) (t : c → ℝ) :
    0 ≤ t ⬝ᵥ (graph B *ᵥ t) := by
  have hsum : 0 ≤ ∑ a, ∑ b, overlap B a b * (t a - t b)^2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (overlap_nonneg h a b) (sq_nonneg _)
  linarith [twice_graph_energy h t]

private theorem agree_of_zero_energy {B : Matrix v c ℝ} (h : Covered B) (t : c → ℝ)
    (hz : t ⬝ᵥ (graph B *ᵥ t) = 0) :
    ∀ a b, 0 < overlap B a b → t a = t b := by
  have zeroSum := (twice_graph_energy h t).symm
  rw [hz, mul_zero] at zeroSum
  have nonneg (a b : c) : 0 ≤ overlap B a b * (t a - t b)^2 :=
    mul_nonneg (overlap_nonneg h a b) (sq_nonneg _)
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ ↦ Finset.sum_nonneg (fun b _ ↦ nonneg a b))).mp zeroSum
  intro a b hab
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ nonneg a k)).mp
    (row a (Finset.mem_univ a)) b (Finset.mem_univ b)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp term).resolve_left hab.ne'))

/-- The nullspace contains one free constant on each connected component. -/
theorem graph_kernel_iff {B : Matrix v c ℝ} (h : Covered B) (t : c → ℝ) :
    graph B *ᵥ t = 0 ↔ ∀ a b, 0 < overlap B a b → t a = t b := by
  constructor
  · intro ht
    exact agree_of_zero_energy h t (by rw [ht, dotProduct_zero])
  · intro agree
    funext a
    rw [graph_apply h]
    apply Finset.sum_eq_zero
    intro b _
    rcases (overlap_nonneg h a b).eq_or_lt with hz | hab
    · rw [← hz, zero_mul]
    · rw [agree a b hab, sub_self, mul_zero]

/-- Connectivity is reachability using strictly positive overlap edges. -/
def Connected (B : Matrix v c ℝ) : Prop :=
  ∀ a b, Relation.ReflTransGen (fun x y ↦ 0 < overlap B x y) a b

omit [DecidableEq c] in
private theorem constant_of_agreement {B : Matrix v c ℝ} (hc : Connected B) (t : c → ℝ)
    (agree : ∀ a b, 0 < overlap B a b → t a = t b) (a b : c) : t a = t b := by
  induction hc a b with
  | refl => rfl
  | tail _ hlast ih => exact ih.trans (agree _ _ hlast)

theorem connected_kernel {B : Matrix v c ℝ} (h : Covered B) (hc : Connected B) (t : c → ℝ)
    (ht : graph B *ᵥ t = 0) (a b : c) : t a = t b :=
  constant_of_agreement hc t ((graph_kernel_iff h t).mp ht) a b

/-- The graph rank counts connected footprint coordinates after one gauge. -/
theorem connected_rank [Nonempty c] {B : Matrix v c ℝ} (h : Covered B) (hc : Connected B) :
    (graph B).rank + 1 = Fintype.card c := by
  let b := Classical.choice (inferInstance : Nonempty c)
  let e : (graph B).mulVecLin.ker ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.val b
      invFun := fun a ↦ ⟨fun _ ↦ a, LinearMap.mem_ker.mpr (graph_constant h a)⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦
        connected_kernel h hc x.val (LinearMap.mem_ker.mp x.property) b i)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have dim := e.finrank_eq
  rw [Module.finrank_self] at dim
  simpa only [Matrix.rank, dim, Module.finrank_pi] using (graph B).mulVecLin.finrank_range_add_finrank_ker

theorem graph_transpose (B : Matrix v c ℝ) : (graph B)ᵀ = graph B := by
  simp only [graph, overlap, mass, inverseMass, transpose_sub, diagonal_transpose, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

theorem graph_posSemidef {B : Matrix v c ℝ} (h : Covered B) : (graph B).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using graph_transpose B
  · intro t
    simpa only [star_trivial] using graph_energy_nonneg h t

/-- The physical variance also has a positive pairwise energy, this time
summing physical cell pairs over their common footprint components. -/
theorem twice_physical_energy {B : Matrix v c ℝ} (h : Covered B) (p : v → ℝ) :
    2 * (p ⬝ᵥ (physical B *ᵥ p)) = ∑ i, ∑ j, overlap Bᵀ i j * (p i - p j)^2 := by
  rw [physical_eq_transposed_graph, twice_graph_energy h.transpose]

theorem physical_posSemidef {B : Matrix v c ℝ} (h : Covered B) : (physical B).PosSemidef := by
  rw [physical_eq_transposed_graph]
  exact graph_posSemidef h.transpose

theorem graph_total {B : Matrix v c ℝ} (h : Covered B) (t : c → ℝ) :
    ∑ a, (graph B *ᵥ t) a = 0 := by
  rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose, graph_transpose]
  change (graph B *ᵥ (fun _ ↦ (1 : ℝ))) ⬝ᵥ t = 0
  rw [graph_constant h, zero_dotProduct]

/-- Given every row away from the pin, the full graph equation holds exactly
when the load has zero total. -/
theorem graph_eq_iff_total_of_retained_rows {B : Matrix v c ℝ} (h : Covered B) (pin : c)
    (f t : c → ℝ) (hrows : ∀ a, a ≠ pin → (graph B *ᵥ t) a = f a) :
    graph B *ᵥ t = f ↔ (∑ a, f a) = 0 := by
  constructor
  · rintro rfl
    exact graph_total h t
  · intro hf
    have hsum : ∑ a, ((graph B *ᵥ t) a - f a) = 0 := by
      rw [Finset.sum_sub_distrib, graph_total h, hf, sub_zero]
    have hpin : (graph B *ᵥ t) pin - f pin = 0 := by
      rw [← hsum]
      symm
      apply Finset.sum_eq_single pin
      · intro a _ ha
        rw [hrows a ha, sub_self]
      · intro ha
        exact (ha (Finset.mem_univ pin)).elim
    funext a
    by_cases ha : a = pin
    · subst a
      exact sub_eq_zero.mp hpin
    · exact hrows a ha

/-- Connectivity and zero total suffice for a unique coarse potential with
zero arithmetic mean. Adding the all-ones matrix gives an invertible gauge
extension of the graph, including the single-component case. -/
theorem existsUnique_graph [Nonempty c] {B : Matrix v c ℝ} (h : Covered B) (hc : Connected B)
    (f : c → ℝ) (hf : ∑ a, f a = 0) :
    ∃! t : c → ℝ, graph B *ᵥ t = f ∧ (∑ a, t a) = 0 := by
  classical
  let M := graph B + Matrix.of (fun _ _ : c ↦ (1 : ℝ))
  have hn : (Fintype.card c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have action (t : c → ℝ) : M *ᵥ t = graph B *ᵥ t + fun _ ↦ ∑ a, t a := by
    dsimp only [M]
    rw [add_mulVec]
    congr 1
    funext a
    simp [mulVec, dotProduct]
  have actionZero (t : c → ℝ) (hz : ∑ a, t a = 0) : M *ᵥ t = graph B *ᵥ t := by
    calc M *ᵥ t = graph B *ᵥ t + 0 := by rw [action, hz]; rfl
         _ = graph B *ᵥ t := add_zero _
  have total (t : c → ℝ) : ∑ a, (M *ᵥ t) a = (Fintype.card c : ℝ) * ∑ a, t a := by
    rw [action]
    simp [Finset.sum_add_distrib, graph_total h]
  have zeroTotal (t : c → ℝ) (hz : ∑ a, (M *ᵥ t) a = 0) : ∑ a, t a = 0 := by
    rw [total] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn
  have ker (t : c → ℝ) (ht : M *ᵥ t = 0) : t = 0 := by
    have hz := zeroTotal t (by simp [ht])
    have hker : graph B *ᵥ t = 0 := (actionZero t hz).symm.trans ht
    let b := Classical.choice (inferInstance : Nonempty c)
    have every := connected_kernel h hc t hker
    have hb : (Fintype.card c : ℝ) * t b = 0 := by
      calc _ = ∑ _a : c, t b := by simp
           _ = ∑ a, t a := Finset.sum_congr rfl fun a _ ↦ every b a
           _ = 0 := hz
    exact funext fun a ↦ (every a b).trans ((mul_eq_zero.mp hb).resolve_left hn)
  have inj : Function.Injective M.mulVec := by
    intro x y hxy
    exact sub_eq_zero.mp (ker _ (by rw [mulVec_sub, hxy, sub_self]))
  obtain ⟨t, ht⟩ := (mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp inj)) f
  have hz := zeroTotal t (by rwa [ht])
  have hsol : graph B *ᵥ t = f := (actionZero t hz).symm.trans ht
  refine ⟨t, ⟨hsol, hz⟩, ?_⟩
  rintro u ⟨hu, hsum⟩
  apply inj
  exact (actionZero u hsum).trans ((hu.trans hsol.symm).trans (actionZero t hz).symm)

/-- Any two solutions of the full equation on a connected overlap graph recover
the same centered pressure. A pinned solve that omits one row recovers that row
when the coarse load has zero total. -/
theorem independent_of_pin [Nonempty c] [Nonempty v] {B : Matrix v c ℝ}
    (h : Covered B) (hc : Connected B) (g : v → ℝ) (t u : c → ℝ)
    (ht : graph B *ᵥ t = rhs B g) (hu : graph B *ᵥ u = rhs B g) :
    recenter (recover B g u) = recenter (recover B g t) := by
  classical
  let b := Classical.choice (inferInstance : Nonempty c)
  have ker : graph B *ᵥ (u - t) = 0 := by rw [mulVec_sub, ht, hu, sub_self]
  have shift : u = t + fun _ ↦ (u - t) b := by
    funext a
    have eq := connected_kernel h hc (u - t) ker a b
    simp only [Pi.sub_apply, Pi.add_apply] at *
    linarith
  rw [shift, recover_shift h, recenter_shift]

/-- A compatible physical load admits the complete two-level application
under connected positive overlap, with both graph and pressure gauges fixed. -/
theorem exists_application [Nonempty c] [Nonempty v] {B : Matrix v c ℝ}
    (h : Covered B) (hc : Connected B) (g : v → ℝ) (hg : ∑ i, g i = 0) :
    ∃ t : c → ℝ, graph B *ᵥ t = rhs B g ∧ (∑ a, t a) = 0 ∧
      physical B *ᵥ recenter (recover B g t) = g ∧ (∑ i, recenter (recover B g t) i) = 0 := by
  obtain ⟨t, ⟨ht, hz⟩, _⟩ := existsUnique_graph h hc (rhs B g) ((rhs_total h g).trans hg)
  exact ⟨t, ht, hz, recover_recentered h g t ht⟩

theorem existsUnique_physical [Nonempty c] [Nonempty v] {B : Matrix v c ℝ}
    (h : Covered B) (hc : Connected B) (g : v → ℝ) (hg : ∑ i, g i = 0) :
    ∃! p : v → ℝ, physical B *ᵥ p = g ∧ (∑ i, p i) = 0 := by
  obtain ⟨t, ht, _, hp, hz⟩ := exists_application h hc g hg
  refine ⟨_, ⟨hp, hz⟩, ?_⟩
  rintro u ⟨hu, hzero⟩
  let k := inverseMass Bᵀ *ᵥ (Bᵀ *ᵥ u)
  obtain ⟨hk, hrec⟩ := (block_iff_graph h g u k).mp ((block_iff_physical h g u k).mpr ⟨hu, rfl⟩)
  calc u = recenter u := by funext i; simp [recenter, hzero]
       _ = recenter (recover B g k) := congrArg recenter hrec
       _ = _ := independent_of_pin h hc g t k ht hk

/-- Identity membership has positive degrees but no exchange between its
two components. A globally balanced physical load need not be admissible. -/
theorem disconnected_balanced_load :
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    let g : Fin 2 → ℝ := ![1, -1]
    Covered I ∧ (∑ i, g i) = 0 ∧ graph I = 0 ∧
      ¬ ∃ t : Fin 2 → ℝ, graph I *ᵥ t = rhs I g := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g : Fin 2 → ℝ := ![1, -1]
  have d : degree I = fun _ ↦ 1 := by
    funext i
    simp [degree, I, one_apply]
  have hd : mass I = 1 := by simp [mass, d]
  have hi : inverseMass I = 1 := by simp [inverseMass, d]
  have ht : Iᵀ = I := transpose_one
  have covered : Covered I := by
    constructor
    · intro i j
      by_cases hij : i = j <;> simp [I, one_apply, hij]
    · simp [d]
    · simp [ht, d]
  have zero : graph I = 0 := by simp [graph, overlap, ht, hd, hi, I]
  have load : rhs I g = g := by simp [rhs, ht, hi, I]
  refine ⟨covered, by norm_num [Fin.sum_univ_two], zero, ?_⟩
  rintro ⟨t, sol⟩
  change graph I *ᵥ t = rhs I g at sol
  rw [zero, zero_mulVec, load] at sol
  have := congrFun sol 0
  norm_num [g] at this

/-- Three identical footprint copies over two cells have graph rank two
and physical rank one. All compatible physical loads have zero graph load. -/
theorem duplicate_components :
    let B := Matrix.of (fun (_ : Fin 2) (_ : Fin 3) ↦ (1 : ℝ))
    (graph B).rank = 2 ∧ (physical B).rank = 1 ∧
      ∀ g : Fin 2 → ℝ, (∑ i, g i) = 0 → rhs B g = 0 := by
  let B := Matrix.of (fun (_ : Fin 2) (_ : Fin 3) ↦ (1 : ℝ))
  have h : Covered B := by
    constructor <;> intros <;> norm_num [degree, B, Fin.sum_univ_two, Fin.sum_univ_three]
  have hc : Connected B := fun a b ↦ Relation.ReflTransGen.single
    ((overlap_pos_iff h a b).mpr ⟨0, by norm_num [B], by norm_num [B]⟩)
  have hv : Connected Bᵀ := fun i j ↦ Relation.ReflTransGen.single
    ((overlap_pos_iff h.transpose i j).mpr ⟨0, by norm_num [B], by norm_num [B]⟩)
  have rc := connected_rank h hc
  have rv := connected_rank h.transpose hv
  rw [← physical_eq_transposed_graph] at rv
  simp only [Fintype.card_fin] at rc rv
  change (graph B).rank = 2 ∧ (physical B).rank = 1 ∧ _
  refine ⟨by omega, by omega, ?_⟩
  intro g hg
  rw [Fin.sum_univ_two] at hg
  funext a
  change ((Bᵀ *ᵥ (inverseMass B *ᵥ g)) a) = 0
  rw [mulVec, dotProduct, Fin.sum_univ_two]
  norm_num [inverseMass, B, degree, mulVec_diagonal, Fin.sum_univ_three]
  linarith

namespace WeakBridge

/-- The middle cell is the only overlap and has small membership on both sides. -/
def membership (ε : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := !![1,0; ε,ε; 0,1]

def load : Fin 3 → ℝ := ![1,0,-1]

noncomputable def potential (ε : ℝ) : Fin 3 → ℝ := ![1+ε⁻¹, 0, -(1+ε⁻¹)]

noncomputable def coarse (ε : ℝ) : Fin 2 → ℝ := ![ε⁻¹, -ε⁻¹]

theorem covered {ε : ℝ} (he : 0 < ε) : Covered (membership ε) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [membership, he.le]
  · intro i
    fin_cases i <;> norm_num [degree, membership, Fin.sum_univ_two]
    linarith
  · intro a
    fin_cases a <;> norm_num [degree, membership, Fin.sum_univ_three, cons_val_two, vecHead,
      vecTail] <;> linarith

theorem weight {ε : ℝ} (he : 0 < ε) : overlap (membership ε) 0 1 = ε / 2 := by
  rw [overlap_apply]
  norm_num [membership, degree, Fin.sum_univ_two, Fin.sum_univ_three, cons_val_two, vecHead, vecTail]
  have hn : ε + ε ≠ 0 := by linarith
  field_simp
  ring

theorem connected {ε : ℝ} (he : 0 < ε) : Connected (membership ε) := by
  have w : 0 < overlap (membership ε) 0 1 := (weight he).symm ▸ half_pos he
  intro a b
  fin_cases a <;> fin_cases b
  · exact .refl
  · exact .single w
  · exact .single ((overlap_symm (membership ε) 0 1) ▸ w)
  · exact .refl

/-- Unit transfer between the outside cells has exact physical work
`2 + 2 / ε` despite coverage and connectivity for every positive ε. -/
theorem exchange {ε : ℝ} (he : 0 < ε) :
    graph (membership ε) *ᵥ coarse ε = rhs (membership ε) load ∧
    recover (membership ε) load (coarse ε) = potential ε ∧
    physical (membership ε) *ᵥ potential ε = load ∧
    load ⬝ᵥ potential ε = 2 + 2 / ε := by
  have hb : Block (membership ε) load (potential ε) (coarse ε) := by
    constructor <;> funext i <;> simp only [mass, mulVec_diagonal] <;> fin_cases i <;>
      norm_num [degree, membership, coarse, potential, load, mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_two, cons_val_two, vecHead, vecTail] <;> field_simp <;>
      ring
  have hg := (block_iff_graph (covered he) _ _ _).mp hb
  have hp := (block_iff_physical (covered he) _ _ _).mp hb
  refine ⟨hg.1, hg.2.symm, hp.1, ?_⟩
  simp [load, potential, dotProduct, Fin.sum_univ_three, div_eq_mul_inv]
  ring

end WeakBridge

/-- info: 'Mhd.PressureFootprintGraph.existsUnique_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_physical

/-- info: 'Mhd.PressureFootprintGraph.inverse_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_work

/-- info: 'Mhd.PressureFootprintGraph.graph_eq_iff_total_of_retained_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graph_eq_iff_total_of_retained_rows

/-- info: 'Mhd.PressureFootprintGraph.duplicate_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms duplicate_components

/-- info: 'Mhd.PressureFootprintGraph.WeakBridge.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeakBridge.exchange

end Mhd.PressureFootprintGraph
