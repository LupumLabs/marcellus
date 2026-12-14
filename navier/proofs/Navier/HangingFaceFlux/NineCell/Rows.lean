import Navier.HangingFaceFlux.NineCell.Patch

/-! N1, first part: sparse rows, the bridges `weakSpace_eq`, `nativeSpace_eq`, `weakKernel_eq`,
`nativeKernel_eq` between the spaces of `Patch` and kernels of `rowMap`, the dimension count
`finrank_ker_rowMap` from a right inverse, and the dimensions of `Field`, `weakSpace` and
`nativeSpace`. -/

namespace Navier.HangingFaceFlux.NineCell

/-- A sparse linear form: cell, face, coefficient. -/
abbrev Row := List (Cell × Face × ℚ)

def Row.eval (r : Row) (u : Field) : ℚ := (r.map fun x => x.2.2 * u x.1 x.2.1).sum

theorem Row.eval_add (r : Row) (u v : Field) :
    Row.eval r (u + v) = Row.eval r u + Row.eval r v := by
  induction r with
  | nil => simp [Row.eval]
  | cons x r ih =>
    simp only [Row.eval, List.map_cons, List.sum_cons, Pi.add_apply] at *; rw [ih]; ring

theorem Row.eval_smul (r : Row) (t : ℚ) (u : Field) : Row.eval r (t • u) = t * Row.eval r u := by
  induction r with
  | nil => simp [Row.eval]
  | cons x r ih =>
    simp only [Row.eval, List.map_cons, List.sum_cons, Pi.smul_apply, smul_eq_mul] at *
    rw [ih]; ring

def rowMap {ι : Type*} (rows : ι → Row) : Field →ₗ[ℚ] (ι → ℚ) where
  toFun u i := Row.eval (rows i) u
  map_add' _ _ := funext fun _ => Row.eval_add _ _ _
  map_smul' _ _ := funext fun _ => Row.eval_smul _ _ _

theorem finrank_field : Module.finrank ℚ Field = 54 := by
  simp only [Field, Cell, Face, Module.finrank_pi_fintype, Module.finrank_self, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- If `dual j` evaluates to `1` on row `j` and to `0` on every other row, the kernel of
`rowMap rows` has dimension `54 - Fintype.card ι`. -/
theorem finrank_ker_rowMap {ι : Type*} [Fintype ι] [DecidableEq ι] (rows : ι → Row)
    (dual : ι → Field) (h : ∀ i j, Row.eval (rows i) (dual j) = if i = j then 1 else 0) :
    Module.finrank ℚ (LinearMap.ker (rowMap rows)) = 54 - Fintype.card ι := by
  have hsurj : Function.Surjective (rowMap rows) := by
    intro t
    refine ⟨∑ j, t j • dual j, funext fun i => ?_⟩
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    change ∑ j, t j * Row.eval (rows i) (dual j) = t i
    simp [h]
  have := LinearMap.finrank_range_add_finrank_ker (rowMap rows)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    finrank_field] at this
  omega

/-! ## Rows -/

def single (K : Cell) (f : Face) : Field := fun K' f' => if K' = K ∧ f' = f then 1 else 0

/-- A field from a sparse list of quadrupled coordinates keyed by `6 K + f`. For a repeated key
the first entry is used, and keys of no face are ignored; the tables of `Dimensions` have
distinct keys below `54` (`kernelDual_keys`). -/
def ofSparse (l : List (ℕ × ℤ)) : Field :=
  fun K f => (((l.lookup (6 * K.val + f.val)).getD 0 : ℤ) : ℚ) / 4

def sharedRow (i : Fin 12) : Row :=
  [((shared i).1.1, (shared i).1.2, 1), ((shared i).2.1, (shared i).2.2, -1)]

def weakRow : Row :=
  [(coarse, hi 0, 4), (fine 0 0 0, lo 0, -1), (fine 0 0 1, lo 0, -1), (fine 0 1 0, lo 0, -1),
    (fine 0 1 1, lo 0, -1)]

def nativeRow (p : Fin 2 × Fin 2) : Row := [(fine 0 p.1 p.2, lo 0, 1), (coarse, hi 0, -1)]

def exteriorRow (i : Fin 25) : Row := [((exterior i).1, (exterior i).2, 1)]

def netRow (K : Cell) : Row :=
  [(K, hi 0, 1), (K, lo 0, -1), (K, hi 1, 1), (K, lo 1, -1), (K, hi 2, 1), (K, lo 2, -1)]

theorem sharedRow_eval (i : Fin 12) (u : Field) :
    Row.eval (sharedRow i) u =
      u (shared i).1.1 (shared i).1.2 - u (shared i).2.1 (shared i).2.2 := by
  simp [sharedRow, Row.eval]; ring

theorem weakRow_eval (u : Field) :
    Row.eval weakRow u = 4 * u coarse (hi 0) - ∑ b : Fin 2, ∑ c : Fin 2, u (fine 0 b c) (lo 0) := by
  simp [weakRow, Row.eval, Fin.sum_univ_two]; ring

theorem exteriorRow_eval (i : Fin 25) (u : Field) :
    Row.eval (exteriorRow i) u = u (exterior i).1 (exterior i).2 := by
  simp [exteriorRow, Row.eval]

theorem netRow_eval (K : Cell) (u : Field) : Row.eval (netRow K) u = net u K := by
  simp [netRow, Row.eval, net, Fin.sum_univ_three]; ring

theorem fineTied_iff (u : Field) : FineTied u ↔ ∀ i, Row.eval (sharedRow i) u = 0 := by
  simp only [FineTied, sharedRow_eval, sub_eq_zero]

theorem weakTie_iff (u : Field) : WeakTie u ↔ Row.eval weakRow u = 0 := by
  rw [weakRow_eval, sub_eq_zero, WeakTie]

theorem nativeTie_iff (u : Field) : NativeTie u ↔ ∀ p, Row.eval (nativeRow p) u = 0 := by
  have e (p : Fin 2 × Fin 2) :
      Row.eval (nativeRow p) u = u (fine 0 p.1 p.2) (lo 0) - u coarse (hi 0) := by
    simp [nativeRow, Row.eval]; ring
  simp only [e, sub_eq_zero, NativeTie, Prod.forall]

theorem closed_iff (u : Field) : Closed u ↔ ∀ i, Row.eval (exteriorRow i) u = 0 := by
  simp only [Closed, exteriorRow_eval]

/-! ## Implied rows -/

/-- Dense coefficients of a sparse row. -/
def Row.coeff (r : Row) : Field :=
  fun K f => (r.map fun x => if x.1 = K ∧ x.2.1 = f then x.2.2 else 0).sum

def pair (φ u : Field) : ℚ := ∑ K, ∑ f, φ K f * u K f

theorem pair_add_left (φ ψ u : Field) : pair (φ + ψ) u = pair φ u + pair ψ u := by
  simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pair_point (K : Cell) (f : Face) (c : ℚ) (u : Field) :
    pair (fun K' f' => if K = K' ∧ f = f' then c else 0) u = c * u K f := by
  simp [pair, ite_and]

theorem Row.eval_eq_pair (r : Row) (u : Field) : Row.eval r u = pair (Row.coeff r) u := by
  induction r with
  | nil => simp [Row.eval, Row.coeff, pair]
  | cons x r ih =>
    obtain ⟨K, f, c⟩ := x
    have hc : Row.coeff ((K, f, c) :: r) =
        (fun K' f' => if K = K' ∧ f = f' then c else 0) + Row.coeff r := by
      funext K' f'; simp [Row.coeff]
    rw [hc, pair_add_left, pair_point, ← ih]
    simp [Row.eval]

/-- If the coefficients of `r` are the combination `μ` of the coefficients of `rows` and every row
of `rows` vanishes at `u`, then `r` vanishes at `u`. -/
theorem Row.eval_eq_zero_of_coeff {ι : Type*} [Fintype ι] (rows : ι → Row) (μ : ι → ℚ) (r : Row)
    (h : Row.coeff r = ∑ i, μ i • Row.coeff (rows i)) {u : Field}
    (hu : ∀ i, Row.eval (rows i) u = 0) : Row.eval r u = 0 := by
  classical
  have lin : ∀ (s : Finset ι), pair (∑ i ∈ s, μ i • Row.coeff (rows i)) u =
      ∑ i ∈ s, μ i * pair (Row.coeff (rows i)) u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [pair]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1; congr 1; funext K; congr 1; funext f; ring
  rw [Row.eval_eq_pair, h, lin]
  simp [← Row.eval_eq_pair, hu]

/-- Integer coefficients of a row, read through `Rat.num`; they are the coefficients when every
coefficient is an integer (`Row.coeff_eq_coeffZ`), which `rows_integral` decides for the rows
used. -/
def Row.coeffZ (r : Row) (K : Cell) (f : Face) : ℤ :=
  (r.map fun x => if x.1 = K ∧ x.2.1 = f then x.2.2.num else 0).sum

theorem Row.coeff_eq_coeffZ (r : Row) (h : ∀ x ∈ r, x.2.2.den = 1) (K : Cell) (f : Face) :
    Row.coeff r K f = (Row.coeffZ r K f : ℚ) := by
  induction r with
  | nil => simp [Row.coeff, Row.coeffZ]
  | cons x r ih =>
    have hx := Rat.coe_int_num_of_den_eq_one (h x List.mem_cons_self)
    have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [Row.coeff, Row.coeffZ, List.map_cons, List.sum_cons] at hr ⊢
    rw [hr]
    push_cast
    split_ifs <;> simp [hx]

/-- If every coefficient of `r` and of `rows` is an integer, `c ≠ 0`, `c` times the integer
coefficients of `r` are the combination `μ` of those of `rows`, and every row of `rows` vanishes
at `u`, then `r` vanishes at `u`. -/
theorem Row.eval_eq_zero_of_coeffZ {ι : Type*} [Fintype ι] (rows : ι → Row) (μ : ι → ℤ) (c : ℤ)
    (r : Row) (hc : c ≠ 0) (hr : ∀ x ∈ r, x.2.2.den = 1) (hint : ∀ i, ∀ x ∈ rows i, x.2.2.den = 1)
    (h : ∀ K f, c * Row.coeffZ r K f = ∑ i, μ i * Row.coeffZ (rows i) K f) {u : Field}
    (hu : ∀ i, Row.eval (rows i) u = 0) : Row.eval r u = 0 := by
  refine Row.eval_eq_zero_of_coeff rows (fun i => (μ i : ℚ) / c) r ?_ hu
  funext K f
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Row.coeff_eq_coeffZ _ (hint _), Row.coeff_eq_coeffZ _ hr]
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have e := congrArg (fun z : ℤ => (z : ℚ)) (h K f)
  push_cast at e
  have hs : ∑ i, (μ i : ℚ) / c * (Row.coeffZ (rows i) K f : ℚ) =
      (∑ i, (μ i : ℚ) * Row.coeffZ (rows i) K f) / c := by
    rw [Finset.sum_div]; congr 1; funext i; ring
  rw [hs, ← e]
  field_simp

/-- Integer multipliers of the boundary rows in the coarse divergence identity: the outward sign
of the face, times `4` on the coarse cell. -/
def exteriorMuZ (i : Fin 25) : ℤ :=
  (if (exterior i).2.val % 2 = 1 then 1 else -1) * (if (exterior i).1 = coarse then 4 else 1)

/-- The weak-kernel rows: fine ties, the weak tie, boundary faces, the eight fine divergences. -/
def weakKernelRows : Fin 12 ⊕ Unit ⊕ Fin 25 ⊕ Fin 8 → Row :=
  Sum.elim sharedRow (Sum.elim (fun _ => weakRow) (Sum.elim exteriorRow fun i => netRow i.succ))

def nativeKernelRows : Fin 12 ⊕ (Fin 2 × Fin 2) ⊕ Fin 25 ⊕ Fin 8 → Row :=
  Sum.elim sharedRow (Sum.elim nativeRow (Sum.elim exteriorRow fun i => netRow i.succ))

/-- `4` times the integer coefficients of the coarse divergence row are the combination of those
of `weakKernelRows` with multiplier `1` on the fine ties and on the weak tie, `exteriorMuZ` on the
boundary rows, and `-1` on the fine divergences. -/
theorem coarse_net_weak : ∀ K f, 4 * Row.coeffZ (netRow coarse) K f = ∑ i, Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => 1) (Sum.elim exteriorMuZ fun _ => -1)) i *
      Row.coeffZ (weakKernelRows i) K f := by
  decide +kernel

/-- `4` times the integer coefficients of the coarse divergence row are the combination of those
of `nativeKernelRows` with multiplier `1` on the fine ties, `-1` on the native ties, `exteriorMuZ`
on the boundary rows, and `-1` on the fine divergences. -/
theorem coarse_net_native : ∀ K f, 4 * Row.coeffZ (netRow coarse) K f = ∑ i,
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) (Sum.elim exteriorMuZ fun _ => -1)) i *
      Row.coeffZ (nativeKernelRows i) K f := by
  decide +kernel

/-- Every coefficient of every kernel row, and of the coarse divergence row, is an integer. -/
theorem rows_integral : (∀ x ∈ netRow coarse, x.2.2.den = 1) ∧
    (∀ i, ∀ x ∈ weakKernelRows i, x.2.2.den = 1) ∧
      (∀ i, ∀ x ∈ nativeKernelRows i, x.2.2.den = 1) := by
  decide +kernel

/-! ## Bridges -/

def weakSpaceRows : Fin 12 ⊕ Unit → Row := Sum.elim sharedRow fun _ => weakRow

def nativeSpaceRows : Fin 12 ⊕ (Fin 2 × Fin 2) → Row := Sum.elim sharedRow nativeRow

theorem weakSpace_eq : weakSpace = LinearMap.ker (rowMap weakSpaceRows) := by
  ext u
  rw [LinearMap.mem_ker, funext_iff]
  change (FineTied u ∧ WeakTie u) ↔ ∀ i, Row.eval (weakSpaceRows i) u = 0
  rw [fineTied_iff, weakTie_iff, Sum.forall]
  simp [weakSpaceRows]

theorem nativeSpace_eq : nativeSpace = LinearMap.ker (rowMap nativeSpaceRows) := by
  ext u
  rw [LinearMap.mem_ker, funext_iff]
  change (FineTied u ∧ NativeTie u) ↔ ∀ i, Row.eval (nativeSpaceRows i) u = 0
  rw [fineTied_iff, nativeTie_iff, Sum.forall]
  simp [nativeSpaceRows]

theorem weakKernel_eq : weakKernel = LinearMap.ker (rowMap weakKernelRows) := by
  ext u
  rw [LinearMap.mem_ker, funext_iff]
  change ((FineTied u ∧ WeakTie u) ∧ (Sourceless u ∧ Closed u)) ↔
    ∀ i, Row.eval (weakKernelRows i) u = 0
  constructor
  · rintro ⟨⟨ht, hw⟩, hs, hc⟩ i
    rcases i with i | _ | i | i
    · exact (fineTied_iff u).1 ht i
    · exact (weakTie_iff u).1 hw
    · exact (closed_iff u).1 hc i
    · change Row.eval (netRow i.succ) u = 0
      rw [netRow_eval]; exact hs _
  · intro h
    have h0 := Row.eval_eq_zero_of_coeffZ _ _ 4 _ (by norm_num) rows_integral.1
      rows_integral.2.1 coarse_net_weak h
    refine ⟨⟨(fineTied_iff u).2 fun i => h (.inl i), (weakTie_iff u).2 (h (.inr (.inl ())))⟩,
      fun K => ?_, (closed_iff u).2 fun i => h (.inr (.inr (.inl i)))⟩
    refine Fin.cases ?_ (fun i => ?_) K
    · rw [← netRow_eval]; exact h0
    · rw [← netRow_eval]; exact h (.inr (.inr (.inr i)))

theorem nativeKernel_eq : nativeKernel = LinearMap.ker (rowMap nativeKernelRows) := by
  ext u
  rw [LinearMap.mem_ker, funext_iff]
  change ((FineTied u ∧ NativeTie u) ∧ (Sourceless u ∧ Closed u)) ↔
    ∀ i, Row.eval (nativeKernelRows i) u = 0
  constructor
  · rintro ⟨⟨ht, hw⟩, hs, hc⟩ i
    rcases i with i | p | i | i
    · exact (fineTied_iff u).1 ht i
    · exact (nativeTie_iff u).1 hw p
    · exact (closed_iff u).1 hc i
    · change Row.eval (netRow i.succ) u = 0
      rw [netRow_eval]; exact hs _
  · intro h
    have h0 := Row.eval_eq_zero_of_coeffZ _ _ 4 _ (by norm_num) rows_integral.1
      rows_integral.2.2 coarse_net_native h
    refine ⟨⟨(fineTied_iff u).2 fun i => h (.inl i),
      (nativeTie_iff u).2 fun p => h (.inr (.inl p))⟩,
      fun K => ?_, (closed_iff u).2 fun i => h (.inr (.inr (.inl i)))⟩
    refine Fin.cases ?_ (fun i => ?_) K
    · rw [← netRow_eval]; exact h0
    · rw [← netRow_eval]; exact h (.inr (.inr (.inr i)))

/-! ## Right inverses -/

/-- `4` times the value of a row at `ofSparse l`, when every coefficient is an integer. -/
def Row.evalSparse (r : Row) (l : List (ℕ × ℤ)) : ℤ :=
  (r.map fun x => x.2.2.num * ((l.lookup (6 * x.1.val + x.2.1.val)).getD 0)).sum

theorem Row.eval_ofSparse (r : Row) (l : List (ℕ × ℤ)) (h : ∀ x ∈ r, x.2.2.den = 1) :
    Row.eval r (ofSparse l) = (Row.evalSparse r l : ℚ) / 4 := by
  induction r with
  | nil => simp [Row.eval, Row.evalSparse]
  | cons x r ih =>
    have hx := Rat.coe_int_num_of_den_eq_one (h x List.mem_cons_self)
    have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [Row.eval, Row.evalSparse, List.map_cons, List.sum_cons] at hr ⊢
    rw [hr]
    push_cast
    rw [hx]
    simp only [ofSparse]
    ring

/-- If every row has integer coefficients and `Row.evalSparse` is `4` on the diagonal and `0` off
it, then the fields `ofSparse (table j)` are a right inverse of the rows. -/
theorem dual_of_sparse {ι : Type*} [DecidableEq ι] (rows : ι → Row) (table : ι → List (ℕ × ℤ))
    (hint : ∀ i, ∀ x ∈ rows i, x.2.2.den = 1)
    (h : ∀ i j, Row.evalSparse (rows i) (table j) = if i = j then 4 else 0) :
    ∀ i j, Row.eval (rows i) (ofSparse (table j)) = if i = j then 1 else 0 := by
  intro i j
  rw [Row.eval_ofSparse _ _ (hint i), h i j]
  split_ifs <;> norm_num

/-- Quadrupled right inverse of `weakSpaceRows`: the low cell's face of each tie, and a quarter of
the coarse face `x = 1`. -/
def weakSpaceDual : Fin 12 ⊕ Unit → List (ℕ × ℤ) :=
  Sum.elim (fun i => [(6 * (shared i).1.1.val + (shared i).1.2.val, 4)]) fun _ => [(1, 1)]

/-- Quadrupled right inverse of `nativeSpaceRows`: the low cell's face of each tie, and each
hanging face. -/
def nativeSpaceDual : Fin 12 ⊕ (Fin 2 × Fin 2) → List (ℕ × ℤ) :=
  Sum.elim (fun i => [(6 * (shared i).1.1.val + (shared i).1.2.val, 4)])
    fun p => [(6 * (fine 0 p.1 p.2).val, 4)]

theorem weakSpace_dual : ∀ i j, Row.eval (weakSpaceRows i) (ofSparse (weakSpaceDual j)) =
    if i = j then 1 else 0 :=
  dual_of_sparse _ _ (by decide +kernel) (by decide +kernel)

theorem nativeSpace_dual : ∀ i j, Row.eval (nativeSpaceRows i) (ofSparse (nativeSpaceDual j)) =
    if i = j then 1 else 0 :=
  dual_of_sparse _ _ (by decide +kernel) (by decide +kernel)

/-! ## Spaces -/

/-- `Field` has dimension `54`. -/
theorem finrank_broken : Module.finrank ℚ Field = 54 := finrank_field

/-- `weakSpace` has dimension `41`. -/
theorem finrank_weakSpace : Module.finrank ℚ weakSpace = 41 := by
  rw [weakSpace_eq, finrank_ker_rowMap _ _ weakSpace_dual]; rfl

/-- `nativeSpace` has dimension `38`. -/
theorem finrank_nativeSpace : Module.finrank ℚ nativeSpace = 38 := by
  rw [nativeSpace_eq, finrank_ker_rowMap _ _ nativeSpace_dual]; rfl

end Navier.HangingFaceFlux.NineCell
