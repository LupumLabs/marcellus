import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Exact assembly rows of the order-k patch spaces and kernel-checked dimension instances.
Field coefficients are padded cell-local monomials `u r c a b`, `a, b ≤ k+1`; padding rows force
the unused degrees of `RT_k = Q_{k+1,k} × Q_{k,k+1}` to zero. Divergence and curl rows use
physical scaling `1/h`. The hanging face ties the fine trace to the coarse restriction
`b((j+s)/2)`. The dimension instances are kernel-checked at `k = 0`, and at `k = 1` for `V_1` and
`Z_1`, by triangular pivot lists and sparse kernel families on row lists (`ListCertificate`).
The last section
sets up the six-rectangle tests and their work, and counts the zero-work fields at `k = 0`. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Matrix

section Certificate

variable {ρ : Type*} {N r d : ℕ}

/-- A kernel family with an identity block on `free` gives a lower bound. -/
theorem le_finrank_ker_of_family (C : Matrix ρ (Fin N) ℚ) (K : Fin d → Fin N → ℚ)
    (hK : ∀ l, C *ᵥ K l = 0) (free : Fin d → Fin N)
    (hfree : ∀ l l', K l (free l') = if l = l' then 1 else 0) :
    d ≤ Module.finrank ℚ (LinearMap.ker C.mulVecLin) := by
  classical
  let κ : Fin d → LinearMap.ker C.mulVecLin := fun l => ⟨K l, hK l⟩
  have hind : LinearIndependent ℚ κ := by
    rw [linearIndependent_iff']
    intro s c hs l hl
    have h := congrArg (fun v : LinearMap.ker C.mulVecLin => (v : Fin N → ℚ) (free l)) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, κ, hfree, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', ZeroMemClass.coe_zero,
      Pi.zero_apply] at h
    simpa [hl] using h
  simpa using hind.fintype_card_le_finrank

/-- A lower triangular pivot block of size `r` gives the upper bound `N - r`. -/
theorem finrank_ker_le_of_pivots (C : Matrix ρ (Fin N) ℚ)
    (rowP : Fin r → ρ) (colP : Fin r → Fin N)
    (hdiag : ∀ i, C (rowP i) (colP i) ≠ 0)
    (htri : ∀ i j, i < j → C (rowP i) (colP j) = 0) :
    Module.finrank ℚ (LinearMap.ker C.mulVecLin) ≤ N - r := by
  classical
  let g : (Fin N → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := fun v i => (C *ᵥ v) (rowP i)
      map_add' := fun v w => by ext i; simp [mulVec_add]
      map_smul' := fun c v => by ext i; simp [mulVec_smul] }
  let T : Matrix (Fin r) (Fin r) ℚ := fun i j => C (rowP i) (colP j)
  have hT : T.det ≠ 0 := by
    rw [det_of_lowerTriangular T (fun i j hij => htri i j hij)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
  have hsurj : Function.Surjective g := by
    intro w
    let y := T⁻¹ *ᵥ w
    refine ⟨∑ j, y j • Pi.single (colP j) (1 : ℚ), ?_⟩
    ext i
    have hcol : ∀ j, (C *ᵥ Pi.single (colP j) (1 : ℚ)) (rowP i) = T i j := by
      intro j
      simp [T, mulVec, dotProduct, Pi.single_apply]
    have hy : T *ᵥ y = w := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT), one_mulVec]
    change (C *ᵥ ∑ j, y j • Pi.single (colP j) (1 : ℚ)) (rowP i) = w i
    rw [← hy]
    simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol]
    simp [mulVec, dotProduct, mul_comm]
  have hrange : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  have hle : LinearMap.ker C.mulVecLin ≤ LinearMap.ker g := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext i
    change (C *ᵥ v) (rowP i) = 0
    rw [show C *ᵥ v = C.mulVecLin v from rfl, hv]
    rfl
  have := Submodule.finrank_mono hle
  omega

/-- Rank-nullity from a triangular pivot block and a kernel family with an identity block. -/
theorem finrank_ker_of_certificate (C : Matrix ρ (Fin N) ℚ)
    (rowP : Fin r → ρ) (colP : Fin r → Fin N)
    (hdiag : ∀ i, C (rowP i) (colP i) ≠ 0)
    (htri : ∀ i j, i < j → C (rowP i) (colP j) = 0)
    (K : Fin d → Fin N → ℚ) (hK : ∀ l, C *ᵥ K l = 0)
    (free : Fin d → Fin N) (hfree : ∀ l l', K l (free l') = if l = l' then 1 else 0)
    (hd : d + r = N) :
    Module.finrank ℚ (LinearMap.ker C.mulVecLin) = d :=
  le_antisymm ((finrank_ker_le_of_pivots C rowP colP hdiag htri).trans (by omega))
    (le_finrank_ker_of_family C K hK free hfree)

/-- The kernel family spans the kernel once the dimensions agree. -/
theorem span_eq_ker_of_family (C : Matrix ρ (Fin N) ℚ) (K : Fin d → Fin N → ℚ)
    (hK : ∀ l, C *ᵥ K l = 0) (free : Fin d → Fin N)
    (hfree : ∀ l l', K l (free l') = if l = l' then 1 else 0)
    (hdim : Module.finrank ℚ (LinearMap.ker C.mulVecLin) = d) :
    Submodule.span ℚ (Set.range K) = LinearMap.ker C.mulVecLin := by
  classical
  have hle : Submodule.span ℚ (Set.range K) ≤ LinearMap.ker C.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact hK l
  have hind : LinearIndependent ℚ K := by
    rw [linearIndependent_iff']
    intro s c hs l hl
    have h := congrFun hs (free l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfree, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Pi.zero_apply] at h
    simpa [hl] using h
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_span_eq_card hind, Fintype.card_fin, hdim]

variable {ρ' : Type*}

theorem ker_fromRows (A : Matrix ρ (Fin N) ℚ) (B : Matrix ρ' (Fin N) ℚ) :
    LinearMap.ker (Matrix.fromRows A B).mulVecLin =
      LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply, fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩
    funext i
    cases i with
    | inl i => exact congrFun h1 i
    | inr i => exact congrFun h2 i

end Certificate

section ListCertificate

/-! Certificates on row lists: rows are checked by one pass over the list, sparse vectors entry
by entry, and pivots by a triangular check on `(row, column)` pairs. -/

variable {α : Type*} (ent : α → ℕ → ℚ)

/-- The matrix of a row list with entry function `ent`. -/
def listMatrix (rows : List α) (N : ℕ) : Matrix (Fin rows.length) (Fin N) ℚ :=
  fun i j => ent (rows.get i) j.val

/-- A sparse vector: the sum of `v • eᵢ` over its entries `(i, v)` with `i < N`. -/
def toVec (N : ℕ) (s : List (ℕ × ℚ)) : Fin N → ℚ :=
  (s.map fun cv => if h : cv.1 < N then cv.2 • Pi.single (⟨cv.1, h⟩ : Fin N) (1 : ℚ) else 0).sum

/-- The value of one row on a sparse vector. -/
def sparseDot (N : ℕ) (row : α) (s : List (ℕ × ℚ)) : ℚ :=
  (s.map fun cv => if cv.1 < N then cv.2 * ent row cv.1 else 0).sum

/-- Lower triangular pivots: each row is nonzero at its column and zero at every later column. -/
def triCheck (piv : List (α × ℕ)) : Bool :=
  piv.tails.all fun t => match t with
    | [] => true
    | p :: rest => (ent p.1 p.2 != 0) && rest.all (fun q => ent p.1 q.2 == 0)

theorem triCheck_cons (p : α × ℕ) (rest : List (α × ℕ)) :
    triCheck ent (p :: rest) =
      ((ent p.1 p.2 != 0) && rest.all (fun q => ent p.1 q.2 == 0) && triCheck ent rest) := by
  simp only [triCheck, List.tails, List.all_cons]

theorem mulVec_toVec {ρ : Type*} {N : ℕ} (C : Matrix ρ (Fin N) ℚ) (s : List (ℕ × ℚ)) (i : ρ) :
    (C *ᵥ toVec N s) i = (s.map fun cv => if h : cv.1 < N then cv.2 * C i ⟨cv.1, h⟩ else 0).sum := by
  classical
  induction s with
  | nil => simp [toVec]
  | cons cv s ih =>
    simp only [toVec, List.map_cons, List.sum_cons, mulVec_add] at ih ⊢
    rw [Pi.add_apply, ih]
    congr 1
    split_ifs with h
    · rw [mulVec_smul, mulVec_single]
      simp
    · simp

theorem mem_ker_listMatrix_iff (rows : List α) (N : ℕ) (v : Fin N → ℚ) :
    v ∈ LinearMap.ker (listMatrix ent rows N).mulVecLin ↔
      ∀ row ∈ rows, (fun j : Fin N => ent row j.val) ⬝ᵥ v = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h row hrow
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
    exact congrFun h i
  · intro h
    funext i
    exact h _ (List.get_mem rows i)

theorem toVec_mem_ker (rows : List α) (N : ℕ) (s : List (ℕ × ℚ))
    (h : ∀ row ∈ rows, sparseDot ent N row s = 0) :
    toVec N s ∈ LinearMap.ker (listMatrix ent rows N).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  rw [mulVec_toVec, Pi.zero_apply]
  refine Eq.trans ?_ (h (rows.get i) (List.get_mem rows i))
  unfold sparseDot
  congr 1

theorem ker_listMatrix_append (rows rows' : List α) (N : ℕ) :
    LinearMap.ker (Matrix.fromRows (listMatrix ent rows N) (listMatrix ent rows' N)).mulVecLin =
      LinearMap.ker (listMatrix ent (rows ++ rows') N).mulVecLin := by
  ext v
  rw [ker_fromRows, Submodule.mem_inf, mem_ker_listMatrix_iff, mem_ker_listMatrix_iff,
    mem_ker_listMatrix_iff]
  simp only [List.mem_append]
  exact ⟨fun h row hr => hr.elim (h.1 row) (h.2 row),
    fun h => ⟨fun row hr => h row (Or.inl hr), fun row hr => h row (Or.inr hr)⟩⟩

theorem triCheck_spec : ∀ piv : List (α × ℕ), triCheck ent piv = true →
    (∀ i : Fin piv.length, ent (piv.get i).1 (piv.get i).2 ≠ 0) ∧
      ∀ i j : Fin piv.length, i < j → ent (piv.get i).1 (piv.get j).2 = 0
  | [], _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | p :: rest, h => by
    rw [triCheck_cons] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hd, hall⟩, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := triCheck_spec rest hrest
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · cases i using Fin.cases with
      | zero => exact hd
      | succ i => exact ih1 i
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => exact hall _ (List.get_mem rest j)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j => exact ih2 i j (Fin.succ_lt_succ_iff.mp hij)

/-- A triangular pivot list drawn from the rows bounds the kernel dimension. -/
theorem finrank_ker_le_of_triCheck [DecidableEq α] (rows : List α) (N : ℕ) (piv : List (α × ℕ))
    (htri : triCheck ent piv = true) (hrows : ∀ p ∈ piv, p.1 ∈ rows) (hcols : ∀ p ∈ piv, p.2 < N) :
    Module.finrank ℚ (LinearMap.ker (listMatrix ent rows N).mulVecLin) ≤ N - piv.length := by
  obtain ⟨hdiag, hlow⟩ := triCheck_spec ent piv htri
  let D : Matrix (Fin piv.length) (Fin N) ℚ := fun i j => ent (piv.get i).1 j.val
  let colP : Fin piv.length → Fin N := fun i => ⟨(piv.get i).2, hcols _ (List.get_mem piv i)⟩
  have hD := finrank_ker_le_of_pivots D id colP (fun i => hdiag i) (fun i j hij => hlow i j hij)
  refine (Submodule.finrank_mono ?_).trans hD
  intro v hv
  rw [mem_ker_listMatrix_iff] at hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  exact hv _ (hrows _ (List.get_mem piv i))

/-- Kernel dimension from a triangular pivot list and a sparse kernel family with identity block. -/
theorem finrank_ker_listMatrix [DecidableEq α] (rows : List α) (N d : ℕ) (piv : List (α × ℕ))
    (htri : triCheck ent piv = true) (hrows : ∀ p ∈ piv, p.1 ∈ rows) (hcols : ∀ p ∈ piv, p.2 < N)
    (data : Fin d → List (ℕ × ℚ)) (hK : ∀ l, ∀ row ∈ rows, sparseDot ent N row (data l) = 0)
    (free : Fin d → Fin N) (hfree : ∀ l l', toVec N (data l) (free l') = if l = l' then 1 else 0)
    (hd : d + piv.length = N) :
    Module.finrank ℚ (LinearMap.ker (listMatrix ent rows N).mulVecLin) = d :=
  le_antisymm ((finrank_ker_le_of_triCheck ent rows N piv htri hrows hcols).trans (by omega))
    (le_finrank_ker_of_family _ (fun l => toVec N (data l))
      (fun l => LinearMap.mem_ker.mp (toVec_mem_ker ent rows N (data l) (hK l))) free hfree)

end ListCertificate

/-- A rectangle by its physical side lengths. -/
structure Rect where
  hx : ℚ
  hy : ℚ

inductive Side
  | west
  | east
  | south
  | north
  deriving DecidableEq

/-- Rectangles, interior vertical faces `(left, right, half)`, interior horizontal faces
`(below, above)` and exterior segments. `half = some j` ties the right fine cell to half `j`
of the left coarse face. -/
structure Mesh where
  rects : List Rect
  vfaces : List (ℕ × ℕ × Option ℕ)
  hfaces : List (ℕ × ℕ)
  exterior : List (ℕ × Side)

def Mesh.hx (M : Mesh) (r : ℕ) : ℚ := (M.rects.getD r ⟨1, 1⟩).hx

def Mesh.hy (M : Mesh) (r : ℕ) : ℚ := (M.rects.getD r ⟨1, 1⟩).hy

/-- The five-cell patch: `C0`, then `K00, K01, K10, K11`. -/
def five : Mesh where
  rects := [⟨1, 1⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩]
  vfaces := [(0, 1, some 0), (0, 2, some 1), (1, 3, none), (2, 4, none)]
  hfaces := [(1, 2), (3, 4)]
  exterior := [(0, .west), (3, .east), (4, .east), (0, .south), (1, .south), (3, .south),
    (0, .north), (2, .north), (4, .north)]

/-- The red-refined patch: `C0` split at `y = 1/2` into `R00, R01`, then the four squares. -/
def six : Mesh where
  rects := [⟨1, 1 / 2⟩, ⟨1, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩]
  vfaces := [(0, 2, none), (1, 3, none), (2, 4, none), (3, 5, none)]
  hfaces := [(0, 1), (2, 3), (4, 5)]
  exterior := [(0, .west), (1, .west), (4, .east), (5, .east), (0, .south), (2, .south),
    (4, .south), (1, .north), (3, .north), (5, .north)]

/-- One assembly row. -/
inductive Row
  | pad (r c a b : ℕ)
  | div (r a b : ℕ)
  | curl (r a b : ℕ)
  | vtrace (left right : ℕ) (half : Option ℕ) (c m : ℕ)
  | htrace (below above c m : ℕ)
  | normal (r : ℕ) (side : Side) (m : ℕ)
  | mortar (coarse low up q : ℕ)
  deriving DecidableEq

/-- Coefficient of `sᵐ` in `yᵇ`, with `y = (j+s)/2` on a tied half. -/
def tieCoeff : Option ℕ → ℕ → ℕ → ℚ
  | none, b, m => if b = m then 1 else 0
  | some j, b, m => if m ≤ b then (b.choose m : ℚ) * (j : ℚ) ^ (b - m) / 2 ^ b else 0

/-- `∫₀¹ sᵇ ((j+s)/2)^q ds/2`: the fine monomial `sᵇ` against `y^q` on half `j`. -/
def halfMoment (j b q : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (q + 1), (q.choose m : ℚ) * (j : ℚ) ^ (q - m) / 2 ^ q / (2 * (b + m + 1))

/-- Entry of a row at the padded coefficient `(r', c', a', b')`. -/
def Row.entry (M : Mesh) : Row → ℕ → ℕ → ℕ → ℕ → ℚ
  | .pad r c a b, r', c', a', b' => if r = r' ∧ c = c' ∧ a = a' ∧ b = b' then 1 else 0
  | .div r a b, r', c', a', b' =>
      if r = r' then
        (if c' = 0 ∧ a' = a + 1 ∧ b' = b then (a + 1 : ℚ) / M.hx r else 0) +
          (if c' = 1 ∧ a' = a ∧ b' = b + 1 then (b + 1 : ℚ) / M.hy r else 0)
      else 0
  | .curl r a b, r', c', a', b' =>
      if r = r' then
        (if c' = 1 ∧ a' = a + 1 ∧ b' = b then (a + 1 : ℚ) / M.hx r else 0) -
          (if c' = 0 ∧ a' = a ∧ b' = b + 1 then (b + 1 : ℚ) / M.hy r else 0)
      else 0
  | .vtrace L R half c m, r', c', a', b' =>
      if c' = c then
        (if r' = L then tieCoeff half b' m else 0) -
          (if r' = R ∧ a' = 0 ∧ b' = m then 1 else 0)
      else 0
  | .htrace B A c m, r', c', a', b' =>
      if c' = c then
        (if r' = B ∧ a' = m then 1 else 0) - (if r' = A ∧ a' = m ∧ b' = 0 then 1 else 0)
      else 0
  | .normal r side m, r', c', a', b' =>
      if r' = r then
        match side with
        | .west => if c' = 0 ∧ a' = 0 ∧ b' = m then 1 else 0
        | .east => if c' = 0 ∧ b' = m then 1 else 0
        | .south => if c' = 1 ∧ b' = 0 ∧ a' = m then 1 else 0
        | .north => if c' = 1 ∧ a' = m then 1 else 0
      else 0
  | .mortar L lo up q, r', c', a', b' =>
      if c' = 0 then
        (if r' = L then 1 / (b' + q + 1 : ℚ) else 0) -
          (if r' = lo ∧ a' = 0 then halfMoment 0 b' q else 0) -
          (if r' = up ∧ a' = 0 then halfMoment 1 b' q else 0)
      else 0

/-- Padded coefficient index `((r * 2 + c) * (k+2) + a) * (k+2) + b`. -/
def decodeField (k j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (j / (2 * (k + 2) * (k + 2)), j / ((k + 2) * (k + 2)) % 2, j / (k + 2) % (k + 2), j % (k + 2))

def fieldSize (m k : ℕ) : ℕ := m * 2 * (k + 2) * (k + 2)

/-- The matrix of a row list on the padded coefficients. -/
def rowMatrix (M : Mesh) (k : ℕ) (rows : List Row) :
    Matrix (Fin rows.length) (Fin (fieldSize M.rects.length k)) ℚ :=
  fun i j => match decodeField k j.val with
    | (r, c, a, b) => (rows.get i).entry M r c a b

def padRows (m k : ℕ) : List Row :=
  (List.range m).flatMap fun r =>
    ((List.range (k + 2)).map fun a => Row.pad r 0 a (k + 1)) ++
      (List.range (k + 2)).map fun b => Row.pad r 1 (k + 1) b

def divRows (m k : ℕ) : List Row :=
  (List.range m).flatMap fun r =>
    (List.range (k + 1)).flatMap fun a => (List.range (k + 1)).map fun b => Row.div r a b

def curlRows (m k : ℕ) : List Row :=
  (List.range m).flatMap fun r =>
    (List.range (k + 2)).flatMap fun a => (List.range (k + 2)).map fun b => Row.curl r a b

def vtraceRows (faces : List (ℕ × ℕ × Option ℕ)) (c deg : ℕ) : List Row :=
  faces.flatMap fun f => (List.range (deg + 1)).map fun m => Row.vtrace f.1 f.2.1 f.2.2 c m

def htraceRows (faces : List (ℕ × ℕ)) (c deg : ℕ) : List Row :=
  faces.flatMap fun f => (List.range (deg + 1)).map fun m => Row.htrace f.1 f.2 c m

def normalRows (ext : List (ℕ × Side)) (k : ℕ) : List Row :=
  ext.flatMap fun e => (List.range (k + 1)).map fun m => Row.normal e.1 e.2 m

/-- Divergence, interior normal jumps with the tie, and exterior normals. -/
def nativeRows (M : Mesh) (k : ℕ) : List Row :=
  divRows M.rects.length k ++ vtraceRows M.vfaces 0 k ++ htraceRows M.hfaces 1 k ++
    normalRows M.exterior k

/-- Cell curl and interior tangential continuity with the tie. -/
def gradientRows (M : Mesh) (k : ℕ) : List Row :=
  curlRows M.rects.length k ++ vtraceRows M.vfaces 1 (k + 1) ++ htraceRows M.hfaces 0 (k + 1)

/-- The native rows with the two tied coarse faces replaced by whole-edge moments. -/
def mortarRows (k : ℕ) : List Row :=
  divRows 5 k ++ vtraceRows [(1, 3, none), (2, 4, none)] 0 k ++
    ((List.range (k + 1)).map fun q => Row.mortar 0 1 2 q) ++ htraceRows five.hfaces 1 k ++
    normalRows five.exterior k

/-- Padding rows stacked over the given rows. -/
def padded (M : Mesh) (k : ℕ) (rows : List Row) :=
  Matrix.fromRows (rowMatrix M k (padRows M.rects.length k)) (rowMatrix M k rows)

/-- A sparse coefficient vector from `(index, value)` pairs. -/
def sparse (N : ℕ) (l : List (ℕ × ℚ)) : Fin N → ℚ := fun j => (l.lookup j.val).getD 0

/-- Coefficient model of `V_k`: padded coefficients with the unused degrees zero. -/
abbrev rtSpace (M : Mesh) (k : ℕ) := LinearMap.ker (rowMatrix M k (padRows M.rects.length k)).mulVecLin

/-- Coefficient model of `Z_k = V_k ∩ Z`: zero divergence, zero interior normal jumps with the
tie, zero exterior normal. -/
abbrev nativeKernel (M : Mesh) (k : ℕ) := LinearMap.ker (padded M k (nativeRows M k)).mulVecLin

/-- Coefficient model of `G_k = V_k ∩ W`: zero cell curl and zero tangential jumps with the tie. -/
abbrev gradientKernel (k : ℕ) := LinearMap.ker (padded five k (gradientRows five k)).mulVecLin

/-- The kernel when the coarse face is matched only by whole-edge moments. -/
abbrev mortarKernel (k : ℕ) := LinearMap.ker (padded five k (mortarRows k)).mulVecLin

theorem padded_le_rtSpace (M : Mesh) (k : ℕ) (rows : List Row) :
    LinearMap.ker (padded M k rows).mulVecLin ≤ rtSpace M k := by
  rw [padded, ker_fromRows]
  exact inf_le_left

/-- The entry of a field row at a flat padded index. -/
def fieldEnt (M : Mesh) (k : ℕ) (row : Row) (j : ℕ) : ℚ :=
  match decodeField k j with
  | (r, c, a, b) => row.entry M r c a b

theorem rowMatrix_eq_listMatrix (M : Mesh) (k : ℕ) (rows : List Row) :
    rowMatrix M k rows = listMatrix (fieldEnt M k) rows (fieldSize M.rects.length k) := by
  funext i j
  rfl

theorem ker_padded (M : Mesh) (k : ℕ) (rows : List Row) :
    LinearMap.ker (padded M k rows).mulVecLin = LinearMap.ker (listMatrix (fieldEnt M k)
      (padRows M.rects.length k ++ rows) (fieldSize M.rects.length k)).mulVecLin := by
  rw [padded, rowMatrix_eq_listMatrix, rowMatrix_eq_listMatrix]
  exact ker_listMatrix_append _ _ _ _

theorem fieldLen_five_0 : fieldSize five.rects.length 0 = 40 := by rfl

theorem padLen_five_0 : (padRows five.rects.length 0).length = 20 := by rfl

def pad0Pivots : List (Row × ℕ) :=
  [(.pad 4 1 1 1, 39), (.pad 4 1 1 0, 38), (.pad 4 0 1 1, 35), (.pad 4 0 0 1, 33), (.pad 3 1 1 1, 31), (.pad 3 1 1 0, 30), (.pad 3 0 1 1, 27), (.pad 3 0 0 1, 25), (.pad 2 1 1 1, 23), (.pad 2 1 1 0, 22), (.pad 2 0 1 1, 19), (.pad 2 0 0 1, 17), (.pad 1 1 1 1, 15), (.pad 1 1 1 0, 14), (.pad 1 0 1 1, 11), (.pad 1 0 0 1, 9), (.pad 0 1 1 1, 7), (.pad 0 1 1 0, 6), (.pad 0 0 1 1, 3), (.pad 0 0 0 1, 1)]

def pad0Data : List (List (ℕ × ℚ)) :=
  [[(0, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(8, 1)], [(10, 1)],
    [(12, 1)], [(13, 1)], [(16, 1)], [(18, 1)], [(20, 1)], [(21, 1)],
    [(24, 1)], [(26, 1)], [(28, 1)], [(29, 1)], [(32, 1)], [(34, 1)],
    [(36, 1)], [(37, 1)]]

def pad0FreeList : List ℕ := [0, 2, 4, 5, 8, 10, 12, 13, 16, 18, 20, 21, 24, 26, 28, 29, 32, 34, 36, 37]

def native0Pivots : List (Row × ℕ) :=
  [(.normal 0 .south 0, 4), (.normal 0 .north 0, 5), (.div 0 0 0, 2), (.pad 0 0 1 1, 3), (.pad 0 0 0 1, 1), (.normal 0 .west 0, 0), (.vtrace 0 2 (some 1) 0 0, 16), (.normal 3 .south 0, 28), (.htrace 3 4 1 0, 29), (.vtrace 0 1 (some 0) 0 0, 8), (.div 3 0 0, 26), (.normal 3 .east 0, 24), (.vtrace 1 3 (none) 0 0, 10), (.div 1 0 0, 13), (.normal 1 .south 0, 12), (.htrace 1 2 1 0, 20), (.normal 2 .north 0, 21), (.div 2 0 0, 18), (.vtrace 2 4 (none) 0 0, 32), (.normal 4 .east 0, 34), (.div 4 0 0, 37), (.pad 4 1 1 1, 39), (.pad 4 1 1 0, 38), (.pad 4 0 1 1, 35), (.pad 4 0 0 1, 33), (.pad 3 1 1 1, 31), (.pad 3 1 1 0, 30), (.pad 3 0 1 1, 27), (.pad 3 0 0 1, 25), (.pad 2 1 1 1, 23), (.pad 2 1 1 0, 22), (.pad 2 0 1 1, 19), (.pad 2 0 0 1, 17), (.pad 1 1 1 1, 15), (.pad 1 1 1 0, 14), (.pad 1 0 1 1, 11), (.pad 1 0 0 1, 9), (.pad 0 1 1 1, 7), (.pad 0 1 1 0, 6)]

def native0Data : List (List (ℕ × ℚ)) :=
  [[(10, 1), (13, -1), (18, -1), (20, -1), (21, 1), (24, 1), (26, -1), (29, 1), (32, -1), (34, 1), (36, 1), (37, -1)]]

def native0FreeList : List ℕ := [36]

def pad1Pivots : List (Row × ℕ) :=
  [(.pad 4 1 2 2, 89), (.pad 4 1 2 1, 88), (.pad 4 1 2 0, 87), (.pad 4 0 2 2, 80), (.pad 4 0 1 2, 77), (.pad 4 0 0 2, 74), (.pad 3 1 2 2, 71), (.pad 3 1 2 1, 70), (.pad 3 1 2 0, 69), (.pad 3 0 2 2, 62), (.pad 3 0 1 2, 59), (.pad 3 0 0 2, 56), (.pad 2 1 2 2, 53), (.pad 2 1 2 1, 52), (.pad 2 1 2 0, 51), (.pad 2 0 2 2, 44), (.pad 2 0 1 2, 41), (.pad 2 0 0 2, 38), (.pad 1 1 2 2, 35), (.pad 1 1 2 1, 34), (.pad 1 1 2 0, 33), (.pad 1 0 2 2, 26), (.pad 1 0 1 2, 23), (.pad 1 0 0 2, 20), (.pad 0 1 2 2, 17), (.pad 0 1 2 1, 16), (.pad 0 1 2 0, 15), (.pad 0 0 2 2, 8), (.pad 0 0 1 2, 5), (.pad 0 0 0 2, 2)]

def pad1Data : List (List (ℕ × ℚ)) :=
  [[(0, 1)], [(1, 1)], [(3, 1)], [(4, 1)], [(6, 1)], [(7, 1)],
    [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)],
    [(18, 1)], [(19, 1)], [(21, 1)], [(22, 1)], [(24, 1)], [(25, 1)],
    [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)],
    [(36, 1)], [(37, 1)], [(39, 1)], [(40, 1)], [(42, 1)], [(43, 1)],
    [(45, 1)], [(46, 1)], [(47, 1)], [(48, 1)], [(49, 1)], [(50, 1)],
    [(54, 1)], [(55, 1)], [(57, 1)], [(58, 1)], [(60, 1)], [(61, 1)],
    [(63, 1)], [(64, 1)], [(65, 1)], [(66, 1)], [(67, 1)], [(68, 1)],
    [(72, 1)], [(73, 1)], [(75, 1)], [(76, 1)], [(78, 1)], [(79, 1)],
    [(81, 1)], [(82, 1)], [(83, 1)], [(84, 1)], [(85, 1)], [(86, 1)]]

def pad1FreeList : List ℕ := [0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 36, 37, 39, 40, 42, 43, 45, 46, 47, 48, 49, 50, 54, 55, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 72, 73, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86]

def native1Pivots : List (Row × ℕ) :=
  [(.normal 0 .south 1, 12), (.normal 0 .north 1, 13), (.normal 0 .south 0, 9), (.normal 0 .north 0, 10), (.div 0 1 1, 7), (.div 0 1 0, 6), (.div 0 0 1, 4), (.div 0 0 0, 3), (.pad 0 0 2 2, 8), (.pad 0 0 1 2, 5), (.pad 0 0 0 2, 2), (.normal 0 .west 1, 1), (.normal 0 .west 0, 0), (.vtrace 0 2 (some 1) 0 0, 36), (.vtrace 0 2 (some 1) 0 1, 37), (.normal 3 .south 1, 66), (.htrace 3 4 1 1, 67), (.normal 3 .south 0, 63), (.htrace 3 4 1 0, 64), (.normal 1 .south 1, 30), (.htrace 1 2 1 1, 31), (.vtrace 0 1 (some 0) 0 1, 19), (.div 3 1 1, 61), (.div 3 0 1, 58), (.normal 3 .east 1, 55), (.div 1 1 1, 25), (.vtrace 1 3 (none) 0 1, 22), (.vtrace 0 1 (some 0) 0 0, 18), (.div 3 1 0, 60), (.div 3 0 0, 57), (.normal 3 .east 0, 54), (.div 1 1 0, 24), (.vtrace 1 3 (none) 0 0, 21), (.div 1 0 1, 29), (.div 1 0 0, 28), (.normal 1 .south 0, 27), (.htrace 1 2 1 0, 45), (.vtrace 2 4 (none) 0 1, 40), (.div 2 1 1, 50), (.normal 2 .north 1, 49), (.div 2 0 1, 47), (.normal 2 .north 0, 46), (.div 2 1 0, 42), (.div 2 0 0, 39), (.vtrace 2 4 (none) 0 0, 72), (.normal 4 .north 0, 82), (.div 4 0 1, 76), (.normal 4 .east 1, 79), (.div 4 0 0, 75), (.normal 4 .east 0, 78), (.div 4 1 1, 86), (.div 4 1 0, 85), (.pad 4 1 2 2, 89), (.pad 4 1 2 1, 88), (.pad 4 1 2 0, 87), (.pad 4 0 2 2, 80), (.pad 4 0 1 2, 77), (.pad 4 0 0 2, 74), (.pad 3 1 2 2, 71), (.pad 3 1 2 1, 70), (.pad 3 1 2 0, 69), (.pad 3 0 2 2, 62), (.pad 3 0 1 2, 59), (.pad 3 0 0 2, 56), (.pad 2 1 2 2, 53), (.pad 2 1 2 1, 52), (.pad 2 1 2 0, 51), (.pad 2 0 2 2, 44), (.pad 2 0 1 2, 41), (.pad 2 0 0 2, 38), (.pad 1 1 2 2, 35), (.pad 1 1 2 1, 34), (.pad 1 1 2 0, 33), (.pad 1 0 2 2, 26), (.pad 1 0 1 2, 23), (.pad 1 0 0 2, 20), (.pad 0 1 2 2, 17), (.pad 0 1 2 1, 16), (.pad 0 1 2 0, 15)]

def native1Data : List (List (ℕ × ℚ)) :=
  [[(3, 1), (4, -2), (10, -1), (11, 1), (18, 1), (19, -1), (21, -1), (22, 1), (28, 1), (29, -1/2), (37, -1), (40, 1), (45, 1/2), (47, -1/2)], [(6, 1/2), (7, -1), (13, -1), (14, 1), (18, 1/2), (19, -1/2), (21, -1/2), (22, 1/2), (28, 1/2), (29, -1/4), (37, -1/2), (40, 1/2), (45, 1/4), (47, -1/4)], [(21, -1/2), (22, 1), (24, 1/2), (25, -1), (28, 1/2), (29, -1/2), (31, -1), (32, 1)], [(39, 1/2), (40, -1), (42, -1/2), (43, 1), (46, -1/2), (47, 1/2), (49, 1), (50, -1)], [(21, 1/2), (24, -1/2), (28, -1/2), (31, 1), (39, -1/2), (42, 1/2), (45, -1/2), (46, 1/2), (48, 1), (49, -1)], [(21, -1), (22, 2), (28, 1), (29, -1), (54, -1), (55, 2), (57, 1), (58, -2), (64, -1), (65, 1)],
    [(21, -1/2), (22, 1), (28, 1/2), (29, -1/2), (54, -1/2), (55, 1), (60, 1/2), (61, -1), (67, -1), (68, 1)], [(39, -1/2), (40, 1), (46, 1/2), (47, -1/2), (72, -1/2), (73, 1), (78, 1/2), (79, -1), (85, -1), (86, 1)], [(21, 1), (28, -1), (39, -1), (45, -1), (46, 1), (54, 1), (57, -1), (64, 1), (72, -1), (75, 1), (81, 1), (82, -1)], [(75, 1), (76, -2), (78, -1), (79, 2), (82, -1), (83, 1), (85, 2), (86, -2)], [(21, 1/2), (28, -1/2), (39, -1/2), (45, -1/2), (46, 1/2), (54, 1/2), (60, -1/2), (67, 1), (72, -1/2), (78, 1/2), (84, 1), (85, -1)]]

def native1FreeList : List ℕ := [11, 14, 32, 43, 48, 65, 68, 73, 81, 83, 84]

def gradient0Pivots : List (Row × ℕ) :=
  [(.pad 0 1 1 1, 7), (.pad 0 1 1 0, 6), (.vtrace 0 2 (some 1) 1 0, 4), (.vtrace 0 2 (some 1) 1 1, 21), (.pad 2 1 1 1, 23), (.vtrace 2 4 (none) 1 1, 37), (.pad 2 1 1 0, 22), (.vtrace 2 4 (none) 1 0, 36), (.vtrace 0 1 (some 0) 1 1, 13), (.pad 1 1 1 1, 15), (.vtrace 1 3 (none) 1 1, 29), (.vtrace 0 1 (some 0) 1 0, 12), (.pad 1 1 1 0, 14), (.vtrace 1 3 (none) 1 0, 28), (.pad 3 0 1 1, 27), (.htrace 3 4 0 1, 26), (.pad 3 0 0 1, 25), (.htrace 3 4 0 0, 24), (.pad 1 0 1 1, 11), (.htrace 1 2 0 1, 10), (.pad 1 0 0 1, 9), (.htrace 1 2 0 0, 8), (.pad 4 1 1 1, 39), (.pad 4 1 1 0, 38), (.pad 4 0 1 1, 35), (.pad 4 0 0 1, 33), (.pad 3 1 1 1, 31), (.pad 3 1 1 0, 30), (.pad 2 0 1 1, 19), (.pad 2 0 0 1, 17), (.pad 0 0 1 1, 3), (.pad 0 0 0 1, 1)]

def gradient0Data : List (List (ℕ × ℚ)) :=
  [[(0, 1)], [(2, 1)], [(4, -1/2), (5, 1), (12, -1/2), (13, 1/2), (21, 1/2), (28, -1/2), (29, 1/2), (37, 1/2)], [(8, 1), (16, 1)], [(10, 1), (18, 1)], [(4, 1), (12, 1), (20, 1), (28, 1), (36, 1)],
    [(24, 1), (32, 1)], [(26, 1), (34, 1)]]

def gradient0FreeList : List ℕ := [0, 2, 5, 16, 18, 20, 32, 34]

def stack0Pivots : List (Row × ℕ) :=
  [(.normal 0 .south 0, 4), (.normal 0 .north 0, 5), (.div 0 0 0, 2), (.pad 0 0 1 1, 3), (.pad 0 0 0 1, 1), (.normal 0 .west 0, 0), (.vtrace 0 2 (some 1) 0 0, 16), (.pad 0 1 1 1, 7), (.vtrace 0 1 (some 0) 1 1, 13), (.vtrace 0 1 (some 0) 0 0, 8), (.div 1 0 0, 10), (.vtrace 1 3 (none) 0 0, 24), (.normal 3 .east 0, 26), (.div 3 0 0, 29), (.normal 3 .south 0, 28), (.htrace 3 4 1 0, 36), (.normal 1 .south 0, 12), (.htrace 1 2 1 0, 20), (.normal 2 .north 0, 21), (.div 2 0 0, 18), (.vtrace 2 4 (none) 0 0, 32), (.normal 4 .east 0, 34), (.div 4 0 0, 37), (.pad 4 1 1 1, 39), (.pad 4 1 1 0, 38), (.pad 4 0 1 1, 35), (.pad 4 0 0 1, 33), (.pad 3 1 1 1, 31), (.pad 3 1 1 0, 30), (.pad 3 0 1 1, 27), (.pad 3 0 0 1, 25), (.pad 2 1 1 1, 23), (.pad 2 1 1 0, 22), (.pad 2 0 1 1, 19), (.pad 2 0 0 1, 17), (.pad 1 1 1 1, 15), (.pad 1 1 1 0, 14), (.pad 1 0 1 1, 11), (.pad 1 0 0 1, 9), (.pad 0 1 1 0, 6)]

def mortar0Pivots : List (Row × ℕ) :=
  [(.normal 0 .south 0, 4), (.normal 0 .north 0, 5), (.div 0 0 0, 2), (.pad 2 0 0 1, 17), (.pad 1 0 0 1, 9), (.pad 0 0 1 1, 3), (.pad 0 0 0 1, 1), (.normal 0 .west 0, 0), (.mortar 0 1 2 0, 8), (.normal 3 .south 0, 28), (.htrace 3 4 1 0, 29), (.div 3 0 0, 26), (.normal 3 .east 0, 24), (.vtrace 1 3 (none) 0 0, 10), (.div 1 0 0, 13), (.normal 1 .south 0, 12), (.htrace 1 2 1 0, 20), (.normal 2 .north 0, 21), (.div 2 0 0, 18), (.vtrace 2 4 (none) 0 0, 32), (.normal 4 .east 0, 34), (.div 4 0 0, 37), (.pad 4 1 1 1, 39), (.pad 4 1 1 0, 38), (.pad 4 0 1 1, 35), (.pad 4 0 0 1, 33), (.pad 3 1 1 1, 31), (.pad 3 1 1 0, 30), (.pad 3 0 1 1, 27), (.pad 3 0 0 1, 25), (.pad 2 1 1 1, 23), (.pad 2 1 1 0, 22), (.pad 2 0 1 1, 19), (.pad 1 1 1 1, 15), (.pad 1 1 1 0, 14), (.pad 1 0 1 1, 11), (.pad 0 1 1 1, 7), (.pad 0 1 1 0, 6)]

def mortar0Data : List (List (ℕ × ℚ)) :=
  [[(8, -1), (10, 1), (13, -1), (16, 1), (18, -1), (20, -1), (21, 1)], [(10, 1), (13, -1), (18, -1), (20, -1), (21, 1), (24, 1), (26, -1), (29, 1), (32, -1), (34, 1), (36, 1), (37, -1)]]

def mortar0FreeList : List ℕ := [16, 36]

def six0Pivots : List (Row × ℕ) :=
  [(.normal 4 .south 0, 36), (.htrace 4 5 1 0, 37), (.normal 2 .south 0, 20), (.htrace 2 3 1 0, 21), (.div 4 0 0, 34), (.normal 4 .east 0, 32), (.div 2 0 0, 18), (.vtrace 2 4 (none) 0 0, 16), (.normal 0 .west 0, 0), (.vtrace 0 2 (none) 0 0, 2), (.div 0 0 0, 5), (.normal 0 .south 0, 4), (.htrace 0 1 1 0, 12), (.normal 1 .north 0, 13), (.div 1 0 0, 10), (.normal 1 .west 0, 8), (.vtrace 1 3 (none) 0 0, 24), (.normal 3 .north 0, 29), (.div 3 0 0, 26), (.vtrace 3 5 (none) 0 0, 40), (.normal 5 .east 0, 42), (.div 5 0 0, 45), (.pad 5 1 1 1, 47), (.pad 5 1 1 0, 46), (.pad 5 0 1 1, 43), (.pad 5 0 0 1, 41), (.pad 4 1 1 1, 39), (.pad 4 1 1 0, 38), (.pad 4 0 1 1, 35), (.pad 4 0 0 1, 33), (.pad 3 1 1 1, 31), (.pad 3 1 1 0, 30), (.pad 3 0 1 1, 27), (.pad 3 0 0 1, 25), (.pad 2 1 1 1, 23), (.pad 2 1 1 0, 22), (.pad 2 0 1 1, 19), (.pad 2 0 0 1, 17), (.pad 1 1 1 1, 15), (.pad 1 1 1 0, 14), (.pad 1 0 1 1, 11), (.pad 1 0 0 1, 9), (.pad 0 1 1 1, 7), (.pad 0 1 1 0, 6), (.pad 0 0 1 1, 3), (.pad 0 0 0 1, 1)]

def six0Data : List (List (ℕ × ℚ)) :=
  [[(2, 1), (5, -1/2), (10, -1), (12, -1/2), (13, 1/2), (16, 1), (18, -1), (21, 1), (24, -1), (26, 1), (28, 1), (29, -1)], [(2, 1), (5, -1/2), (10, -1), (12, -1/2), (13, 1/2), (16, 1), (24, -1), (32, 1), (34, -1), (37, 1), (40, -1), (42, 1), (44, 1), (45, -1)]]

def six0FreeList : List ℕ := [28, 44]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Instance `k = 0`: `rtSpace five 0` has dimension `20`. -/
theorem rtSpace_finrank_zero : Module.finrank ℚ (rtSpace five 0) = 20 := by
  show Module.finrank ℚ (LinearMap.ker (listMatrix (fieldEnt five 0) (padRows five.rects.length 0) _).mulVecLin) = 20
  exact finrank_ker_listMatrix _ _ _ 20 pad0Pivots (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun l => pad0Data.getD l.val []) (by decide +kernel) (fun l => ⟨pad0FreeList.getD l.val 0 % fieldSize five.rects.length 0, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Instance `k = 1`: `rtSpace five 1` has dimension `60`. -/
theorem rtSpace_finrank_one : Module.finrank ℚ (rtSpace five 1) = 60 := by
  show Module.finrank ℚ (LinearMap.ker (listMatrix (fieldEnt five 1) (padRows five.rects.length 1) _).mulVecLin) = 60
  exact finrank_ker_listMatrix _ _ _ 60 pad1Pivots (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun l => pad1Data.getD l.val []) (by decide +kernel) (fun l => ⟨pad1FreeList.getD l.val 0 % fieldSize five.rects.length 1, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- At `k = 0`, `nativeKernel five 0` has dimension `1`. -/
theorem dimZ_zero : Module.finrank ℚ (nativeKernel five 0) = 1 := by
  rw [show nativeKernel five 0 = _ from ker_padded five 0 (nativeRows five 0)]
  exact finrank_ker_listMatrix _ _ _ 1 native0Pivots (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun l => native0Data.getD l.val []) (by decide +kernel) (fun l => ⟨native0FreeList.getD l.val 0 % fieldSize five.rects.length 0, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Instance `k = 1`, the first order with nonconstant normal traces (at `k = 0` the tie already
acts on constants): `nativeKernel five 1` has dimension `11`. -/
theorem dimZ_one : Module.finrank ℚ (nativeKernel five 1) = 11 := by
  rw [show nativeKernel five 1 = _ from ker_padded five 1 (nativeRows five 1)]
  exact finrank_ker_listMatrix _ _ _ 11 native1Pivots (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun l => native1Data.getD l.val []) (by decide +kernel) (fun l => ⟨native1FreeList.getD l.val 0 % fieldSize five.rects.length 1, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Instance `k = 0`: `gradientKernel 0` has dimension `8`; the tangential traces have degree `1`,
so the tie acts on nonconstant traces. -/
theorem dimG_zero : Module.finrank ℚ (gradientKernel 0) = 8 := by
  rw [show gradientKernel 0 = _ from ker_padded five 0 (gradientRows five 0)]
  exact finrank_ker_listMatrix _ _ _ 8 gradient0Pivots (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun l => gradient0Data.getD l.val []) (by decide +kernel) (fun l => ⟨gradient0FreeList.getD l.val 0 % fieldSize five.rects.length 0, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- At `k = 0`, the whole-edge moment coupling has kernel dimension `2`. -/
theorem dimMortar_zero : Module.finrank ℚ (mortarKernel 0) = 2 := by
  rw [show mortarKernel 0 = _ from ker_padded five 0 (mortarRows 0)]
  exact finrank_ker_listMatrix _ _ _ 2 mortar0Pivots (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun l => mortar0Data.getD l.val []) (by decide +kernel) (fun l => ⟨mortar0FreeList.getD l.val 0 % fieldSize five.rects.length 0, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Instance `k = 0`: the red-refined native kernel has dimension `2`. -/
theorem dimSix_zero : Module.finrank ℚ (nativeKernel six 0) = 2 := by
  rw [show nativeKernel six 0 = _ from ker_padded six 0 (nativeRows six 0)]
  exact finrank_ker_listMatrix _ _ _ 2 six0Pivots (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun l => six0Data.getD l.val []) (by decide +kernel) (fun l => ⟨six0FreeList.getD l.val 0 % fieldSize six.rects.length 0, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Instance `k = 0`: `nativeKernel five 0 ⊓ gradientKernel 0 = ⊥`. -/
theorem native_inf_gradient_zero : nativeKernel five 0 ⊓ gradientKernel 0 = ⊥ := by
  have h := finrank_ker_le_of_triCheck (fieldEnt five 0)
    ((padRows five.rects.length 0 ++ nativeRows five 0) ++ (padRows five.rects.length 0 ++ gradientRows five 0))
    (fieldSize five.rects.length 0) stack0Pivots (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hz : fieldSize five.rects.length 0 - stack0Pivots.length = 0 := by rfl
  rw [hz, Nat.le_zero, Submodule.finrank_eq_zero, ← ker_listMatrix_append, ker_fromRows] at h
  rw [show nativeKernel five 0 = _ from ker_padded five 0 (nativeRows five 0),
    show gradientKernel 0 = _ from ker_padded five 0 (gradientRows five 0)]
  exact h

/-- The kernel families used downstream, as functions. -/
def native0Kernel (l : Fin 1) : Fin (fieldSize five.rects.length 0) → ℚ := toVec _ (native0Data.getD l.val [])

def native0Free (l : Fin 1) : Fin (fieldSize five.rects.length 0) :=
  ⟨native0FreeList.getD l.val 0 % fieldSize five.rects.length 0, Nat.mod_lt _ (by decide)⟩

def six0Kernel (l : Fin 2) : Fin (fieldSize six.rects.length 0) → ℚ := toVec _ (six0Data.getD l.val [])

def six0Free (l : Fin 2) : Fin (fieldSize six.rects.length 0) :=
  ⟨six0FreeList.getD l.val 0 % fieldSize six.rects.length 0, Nat.mod_lt _ (by decide)⟩

theorem padded_toVec_zero (M : Mesh) (k : ℕ) (rows : List Row) (s : List (ℕ × ℚ))
    (h : ∀ row ∈ padRows M.rects.length k ++ rows,
      sparseDot (fieldEnt M k) (fieldSize M.rects.length k) row s = 0) :
    padded M k rows *ᵥ toVec _ s = 0 := by
  have hm := toVec_mem_ker (fieldEnt M k) _ _ s h
  rw [← ker_padded] at hm
  exact hm

set_option maxRecDepth 100000 in
theorem native0_kernel : ∀ l, padded five 0 (nativeRows five 0) *ᵥ native0Kernel l = 0 :=
  fun l => padded_toVec_zero _ _ _ _ (by revert l; decide +kernel)

set_option maxRecDepth 100000 in
theorem native0_free : ∀ l l', native0Kernel l (native0Free l') = if l = l' then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem six0_kernel : ∀ l, padded six 0 (nativeRows six 0) *ᵥ six0Kernel l = 0 :=
  fun l => padded_toVec_zero _ _ _ _ (by revert l; decide +kernel)

set_option maxRecDepth 100000 in
theorem six0_free : ∀ l l', six0Kernel l (six0Free l') = if l = l' then 1 else 0 := by
  decide +kernel

/-- Instance `k = 0`: `dim V_0 - dim (Z_0 ⊔ G_0) = 11`, the dimension of any complement `D_0`. -/
theorem dimD_zero : Module.finrank ℚ (rtSpace five 0) -
    Module.finrank ℚ ↥(nativeKernel five 0 ⊔ gradientKernel 0) = 11 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (nativeKernel five 0) (gradientKernel 0)
  rw [native_inf_gradient_zero, finrank_bot, dimZ_zero, dimG_zero] at h
  rw [rtSpace_finrank_zero]
  omega

/-- At `k = 0`, coupling independent half traces to the coarse face by whole-edge moments
gives a strictly larger native kernel than tying the traces to the coarse restriction
(`2 > 1`). -/
theorem mortar_tie_kernel_gt :
    Module.finrank ℚ (nativeKernel five 0) < Module.finrank ℚ (mortarKernel 0) := by
  rw [dimZ_zero, dimMortar_zero]
  norm_num

/-- Instance `k = 0`: the native kernel of the six rectangles is larger than that of the five
cells (`2 > 1`). -/
theorem red_refined_kernel_gt :
    Module.finrank ℚ (nativeKernel five 0) < Module.finrank ℚ (nativeKernel six 0) := by
  rw [dimZ_zero, dimSix_zero]
  norm_num

/-! Increment one on the six rectangles: `T_t` and the loads of padded `V_k`. -/

/-- Scalar coefficient index `(ρ * (t+1) + e) * (t+1) + d` on the six rectangles. -/
def decodeScalar (t j : ℕ) : ℕ × ℕ × ℕ :=
  (j / ((t + 1) * (t + 1)), j / (t + 1) % (t + 1), j % (t + 1))

def scalarSize (m t : ℕ) : ℕ := m * (t + 1) * (t + 1)

/-- Continuity of a broken scalar across one interior face of the six rectangles. -/
inductive ScalarRow
  | vcont (left right m : ℕ)
  | hcont (below above m : ℕ)

def ScalarRow.entry : ScalarRow → ℕ → ℕ → ℕ → ℚ
  | .vcont L R m, ρ, e, d =>
      (if ρ = L ∧ d = m then 1 else 0) - (if ρ = R ∧ e = 0 ∧ d = m then 1 else 0)
  | .hcont B A m, ρ, e, d =>
      (if ρ = B ∧ e = m then 1 else 0) - (if ρ = A ∧ d = 0 ∧ e = m then 1 else 0)

def continuityRows (t : ℕ) : List ScalarRow :=
  six.vfaces.flatMap (fun f => (List.range (t + 1)).map fun m => ScalarRow.vcont f.1 f.2.1 m) ++
    six.hfaces.flatMap (fun f => (List.range (t + 1)).map fun m => ScalarRow.hcont f.1 f.2 m)

/-- Its kernel `T_t` is the coefficient model of continuous piecewise `Q_t` on the six rectangles. -/
def continuityMatrix (t : ℕ) : Matrix (Fin (continuityRows t).length) (Fin (scalarSize 6 t)) ℚ :=
  fun i j => match decodeScalar t j.val with
    | (ρ, e, d) => ((continuityRows t).get i).entry ρ e d

/-- Field cell holding each scalar rectangle; `R00, R01` lie in `C0`. -/
def owner (ρ : ℕ) : ℕ := [0, 0, 1, 2, 3, 4].getD ρ 0

/-- The field cell coordinate is `Y = yLow ρ + yScale ρ * Y'` on rectangle `ρ`. -/
def yLow (ρ : ℕ) : ℚ := if ρ = 1 then 1 / 2 else 0

def yScale (ρ : ℕ) : ℚ := if ρ ≤ 1 then 1 / 2 else 1

/-- Monomial moment formula for `(ξ, ∇v)` of the field monomial `(r, c, a, b)` and the scalar
monomial `(ρ, e, d)`, after composing the field with the affine restriction to `ρ`. -/
def pairEntry (r c a b ρ e d : ℕ) : ℚ :=
  if owner ρ = r then
    ∑ m ∈ Finset.range (b + 1), (b.choose m : ℚ) * yLow ρ ^ (b - m) * yScale ρ ^ m *
      (if c = 0 then (if 1 ≤ e then six.hy ρ * e / ((a + e : ℚ) * (m + d + 1)) else 0)
        else (if 1 ≤ d then six.hx ρ * d / ((a + e + 1 : ℚ) * (m + d)) else 0))
  else 0


/-- The pairing of every scalar monomial with every padded field monomial. -/
def pairMatrix (k t : ℕ) :
    Matrix (Fin (scalarSize 6 t)) (Fin (fieldSize five.rects.length k)) ℚ :=
  fun s j => match decodeField k j.val, decodeScalar t s.val with
    | (r, c, a, b), (ρ, e, d) => pairEntry r c a b ρ e d

/-- Rows of sparse scalar tests. -/
def testMatrix {n S : ℕ} (data : Fin n → List (ℕ × ℚ)) : Matrix (Fin n) (Fin S) ℚ :=
  fun l => sparse S (data l)

/-- Padded fields with zero work against every row of the scalar test matrix `T`. -/
abbrev invisible (k t n : ℕ) (T : Matrix (Fin n) (Fin (scalarSize 6 t)) ℚ) :=
  LinearMap.ker (Matrix.fromRows (rowMatrix five k (padRows five.rects.length k))
    (T * pairMatrix k t)).mulVecLin

theorem invisible_mono {k t n m : ℕ} (T : Matrix (Fin n) (Fin (scalarSize 6 t)) ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) : invisible k t n T ≤ invisible k t m (E * T) := by
  rw [invisible, invisible, ker_fromRows, ker_fromRows]
  refine inf_le_inf_left _ ?_
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

theorem mem_invisible_of_image {k t n : ℕ} (T : Matrix (Fin n) (Fin (scalarSize 6 t)) ℚ)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) (w : Fin (scalarSize 6 t) → ℚ)
    (hpad : rowMatrix five k (padRows five.rects.length k) *ᵥ ξ = 0)
    (hw : pairMatrix k t *ᵥ ξ = w) (hT : T *ᵥ w = 0) : ξ ∈ invisible k t n T := by
  rw [invisible, ker_fromRows, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  exact ⟨hpad, by rw [← Matrix.mulVec_mulVec, hw, hT]⟩

set_option maxHeartbeats 0 in
def scalarTestData1 : Fin 12 → List (ℕ × ℚ) :=
  ![[(0, 1), (1, -1), (2, -1), (3, 1)],
    [(0, -1), (2, 1), (4, -1), (6, 1)],
    [(5, -1), (7, 1)],
    [(0, 1), (1, -1), (8, 1), (9, -1), (10, -1), (11, 1)],
    [(0, -1), (4, -1), (8, -1), (10, 1), (12, -1), (14, 1)],
    [(5, -1), (13, -1), (15, 1)],
    [(0, -1), (1, 1), (8, -1), (9, 1), (16, -1), (17, 1)],
    [(18, -1), (19, 1)],
    [(0, 1), (4, 1), (8, 1), (12, 1), (16, 1), (20, 1)],
    [(5, 1), (13, 1), (21, 1)],
    [(18, 1), (22, 1)],
    [(23, 1)]]

set_option maxHeartbeats 0 in
def reducedTestData0 : Fin 10 → List (ℕ × ℚ) :=
  ![[(0, -1), (2, 1), (4, -1), (6, 1)],
    [(0, -2), (1, 3), (2, 2), (3, -3), (4, 1), (5, -1), (6, -1), (7, 1)],
    [(0, 2), (1, -4), (2, -2), (3, 4), (4, -2), (5, 4), (6, 2), (7, -4)],
    [(0, -1), (2, -1), (4, -1), (5, -2), (6, -1), (7, 4), (8, -2), (10, 2), (12, -2), (13, 2), (14, 2), (15, -4), (21, -2)],
    [(0, 3), (1, -4), (2, -5), (3, 8), (4, -1), (5, 2), (6, 3), (7, -4), (8, -2), (9, 4), (10, 2), (11, -4), (12, 2), (13, -2), (14, -2), (15, 4), (21, 2)],
    [(0, -1), (2, 1), (4, -1), (5, 2), (6, 1), (7, -4), (13, -2), (15, 4), (21, 2)],
    [(0, 1), (2, -1), (4, 1), (5, -2), (6, -1), (7, 4), (13, 2), (21, 2)],
    [(0, -2), (1, 2), (2, 2), (3, -4), (5, -2), (6, -2), (7, 4), (9, -2), (10, -2), (11, 4), (12, -2), (13, 2), (14, 2), (15, -4), (16, -2), (17, 2), (18, 4), (19, -4), (21, -2)],
    [(0, -2), (1, 2), (2, 2), (3, -4), (5, -2), (6, -2), (7, 4), (9, -2), (10, -2), (11, 4), (12, -2), (13, 2), (14, 2), (15, -4), (16, -2), (17, 2), (21, -2)],
    [(0, 2), (1, -2), (2, -2), (3, 4), (5, 2), (6, 2), (7, -4), (9, 2), (10, 2), (11, -4), (12, 2), (13, -2), (14, -2), (15, 4), (16, 2), (17, -2), (18, -2), (19, 4), (21, 2), (22, 2)]]

set_option maxHeartbeats 0 in
def reducedCombination0 : Matrix (Fin 10) (Fin 12) ℚ :=
  fun i l => sparse _ (![[(1, 1)],
    [(0, -3), (1, -1), (2, 1)],
    [(0, 4), (1, 2), (2, -4)],
    [(1, -1), (2, 4), (4, 2), (5, -4), (9, -2)],
    [(0, 8), (1, 3), (2, -4), (3, -4), (4, -2), (5, 4), (9, 2)],
    [(1, 1), (2, -4), (5, 4), (9, 2)],
    [(1, -1), (2, 4), (9, 2)],
    [(0, -4), (1, -2), (2, 4), (3, 4), (4, 2), (5, -4), (6, 2), (7, -4), (9, -2)],
    [(0, -4), (1, -2), (2, 4), (3, 4), (4, 2), (5, -4), (6, 2), (9, -2)],
    [(0, 4), (1, 2), (2, -4), (3, -4), (4, -2), (5, 4), (6, -2), (7, 4), (9, 2), (10, 2)]] i) l

set_option maxHeartbeats 0 in
def invisibleData0 : Fin 10 → List (ℕ × ℚ) :=
  ![[(0, -1/2), (2, 1)],
    [(8, -1/2), (10, 1)],
    [(12, -1/2), (13, 1)],
    [(16, -1/2), (18, 1)],
    [(20, -1/2), (21, 1)],
    [(24, -1/2), (26, 1)],
    [(28, -1/2), (29, 1)],
    [(32, -1/2), (34, 1)],
    [(8, 1), (12, -1), (16, -1), (20, -1), (24, 1), (28, 1), (32, -1), (36, 1)],
    [(8, 1/2), (12, -1/2), (16, -1/2), (20, -1/2), (24, 1/2), (28, 1/2), (32, -1/2), (37, 1)]]

set_option maxHeartbeats 0 in
def invisibleImage0 : Fin 10 → List (ℕ × ℚ) :=
  ![[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(9, -1/2), (10, 1/2), (13, -1/2), (14, -1/2), (15, -1/2), (17, 1/2), (18, 1/2), (19, 1/2), (21, 1/2), (22, -1/2)],
    [(9, -1/4), (10, 1/4), (13, -1/4), (14, -1/4), (15, -1/4), (17, 1/4), (18, 1/4), (19, 1/4), (21, 1/4), (22, -1/4)]]

set_option maxHeartbeats 0 in
def nativeImage0 : Fin 1 → List (ℕ × ℚ) :=
  ![[(9, -1/4), (10, 1/4), (13, -1/4), (14, -1/4), (15, -1/4), (17, 1/4), (18, 1/4), (19, 1/4), (21, 1/4), (22, -1/4)]]

set_option maxHeartbeats 0 in
def reducedPivotRows0 : Fin 30 → Fin (padRows five.rects.length 0).length ⊕ Fin 10 :=
  ![Sum.inl (Fin.cast padLen_five_0.symm 19), Sum.inl (Fin.cast padLen_five_0.symm 18), Sum.inl (Fin.cast padLen_five_0.symm 17), Sum.inl (Fin.cast padLen_five_0.symm 16), Sum.inl (Fin.cast padLen_five_0.symm 15), Sum.inl (Fin.cast padLen_five_0.symm 14), Sum.inl (Fin.cast padLen_five_0.symm 13), Sum.inl (Fin.cast padLen_five_0.symm 12), Sum.inl (Fin.cast padLen_five_0.symm 11), Sum.inl (Fin.cast padLen_five_0.symm 10), Sum.inl (Fin.cast padLen_five_0.symm 9), Sum.inl (Fin.cast padLen_five_0.symm 8), Sum.inl (Fin.cast padLen_five_0.symm 7), Sum.inl (Fin.cast padLen_five_0.symm 6), Sum.inl (Fin.cast padLen_five_0.symm 5), Sum.inl (Fin.cast padLen_five_0.symm 4), Sum.inl (Fin.cast padLen_five_0.symm 3), Sum.inr 9, Sum.inr 7, Sum.inl (Fin.cast padLen_five_0.symm 2), Sum.inl (Fin.cast padLen_five_0.symm 1), Sum.inl (Fin.cast padLen_five_0.symm 0), Sum.inr 4, Sum.inr 8, Sum.inr 3, Sum.inr 5, Sum.inr 6, Sum.inr 1, Sum.inr 0, Sum.inr 2]

set_option maxHeartbeats 0 in
def reducedPivotCols0 : Fin 30 → Fin (fieldSize five.rects.length 0) :=
  ![Fin.cast fieldLen_five_0.symm 39, Fin.cast fieldLen_five_0.symm 38, Fin.cast fieldLen_five_0.symm 35, Fin.cast fieldLen_five_0.symm 33, Fin.cast fieldLen_five_0.symm 31, Fin.cast fieldLen_five_0.symm 30, Fin.cast fieldLen_five_0.symm 27, Fin.cast fieldLen_five_0.symm 25, Fin.cast fieldLen_five_0.symm 23, Fin.cast fieldLen_five_0.symm 22, Fin.cast fieldLen_five_0.symm 19, Fin.cast fieldLen_five_0.symm 17, Fin.cast fieldLen_five_0.symm 15, Fin.cast fieldLen_five_0.symm 14, Fin.cast fieldLen_five_0.symm 11, Fin.cast fieldLen_five_0.symm 9, Fin.cast fieldLen_five_0.symm 7, Fin.cast fieldLen_five_0.symm 32, Fin.cast fieldLen_five_0.symm 24, Fin.cast fieldLen_five_0.symm 6, Fin.cast fieldLen_five_0.symm 3, Fin.cast fieldLen_five_0.symm 1, Fin.cast fieldLen_five_0.symm 12, Fin.cast fieldLen_five_0.symm 28, Fin.cast fieldLen_five_0.symm 8, Fin.cast fieldLen_five_0.symm 16, Fin.cast fieldLen_five_0.symm 20, Fin.cast fieldLen_five_0.symm 4, Fin.cast fieldLen_five_0.symm 0, Fin.cast fieldLen_five_0.symm 5]

set_option maxHeartbeats 0 in
def invisibleFree0 : Fin 10 → Fin (fieldSize five.rects.length 0) :=
  ![Fin.cast fieldLen_five_0.symm 2, Fin.cast fieldLen_five_0.symm 10, Fin.cast fieldLen_five_0.symm 13, Fin.cast fieldLen_five_0.symm 18, Fin.cast fieldLen_five_0.symm 21, Fin.cast fieldLen_five_0.symm 26, Fin.cast fieldLen_five_0.symm 29, Fin.cast fieldLen_five_0.symm 34, Fin.cast fieldLen_five_0.symm 36, Fin.cast fieldLen_five_0.symm 37]

theorem contLen_1 : (continuityRows 1).length = 14 := by rfl

theorem scalarLen_1 : scalarSize 6 1 = 24 := by rfl

set_option maxHeartbeats 0 in
def contPivotRows1 : Fin 12 → Fin (continuityRows 1).length :=
  ![Fin.cast contLen_1.symm 13, Fin.cast contLen_1.symm 6, Fin.cast contLen_1.symm 11, Fin.cast contLen_1.symm 5, Fin.cast contLen_1.symm 2, Fin.cast contLen_1.symm 9, Fin.cast contLen_1.symm 1, Fin.cast contLen_1.symm 8, Fin.cast contLen_1.symm 0, Fin.cast contLen_1.symm 4, Fin.cast contLen_1.symm 7, Fin.cast contLen_1.symm 3]

set_option maxHeartbeats 0 in
def contPivotCols1 : Fin 12 → Fin (scalarSize 6 1) :=
  ![Fin.cast scalarLen_1.symm 18, Fin.cast scalarLen_1.symm 12, Fin.cast scalarLen_1.symm 10, Fin.cast scalarLen_1.symm 9, Fin.cast scalarLen_1.symm 4, Fin.cast scalarLen_1.symm 2, Fin.cast scalarLen_1.symm 1, Fin.cast scalarLen_1.symm 0, Fin.cast scalarLen_1.symm 8, Fin.cast scalarLen_1.symm 16, Fin.cast scalarLen_1.symm 13, Fin.cast scalarLen_1.symm 5]

set_option maxHeartbeats 0 in
def scalarFree1 : Fin 12 → Fin (scalarSize 6 1) :=
  ![Fin.cast scalarLen_1.symm 3, Fin.cast scalarLen_1.symm 6, Fin.cast scalarLen_1.symm 7, Fin.cast scalarLen_1.symm 11, Fin.cast scalarLen_1.symm 14, Fin.cast scalarLen_1.symm 15, Fin.cast scalarLen_1.symm 17, Fin.cast scalarLen_1.symm 19, Fin.cast scalarLen_1.symm 20, Fin.cast scalarLen_1.symm 21, Fin.cast scalarLen_1.symm 22, Fin.cast scalarLen_1.symm 23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Instance `t = 1`: the six-rectangle continuity kernel `T_1` has dimension `12`; the listed
tests span it (`scalarTests_span_1`). -/
theorem scalarT_finrank_1 : Module.finrank ℚ (LinearMap.ker (continuityMatrix 1).mulVecLin) = 12 := by
  have hdiag : ∀ i, continuityMatrix 1 (contPivotRows1 i) (contPivotCols1 i) ≠ 0 := by decide +kernel
  have htri : ∀ i j, i < j → continuityMatrix 1 (contPivotRows1 i) (contPivotCols1 j) = 0 := by
    decide +kernel
  have hK : ∀ l i, (continuityMatrix 1 *ᵥ testMatrix scalarTestData1 l) i = 0 := by decide +kernel
  have hfree : ∀ l l', testMatrix (S := scalarSize 6 1) scalarTestData1 l (scalarFree1 l') =
      if l = l' then 1 else 0 := by decide +kernel
  exact finrank_ker_of_certificate _ contPivotRows1 contPivotCols1 hdiag htri _
    (fun l => funext (hK l)) scalarFree1 hfree (by rw [scalarLen_1])

theorem scalarTests_span_1 : Submodule.span ℚ (Set.range (testMatrix (S := scalarSize 6 1) scalarTestData1)) =
    LinearMap.ker (continuityMatrix 1).mulVecLin := by
  have hK : ∀ l i, (continuityMatrix 1 *ᵥ testMatrix scalarTestData1 l) i = 0 := by decide +kernel
  have hfree : ∀ l l', testMatrix (S := scalarSize 6 1) scalarTestData1 l (scalarFree1 l') =
      if l = l' then 1 else 0 := by decide +kernel
  exact span_eq_ker_of_family _ _ (fun l => funext (hK l)) scalarFree1 hfree scalarT_finrank_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reducedTests_0 :
    reducedCombination0 * testMatrix (S := scalarSize 6 1) scalarTestData1 =
      testMatrix reducedTestData0 := by
  have h : ∀ i s, (reducedCombination0 * testMatrix (S := scalarSize 6 1) scalarTestData1) i s =
      testMatrix reducedTestData0 i s := by decide +kernel
  exact Matrix.ext h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem invisible_upper_0 :
    Module.finrank ℚ (invisible 0 1 12 (testMatrix scalarTestData1)) ≤ 10 := by
  have hle := invisible_mono (k := 0) (testMatrix (S := scalarSize 6 1) scalarTestData1) reducedCombination0
  rw [reducedTests_0] at hle
  have hdiag : ∀ i, (Matrix.fromRows (rowMatrix five 0 (padRows five.rects.length 0))
      (testMatrix reducedTestData0 * pairMatrix 0 1)) (reducedPivotRows0 i) (reducedPivotCols0 i) ≠ 0 := by
    decide +kernel
  have htri : ∀ i j, i < j → (Matrix.fromRows (rowMatrix five 0 (padRows five.rects.length 0))
      (testMatrix reducedTestData0 * pairMatrix 0 1)) (reducedPivotRows0 i) (reducedPivotCols0 j) = 0 := by
    decide +kernel
  have h := finrank_ker_le_of_pivots _ reducedPivotRows0 reducedPivotCols0 hdiag htri
  have hN : fieldSize five.rects.length 0 - 30 = 10 := by rw [fieldLen_five_0]
  exact (Submodule.finrank_mono hle).trans (h.trans_eq hN)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem invisible_lower_0 :
    10 ≤ Module.finrank ℚ (invisible 0 1 12 (testMatrix scalarTestData1)) := by
  have hpad : ∀ l i, (rowMatrix five 0 (padRows five.rects.length 0) *ᵥ sparse _ (invisibleData0 l)) i = 0 := by
    decide +kernel
  have hw : ∀ l s, (pairMatrix 0 1 *ᵥ sparse _ (invisibleData0 l)) s = sparse _ (invisibleImage0 l) s := by
    decide +kernel
  have hT : ∀ l i, (testMatrix (S := scalarSize 6 1) scalarTestData1 *ᵥ sparse _ (invisibleImage0 l)) i = 0 := by
    decide +kernel
  have hfree : ∀ l l', sparse (fieldSize five.rects.length 0) (invisibleData0 l) (invisibleFree0 l') =
      if l = l' then 1 else 0 := by decide +kernel
  have hmem : ∀ l, sparse _ (invisibleData0 l) ∈ invisible 0 1 12 (testMatrix scalarTestData1) :=
    fun l => mem_invisible_of_image _ _ _ (funext (hpad l)) (funext (hw l)) (funext (hT l))
  exact le_finrank_ker_of_family _ (fun l => sparse _ (invisibleData0 l))
    (fun l => by simpa using hmem l) invisibleFree0 hfree

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nativeKernel_le_invisible_0 :
    nativeKernel five 0 ≤ invisible 0 1 12 (testMatrix scalarTestData1) := by
  have hw : ∀ l s, (pairMatrix 0 1 *ᵥ native0Kernel l) s = sparse _ (nativeImage0 l) s := by
    decide +kernel
  have hT : ∀ l i, (testMatrix (S := scalarSize 6 1) scalarTestData1 *ᵥ sparse _ (nativeImage0 l)) i = 0 := by
    decide +kernel
  have hspan : Submodule.span ℚ (Set.range native0Kernel) = nativeKernel five 0 :=
    span_eq_ker_of_family _ native0Kernel native0_kernel native0Free native0_free dimZ_zero
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  have hpad : rowMatrix five 0 (padRows five.rects.length 0) *ᵥ native0Kernel l = 0 :=
    padded_le_rtSpace five 0 (nativeRows five 0) (native0_kernel l)
  exact mem_invisible_of_image _ _ _ hpad (funext (hw l)) (funext (hT l))

/-- Instance `k = 0`: the padded fields with zero work against the listed basis of `T_1` have
dimension `9` more than `nativeKernel five 0`, which they contain. -/
theorem increment_one_codim_zero :
    Module.finrank ℚ (invisible 0 1 12 (testMatrix scalarTestData1)) -
      Module.finrank ℚ (nativeKernel five 0) = 9 := by
  have := le_antisymm invisible_upper_0 invisible_lower_0
  rw [this, dimZ_zero]