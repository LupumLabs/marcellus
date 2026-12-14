import Mathlib.Analysis.InnerProductSpace.Adjoint
import Navier.FourierResidualHalo
import Navier.FourierSchurCapture.Gram
import Navier.HomPolyCapture.Meaning.FourierSchur

/-!
# Strong Schur recovery from finite signed Gram replays

The port and the full residual have independent row sets. The observation
is checked on its adjoint so that every replay has a finite input dimension.
-/

namespace Navier.FourierSchurCapture

open Aeneas Aeneas.Std NavierFourierSchurCapture
open Navier.HomPolyCapture.Meaning.FourierSchur
open Navier.AccretiveSchurReturn Navier.FourierResidualHalo
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

abbrev Core (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {m n : ℕ} {T : Type*} [NormedAddCommGroup T]

section Measurement

variable [NormedSpace ℝ T]

/-- The matrix may have its own dyadic scale. Charge its rounding error
before comparing with the bound used by the disk. -/
structure Measurement (R : Core n →L[ℝ] T) (coord : Fin m → T →L[ℝ] ℝ) (bound : ℝ) where
  entries : Slice I64
  rows : Usize
  cols : Usize
  cap : U64
  matrix : Fin m → Fin n → ℤ
  scale : ℝ
  error : ℝ
  row_count : rows.val = m
  col_count : cols.val = n
  layout : ∀ k i, (entries.val[i.val * m + k.val]?).map (fun x => x.val) = some (matrix k i)
  checked : hom_poly.schur.check_gram entries rows cols cap = Result.ok hom_poly.kernel.HomStatus.Ok
  positive : 0 < scale
  nonneg : 0 ≤ error
  enclosure : ∑ i : Fin n, ∑ k : Fin m,
    (coord k (R (EuclideanSpace.single i 1)) - (matrix k i : ℝ) / scale) ^ 2 ≤ error ^ 2
  budget : (cap.val : ℝ) / scale + error ≤ bound

theorem Measurement.bound {R : Core n →L[ℝ] T} {coord : Fin m → T →L[ℝ] ℝ} {b : ℝ}
    (M : Measurement R coord b)
    (hR : ∀ x, ‖R x‖ ^ 2 = ∑ k, (coord k (R x)) ^ 2) : ‖R‖ ≤ b :=
  (SignedFourierGram.opNorm_le_of_entry_error M.matrix R coord M.positive
    (check_gram_sound _ _ _ _ _ M.row_count M.col_count M.layout M.checked)
    hR M.nonneg M.enclosure).trans M.budget

end Measurement

variable {κ : Type*} {b r p : ℕ} [InnerProductSpace ℝ T] [CompleteSpace T]

/-- The observation row reads only the retained coordinates. -/
structure Port (coord : κ → T →L[ℝ] ℝ) (e : Fin p ↪ κ) (P : T →L[ℝ] Core n) where
  proj : T →L[ℝ] T
  inside : ∀ y, ∀ k ∈ Set.range e, coord k (proj y) = coord k y
  outside : ∀ y k, k ∉ Set.range e → coord k (proj y) = 0
  reads : ∀ y, (∀ k ∈ Set.range e, coord k y = 0) → P y = 0

/-- Parseval turns coordinate restriction into an orthogonal projection. -/
theorem Port.symmetric {coord : κ → T →L[ℝ] ℝ} {e : Fin p ↪ κ}
    {P : T →L[ℝ] Core n} (J : Port coord e P)
    (parseval : ∀ y, HasSum (fun k => (coord k y) ^ 2) (‖y‖ ^ 2)) :
    adjoint J.proj = J.proj := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  have cross (u v : T) : HasSum (fun k => 2 * (coord k u * coord k v)) (2 * ⟪u, v⟫_ℝ) := by
    have h := ((parseval (u + v)).sub (parseval u)).sub (parseval v)
    rw [norm_add_sq_real] at h
    convert h using 1 <;> try rfl
    · funext k
      simp only [map_add]
      ring
    · ring
  have he : (fun k => 2 * (coord k x * coord k (J.proj y))) =
      (fun k => 2 * (coord k (J.proj x) * coord k y)) := by
    funext k
    by_cases hk : k ∈ Set.range e
    · rw [J.inside _ _ hk, J.inside _ _ hk]
    · simp [J.outside _ _ hk]
  have h := cross x (J.proj y)
  rw [he] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (h.unique (cross (J.proj x) y))

/-- Six accepted measurements discharge all operator caps. Only the tail floor
and the scalar comparisons remain after binding the stencil and coordinate errors. -/
theorem certified (L : Blocks (Core n) T) (A : Core n →L[ℝ] Core n) (W : Core n →L[ℝ] T)
    (coord : κ → T →L[ℝ] ℝ) (parseval : ∀ y, HasSum (fun k => (coord k y) ^ 2) (‖y‖ ^ 2))
    (F : Stencil coord L.C W L.H)
    (buffer : Fin b ↪ κ) (full : Fin r ↪ κ) (near : Fin p ↪ κ)
    (hw : F.buffer ⊆ Set.range buffer) (hr : F.outgoing ⊆ Set.range full)
    (J : Port coord near (A.comp L.B))
    (caps : DiskCaps) (floor target : U64) {grid a w M₂ : ℝ} (hg : 0 < grid)
    (disk : caps.Accepted floor target)
    (ma : Measurement A EuclideanSpace.proj a)
    (mw : Measurement W (coord ∘ buffer) w)
    (mp : Measurement (adjoint (A.comp L.B)) (coord ∘ near) (value grid caps.row))
    (mr : Measurement (L.residual W) (coord ∘ full) (value grid caps.residual))
    (mj : Measurement (J.proj.comp (L.residual W)) (coord ∘ near) (value grid caps.port_residual))
    (me : Measurement (ContinuousLinearMap.id ℝ (Core n) - A.comp (L.D + L.B.comp W))
      EuclideanSpace.proj (value grid caps.finite))
    (hf : ∀ y, value grid floor * ‖y‖ ^ 2 ≤ ⟪L.H y, y⟫_ℝ)
    (hδ : value grid target < 1)
    (hm : recovery (value grid target) (value grid floor) a w
      (value grid caps.row) (value grid caps.residual) ≤ M₂) :
    L.Certified A (value grid target) M₂ := by
  have factor := port_factor coord _ J.proj _ J.reads J.inside
  have hproj := congrArg (fun P => adjoint P) factor
  rw [ContinuousLinearMap.adjoint_comp, J.symmetric parseval] at hproj
  refine caps.certified floor target L A W J.proj hg disk hf factor
    (ma.bound fun x => EuclideanSpace.real_norm_sq_eq _) (mw.bound ?_) ?_
    (mr.bound (F.residual_norm_sq full hr parseval)) (mj.bound ?_)
    (me.bound fun x => EuclideanSpace.real_norm_sq_eq _) hδ hm
  · intro x
    exact norm_sq_of_cover coord buffer parseval _ fun k hk =>
      F.buffer_zero x k (mt (@hw _) hk)
  · rw [← adjoint.norm_map (A.comp L.B)]
    apply mp.bound
    intro x
    apply norm_sq_of_cover coord near parseval
    intro k hk
    rw [← hproj]
    exact J.outside _ k hk
  · intro x
    exact norm_sq_of_cover coord near parseval _ (J.outside _)

end

end Navier.FourierSchurCapture

/-- info: 'Navier.FourierSchurCapture.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.certified
