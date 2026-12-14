import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Obstruction

/-! # The three landed squares as an accepted instance

The cells of `PotentialLower.Staged` are the terms `v₁²/3` with mass `2 - x₁`,
`(v₁² + v₁v₂ + v₂²)/3` with mass `1/32 + x₁ - x₂`, and `v₂²/3` with mass `1 + x₂`; the model runs
from `(0, 0)` to `(1, 1)` in their triangle `0 ≤ x₂ ≤ x₁ ≤ 1` with `T = 1` and the contact
`x₂(3/4) = 1/2` of `Staged.TimedTraversal`. The landed global tests `(1/2, 1/2)`,
`(32/33, 32/33)`, `(1/2, 1/2)` balance the constant costate `(43/33, 43/33)` exactly, so the
certificate is free. The landed envelope `43/33` is not tight: the majorant `∑ mᵢ(w) zᵢᵀSᵢzᵢ`
peaks at the vertex `(1, 0)` with value `25/22`, and the certificate with that envelope has price
`97/66`. Every timed traversal costs at least `97/66` in the reconstructed action; the bound does
not use the forward rates.
-/

open MeasureTheory Set Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Staged

open PotentialLower (Coord dot rate AC Cell)
open PotentialLower.Staged (cells domain TimedTraversal)
open Certificate Obstruction

noncomputable section

theorem cells_eq : cells =
    ![⟨⟨0, 0, 1, zero_lt_one⟩, 2, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
      ⟨⟨1, 0, 1, zero_lt_one⟩, 1 / 32, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩,
      ⟨⟨2, 0, 1, zero_lt_one⟩, 1, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩] := rfl

/-- The rational terms of the three landed squares. -/
def terms : Fin 3 → RatTerm :=
  ![⟨1 / 3, 0, 0, 2, (-1, 0)⟩, ⟨1 / 3, 1 / 6, 1 / 3, 1 / 32, (1, -1)⟩, ⟨0, 0, 1 / 3, 1, (0, 1)⟩]

def triangle : List (ℚ × ℚ) := [(0, 0), (1, 0), (1, 1)]

def model : Model (Fin 3) :=
  ⟨terms, (0, 0), (1, 1), 3 / 4, 1, triangle, triangle, [(1 / 2, 1 / 2), (1, 1 / 2)]⟩

/-- The model integrand is the landed action of the three squares. -/
theorem integrand_eq (x v : Coord) : model.integrand x v = PotentialLower.action cells x v := by
  rw [cells_eq]
  simp only [Model.integrand, integrand, model, terms, RatTerm.real, Form.eval, Term.mass,
    PotentialLower.action, Fin.sum_univ_three, Cell.mass, Cell.quadratic, PhaseLift.cellQuadratic,
    Cell.faces,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, dot]
  push_cast
  ring_nf

def piece (stop : ℚ) : Piece (Fin 3) :=
  ⟨stop, (C (43 / 33), C (43 / 33)),
    ![(C (1 / 2), C (1 / 2)), (C (32 / 33), C (32 / 33)), (C (1 / 2), C (1 / 2))], C (25 / 22)⟩

def cert : Certificate (Fin 3) := ⟨[piece (3 / 4), piece 1], 1⟩

theorem rateTest_zero (stop : ℚ) : (piece stop).rateTest terms = (0, 0) := by
  refine Prod.ext ?_ ?_ <;> refine Polynomial.funext fun u => ?_ <;>
    simp [Piece.rateTest, RatTerm.apply, terms, piece, Fin.sum_univ_three] <;> norm_num

theorem cert_free : cert.Free model := by
  intro j hj
  simp only [cert, length, List.length_cons, List.length_nil] at hj
  interval_cases j <;> exact rateTest_zero _

theorem cert_valid : cert.Valid model where
  psd i := by fin_cases i <;> norm_num [model, terms, RatTerm.PosSemidef]
  mass_pos w hw i := by
    simp only [model, triangle, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    fin_cases i <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [model, terms, RatTerm.mass, dotQ]
  cut_pos := by norm_num [cert]
  cut_lt := by norm_num [cert, length]
  steps j hj := by
    simp only [cert, length, List.length_cons, List.length_nil] at hj
    interval_cases j <;> norm_num [time, Certificate.piece, cert, piece]
  at_contact := by norm_num [time, Certificate.piece, cert, piece, model]
  at_horizon := by norm_num [time, Certificate.piece, cert, piece, model, length]
  rate_tests j hj := by
    have h := cert_free j hj
    rw [h]
    exact ⟨fun u _ => by simp, fun u _ => by simp⟩
  vertex_tests j hj w hw u hu := by
    simp only [cert, length, List.length_cons, List.length_nil] at hj
    simp only [slab, ite_self, model, triangle, List.mem_cons, List.not_mem_nil, or_false] at hw
    interval_cases j <;> rcases hw with rfl | rfl | rfl <;>
      norm_num [Piece.vertexTest, RatTerm.quad, RatTerm.mass, dotQ, model, terms,
        Certificate.piece, cert, piece, duration, time, Fin.sum_univ_three, map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]

theorem cert_price : cert.price model = 97 / 66 := by
  norm_num [price, cert, piece, model, length, Certificate.piece, time, duration, evalPair,
    dotQ, support, jump, cutSet, Finset.sum_range_succ]

theorem triangle_mem {x : Coord} (hx : x ∈ domain) : x ∈ hull triangle := by
  obtain ⟨h₂, h₂₁, h₁⟩ := hx
  refine mem_hull_of_weights ![(0, 0), (1, 0), (1, 1)] (fun i => by fin_cases i <;> simp [triangle])
    ![1 - x.1, x.1 - x.2, x.2] (fun i => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]) ?_
  ext <;> simp [Fin.sum_univ_three, toCoord]

theorem contact_mem {x : Coord} (hx : x ∈ domain) (h : x.2 = 1 / 2) :
    x ∈ hull [(1 / 2, 1 / 2), (1, 1 / 2)] := by
  obtain ⟨-, h₂₁, h₁⟩ := hx
  refine mem_hull_of_weights ![(1 / 2, 1 / 2), (1, 1 / 2)] (fun i => by fin_cases i <;> simp)
    ![2 * (1 - x.1), 2 * x.1 - 1] (fun i => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two]; ring) ?_
  ext <;> simp [Fin.sum_univ_two, toCoord, h] <;> ring

/-- Every timed traversal of the three squares costs at least `97/66`, a free bound: it does not
use the forward rates. -/
theorem timed_lower {r : ℝ → Coord} (hr : TimedTraversal r) :
    97 / 66 ≤ PotentialLower.kineticAction cells r 0 1 := by
  obtain ⟨integrable, price⟩ := PotentialLower.kineticAction_eq zero_le_one hr.finite
  rw [price]
  have eq : (fun t => model.integrand (r t) (rate r t)) =
      fun t => PotentialLower.action cells (r t) (rate r t) :=
    funext fun t => integrand_eq _ _
  have hT : ((model.horizon : ℚ) : ℝ) = 1 := by norm_num [model]
  have hτ : ((model.contact : ℚ) : ℝ) = 3 / 4 := by norm_num [model]
  have h := cert_valid.relaxed_lower cert_free (r := r) (by rw [hT]; exact hr.ac)
    (by rw [hr.start]; simp [model, toCoord]) (by rw [hT, hr.finish]; norm_num [model, toCoord])
    (fun t ht => triangle_mem (hr.states t ⟨ht.1, (by rw [hτ] at ht; linarith [ht.2])⟩))
    (fun t ht => triangle_mem (hr.states t ⟨(by rw [hτ] at ht; linarith [ht.1]),
      (by rw [hT] at ht; exact ht.2)⟩))
    (by rw [hτ]; exact contact_mem (hr.states _ ⟨by norm_num, by norm_num⟩) hr.hit)
    (by rw [hT, eq]; exact integrable)
  rw [cert_price, hT, eq] at h
  have e : ((97 / 66 : ℚ) : ℝ) = 97 / 66 := by norm_num
  rwa [e] at h

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Staged
