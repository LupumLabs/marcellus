import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPower

/-! # Polynomial clearing of spatial Wronskians

A minor of size m costs total spatial degree at most 5dm² when d
bounds both defining equations, the numerators and the bases. The
same nonzero factor is removed in each row and in each column.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusWronskian

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet HeightApolloniusVelocity
open HeightApolloniusPower MvPolynomial Matrix Finset

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {ι : Type*} {A B : ι → Poly} {m d : ℕ}

def cleared (V : Triple) (k : Fin 3) (A B : ι → Poly) (e : ι → ℝ) (v : Fin m → ι) :
    Matrix (Fin m) (Fin m) Poly :=
  Matrix.of fun r j => numerator V k (A (v j)) (B (v j)) (e (v j)) r.val *
    (B (v j)) ^ (m - (r.val+1))

theorem numerator_degree {a b : Poly} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) (k : Fin 3) (e : ℝ) (r : ℕ) :
    (numerator (normal P Q) k a b e r).totalDegree ≤ (r+1)*(5*d) := by
  have hv := vector_degree hp hq
  induction r with
  | zero => simp only [numerator,zero_add,one_mul]; omega
  | succ r ih =>
    rw [numerator,Nat.succ_mul]
    have hd := HeightApolloniusJet.degree hv ih
    have g := (totalDegree_mul ..).trans (Nat.add_le_add (hv k) hb)
    have s := (totalDegree_mul ..).trans (Nat.add_le_add g hd)
    refine (totalDegree_add ..).trans (max_le (s.trans (by omega)) ?_)
    refine (totalDegree_mul ..).trans (Nat.add_le_add ih ?_)
    refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      exact (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add (le_of_eq
        (totalDegree_C _)) (hv k))) (HeightApolloniusJet.degree hv hb)).trans (by omega)
    apply (totalDegree_mul ..).trans
    exact (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add (le_of_eq
      (totalDegree_C _)) hb)) (HeightApolloniusJet.degree hv (hv k))).trans (by omega)

theorem cost (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (ha : ∀ i, (A i).totalDegree ≤ d) (hb : ∀ i, (B i).totalDegree ≤ d)
    (k : Fin 3) (e : ι → ℝ) (v : Fin m → ι) :
    (cleared (normal P Q) k A B e v).det.totalDegree ≤ 5*d*m^2 := by
  have entry (r j : Fin m) :
      (cleared (normal P Q) k A B e v r j).totalDegree ≤ m*(5*d) := by
    simp only [cleared, Matrix.of_apply]
    have le := Nat.add_le_add (numerator_degree hp hq (ha (v j)) (hb (v j)) k (e (v j)) r.val)
      (Nat.mul_le_mul_left (m-(r.val+1)) ((hb (v j)).trans (show d ≤ 5*d by omega)))
    rw [← Nat.add_mul,Nat.add_sub_of_le r.isLt] at le
    exact (totalDegree_mul ..).trans ((Nat.add_le_add_left (totalDegree_pow ..) _).trans le)
  rw [det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul ..).trans
  rw [← map_intCast (C : ℝ →+* Poly),totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans <| (sum_le_sum (fun j _ => entry (σ j) j)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

theorem criterion (G : Chart P Q k I f) (ht : t ∈ I) (A B : ι → Poly)
    (e : ι → ℝ) (v : Fin m → ι) (pos : ∀ i, 0 < observe f (B i) t) :
    (Curve.matrix (powers f (normal P Q) k A B e) v t).det ≠ 0 ↔
      observe f (cleared (normal P Q) k A B e v).det t ≠ 0 := by
  let Z := cleared (normal P Q) k A B e v
  let col := fun j => observe f (B (v j)) t ^ (e (v j) + 1 - m)
  let row := fun r : Fin m => factor f (normal P Q k) t ^ r.val
  let Y := Matrix.of fun i j => col j * (eval (f t)).mapMatrix Z i j
  have mat : Curve.matrix (powers f (normal P Q) k A B e) v t =
      Matrix.of fun i j => row i * Y i j := by
    ext i j
    change _ = row i * (col j * eval (f t) (Z i j))
    have eq : e (v j) - i.val = e (v j) + 1 - m + (↑(m-(i.val+1)) : ℝ) := by
      rw [Nat.cast_sub i.isLt,Nat.cast_succ]
      ring
    simp only [Curve.matrix,Matrix.of_apply,powers,row,col,Z,cleared,map_mul,map_pow]
    rw [eq,Real.rpow_add (pos (v j)),Real.rpow_natCast]
    simp only [observe]
    ring
  have pc : 0 < ∏ j, col j := prod_pos fun j _ => Real.rpow_pos_of_pos (pos (v j)) _
  have pr : ∏ i, row i ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 (G.live _ ht)))
  rw [mat,det_mul_column,mul_ne_zero_iff,and_iff_right pr]
  unfold Y
  rw [det_mul_row,← RingHom.map_det,mul_ne_zero_iff,and_iff_right pc.ne']
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusWronskian
