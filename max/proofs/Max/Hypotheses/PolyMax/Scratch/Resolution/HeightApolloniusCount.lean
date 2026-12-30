import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusWronskian
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusZeros

/-! # Counting isolated zeros of real power sums on one graph

The budget for n terms and total degree d is n + (10d)³ n⁴(n³+n²).
A chosen minor needs a witness on the same graph before any ambient
polynomial bound is applied. The interpolation may drop dependent
columns and no minor is assumed generically nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCount

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet HeightApolloniusVelocity
open HeightApolloniusZeros HeightApolloniusPower HeightApolloniusWronskian
open MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {ι : Type*} [Fintype ι] {A B : ι → Poly} {d : ℕ}

def price (d n : ℕ) := Curve.budget ((10*d)^3*n^4) 0 n

def value (f : ℝ → Point) (A B : ι → Poly) (e : ι → ℝ) (t : ℝ) :=
  ∑ i, observe f (A i) t * observe f (B i) t ^ e i

theorem bound (G : Chart P Q k I f) (hd : 0 < d) (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (ha : ∀ i, (A i).totalDegree ≤ d)
    (hb : ∀ i, (B i).totalDegree ≤ d) (e : ι → ℝ)
    (pos : ∀ t ∈ I, ∀ i, 0 < observe f (B i) t) :
    Curve.WronskianBound (powers f (normal P Q) k A B e) I
      ((10*d)^3*(Fintype.card ι)^4) := by
  rintro m v ⟨x,hx,nonzero⟩
  by_cases hm : m = 0
  · subst m
    exact ⟨∅,by simp,fun _ _ => by simp⟩
  have high : d ≤ 5*d*m^2 := (show d ≤ 5*d by omega).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have seen := (criterion G hx A B e v (pos _ hx)).mp nonzero
  obtain ⟨T,cap,cut⟩ := finite_cuts G ⟨x,hx,seen⟩ (hd.trans_le high)
    (hp.trans high) (hq.trans high) (HeightApolloniusWronskian.cost hp hq ha hb k e v)
  refine ⟨T,cap.trans ?_,?_⟩
  · have le := Nat.pow_le_pow_left (Curve.size_le nonzero) 4
    refine le_trans ?_ (Nat.mul_le_mul_right (m^2) (Nat.mul_le_mul_left ((10*d)^3) le))
    exact le_of_eq (by ring)
  intro y hy
  rw [criterion G hy A B e v (pos _ hy)]
  exact not_congr (cut y hy)

theorem analytic_value (G : Chart P Q k I f) (ht : t ∈ I) (A B : ι → Poly)
    (e : ι → ℝ) (pos : ∀ i, 0 < observe f (B i) t) :
    AnalyticAt ℝ (value f A B e) t := by
  have eq : Curve.total (powers f (normal P Q) k A B e) 0 = value f A B e := by
    funext s
    simp [Curve.total,powers,numerator,value]
  rw [← eq]
  exact (HeightApolloniusPower.system G ht A B e pos).total_analytic 0

theorem scalar (G : Chart P Q k I f) (hd : 0 < d) (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (ha : ∀ i, (A i).totalDegree ≤ d)
    (hb : ∀ i, (B i).totalDegree ≤ d) (e : ι → ℝ)
    (pos : ∀ t ∈ I, ∀ i, 0 < observe f (B i) t) (T : Finset ℝ)
    (hit : ∀ t ∈ T, t ∈ I ∧ Curve.Single (fun s => value f A B e s = 0) t) :
    T.card ≤ price d (Fintype.card ι) := by
  have sys := fun t ht => HeightApolloniusPower.system G ht A B e (pos t ht)
  refine Curve.count_jet (P := ∅) G.op sys (bound G hd hp hq ha hb e pos)
    (Set.Subset.refl I) (fun _ _ => Finset.notMem_empty _)
    (fun _ a _ b _ _ => G.con.ordConnected.out a b) T ?_
  simpa [Curve.total,powers,numerator,value] using hit

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCount
