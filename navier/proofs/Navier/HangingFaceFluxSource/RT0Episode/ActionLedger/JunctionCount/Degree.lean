import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Residual
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Degrees of the residual polynomials

Polynomials in `s = X 0`, `y = X 1`, `w = X 2` with formal partial derivatives. `Bideg p d e`:
every monomial of `p` has degree at most `d` in `(s, y)` and at most `e` in `w`. For `n` cells
with masses of state degree at most one (affine in the physical state is affine in `(s, y)`) and
constant numerators, `P = ∏ mᵢ` and the entries `Σᵢ Sᵢ ∏_{j ≠ i} mⱼ` of `A = P G` give
`J = residualPoly` with state degree at most `3n - 3` and slope degree at most `4`
(`residualPoly_degree`) and `K₀ = curvaturePoly` with state degree at most `3n - 2` and no `w`
(`curvaturePoly_degree`). Positivity of the numerators plays no role in the count.
-/

open MvPolynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

variable {R : Type*} [CommRing R]

/-- Every monomial of `p` has degree at most `d` in `(X 0, X 1)` and at most `e` in `X 2`. -/
def Bideg (p : MvPolynomial (Fin 3) R) (d e : ℕ) : Prop :=
  ∀ m ∈ p.support, m 0 + m 1 ≤ d ∧ m 2 ≤ e

namespace Bideg

variable {p q : MvPolynomial (Fin 3) R} {d d' e e' : ℕ}

theorem mono (h : Bideg p d e) (hd : d ≤ d') (he : e ≤ e') : Bideg p d' e' :=
  fun m hm => ⟨(h m hm).1.trans hd, (h m hm).2.trans he⟩

theorem zero : Bideg (0 : MvPolynomial (Fin 3) R) d e := by
  simp [Bideg]

theorem add (hp : Bideg p d e) (hq : Bideg q d e) : Bideg (p + q) d e := fun m hm =>
  (Finset.mem_union.1 (support_add hm)).elim (hp m) (hq m)

theorem neg (hp : Bideg p d e) : Bideg (-p) d e := by
  intro m hm
  rw [mem_support_iff, coeff_neg, neg_ne_zero, ← mem_support_iff] at hm
  exact hp m hm

theorem sub (hp : Bideg p d e) (hq : Bideg q d e) : Bideg (p - q) d e := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem mul (hp : Bideg p d e) (hq : Bideg q d' e') : Bideg (p * q) (d + d') (e + e') := by
  classical
  intro m hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.1 (support_mul p q hm)
  simp only [Finsupp.add_apply]
  have := hp m₁ h₁
  have := hq m₂ h₂
  omega

theorem monomial {m : Fin 3 →₀ ℕ} (c : R) (h : m 0 + m 1 ≤ d ∧ m 2 ≤ e) :
    Bideg (MvPolynomial.monomial m c) d e := by
  intro m' hm'
  rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  exact h

theorem C (c : R) : Bideg (MvPolynomial.C c) 0 0 :=
  Bideg.monomial c (by simp)

theorem ofNat (k : ℕ) [k.AtLeastTwo] : Bideg (OfNat.ofNat k : MvPolynomial (Fin 3) R) 0 0 := by
  rw [← map_ofNat MvPolynomial.C k]
  exact Bideg.C _

theorem one : Bideg (1 : MvPolynomial (Fin 3) R) 0 0 := by
  rw [← map_one MvPolynomial.C]
  exact Bideg.C _

theorem X_state {i : Fin 3} (hi : i = 0 ∨ i = 1) : Bideg (X i : MvPolynomial (Fin 3) R) 1 0 :=
  Bideg.monomial 1 (by rcases hi with rfl | rfl <;> simp)

theorem X_slope : Bideg (X 2 : MvPolynomial (Fin 3) R) 0 1 :=
  Bideg.monomial 1 (by simp)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (Fin 3) R}
    (h : ∀ i ∈ s, Bideg (f i) d e) : Bideg (∑ i ∈ s, f i) d e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bideg.zero : Bideg (0 : MvPolynomial (Fin 3) R) d e)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow (hp : Bideg p d e) (k : ℕ) : Bideg (p ^ k) (k * d) (k * e) := by
  induction k with
  | zero => simpa using (Bideg.one : Bideg (1 : MvPolynomial (Fin 3) R) 0 0)
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul hp).mono (by rw [Nat.succ_mul]) (by rw [Nat.succ_mul])

theorem prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (Fin 3) R}
    (h : ∀ i ∈ s, Bideg (f i) d e) : Bideg (∏ i ∈ s, f i) (s.card * d) (s.card * e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bideg.one : Bideg (1 : MvPolynomial (Fin 3) R) 0 0)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ((h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono ?_ ?_ <;> nlinarith

/-- A state partial derivative as a sum over the support. -/
theorem pderiv_eq_sum (p : MvPolynomial (Fin 3) R) (i : Fin 3) :
    pderiv i p = ∑ m ∈ p.support,
      MvPolynomial.monomial (m - Finsupp.single i 1) (coeff m p * (m i : R)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp [pderiv_monomial]

/-- A state partial derivative lowers the state degree. -/
theorem pderiv (hp : Bideg p d e) {i : Fin 3} (hi : i = 0 ∨ i = 1) :
    Bideg (MvPolynomial.pderiv i p) (d - 1) e := by
  rw [pderiv_eq_sum]
  refine Bideg.sum _ fun m hm => ?_
  by_cases h0 : m i = 0
  · simp [h0, Bideg.zero]
  · refine Bideg.monomial _ ?_
    have := hp m hm
    rcases hi with rfl | rfl <;>
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] <;> simp <;> omega

/-- A state partial derivative kills a polynomial without state variables. -/
theorem pderiv_eq_zero (hp : Bideg p 0 e) {i : Fin 3} (hi : i = 0 ∨ i = 1) :
    MvPolynomial.pderiv i p = 0 := by
  rw [pderiv_eq_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := hp m hm
  have h0 : m i = 0 := by rcases hi with rfl | rfl <;> omega
  simp [h0]

end Bideg

/-- The transport derivative `D_w = ∂_s + w ∂_y` at fixed `w`. -/
noncomputable def transport (p : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  pderiv 0 p + X 2 * pderiv 1 p

theorem Bideg.transport {p : MvPolynomial (Fin 3) R} {d e : ℕ} (hp : Bideg p d e) :
    Bideg (JunctionCount.transport p) (d - 1) (e + 1) := by
  refine ((hp.pderiv (Or.inl rfl)).mono le_rfl (Nat.le_succ e)).add ?_
  exact (Bideg.X_slope.mul (hp.pderiv (Or.inr rfl))).mono (by omega) (by omega)

theorem Bideg.quad {a b c : MvPolynomial (Fin 3) R} {d e : ℕ} (ha : Bideg a d e)
    (hb : Bideg b d e) (hc : Bideg c d e) : Bideg (JunctionCount.quad a b c (X 2)) d (e + 2) := by
  have h1 : Bideg (1 - X 2 : MvPolynomial (Fin 3) R) 0 1 :=
    (Bideg.one.mono le_rfl (Nat.zero_le 1)).sub Bideg.X_slope
  unfold JunctionCount.quad
  have t1 : Bideg (a * (1 - X 2) ^ 2) d (e + 2) := (ha.mul (h1.pow 2)).mono (by omega) (by omega)
  have t2 : Bideg (2 * b * (1 - X 2) * X 2) d (e + 2) :=
    ((((Bideg.ofNat 2).mul hb).mul h1).mul Bideg.X_slope).mono (by omega) (by omega)
  have t3 : Bideg (c * X 2 ^ 2) d (e + 2) :=
    (hc.mul (Bideg.X_slope.pow 2)).mono (by omega) (by omega)
  exact (t1.add t2).add t3

theorem Bideg.cross {a b c : MvPolynomial (Fin 3) R} {d e : ℕ} (ha : Bideg a d e)
    (hb : Bideg b d e) (hc : Bideg c d e) : Bideg (JunctionCount.cross a b c (X 2)) d (e + 1) := by
  have h1 : Bideg (1 - X 2 : MvPolynomial (Fin 3) R) 0 1 :=
    (Bideg.one.mono le_rfl (Nat.zero_le 1)).sub Bideg.X_slope
  unfold JunctionCount.cross
  have t1 : Bideg (b * (1 - X 2)) d (e + 1) := (hb.mul h1).mono (by omega) (by omega)
  have t2 : Bideg (c * X 2) d (e + 1) := (hc.mul Bideg.X_slope).mono (by omega) (by omega)
  have t3 : Bideg (a * (1 - X 2)) d (e + 1) := (ha.mul h1).mono (by omega) (by omega)
  have t4 : Bideg (b * X 2) d (e + 1) := (hb.mul Bideg.X_slope).mono (by omega) (by omega)
  exact (t1.add t2).sub (t3.add t4)

/-- Degree count for `J` from bounds on its inputs, state degree `d ≥ 1` for the entries. -/
theorem Bideg.residualNum {a b c P aY bY cY PY aD bD cD PD : MvPolynomial (Fin 3) R} {d : ℕ}
    (hd : 1 ≤ d) (ha : Bideg a d 0) (hb : Bideg b d 0) (hc : Bideg c d 0) (hP : Bideg P (d + 1) 0)
    (haY : Bideg aY (d - 1) 0) (hbY : Bideg bY (d - 1) 0) (hcY : Bideg cY (d - 1) 0)
    (hPY : Bideg PY d 0) (haD : Bideg aD (d - 1) 1) (hbD : Bideg bD (d - 1) 1)
    (hcD : Bideg cD (d - 1) 1) (hPD : Bideg PD d 1) :
    Bideg (JunctionCount.residualNum a b c P aY bY cY PY aD bD cD PD (X 2)) (3 * d) 4 := by
  have hN := Bideg.quad ha hb hc
  have hNY := Bideg.quad haY hbY hcY
  have hB := Bideg.cross ha hb hc
  have hDB := Bideg.cross haD hbD hcD
  have hND := Bideg.quad haD hbD hcD
  unfold JunctionCount.residualNum
  have u1 : Bideg (P * JunctionCount.quad aY bY cY (X 2)) (2 * d) 2 :=
    (hP.mul hNY).mono (by omega) (by omega)
  have u2 : Bideg (JunctionCount.quad a b c (X 2) * PY) (2 * d) 2 :=
    (hN.mul hPY).mono (by omega) (by omega)
  have t1 := (hN.mul (u1.sub u2)).mono (d' := 3 * d) (e' := 4) (by omega) (by omega)
  have t2 : Bideg (2 * P * JunctionCount.quad a b c (X 2) * JunctionCount.cross aD bD cD (X 2))
      (3 * d) 4 := ((((Bideg.ofNat 2).mul hP).mul hN).mul hDB).mono (by omega) (by omega)
  have u3 : Bideg (PD * JunctionCount.quad a b c (X 2)) (2 * d) 3 :=
    (hPD.mul hN).mono (by omega) (by omega)
  have u4 : Bideg (P * JunctionCount.quad aD bD cD (X 2)) (2 * d) 3 :=
    (hP.mul hND).mono (by omega) (by omega)
  have t3 := (hB.mul (u3.add u4)).mono (d' := 3 * d) (e' := 4) (by omega) (by omega)
  exact (t1.sub t2).add t3

/-- `P = ∏ mᵢ`. -/
noncomputable def massProduct {n : ℕ} (m : Fin n → MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R :=
  ∏ i, m i

/-- An entry `Σᵢ Sᵢ ∏_{j ≠ i} mⱼ` of `A = P G`, `G = Σᵢ Sᵢ/mᵢ`. -/
noncomputable def entry {n : ℕ} (m : Fin n → MvPolynomial (Fin 3) R) (S : Fin n → R) :
    MvPolynomial (Fin 3) R :=
  ∑ i, MvPolynomial.C (S i) * ∏ j ∈ Finset.univ.erase i, m j

/-- `J` for masses `m` and numerator entries `S₁₁, S₁₂, S₂₂`, with formal partial derivatives. -/
noncomputable def residualPoly {n : ℕ} (m : Fin n → MvPolynomial (Fin 3) R)
    (S₁₁ S₁₂ S₂₂ : Fin n → R) : MvPolynomial (Fin 3) R :=
  residualNum (entry m S₁₁) (entry m S₁₂) (entry m S₂₂) (massProduct m)
    (pderiv 1 (entry m S₁₁)) (pderiv 1 (entry m S₁₂)) (pderiv 1 (entry m S₂₂))
    (pderiv 1 (massProduct m))
    (transport (entry m S₁₁)) (transport (entry m S₁₂)) (transport (entry m S₂₂))
    (transport (massProduct m)) (X 2)

/-- `K₀ = 2 P det A` for masses `m` and numerator entries `S₁₁, S₁₂, S₂₂`. -/
noncomputable def curvaturePoly {n : ℕ} (m : Fin n → MvPolynomial (Fin 3) R)
    (S₁₁ S₁₂ S₂₂ : Fin n → R) : MvPolynomial (Fin 3) R :=
  curvatureNum (entry m S₁₁) (entry m S₁₂) (entry m S₂₂) (massProduct m)

theorem Bideg.massProduct {n : ℕ} {m : Fin n → MvPolynomial (Fin 3) R}
    (hm : ∀ i, Bideg (m i) 1 0) : Bideg (JunctionCount.massProduct m) n 0 := by
  have h := Bideg.prod Finset.univ (fun i _ => hm i)
  simpa [JunctionCount.massProduct] using h

theorem Bideg.entry {n : ℕ} {m : Fin n → MvPolynomial (Fin 3) R}
    (hm : ∀ i, Bideg (m i) 1 0) (S : Fin n → R) : Bideg (JunctionCount.entry m S) (n - 1) 0 := by
  refine Bideg.sum _ fun i _ => ?_
  have hp := Bideg.prod (Finset.univ.erase i) (fun j _ => hm j)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hp
  exact ((Bideg.C (S i)).mul hp).mono (by omega) (by omega)

/-- **N2.** For `n ≥ 1` cells with masses of state degree at most one and constant numerators,
the residual polynomial `J` has state degree at most `3n - 3` and slope degree at most `4`. -/
theorem residualPoly_degree {n : ℕ} (hn : 1 ≤ n) {m : Fin n → MvPolynomial (Fin 3) R}
    (hm : ∀ i, ∀ μ ∈ (m i).support, μ 0 + μ 1 ≤ 1 ∧ μ 2 ≤ 0) (S₁₁ S₁₂ S₂₂ : Fin n → R) :
    ∀ μ ∈ (residualPoly m S₁₁ S₁₂ S₂₂).support, μ 0 + μ 1 ≤ 3 * n - 3 ∧ μ 2 ≤ 4 := by
  have hm' : ∀ i, Bideg (m i) 1 0 := hm
  have hA := fun S => Bideg.entry hm' S
  have hP := Bideg.massProduct hm'
  show Bideg _ _ _
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- One cell: the entries are constant.
    obtain rfl : n = 1 := by omega
    have hz : ∀ S : Fin 1 → R, pderiv 1 (entry m S) = 0 :=
      fun S => (hA S).pderiv_eq_zero (Or.inr rfl)
    have ht : ∀ S : Fin 1 → R, transport (entry m S) = 0 := fun S => by
      simp [transport, (hA S).pderiv_eq_zero (Or.inl rfl), (hA S).pderiv_eq_zero (Or.inr rfl)]
    have hPY : Bideg (pderiv 1 (massProduct m)) 0 0 := hP.pderiv (Or.inr rfl)
    have hPD : Bideg (transport (massProduct m)) 0 1 := hP.transport
    have hN := Bideg.quad (hA S₁₁) (hA S₁₂) (hA S₂₂)
    have hB := Bideg.cross (hA S₁₁) (hA S₁₂) (hA S₂₂)
    unfold residualPoly residualNum
    simp only [hz, ht, JunctionCount.quad, JunctionCount.cross, mul_zero, zero_mul, add_zero,
      sub_zero, zero_sub, zero_add, sub_self] at hN hB ⊢
    exact ((hN.mul (hN.mul hPY).neg).add (hB.mul (hPD.mul hN))).mono (by omega) (by omega)
  · have hd : 1 ≤ n - 1 := by omega
    have h := Bideg.residualNum hd (hA S₁₁) (hA S₁₂) (hA S₂₂)
      (hP.mono (by omega) le_rfl) ((hA S₁₁).pderiv (Or.inr rfl)) ((hA S₁₂).pderiv (Or.inr rfl))
      ((hA S₂₂).pderiv (Or.inr rfl)) ((hP.pderiv (Or.inr rfl)).mono (by omega) le_rfl)
      (hA S₁₁).transport (hA S₁₂).transport (hA S₂₂).transport
      ((hP.transport).mono (by omega) le_rfl)
    exact h.mono (by omega) le_rfl

/-- **N2.** `K₀` has state degree at most `3n - 2` and does not depend on `w`. -/
theorem curvaturePoly_degree {n : ℕ} {m : Fin n → MvPolynomial (Fin 3) R}
    (hm : ∀ i, ∀ μ ∈ (m i).support, μ 0 + μ 1 ≤ 1 ∧ μ 2 ≤ 0) (S₁₁ S₁₂ S₂₂ : Fin n → R) :
    ∀ μ ∈ (curvaturePoly m S₁₁ S₁₂ S₂₂).support, μ 0 + μ 1 ≤ 3 * n - 2 ∧ μ 2 ≤ 0 := by
  have hm' : ∀ i, Bideg (m i) 1 0 := hm
  have hA := fun S => Bideg.entry hm' S
  have hP := Bideg.massProduct hm'
  show Bideg _ _ _
  unfold curvaturePoly curvatureNum
  have hdet : Bideg (entry m S₁₁ * entry m S₂₂ - entry m S₁₂ ^ 2) (2 * (n - 1)) 0 :=
    (((hA S₁₁).mul (hA S₂₂)).mono (by omega) le_rfl).sub
      (((hA S₁₂).pow 2).mono (by omega) (by omega))
  exact (((Bideg.ofNat 2).mul hP).mul hdet).mono (by omega) (by omega)

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
