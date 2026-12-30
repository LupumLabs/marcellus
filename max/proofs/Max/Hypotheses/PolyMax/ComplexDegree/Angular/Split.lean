import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Capture
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Signs
import Max.Hypotheses.PolyMax.ComplexDegree.Counting
import Max.Hypotheses.PolyMax.ComplexDegree.Positive

/-! # Separating real mass from grouped nonreal cancellation -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Electrostatics
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def realLifts (p : Fin n → Space) (q : Fin n → ℝ) :=
  ((universal p).fiber (fun i => (q i : ℂ))).filter RealPosition

def realMass (p : Fin n → Space) (q : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (y : Space) : ℝ :=
  ∑ z ∈ realLifts p q, (kernel p e s y z).re

/-- Sum first. Terms at conjugate positions and unrelated positions can
cancel. No absolute values or positive parts are taken. -/
def nonrealMass (p : Fin n → Space) (q : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (y : Space) : ℝ :=
  ∑ z ∈ (universal p).fiber (fun i => (q i : ℂ)) with ¬ RealPosition z, (kernel p e s y z).re

theorem mem_realLifts {z : Point n} :
    z ∈ realLifts p q ↔ Simple (system p (fun i => (q i : ℂ))) z ∧ RealPosition z := by
  rw [realLifts,mem_filter,(universal p).mem]

/-- A detector with one factor of two per test has an exact budget.
The real part is taken after summing over the full nonreal complement. -/
theorem split_of_total (p : Fin n → Space) (q : Fin n → ℝ) (s : Finset (Fin n))
    (W : Point n → ℂ) (total : Moments.trace (universal p) W (fun i => (q i : ℂ)) =
      (degree n : ℂ) / 2^s.card) :
    8 * ((∑ z ∈ realLifts p q, (W z).re) +
      ∑ z ∈ (universal p).fiber (fun i => (q i : ℂ)) with ¬ RealPosition z, (W z).re) =
      2^(n-s.card) * ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) := by
  rw [realLifts,sum_filter_add_sum_filter_not]
  have id := congrArg Complex.re total
  rw [Moments.trace,Complex.re_sum] at id
  have eq : ((degree n:ℂ)/2^s.card).re = (degree n:ℝ)/2^s.card := by
    rw [← Complex.ofReal_re ((degree n:ℝ)/2^s.card)]
    push_cast
    rfl
  rw [id,eq,← mul_div_assoc,div_eq_iff (by positivity)]
  have deg := congrArg (fun a : ℕ => (a:ℝ)) (degree_eq n)
  push_cast at deg
  have sz : s.card ≤ n := s.card_le_univ.trans_eq (Fintype.card_fin n)
  rw [deg,show (2:ℝ)^n = 2^(n-s.card)*2^s.card by rw [← pow_add,Nat.sub_add_cancel sz]]
  ring

theorem path_split (gp : General p) (four : 4 ≤ n) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (e : Equiv.Perm (Fin n)) (i : Fin n) (y : Space) :
    4 * (realMass p q e (univ.erase i) y + nonrealMass p q e (univ.erase i) y) =
      ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) := by
  have ha := Moments.full_mem gp (universal p) full (fun i => Complex.ofReal_ne_zero.mpr (hq i))
  rw [realMass,realLifts,nonrealMass,sum_filter_add_sum_filter_not]
  have eq := congrArg Complex.re (path_total gp four ha e i y)
  simpa [Moments.trace,Complex.re_sum] using eq

theorem atom_nonneg {z : Point n} (hz : z ∈ realLifts p q)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (y : Space) :
    0 ≤ (kernel p e s y z).re := by
  obtain ⟨root,real⟩ := mem_realLifts.mp hz
  obtain ⟨v,pos,_,ev⟩ := real_range root.root real e s y
  rwa [ev,Complex.ofReal_re]

/-- A capture estimate on arbitrary finite position lists transfers to
positive lifts inside a full fiber. Only the selected centers need
nonnegativity on other real lifts. -/
theorem witness_of_capture (full : Full p (fun i => (q i : ℂ)))
    (W : Space → Point n → ℝ) (K : ℕ)
    (nonneg : ∀ y, Equilibrium p q y → ∀ z ∈ realLifts p q, 0 ≤ W y z)
    (see : ∀ {m : ℕ} {x : Fin m → Space}, (∀ j i, x j ≠ p i) → 0 < m →
      ∃ j, (m:ℝ) ≤ K * ∑ k, W (x j) (physical p (x k)))
    (pos : 0 < (positiveFiber p q).ncard) :
    ∃ y, Equilibrium p q y ∧
      ((positiveFiber p q).ncard : ℝ) ≤ K * ∑ z ∈ realLifts p q, W y z := by
  have sub : positiveFiber p q ⊆ ↑(realLifts p q) :=
    fun z hz => mem_realLifts.mpr ⟨full.simple z hz.1,hz.2.1⟩
  let A := positiveFiber p q
  have finite : A.Finite := (realLifts p q).finite_toSet.subset sub
  letI := finite.fintype
  let f := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard A)).symm
  have get (j : Fin A.ncard) : ∃ x, Equilibrium p q x ∧ physical p x = (f j).val := by
    have hz : (f j).val ∈ positiveFiber p q := (f j).property
    rwa [full.positive,Set.mem_image] at hz
  choose x eq val using get
  obtain ⟨j,le⟩ := see (x := x) (fun k => (eq k).1) pos
  refine ⟨x j,eq j,le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  let F := W (x j)
  have rows : (∑ k, F (physical p (x k))) = ∑ z ∈ finite.toFinset, F z := by
    apply sum_bij (fun k _ => (f k).val)
    · exact fun k _ => finite.mem_toFinset.mpr (f k).property
    · exact fun i _ k _ h => f.injective (Subtype.ext h)
    · intro z hz
      obtain ⟨k,hk⟩ := f.surjective ⟨z,finite.mem_toFinset.mp hz⟩
      exact ⟨k,mem_univ _,congrArg Subtype.val hk⟩
    exact fun k _ => congrArg F (val k)
  refine rows.le.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · exact fun z hz => sub (finite.mem_toFinset.mp hz)
  exact fun z hz _ => nonneg (x j) (eq j) z hz

/-- On each full fiber one of its physical roots sees a polynomial share
of the physical count. The order and edge set can be fixed in advance. -/
theorem witness (hn : 2 ≤ n) (hp : Function.Injective p)
    (full : Full p (fun i => (q i : ℂ))) (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (pos : 0 < (positiveFiber p q).ncard) :
    ∃ y, Equilibrium p q y ∧
      ((positiveFiber p q).ncard : ℝ) ≤ regions n * realMass p q e s y :=
  witness_of_capture full (fun y z => (kernel p e s y z).re) (regions n)
    (fun y _ _ hz => atom_nonneg hz e s y)
    (fun off => exists_center hn hp off e s) pos

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
