import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Cycle
import Max.Hypotheses.PolyMax.ComplexDegree.Positive

/-! # Physical mass and the negative part of a cycle trace -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Electrostatics

variable {n D : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {h : Bounded (system p) D} {a : Fin n → ℂ}

/-- Total magnitude of the negative real contributions on a simple fiber. -/
def negative (h : Bounded (system p) D) (F : Point n → ℂ) (a : Fin n → ℂ) : ℝ :=
  ∑ z ∈ h.fiber a, max 0 (-(F z).re)

theorem trace_add_negative (h : Bounded (system p) D) (F : Point n → ℂ) (a : Fin n → ℂ) :
    (trace h F a).re + negative h F a = ∑ z ∈ h.fiber a, max 0 (F z).re := by
  rw [trace,Complex.re_sum,negative,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases le_total 0 (F z).re with hp|hp <;> simp [hp]

theorem term_le {z : Point n} (hz : z ∈ h.fiber a) (F : Point n → ℂ) :
    (F z).re ≤ (trace h F a).re + negative h F a := by
  rw [trace_add_negative]
  exact (le_max_right 0 _).trans (single_le_sum (f := fun w => max 0 (F w).re)
    (fun _ _ => le_max_left ..) hz)

theorem physical_mul_le {c : ℝ} (full : Full p (fun i => (q i : ℂ))) {F : Point n → ℂ}
    (major : ∀ x, Equilibrium p q x → c ≤ (F (physical p x)).re) :
    ((positiveFiber p q).ncard : ℝ) * c ≤
      (trace h F (fun i => (q i : ℂ))).re + negative h F (fun i => (q i : ℂ)) := by
  have sub : positiveFiber p q ⊆ ↑(h.fiber (fun i => (q i : ℂ))) :=
    fun z hz => h.mem.mpr (full.simple z hz.1)
  have fin := (h.fiber _).finite_toSet.subset sub
  rw [trace_add_negative,Set.ncard_eq_toFinset_card _ fin]
  calc
    _ = ∑ _ ∈ fin.toFinset, c := by simp
    _ ≤ ∑ z ∈ fin.toFinset, max 0 (F z).re := by
      apply sum_le_sum
      intro z hz
      have member := fin.mem_toFinset.mp hz
      rw [full.positive] at member
      obtain ⟨x,hx,rfl⟩ := member
      exact le_max_of_le_right (major x hx)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ hz => sub (fin.mem_toFinset.mp hz))
      (fun _ _ _ => le_max_left ..)

theorem physical_le (full : Full p (fun i => (q i : ℂ))) {F : Point n → ℂ}
    (major : ∀ x, Equilibrium p q x → 1 ≤ (F (physical p x)).re) :
    ((positiveFiber p q).ncard : ℝ) ≤
      (trace h F (fun i => (q i : ℂ))).re + negative h F (fun i => (q i : ℂ)) := by
  simpa only [mul_one] using physical_mul_le (h := h) full major

def realCycle (e : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :=
  (∏ i, (1 + d (e (finRotate n i)) / d (e i))) / 2^n

theorem cycle_real (e : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    cycle e (fun i => (d i : ℂ)) = (realCycle e d : ℂ) := by
  simp [cycle,ringWeight,realCycle,Complex.ofReal_prod]

theorem cycle_one (e : Equiv.Perm (Fin n)) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    1 ≤ realCycle e d := by
  let f (i : Fin n) := d (e (finRotate n i)) / d (e i)
  have pos (i) : 0 < f i := div_pos (hd _) (hd _)
  have eq : ∏ i, f i = 1 := by
    unfold f
    rw [prod_div_distrib,Equiv.prod_comp (finRotate n) (fun j => d (e j)),div_self]
    exact (prod_pos fun i _ => hd _).ne'
  have le : ∏ i, 4 * f i ≤ ∏ i, (1+f i)^2 :=
    prod_le_prod (fun i _ => by have := pos i; positivity)
      fun i _ => by nlinarith [sq_nonneg (1-f i)]
  rw [prod_mul_distrib,eq,mul_one,prod_const,card_univ,Fintype.card_fin,prod_pow,
    show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2 n,pow_mul] at le
  rw [realCycle,le_div_iff₀ (by positivity),one_mul]
  exact le_of_sq_le_sq le (prod_nonneg fun i _ => add_nonneg zero_le_one (pos i).le)

theorem cycle_physical (e : Equiv.Perm (Fin n)) {x : Space} (hx : Equilibrium p q x) :
    1 ≤ (cycle e (radii (physical p x))).re := by
  rw [radii_physical hx,cycle_real,Complex.ofReal_re]
  exact cycle_one e fun i => norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1 i))

/-- The signed trace costs a cubic. Any excess needs cancellation. -/
theorem cycle_bound (gp : General p) (hn : 0 < n) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (h : Bounded (system p) D)
    (e : Equiv.Perm (Fin n)) :
    4 * ((positiveFiber p q).ncard : ℝ) ≤
      ((n-1 : ℕ) : ℝ) * (9 * (n-1 : ℕ) * (n-2 : ℕ) + 16) +
        4 * negative h (cycle e ∘ radii) (fun i => (q i : ℂ)) := by
  have good := full_mem gp h full fun i => Complex.ofReal_ne_zero.mpr (hq i)
  have eq := congrArg Complex.re (cycle_total gp good hn e)
  have le := physical_le (h := h) (F := cycle e ∘ radii) full (fun _ => cycle_physical e)
  simp [Complex.mul_re,Complex.mul_im] at eq
  simp only [trace,Function.comp_apply,Complex.re_sum] at le
  linarith

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
