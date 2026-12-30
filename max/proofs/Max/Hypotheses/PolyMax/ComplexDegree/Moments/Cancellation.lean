import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Spike
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Square

/-! # Unbounded cancellation at fixed sites with integer strengths -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift Electrostatics

variable {n D : ℕ} {p : Fin n → Space} {o : Fin n}

private theorem large_term (gp : General p) (hn : 2 ≤ n) (o : Fin n) (C : ℝ)
    (h : Bounded (system p) D) :
    ∀ᶠ k in atTop, ∃ z ∈ h.fiber (amplitude o k), ∀ e : Equiv.Perm (Fin n),
      C < (cycle e (radii z)).re ∧ C < (cycleSquare e z).re := by
  filter_upwards [spike_large gp.injective hn o (max C 1),spike_full gp o] with k ⟨num,le⟩ full
  have ne : {x | Equilibrium p (spike o k) x}.Nonempty := by
    rw [← Set.encard_pos,num]
    exact_mod_cast (by omega : 0 < n-1)
  obtain ⟨x,hx⟩ := ne
  refine ⟨physical p x,h.mem.mpr (full.simple _ (system_physical hx)),fun e => ?_⟩
  have high := le x hx e
  refine ⟨(le_max_left ..).trans_lt high,?_⟩
  rw [cycleSquare,radii_physical hx,cycle_real,← Complex.ofReal_pow,Complex.ofReal_re]
  rw [radii_physical hx,cycle_real,Complex.ofReal_re] at high
  have one := (le_max_right ..).trans_lt high
  exact (le_max_left ..).trans_lt (high.trans_le (le_self_pow₀ one.le (by decide)))

private theorem both (gp : General p) (hn : 2 ≤ n) (o : Fin n) (h : Bounded (system p) D)
    (e : Equiv.Perm (Fin n)) (L : ℝ) :
    ∀ᶠ k in atTop, L < negative h (cycle e ∘ radii) (amplitude o k) ∧
      L < negative h (cycleSquare e) (amplitude o k) := by
  have good : ∀ᶠ k in atTop, amplitude o k ∈ locus h := by
    filter_upwards [spike_full gp o,eventually_gt_atTop 0] with k full hk
    exact full_mem gp h full fun i => Complex.ofReal_ne_zero.mpr (spike_pos hk i).ne'
  obtain ⟨k₀,base⟩ := good.exists
  let c := cycle e ∘ radii
  let sq := cycleSquare e
  let C := L + max (trace h c (amplitude o k₀)).re (trace h sq (amplitude o k₀)).re
  filter_upwards [good,large_term gp hn o C h] with k ha ⟨z,hz,high⟩
  have ht : trace h c (amplitude o k) = trace h c (amplitude o k₀) :=
    (cycle_sum gp ha (by omega) e).trans (cycle_sum gp base (by omega) e).symm
  have hs : trace h sq (amplitude o k) = trace h sq (amplitude o k₀) :=
    square_independent gp ha base e
  have left := term_le hz c
  have right := term_le hz sq
  rw [ht] at left
  rw [hs] at right
  have lo : L + (trace h c (amplitude o k₀)).re < (c z).re :=
    (add_le_add_right (le_max_left ..) _).trans_lt (high e).1
  have hi : L + (trace h sq (amplitude o k₀)).re < (sq z).re :=
    (add_le_add_right (le_max_right ..) _).trans_lt (high e).2
  constructor
  · change L < negative h c _
    linarith only [lo,left]
  · change L < negative h sq _
    linarith only [hi,right]

/-- For any fixed general array, no ordering controls the negative mass.
All signed radii over real positions give nonnegative squared terms by
`real_nonnegative`, so the second divergence comes only from nonreal positions. -/
theorem unbounded (gp : General p) (hn : 2 ≤ n) (o : Fin n)
    (h : Bounded (system p) D) (L : ℝ) :
    ∀ᶠ k in atTop, (∀ i, 0 < spike o k i) ∧ Full p (amplitude o k) ∧
      (positiveFiber p (spike o k)).ncard = n-1 ∧
      ∀ e : Equiv.Perm (Fin n), L < negative h (cycle e ∘ radii) (amplitude o k) ∧
        L < negative h (cycleSquare e) (amplitude o k) := by
  filter_upwards [eventually_gt_atTop 0,spike_full gp o,spike_large gp.injective hn o 0,
    eventually_all.mpr fun e => both gp hn o h e L] with k hk full num bad
  refine ⟨fun _ => spike_pos hk _,full,?_,bad⟩
  rw [Set.ncard_def,Full.card_positive full,num.1,ENat.toNat_coe]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
