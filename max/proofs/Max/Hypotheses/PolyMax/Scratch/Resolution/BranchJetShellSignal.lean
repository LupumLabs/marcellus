import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellDisk
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellGrowth
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSeries

/-! # A relative reduced signal with no charge or node separation cost

For s surviving projected masses and 200sρ² ≤ gap², the largest of
their first s power sums pays the whole outer circle at radius 5ρ.
One actual reduced coefficient of odd order below 2s then passes the
test at price 2⌈log₂(s+1)⌉. The choice of order precedes the choice
of equilibrium samples. At the full chart radius the same conclusion
holds with s replaced by s+⌊s/16⌋ without any size assumption.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellSignal

open Electrostatics BranchJetShell BranchJetShellMoment BranchJetShellDisk
open BranchJetShellPeak BranchChartLine BranchJetDisk BranchJetSeries SplitScale
open HeightAdaptivePower Metric

set_option autoImplicit false
noncomputable section

variable {n L M k J s : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {ρ A B : ℝ} {f : ℂ → ℂ} {C : Param p q x e L M}

def price (s : ℕ) := 2 * Nat.clog 2 (s+1)

theorem fee (s : ℕ) : ((s:ℝ)+1)^2 ≤ (2:ℝ)^price s := by
  have h : (s:ℝ)+1 ≤ (2:ℝ)^(Nat.clog 2 (s+1)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (s+1)
  rw [price,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

theorem criterion : Signal f ρ A k J ↔ 0 < A ∧ A ≤ 2^J * size f (5*ρ) k := by
  rw [Signal,size,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀' (by positivity)]

theorem scale (h : Disk C f ρ A) (plane : Planar p x e) (balance : Balanced p q x)
    (k : ℕ) : size f (5*ρ) k = |coefficient p q x (5*ρ) k e| := by
  have := h.pos
  rw [size,BranchJetBridge.derivative h,Complex.norm_real,Real.norm_eq_abs,
    ← reduced C plane balance,abs_mul,
    abs_of_nonneg (show 0 ≤ (5*ρ)^k / (k.factorial:ℝ) by positivity)]

theorem outer (h : Disk C f ρ A) (plane : Planar p x e) (balance : Balanced p q x)
    (bp : 0 ≤ B) (bound : ∀ j, |moment p q x (5*ρ) j| ≤ B*(1/4)^(j+1-s)) :
    Disk C f ρ (((s:ℝ)+1)^2 * (5*ρ*B)) := by
  have rp := h.pos
  refine ⟨rp,h.fits,h.physical,h.hol,fun z hz => ?_⟩
  apply BranchJetSeries.disk (by positivity) (by positivity) h.hol _ _ (sphere_subset_closedBall hz)
  · intro j
    rw [scale h plane balance,BranchJetShellMoment.even C.root.1 C.axis.1 plane,abs_zero]
  intro j
  rw [scale h plane balance,BranchJetShellMoment.odd C.root.1 C.axis.1 plane,abs_mul,
    abs_mul,abs_of_pos (show 0 < 5*ρ by positivity)]
  refine (mul_le_mul (high j) (mul_le_mul_of_nonneg_left (bound j) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem choose (C : Param p q x e L M) (plane : Planar p x e) (balance : Balanced p q x)
    (live : (support p q x).Nonempty) (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (wide : (support p q x).card ≤ s)
    (decay : ∀ B : ℝ, 0 ≤ B → (∀ j < s, |moment p q x (5*ρ) j| ≤ B) →
      ∀ j, |moment p q x (5*ρ) j| ≤ B*(1/4)^(j+1-s)) :
    ∃ j < s, ∃ A, Disk C (response p q x) ρ A ∧
      Signal (response p q x) ρ A (2*j+1) (price s) := by
  obtain ⟨i,hi,pos,_⟩ := exists_peak live (show 0 < 5*ρ by positivity)
  have mem : i ∈ Finset.range s := Finset.mem_range.mpr (hi.trans_le wide)
  obtain ⟨j,hj,best⟩ := Finset.exists_max_image (Finset.range s)
    (fun k => |moment p q x (5*ρ) k|) ⟨i,mem⟩
  have positive : 0 < |moment p q x (5*ρ) j| := pos.trans_le (best _ mem)
  have le := decay _ positive.le fun k hk => best k (Finset.mem_range.mpr hk)
  have h := outer (BranchJetShellDisk.disk C plane balance rp fits) plane balance positive.le le
  refine ⟨j,Finset.mem_range.mp hj,_,h,criterion.mpr ⟨by positivity,?_⟩⟩
  rw [scale h plane balance,BranchJetShellMoment.odd C.root.1 C.axis.1 plane,abs_mul,
    abs_mul,abs_of_pos (show 0 < 5*ρ by positivity)]
  exact mul_le_mul (fee _) (le_mul_of_one_le_left (by positivity) (gain j))
    (by positivity) (by positivity)

theorem signal (C : Param p q x e L M) (plane : Planar p x e) (balance : Balanced p q x)
    (live : (support p q x).Nonempty) (rp : 0 < ρ) (fits : ρ ≤ radius p x M)
    (room : 200*(support p q x).card*ρ^2 ≤ gap p x^2) :
    ∃ j < (support p q x).card, ∃ A, Disk C (response p q x) ρ A ∧
      Signal (response p q x) ρ A (2*j+1) (price (support p q x).card) := by
  apply choose C plane balance live rp fits le_rfl
  intro B bp first
  exact tail C.root.1 bp (by linarith only [room]) first

open BranchJetShellGrowth in
theorem full (C : Param p q x e L M) (plane : Planar p x e) (balance : Balanced p q x)
    (live : (support p q x).Nonempty) (rp : 0 < ρ) (fits : ρ ≤ radius p x M) :
    ∃ j < window (support p q x).card, ∃ A, Disk C (response p q x) ρ A ∧
      Signal (response p q x) ρ A (2*j+1) (price (window (support p q x).card)) := by
  apply choose C plane balance live rp fits (Nat.le_add_right ..)
  exact fun _ bp => BranchJetShellGrowth.tail C.root.1 live rp fits bp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellSignal
