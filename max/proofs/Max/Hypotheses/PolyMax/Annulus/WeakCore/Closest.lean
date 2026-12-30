import Max.Hypotheses.PolyMax.Annulus.WeakCore.Deletion
import Max.Hypotheses.PolyMax.Annulus.Survival.Anchor
import Max.Hypotheses.PolyMax.ComplexDegree.Physical

/-! # A single exceptional distance at a real point -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics ComplexDegree Lift Sheet Finset

variable {n : ℕ} {p : Fin n → Space} {o : Fin n} {M : ℝ}
  {q : Fin n → ℝ} {x : Space} {s : Signs n} {T S : Finset (Fin n)}

private theorem distance (scale : Scale p o M) {i e : Fin n}
    (ne : i ≠ e) (close : dist x (p e) ≤ dist x (p i)) :
    dist x (p o) < M^4 * dist x (p i) := by
  have pm := scale.pos
  have sep : 1 ≤ M * (2 * dist x (p i)) := by
    apply (Survival.pair_separation pm.le scale.mark ne).trans
    refine mul_le_mul_of_nonneg_left ((dist_triangle (p i) x (p e)).trans ?_) pm.le
    rw [dist_comm (p i),two_mul]
    exact add_le_add le_rfl close
  have pos : 0 < dist x (p i) := by
    by_contra! bad
    have zero := le_antisymm bad dist_nonneg
    norm_num [zero] at sep
  have large : 64 ≤ M^2 := by nlinarith [scale.large]
  have slack : 1 + 4*M^2 < M^4 := by nlinarith [sq_nonneg (M^2 - 4)]
  calc
    _ ≤ dist x (p i) + (M + M) := (dist_triangle x (p i) (p o)).trans
      (add_le_add le_rfl ((dist_le_norm_add_norm ..).trans
        (add_le_add (scale.sites i) (scale.sites o))))
    _ ≤ (1+4*M^2)*dist x (p i) := by
      linarith only [mul_le_mul_of_nonneg_left sep pm.le]
    _ < _ := mul_lt_mul_of_pos_right slack pos

/-- Labels outside the core share the sign of the anchor. -/
def Aligned (T : Finset (Fin n)) (o : Fin n) (s : Signs n) : Prop :=
  ∀ i, i ∉ T → s i = s o

theorem selected_real (scale : Scale p o M) (keep : T ⊆ S)
    (agrees : Aligned T o s) (hx : Equilibrium p q x)
    {e : Fin n} (he : e ∈ S) (closest : ∀ i, dist x (p e) ≤ dist x (p i)) :
    Selected S o (fun _ => 1/M^4) (signed p s x) := by
  intro i hi
  have ne : i ≠ e := fun h => hi (h ▸ he)
  have same := agrees i (mt (@keep i) hi)
  have ratio_real : ratio o i (signed p s x) =
      ((dist x (p i) / dist x (p o) : ℝ) : ℂ) := by
    rw [ratio_eq,signed,radii_sign,radii_physical hx]
    simp only [Path.flip,same,dist_eq_norm,Complex.ofReal_div]
    cases s o <;> simp
  rw [ratio_real,Complex.ofReal_re]
  rw [div_lt_div_iff₀ (pow_pos scale.pos _) (dist_pos.mpr (hx.1 o)),one_mul,mul_comm]
  exact distance scale ne (closest i)

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
