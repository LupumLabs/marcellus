import Max.Hypotheses.PolyMax.Annulus.Sample.Support
import Max.Hypotheses.PolyMax.Annulus.Sample.Discrepancy
import Max.Hypotheses.PolyMax.Annulus.Fractional.Sparse
import Max.Hypotheses.PolyMax.Annulus.Variation

/-! # Paying for the sample once along the path -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Path Fractional

variable {n m k : ℕ} {δ b B : ℝ} {p : Fin n → Space} {u : Fin m → Fin n}

private theorem terminal (hn : 0 < n) (f : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (g : ℝ) :
    ∑ i, (f (e (dst i)) - g) =
      (n:ℝ)*(average f - g) - (f (e ⟨0,hn⟩) - g) := by
  have eq : (n:ℝ)*(average f - g) = ∑ i, (f (e i) - g) := by
    rw [average,mul_sub,mul_inv_cancel_left₀ (by positivity),
      sum_sub_distrib,Equiv.sum_comp e f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [eq]
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_succ,show (⟨0,hn⟩ : Fin (n+1)) = 0 from rfl,add_sub_cancel_left]
    rfl

/-- Sum the log peaks over consecutive pairs. The last subtracted term
accounts for the one vertex absent from the terminal list. -/
private theorem peaks (hn : 0 < n) (f : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    {l h g : ℝ} (lo : ∀ i, l ≤ f i) (hi : ∀ i, f i ≤ h) (gl : l ≤ g) (gh : g ≤ h)
    (disc : |average f - g| ≤ δ * (h-l))
    (var : ∑ i, |f (e (src i)) - f (e (dst i))| ≤ (k:ℝ) * (h-l)) :
    |∑ i, (max (f (e (src i))) (f (e (dst i))) - g)| ≤
      (δ*n + 1 + k) * (h-l) := by
  have endpt : |f (e ⟨0,hn⟩) - g| ≤ h-l :=
    abs_sub_le_iff.mpr ⟨sub_le_sub (hi _) gl,sub_le_sub gh (lo _)⟩
  have main : |∑ i, (f (e (dst i)) - g)| ≤ (δ*n + 1) * (h-l) := by
    rw [terminal hn]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    exact (add_le_add (mul_le_mul_of_nonneg_left disc (Nat.cast_nonneg n)) endpt).trans_eq
      (by ring)
  rw [abs_le] at main ⊢
  have le (i : Fin (n-1)) :
      max (f (e (src i))) (f (e (dst i))) - g ≤
        (f (e (dst i)) - g) + |f (e (src i)) - f (e (dst i))| := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [le_abs_self (f (e (src i)) - f (e (dst i)))])
      (by linarith only [abs_nonneg (f (e (src i)) - f (e (dst i)))])
  constructor
  · refine le_trans ?_ (sum_le_sum (s := univ) fun i _ =>
      sub_le_sub_right (le_max_right (f (e (src i))) (f (e (dst i)))) g)
    linarith only [main.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (sub_nonneg.mpr (gl.trans gh))]
  refine (sum_le_sum fun i _ => le i).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add main.2 var).trans_eq (by ring)

/-- At a complex lift clamping increases the peak. At a real lift where
every pair reaches the floor it leaves every peak unchanged. -/
theorem excess_bounds (hn : 0 < n) (hm : 0 < m) (hd : 0 ≤ δ)
    (h : Tracks p u δ) (e : Equiv.Perm (Fin n)) (ord : Ordered p e k)
    (x : Fin 3 → ℂ) (r : Fin n → ℂ) (sq : ∀ i, r i ^ 2 = quad x (p i))
    (nz : ∀ i, r i ≠ 0) (pb : 0 < b) (le : b ≤ B)
    (hi : ∀ i, ‖r i‖^2 ≤ B) (lo : ∀ j, b ≤ ‖r (u j)‖^2) :
    let F := (δ*n + 1 + k) * Real.log (B/b)
    excess (r ∘ e) (reference u r) ≤ F ∧
    ((∀ i j, i ≠ j → b ≤ max (‖r i‖^2) (‖r j‖^2)) →
      -F ≤ excess (r ∘ e) (reference u r)) := by
  let v (i) := Real.log (max b (‖r i‖^2))
  have q (i) : ‖quad x (p i)‖ = ‖r i‖^2 := by rw [← sq,norm_pow]
  have freq := h.logs hn hm hd x pb le (fun i => (q i).le.trans (hi i))
  simp only [q] at freq
  have eq : average (v ∘ u) = reference u r := by
    simp only [reference,v,level,Function.comp_def,max_eq_right (lo _)]
  change |average v - average (v ∘ u)| ≤ _ at freq
  rw [eq] at freq
  have bot (i) : Real.log b ≤ v i := Real.log_le_log pb (le_max_left ..)
  have top (i) : v i ≤ Real.log B :=
    Real.log_le_log (pb.trans_le (le_max_left ..)) (max_le le (hi i))
  have rng := average_bounds (v := v ∘ u) hm (fun i => bot _) (fun i => top _)
  rw [eq] at rng
  have lvl : Levels (fun i => ‖r (e i)‖^2) k := by
    intro t
    simp_rw [← q]
    exact ord _ ⟨x,t,rfl⟩
  have var := (lvl.floor b).sum pb le (fun _ => le_max_left ..) (fun i => max_le le (hi _))
  rw [Real.log_div (pb.trans_le le).ne' pb.ne'] at var
  have bound := peaks hn v e bot top rng.1 rng.2 freq var
  have same (i j) : max (v i) (v j) =
      Real.log (max b (max (‖r i‖^2) (‖r j‖^2))) := by
    rcases le_total (‖r i‖^2) (‖r j‖^2) with a|a
    · rw [max_eq_right a]
      exact max_eq_right (Real.log_le_log (pb.trans_le (le_max_left ..)) (max_le_max le_rfl a))
    rw [max_eq_left a]
    exact max_eq_left (Real.log_le_log (pb.trans_le (le_max_left ..)) (max_le_max le_rfl a))
  simp only [same] at bound
  rw [abs_le] at bound
  simp only [Real.log_div (pb.trans_le le).ne' pb.ne',excess,Function.comp_apply,peak]
  constructor
  · refine le_trans (sum_le_sum fun i _ => sub_le_sub_right
      (Real.log_le_log ?_ (le_max_right b (max (‖r (e (src i))‖^2) (‖r (e (dst i))‖^2))))
      (reference u r)) bound.2
    exact (pow_pos (norm_pos_iff.mpr (nz _)) _).trans_le (le_max_left ..)
  intro reach
  refine bound.1.trans_eq (sum_congr rfl fun i _ => ?_)
  have ne : src i ≠ dst i := fun h => Nat.ne_of_lt (Nat.lt_succ_self i.val) (congrArg Fin.val h)
  rw [max_eq_right (reach _ _ (e.injective.ne ne))]

end
end Max.Hypotheses.PolyMax.Annulus.Sample
