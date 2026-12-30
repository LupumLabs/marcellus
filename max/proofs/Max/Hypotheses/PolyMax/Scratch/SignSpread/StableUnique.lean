import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableSystem
import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableCompact

/-! # Only one nearby event on each nearby charge line

A unit kernel may reverse its sign. Either sign gives the same
increment and position. The unit sphere is compact, so ruling out all
other limiting vectors also handles kernels not supplied continuously
with the event.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableUnique

open Electrostatics Challenge Folds Set Filter Topology Metric Prepared StableSystem

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {i : Fin n} {s : ℝ} {z v : Space} {g : P n → State}

def atPoint (i : Fin n) (b : P n × ℝ × Space) := line b.1.1 b.1.2 i b.2.1

def matchAt (i : Fin n) (g : P n → State) (b : P n × ℝ × Space) : Prop :=
  ((g b.1).1,(g b.1).2.1) = b.2 ∧ Critical (atPoint i b) b.2.2 (g b.1).2.2

theorem chosen (h : Branch i A s z v g) (w : Space) (pick : Space → Space)
    (cont : Continuous pick) (base : pick w = v)
    (valid : ∀ (B : P n) y u, Critical B y u → Critical B y (pick u)) :
    ∀ᶠ a : (P n × ℝ × Space) × Space in 𝓝 ((A,s,z),w),
      Critical (atPoint i a.1) a.1.2.2 a.2 → matchAt i g a.1 := by
  have c : Continuous (fun a : (P n × ℝ × Space) × Space =>
      (a.1.1,a.1.2.1,a.1.2.2,pick a.2)) := by fun_prop
  have unique := h.unique
  rw [← base] at unique
  filter_upwards [(c.tendsto ((A,s,z),w)).eventually unique] with a eq crit
  have cp := valid _ _ _ crit
  have e : g a.1.1 = (a.1.2.1,a.1.2.2,pick a.2) := eq cp.zero
  unfold matchAt
  rw [e]
  exact ⟨rfl,cp⟩

theorem kernel (crit : Critical (line A.1 A.2 i s) z v)
    (fold : Fold (line A.1 A.2 i) s z v) (h : Branch i A s z v g)
    (w : Space) :
    ∀ᶠ a : (P n × ℝ × Space) × Space in 𝓝 ((A,s,z),w),
      Critical (atPoint i a.1) a.1.2.2 a.2 → matchAt i g a.1 := by
  by_cases zero : equations i A (s,z,w) = 0
  · have c : Critical (line A.1 A.2 i s) z w := critical_of_zero crit.root.1 zero
    rcases axis (A := A) crit fold c with e|e
    · exact chosen h w id continuous_id e (fun _ _ _ hv => hv)
    exact chosen h w Neg.neg continuous_neg (by simp [e]) (fun _ _ _ hv => StableSystem.neg hv)
  have no := (StableSystem.smooth (A := A) (s := s) i w crit.root.1).continuousAt
  have c : Continuous (fun a : (P n × ℝ × Space) × Space =>
      (a.1.1,a.1.2.1,a.1.2.2,a.2)) := by fun_prop
  filter_upwards [(c.tendsto ((A,s,z),w)).eventually (no.eventually_ne zero)] with a ne ca
  exact (ne ca.zero).elim

theorem unique (crit : Critical (line A.1 A.2 i s) z v)
    (fold : Fold (line A.1 A.2 i) s z v) (h : Branch i A s z v g) :
    ∀ᶠ a : P n × ℝ × Space in 𝓝 (A,s,z), ∀ w, Critical (atPoint i a) a.2.2 w →
      matchAt i g a := by
  have all : ∀ᶠ a : P n × ℝ × Space in 𝓝 (A,s,z), ∀ w ∈ sphere (0 : Space) 1,
      Critical (atPoint i a) a.2.2 w → matchAt i g a := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro w _
    exact kernel (A := A) crit fold h w
  filter_upwards [all] with a ha w hw
  apply ha w _ hw
  rw [mem_sphere,dist_zero_right]
  exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp (by rw [hw.unit,one_pow])

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableUnique
