import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentTaylor
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentField
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedCloud

/-! # Three scales of the grouped slope

At a nearest centre with gap r, an interior monopole pays at order
r⁻³ and an interior transfer at order r⁻⁴. All other contributions
have fixed exterior prices evaluated at the centre. A crossing edge
is paid by the interior transfers but is omitted from the vector
first moment. Only the two near endpoints can contribute to that jet.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentBase

open Resolution.BranchCuspKernel RaySignedPlan RaySignedPair RaySignedCloud RaySplit
open Finset
set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x c : Space}
  {s : Finset (Fin n)} {a : Plan n l}

def atoms (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :=
  ∑ i ∈ sᶜ, |q i| / dist c (p i)^3

def pairs (p : Fin n → Space) (a : Plan n l) (c : Space) (s : Finset (Fin n)) :=
  ∑ j ∈ (inner a s)ᶜ, |a.strength j| * dist (p (a.left j)) (p (a.right j)) /
    radius c (p (a.left j)) (p (a.right j)) ^ 4

def exterior (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (c : Space)
    (s : Finset (Fin n)) := atoms p q c s + pairs p a c s

def gauge (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (x c : Space)
    (s : Finset (Fin n)) :=
  load q s / dist x c^3 + carry p a s / dist x c^4 + exterior p q a c s

theorem outer_nn (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (c : Space)
    (s : Finset (Fin n)) : 0 ≤ exterior p q a c s :=
  add_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity)

theorem gauge_nn (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (x c : Space)
    (s : Finset (Fin n)) : 0 ≤ gauge p q a x c s :=
  add_nonneg (add_nonneg (div_nonneg (load_nonneg ..) (by positivity))
    (div_nonneg (carry_nonneg ..) (by positivity))) (outer_nn ..)

def shift (p : Fin n → Space) (a : Plan n l) (s : Finset (Fin n)) (j : Fin l) :=
  if a.left j ∈ s ∧ a.right j ∈ s then p (a.right j) - p (a.left j) else 0

def vector (p : Fin n → Space) (a : Plan n l) (s : Finset (Fin n)) :=
  ∑ j ∈ inner a s, a.strength j • shift p a s j

theorem size (p : Fin n → Space) (a : Plan n l) (s : Finset (Fin n)) :
    ‖vector p a s‖ ≤ carry p a s := by
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  rw [norm_smul,Real.norm_eq_abs,shift]
  split
  · rw [← dist_eq_norm,dist_comm]
  rw [norm_zero,mul_zero]
  positivity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Space → E} {d : ℕ} {C : ℝ}

structure Bounds (K : Space → E) (d : ℕ) (C : ℝ) : Prop where
  one : 1 ≤ C
  value : ∀ {r}, 0 < r → ∀ z : Space, r ≤ ‖z‖ → ‖K z‖ ≤ C / r^d
  difference : ∀ {r}, 0 < r → ∀ x y : Space, r ≤ ‖x‖ → r ≤ ‖y‖ →
    ‖K x - K y‖ ≤ C * ‖x-y‖ / r^(d+1)
  derivative : ∀ {r}, 0 < r → ∀ z : Space, r ≤ ‖z‖ → ‖fderiv ℝ K z‖ ≤ C / r^(d+1)
  linearize : ∀ {r ε}, 0 < r → 0 ≤ ε → 32*ε ≤ 1 →
    ∀ z x y : Space, ‖z‖ = r → ‖x-z‖ ≤ 16*ε*r → ‖y-z‖ ≤ 16*ε*r →
    ‖K x-K y-fderiv ℝ K z (x-y)‖ ≤ C*ε*‖x-y‖ / r^(d+1)

theorem enlarge {B : ℝ} (h : Bounds K d C) (le : C ≤ B) : Bounds K d B := by
  refine ⟨h.one.trans le,?_,?_,?_,?_⟩
  · intro r rp z hz
    exact (h.value rp z hz).trans (div_le_div_of_nonneg_right le (by positivity))
  · intro r rp x y hx hy
    exact (h.difference rp x y hx hy).trans (by gcongr)
  · intro r rp z hz
    exact (h.derivative rp z hz).trans (div_le_div_of_nonneg_right le (by positivity))
  intro r ε rp ep small z x y hz hx hy
  exact (h.linearize rp ep small z x y hz hx hy).trans (by gcongr)

theorem bounds [CompleteSpace E] (rad : Radial K d) : ∃ C, Bounds K d C := by
  obtain ⟨A,ap,ha⟩ := radial_bound rad
  obtain ⟨B,_,hb⟩ := RayMomentRate.pair rad
  obtain ⟨D,_,hd⟩ := radial_bound (radial_deriv rad)
  obtain ⟨F,_,hf⟩ := RayMomentTaylor.uniform rad
  let C := max (max A B) (max D F)
  have a : A ≤ C := le_max_of_le_left (le_max_left ..)
  have b : B ≤ C := le_max_of_le_left (le_max_right ..)
  have c : D ≤ C := le_max_of_le_right (le_max_left ..)
  have f : F ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨C,ap.trans a,?_,?_,?_,?_⟩
  · intro r rp z hz
    exact RayMomentRate.shrink (fun u h => (ha u h).trans a) rp hz
  · intro r rp x y hx hy
    exact (hb _ rp _ _ hx hy).trans (by gcongr)
  · intro r rp z hz
    exact RayMomentRate.shrink (fun u h => (hd u h).trans c) rp hz
  intro r ε rp ep small z x y hz hx hy
  exact (hf _ _ rp ep small z x y hz hx hy).trans (by gcongr)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentBase
