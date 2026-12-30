import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCore

/-! # Synchronizing signs without paying for the squared function

Consider any two rational choices of the same squared values at the
occupied observations. The product of the difference and the sum
after clearing denominators has degree at most four times the common
rational degree. The squared function itself can be arbitrary. On a
retained irreducible component one sign works at all observations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSigns

open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusCore
open HeightApolloniusFactors HeightApolloniusCoprime MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {S : Set Space} {r B : ℕ} {A : Poly} {f g : Space → ℝ}

def Choice (S : Set Space) (r : ℕ) (f : Space → ℝ) :=
  ∃ P Q : Poly, P.totalDegree ≤ r ∧ Q.totalDegree ≤ r ∧
    ∀ x ∈ S, read x Q ≠ 0 ∧ read x P = read x Q * f x

def Pair (S : Set Space) (f g : Space → ℝ) :=
  EqOn f g S ∨ ∀ x ∈ S, f x = -g x

theorem comparison (a : Choice S r f) (b : Choice S r g) (same : ∀ x ∈ S, f x ^ 2 = g x ^ 2) :
    ∃ R : Poly, R.totalDegree ≤ 4*r ∧ (∀ x ∈ S, read x R = 0) ∧
      (R = 0 → Pair S f g) ∧
      ∀ A : Poly, Irreducible A → A ∣ R → Pair (S ∩ zeroSet A) f g := by
  obtain ⟨P,Q,dp,dq,p⟩ := a
  obtain ⟨U,V,du,dv,u⟩ := b
  let L := P*V - Q*U
  let H := P*V + Q*U
  have l (x) (hx : x ∈ S) :
      read x L = (read x Q * read x V) * (f x - g x) := by
    rw [show L = _ from rfl,map_sub,map_mul,map_mul,(p _ hx).2,(u _ hx).2]
    ring
  have h (x) (hx : x ∈ S) :
      read x H = (read x Q * read x V) * (f x + g x) := by
    rw [show H = _ from rfl,map_add,map_mul,map_mul,(p _ hx).2,(u _ hx).2]
    ring
  have ne (x) (hx : x ∈ S) := mul_ne_zero (p x hx).1 (u x hx).1
  have pair (T : Set Space) (sub : T ⊆ S)
      (z : T ⊆ zeroSet L ∨ T ⊆ zeroSet H) : Pair T f g := by
    rcases z with z | z
    · left
      intro x hx
      have e : read x L = 0 := z hx
      rw [l _ (sub hx)] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (ne _ (sub hx)))
    right
    intro x hx
    have e : read x H = 0 := z hx
    rw [h _ (sub hx)] at e
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left (ne _ (sub hx)))
  refine ⟨L*H,?_,?_,?_,?_⟩
  · have left := (totalDegree_mul ..).trans (Nat.add_le_add dp dv)
    have right := (totalDegree_mul ..).trans (Nat.add_le_add dq du)
    have dl := (totalDegree_sub ..).trans (max_le left right)
    have dh := (totalDegree_add ..).trans (max_le left right)
    exact (totalDegree_mul ..).trans ((Nat.add_le_add dl dh).trans (by omega))
  · intro x hx
    rw [map_mul,l x hx,h x hx]
    linear_combination (read x Q * read x V)^2 * same x hx
  · intro eq
    apply pair S (Subset.refl _)
    rcases mul_eq_zero.mp eq with e | e
    · exact Or.inl fun x _ => by change read x L = 0; rw [e,map_zero]
    exact Or.inr fun x _ => by change read x H = 0; rw [e,map_zero]
  intro D ir dvd
  have imp {J : Poly} (div : D ∣ J) : S ∩ zeroSet D ⊆ zeroSet J := by
    obtain ⟨V,e⟩ := div
    intro x hx
    change read x J = 0
    rw [e,map_mul,show read x D = 0 from hx.2,zero_mul]
  exact pair _ inter_subset_left ((ir.prime.dvd_or_dvd dvd).imp imp imp)

theorem component (c : Core S (4*r) B A) (a : Choice S r f) (b : Choice S r g)
    (same : ∀ x ∈ S, f x ^ 2 = g x ^ 2) : Pair (S ∩ zeroSet A) f g := by
  obtain ⟨R,deg,h,_,force⟩ := comparison a b same
  refine force A c.irr (c.test R deg (c.many.trans_le (encard_mono ?_)))
  exact fun x hx => ⟨⟨hx.1,hx.2.1⟩,h _ hx.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSigns
