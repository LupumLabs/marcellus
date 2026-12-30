import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetCost
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentLattice

/-! # From common first-n tests to occupied radial bands

A row may borrow a neighbouring centre. It suffices that rη is at
least the row's nearest-source gap divided by 2^D, and that the row
is within rη/48 of the certified centre. Grouping dyadic bands by
nearest site and taking an ordinary spatial grid gives an explicit
charge proportional to the number of occupied radial scales.
No absolute lower bound for a signed response enters here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetCover

open Electrostatics LiftProject SplitScale HeightAdaptiveJetCost
open HeightMomentBox HeightAnnulusBands Finset

set_option autoImplicit false
noncomputable section

variable {n D t J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {T : Finset Space} {δ : ℝ}

def Ready (p : Fin n → Space) (q : Fin n → ℝ) (D : ℕ) (x : Space) : Prop :=
  ∃ z : Packet p q, 48 * dist z.centre x ≤ z.scale*z.axial ∧
    gap p x ≤ 2^D*(z.scale*z.axial)

def depth (D : ℕ) := D - 16

theorem fits (z : Packet p q) (close : 48 * dist z.centre x ≤ z.scale*z.axial)
    (room : gap p x ≤ 2^D*(z.scale*z.axial)) (small : near p x (depth D) 2 y) :
    z.covers 0 y := by
  apply (ordinary ..).mpr
  have cmp := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(depth D+20))).mp small
  have bound := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by unfold depth; omega : D+4 ≤ depth D+20)
  have aux := (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 2^2*dist x y)).trans
    (cmp.trans room)
  rw [pow_add] at aux
  have pay : 64*dist x y ≤ z.scale*z.axial := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^D)).mp
    linarith only [aux]
  linarith only [pay,close,dist_triangle z.centre x y,dist_nonneg (x := x) (y := y)]

theorem boxes (base : Nat.clog 2 n ≤ t)
    (roots : ∀ x ∈ T, Equilibrium p q x) (ready : ∀ x ∈ T, Ready p q D x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^precision n t * |relative p q x|) :
    ∀ x ∈ T, ∀ U ⊆ T, (∀ y ∈ U, near p x (depth D) 2 y) →
      U.card ≤ (2*n)^2 * lists 0 t := by
  intro x hx U sub small
  obtain ⟨z,close,room⟩ := ready x hx
  exact (cost z.valid (fun y hy => roots y (sub hy))
    (fun y hy => fits z close room (small y hy)) (fun y hy => low y (sub hy))
    base (Nat.zero_le t)).trans (Nat.mul_le_mul_right _ z.limit)

def weight (n J D : ℕ) := n * (J+1) * 2^(3*(depth D+25)) * (2*n)^2

theorem bands (base : Nat.clog 2 n ≤ t)
    (roots : ∀ x ∈ T, Equilibrium p q x) (ready : ∀ x ∈ T, Ready p q D x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^precision n t * |relative p q x|)
    (pos : 0 < δ) (spread : ∀ x ∈ T, δ ≤ gap p x ∧ gap p x ≤ 2^J*δ) :
    T.card ≤ weight n J D * lists 0 t := by
  let R (j : Fin (J+1)) := 2^j.val*δ
  let key := (Fin n × Fin (J+1)) × HeightMomentGrid.Grid (depth D) 2
  let tag (i : key) (x : Space) := R i.1.2 ≤ gap p x ∧
    HeightMomentGrid.box (p i.1.1) (R i.1.2) i.2 x
  have rp (j) : 0 < R j := by unfold R; positivity
  have hit (x) (hx : x ∈ T) : ∃ i, tag i x := by
    obtain ⟨j,hj,hi⟩ := choose pos (spread x hx).1 (spread x hx).2
    obtain ⟨i,_,eq⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (p i)
    have dist : dist x (p i) < 2*R j := (show gap p x = dist x (p i) from eq) ▸ hi
    obtain ⟨w,hw⟩ := HeightMomentGrid.find (depth D) 2 (rp j) dist
    exact ⟨((i,j),w),hj,hw⟩
  have per (i) (U) (sub : U ⊆ T) (all : ∀ x ∈ U, tag i x) :
      U.card ≤ (2*n)^2 * lists 0 t := by
    rcases U.eq_empty_or_nonempty with eq|⟨x,hx⟩
    · simp [eq]
    exact boxes base roots ready low x (sub hx) U sub fun y hy =>
      HeightMomentGrid.close (rp _) (all x hx).2 (all y hy).2 (all x hx).1
  apply (HeightAnnulusBands.cover tag hit per).trans_eq
  simp only [key,HeightMomentGrid.Grid,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    weight,← pow_mul,Nat.mul_assoc,Nat.mul_comm (depth D+2+23) 3]

omit [NeZero n] in
theorem bill (n h D : ℕ) : weight n (4*h+6) D ≤
    2^(3*Nat.clog 2 n+Nat.clog 2 h+3*depth D+81) := by
  have a := Nat.le_pow_clog (by decide : 1 < 2) n
  have b : 4*h+6+1 ≤ 2^(Nat.clog 2 h+4) := by
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) h
    have := Nat.two_pow_pos (Nat.clog 2 h)
    omega
  have c : (2*n)^2 ≤ (2^(1+Nat.clog 2 n))^2 :=
    Nat.pow_le_pow_left (by rw [pow_add,pow_one]; exact Nat.mul_le_mul_left _ a) 2
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)) c).trans_eq
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  congr 1
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetCover
