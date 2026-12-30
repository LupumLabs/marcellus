import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBarrier
import Max.Hypotheses.PolyMax.Conditioned.Components

/-! # Components containing actual singular positions on a charge line

The set of simultaneous small force and determinant defects is tested
on each distance patch by one polynomial. Its positive set contains
the exact singular positions and stays in the tube. Thus the number
of occupied components costs only cubic precision, with no separation
or regularity assumptions on the singular positions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTube

open Set Conditioned Packing.Charts Parabolic EventModel EventZeros EventBarrier

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {c : Chart Space} {T : Finset Space}

def tube (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) :=
  {x | (∀ j, x ≠ p j) ∧ EventSize.Small p q i x (exactInput p x) (tol L)}

def cell (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) :=
  connectedComponentIn (tube p q i L)

theorem inside {x : Space} (h : Vanishing p q i x) (L : ℕ) : x ∈ tube p q i L := by
  have nn : 0 ≤ mass p q i x (exactInput p x) := Finset.sum_nonneg fun j _ => by
    unfold massTerm r2 exactInput
    positivity
  refine ⟨h.1,fun a => ?_,?_⟩
  · rw [h.2.1 a,abs_zero]
    unfold tol
    positivity
  rw [h.2.2,abs_zero]
  unfold tol
  positivity

theorem patch (u : Patch) (live : q i ≠ 0) (domain : ∀ x ∈ u.region c, Domain p c x)
    (mem : ∀ x ∈ T, x ∈ u.region c) (zero : ∀ x ∈ T, Vanishing p q i x)
    (sep : InjOn (cell p q i L) (T : Set Space)) :
    T.card ≤ (EventCount.cost (L+28)+4)^3 := by
  obtain ⟨Q,deg,test⟩ := EventTrial.test c p q i (tol L/16) (L+28)
  let U := point c.center ⁻¹' u.region c ∩ {z | 0 < MvPolynomial.eval z Q}
  have sub : point c.center '' U ⊆ tube p q i L := by
    rintro _ ⟨z,⟨hz,pass⟩,rfl⟩
    have h := domain _ hz
    obtain ⟨w,near,link⟩ := test z h
    have low := EventStability.contain (budget L) live h.away near (link.mp pass)
    rw [show 16 * (tol L/16) = tol L by ring] at low
    exact ⟨h.away,low⟩
  choose z eq using fun x : T => Parabolic.surjective c.center x.val
  have hit (x : T) : point c.center (z x) ∈ u.region c := eq x ▸ mem _ x.property
  have pass (x : T) : 0 < MvPolynomial.eval (z x) Q := by
    obtain ⟨w,near,link⟩ := test (z x) (domain _ (hit x))
    exact link.mpr (EventStability.hit (budget L) live (eq x ▸ zero _ x.property) near)
  have hu (x : T) : z x ∈ U := ⟨hit x,pass x⟩
  suffices Function.Injective (fun x : T => connectedComponentIn U (z x)) by
    simpa [EventCount.cost] using u.count c deg hit pass this
  intro x y e
  have hy : z y ∈ connectedComponentIn U (z x) := by
    rw [show connectedComponentIn U (z x) = connectedComponentIn U (z y) from e]
    exact mem_connectedComponentIn (hu y)
  have h := connectedComponentIn_mono _ sub
    ((Parabolic.continuous c.center).mapsTo_connectedComponentIn (hu x) hy)
  rw [eq x,eq y] at h
  exact Subtype.ext (sep x.property y.property (connectedComponentIn_eq h))

theorem separated :
    ∃ C : ℕ, ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {L : ℕ},
      q i ≠ 0 → ∀ T : Finset Space, (∀ x ∈ T, Vanishing p q i x) →
      InjOn (cell p q i L) (T : Set Space) → T.card ≤ C*n*(L+1)^3 := by
  classical
  obtain ⟨M,cover⟩ := patches
  refine ⟨31*M*752000^3,?_⟩
  intro n p q i L live T zero sep
  let d := EventCount.cost (L+28)+4
  calc
    T.card ≤ 31*n*(M*d^3) := by
      apply count_sites (Nat.zero_lt_of_lt i.isLt) p (fun x hx => (zero x hx).1)
      intro c U sub fit
      obtain ⟨A,size,all,good⟩ := cover p c U fit
      let W (u : Patch) := U.filter (· ∈ u.region c)
      have inc : U ⊆ A.biUnion W := by
        intro y hy
        obtain ⟨u,hu,hy'⟩ := all _ hy
        exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hy,hy'⟩⟩
      have each (u : Patch) (hu : u ∈ A) : (W u).card ≤ d^3 := by
        have st : W u ⊆ T := (Finset.filter_subset _ U).trans sub
        exact patch u live (fun _ h => (good u hu _ h).1)
          (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => zero _ (st h)) (sep.mono st)
      have bd := (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum each))
      rw [Finset.sum_const,smul_eq_mul] at bd
      exact bd.trans (Nat.mul_le_mul_right _ size)
    _ ≤ 31*n*(M*(752000*(L+1))^3) := by
      have small : d ≤ 752000*(L+1) := by unfold d EventCount.cost; omega
      gcongr
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTube
