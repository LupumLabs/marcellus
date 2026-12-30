import Max.Hypotheses.PolyMax.Axial
import Max.Hypotheses.PolyMax.Challenge.Gluing.Integer
import Max.Hypotheses.PolyMax.Five
import Max.Hypotheses.PolyMax.Index

/-! # Arithmetic progressions of exact positive counts

The five-site example supplies at least 24 regular roots. A single
globally regular perturbation fixes an even count d ≥ 24. Copies of this
block and the two-site block give every count d k + r at 4 k + r + 1 sites.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {n k : ℕ}

private theorem positive_sample [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
    (hp : Function.Injective p) (hq : ∀ i, 0 < q i)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ s : Finset Space, (∀ x, x ∈ s ↔ Equilibrium p q x) ∧
      (∃ j, s.card = n - 1 + 2*j) ∧ ∃ A : Sample n s.card, A.Positive := by
  obtain ⟨s,all,card⟩ := Index.positive_count hp hq reg
  have eq : {x | Equilibrium p q x} = s := Set.ext fun x => (all x).symm
  have net : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty
  exact ⟨s,all,⟨_,card⟩,⟨p,q,hp,fun i => (hq i).ne',net.ne',reg,by rw [eq,ncard_coe_finset]⟩,hq⟩

private theorem small (hn : 0 < n) (le : n ≤ 2) :
    ∃ A : Sample n (n-1), A.Positive := by
  letI : NeZero n := ⟨hn.ne'⟩
  let q : Fin n → ℝ := fun _ => 1
  obtain ⟨p,gp,_⟩ := (frequently_rational_position (q := q) 0 (fun _ => one_ne_zero)).exists
  obtain ⟨s,all,⟨j,card⟩,sample⟩ := positive_sample gp.injective
    (q := q) (fun _ => one_pos) gp.nondegenerate
  have col : Collinear ℝ (range p) := by
    interval_cases n
    · refine (collinear_pair ℝ (p 0) (p 0)).subset ?_
      rintro _ ⟨i,rfl⟩
      fin_cases i
      simp
    · refine (collinear_pair ℝ (p 0) (p 1)).subset ?_
      rintro _ ⟨i,rfl⟩
      fin_cases i <;> simp
  have upper := collinear_isolated_bound hn gp.injective gp.active col s (by
    intro x hx
    have reg := gp.nondegenerate x ((all x).mp hx)
    exact ⟨reg.1,reg.isolated.mono fun _ h eq => h eq.2⟩)
  have eq : s.card = n-1 := by
    interval_cases n <;> norm_num at upper ⊢ <;> omega
  rwa [← eq]

/-- The baseline n−1 can be realized by a globally regular positive array. -/
theorem baseline (k : ℕ) : ∃ A : Sample (k+1) k, A.Positive := by
  induction k with
  | zero => exact small (by decide : 0 < 1) (by decide)
  | succ k ih =>
    obtain ⟨A,ha⟩ := ih
    obtain ⟨B,hb⟩ := small (by decide : 0 < 2) (by decide)
    obtain ⟨C,hc⟩ := A.glue B
    exact ⟨C,hc ha hb⟩

private theorem five : ∃ d : ℕ, 24 ≤ d ∧ Even d ∧ ∃ A : Sample 5 d, A.Positive := by
  obtain ⟨u,_,_,inj,reg,y,hy,roots⟩ :=
    Five.nearby_all_regular 0 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨s,all,⟨j,card⟩,sample⟩ := positive_sample inj Five.positive_strengths reg
  have sub : range y ⊆ (s : Set Space) := range_subset_iff.mpr fun i => (all _).mpr (roots i).1
  have le := ncard_le_ncard sub
  rw [ncard_range_of_injective hy, Nat.card_fin, ncard_coe_finset] at le
  exact ⟨s.card,le,⟨j+2,by omega⟩,sample⟩

/-- All arithmetic progressions are obtained from one fixed initial block.
At fixed n, choose any k with 4k ≤ n−1 and put r = n−1−4k. -/
theorem positive_progression :
    ∃ d : ℕ, 24 ≤ d ∧ Even d ∧ ∀ k r h : ℕ,
      ∃ C : Certificate (4*k+r+1) (d*k+r), Exact h C ∧ ∀ i, 0 < charges C i := by
  obtain ⟨d,large,even,A,ha⟩ := five
  refine ⟨d,large,even,?_⟩
  intro k r h
  have blocks : ∃ D : Sample (4*k+r+1) (d*k+r), D.Positive := by
    induction k with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add]
      exact baseline r
    | succ k ih =>
      obtain ⟨B,hb⟩ := ih
      obtain ⟨D,hd⟩ := B.glue A
      rw [show 4*(k+1)+r+1 = (4*k+r+1)+5-1 by omega,
        show d*(k+1)+r = d*k+r+d by ring]
      exact ⟨D,hd hb ha⟩
  obtain ⟨D,hd⟩ := blocks
  obtain ⟨C,ok,sign⟩ := D.integer h
  exact ⟨C,ok,fun i => pos_of_mul_pos_left (sign i) (hd i).le⟩

/-- The linear lower bound is attained or exceeded with every strength
positive. The certificate is for the exact number of equilibria. -/
theorem positive_linear (h : ℕ) (hn : 0 < n) :
    ∃ K : ℕ, n-1 + 20*((n-1)/4) ≤ K ∧
      ∃ C : Certificate n K, Exact h C ∧ ∀ i, 0 < charges C i := by
  obtain ⟨d,large,_,all⟩ := positive_progression
  have data := all ((n-1)/4) ((n-1)%4) h
  rw [show 4*((n-1)/4) + (n-1)%4 + 1 = n by omega] at data
  exact ⟨_,by have := Nat.mul_le_mul_right ((n-1)/4) large; omega,data⟩

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
