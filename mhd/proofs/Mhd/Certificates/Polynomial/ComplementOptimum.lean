import Mhd.Certificates.Polynomial.ComplementRule

/-!
# Weighted complementarity and rigidity

The minimum weighted variation of a complementary polynomial is attained
with a full set of live zeros. Every minimizer forces signed contacts of
the same unique extremal polynomial, also for zero sample tolerances.
-/

namespace Mhd.Certificates.Polynomial.SignedMoments.Exchange
noncomputable section

open Finset _root_.Polynomial

variable {ι : Type*} [Fintype ι] {x a w c : ι → ℝ} {d r : ℕ} {p q : ℝ[X]}

/-- The exact gap is the sum of the signed deficits at the live nodes. -/
theorem moments_contact_iff (hw : Moments d x w) (hp : p.natDegree ≤ d)
    (hb : ∀ i, |p.eval (x i)| ≤ c i) :
    p.eval 1 = ∑ i, |w i| * c i ↔ ∀ i, w i * p.eval (x i) = |w i| * c i := by
  have h (i : ι) (_ : i ∈ univ) : w i * p.eval (x i) ≤ |w i| * c i := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  rw [← reproduce_polynomial hw (Nat.lt_succ_of_le hp),sum_eq_sum_iff_of_le h]
  simp only [mem_univ,forall_const]

/-- Equality at the same signed rule forces equality as polynomials. -/
theorem moments_rigidity (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hw : Moments d x w) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hb : ∀ i, |p.eval (x i)| ≤ c i) (hb' : ∀ i, |q.eval (x i)| ≤ c i)
    (he : p.eval 1 = ∑ i, |w i| * c i) (he' : q.eval 1 = p.eval 1) : q = p := by
  let s := univ.filter fun i => w i ≠ 0
  have hs : d+1 ≤ s.card := support_lower_bound h1 hw
  have hlt (f : ℝ[X]) (hf : f.natDegree ≤ d) : f.degree < ↑s.card :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (show f.natDegree < s.card by omega))
  refine eq_of_degrees_lt_of_eval_index_eq _ hx.injOn (hlt q hq) (hlt p hp) fun i hi => ?_
  exact mul_left_cancel₀ (mem_filter.mp hi).2
    (((moments_contact_iff hw hq hb').mp (he'.trans he) i).trans
      ((moments_contact_iff hw hp hb).mp he i).symm)

/-- For arbitrary nonnegative sample caps the optimal target value is
the minimum weighted complementary mass. A minimizer has exactly r
live zeros. The extremizer is unique even when the optimum is zero. -/
theorem complement_minimax (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hn : d+r+1 = Fintype.card ι) (ha : Moments (d+r) x a) (hc : ∀ i, 0 ≤ c i) :
    ∃ p q : ℝ[X], p.natDegree ≤ d ∧ (∀ i, |p.eval (x i)| ≤ c i) ∧
      q.natDegree ≤ r ∧ q.eval 1 = 1 ∧ (univ.filter fun i => q.eval (x i) = 0).card = r ∧
      p.eval 1 = ∑ i, |a i * q.eval (x i)| * c i ∧
      (∀ f : ℝ[X], f.natDegree ≤ d → (∀ i, |f.eval (x i)| ≤ c i) →
        f.eval 1 ≤ p.eval 1 ∧ (f.eval 1 = p.eval 1 → f = p)) ∧
      (∀ g : ℝ[X], g.natDegree ≤ r → g.eval 1 = 1 →
        p.eval 1 ≤ ∑ i, |a i * g.eval (x i)| * c i) ∧
      ∀ η, (∃ b : Coeff d, Fits x c b η) ↔ 1 ≤ p.eval 1 * η := by
  classical
  obtain ⟨s,_,hs,hf⟩ := minimum_on_subset hx h1 hc
    (show d+1 ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  have hw := rule_moments hx hs
  obtain ⟨q,⟨hq,hq1,he⟩,_⟩ := (moments_iff_complement hx h1 hn ha).mp hw
  let p := profile x c s
  have hp : p.natDegree ≤ d := Nat.le_of_lt_succ (profile_natDegree hx hs)
  have hb (i) : |p.eval (x i)| ≤ c i := hf i (mem_univ _)
  have hval : p.eval 1 = ∑ i, |rule x s i| * c i := by rw [rule_cost,profile_target]
  refine ⟨p,q,hp,hb,hq,hq1,?_,?_,?_,?_,?_⟩
  · have hz : (univ.filter fun i => q.eval (x i) = 0) = sᶜ := by
      ext i
      have e : rule x s i = 0 ↔ i ∉ s := by simp [rule, weight_ne_zero hx h1]
      rw [he,mul_eq_zero,or_iff_right (full_rule_ne_zero h1 hn ha i)] at e
      simp [e]
    rw [hz,card_compl,hs]
    omega
  · simpa only [he] using hval
  · intro f hd h
    refine ⟨?_,moments_rigidity hx h1 hw hp hd hb h hval⟩
    rw [profile_target]
    exact weighted_bound hx (degree_le_natDegree.trans_lt (by
      rw [hs]; exact_mod_cast Nat.lt_succ_of_le hd)) (fun i _ => h i)
  · intro g hd hg
    rw [← reproduce_polynomial (complement_moments ha hd hg) (Nat.lt_succ_of_le hp)]
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  intro η
  rw [profile_target]
  exact fits_iff hx hc hs hb η

end
end Mhd.Certificates.Polynomial.SignedMoments.Exchange
