import Max.Hypotheses.PolyMax.Challenge.Fixed.Generic

/-! # One arithmetic progression with prescribed, possibly irrational strengths

The integer data are positions and velocities. The charges never change,
even under the final dilation.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Filter Topology Set Path

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p a b : Fin n → Space} {q : Fin n → ℝ} {K : ℕ → ℕ}

theorem Realizes.scale (h : Realizes p q k) {s : ℝ} (pos : 0 < s) :
    Realizes (s • p) q k := by
  refine ⟨⟨(smul_right_injective Space pos.ne').comp h.inj,h.active,?_⟩,?_⟩
  · refine h.far.imp_right fun dip => ?_
    have eq : ∑ i, q i • (s • p) i = s • ∑ i, q i • p i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm (q i) s (p i)
    rw [eq]
    exact smul_ne_zero pos.ne' dip
  simpa only [one_smul] using h.toAtCount.scale pos one_ne_zero

private theorem stable {l : ℕ}
    (hits : ∀ j : ℕ, Realizes (a + (j:ℝ) • b) q (K j))
    (last : Realizes b q l) (tail : ∀ᶠ j in atTop, K j = l) :
    ∀ᶠ z in 𝓝 (a,b), (∀ j : ℕ, Realizes (z.1 + (j:ℝ) • z.2) q (K j)) ∧
      Realizes z.2 q l := by
  have h := stable_samples (u := ()) (fun _ p k => Realizes p q k)
    (fun {v p i} r => (continuous_fst.tendsto (p,v)).eventually r.near)
    (fun pos r => r.scale pos) hits last tail
  exact ((continuous_const.prodMk continuous_id).tendsto (a,b)).eventually h

/-- One progression from a given realization to the sharp minimum. Its
velocity array realizes the minimum as well. -/
theorem progression_to_minimum (h : Realizes p q k) (sep : Separated q) :
    ∃ (A B : Fin n → Fin 3 → ℤ) (K : ℕ → ℕ), Walk (baseline q + 1) k (baseline q) K ∧
      (RegularPosition (latticeSite ∘ B) q ∧ Realizes (latticeSite ∘ B) q (baseline q)) ∧
      ∀ j : ℕ, RegularPosition (latticeSite ∘ progression A B j) q ∧
        Realizes (latticeSite ∘ progression A B j) q (K j) := by
  letI : NeZero n := ⟨h.toAdmissible.size.ne'⟩
  obtain ⟨c,f,line,along,through⟩ := descend h sep
  obtain ⟨a,b,K,walk,hits,last⟩ := along.ray line (fun p i => Realizes p q i)
    (fun t ht _ r => ⟨through t ht,r⟩) (fun pos r => r.scale pos)
  obtain ⟨u,v,⟨steps,finish⟩,ru,rv,gp,each⟩ := rational_ray
    (P := fun u v => (∀ j : ℕ, Realizes (u + (j:ℝ) • v) q (K j)) ∧
      Realizes v q (baseline q)) h.active (stable hits last walk.finish)
  obtain ⟨s,A,B,pos,vel,sample⟩ := common_unit ru rv
  have scale {p} (hp : RegularPosition p q) : RegularPosition (s • p) q := by
    simpa only [one_smul] using hp.smul pos zero_lt_one
  refine ⟨A,B,K,walk,?_,fun j => ?_⟩
  · rw [vel]
    exact ⟨scale gp,finish.scale pos⟩
  rw [sample]
  exact ⟨scale (each j),(steps j).scale pos⟩

/-- For integer strengths there are rational isolation boxes at every
step, certifying the corresponding lower bound with no change of units. -/
theorem certified {u : Fin n → ℤ} (eq : (fun i => (u i : ℝ)) = q)
    {A : Fin n → Fin 3 → ℤ}
    (r : Realizes (latticeSite ∘ A) q k) :
    ∃ C : Certificate n k, C.Valid ∧ C.sites = A ∧ C.charges = u := by
  subst q
  exact Gluing.valid_at r.toAdmissible.size r.inj r.active r.reg r.count

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
