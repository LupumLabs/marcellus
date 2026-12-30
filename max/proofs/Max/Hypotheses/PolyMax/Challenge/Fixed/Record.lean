import Max.Hypotheses.PolyMax.Challenge.Mountain

/-! # Extremal counts at a prescribed real charge vector

Keep the whole vector fixed, including its total. Regularity together
with a nonzero monopole or dipole makes the count locally constant.
The maximum also bounds isolated points in singular configurations.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Filter Topology Set Path

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

structure Admissible (p : Fin n → Space) (q : Fin n → ℝ) : Prop where
  inj : Function.Injective p
  active : ∀ i, q i ≠ 0
  far : ∑ i, q i ≠ 0 ∨ ∑ i, q i • p i ≠ 0

structure Realizes (p : Fin n → Space) (q : Fin n → ℝ) (k : ℕ) : Prop
    extends Admissible p q, AtCount (p,q) k

def baseline (q : Fin n → ℝ) := if ∑ i, q i = 0 then n-2 else n-1

private def counts (q : Fin n → ℝ) :=
  {k | ∃ a : Fin n → Space, Function.Injective a ∧ (isolatedLocus a q).ncard = k}

def record (q : Fin n → ℝ) := sSup (counts q)

private theorem nonempty (q : Fin n → ℝ) : (counts q).Nonempty := by
  let a (i : Fin n) := EuclideanSpace.single (0 : Fin 3) (i.val : ℝ)
  have inj : Function.Injective a := by
    intro i j h
    apply Fin.ext
    simpa [a] using congrArg (fun v : Space => v 0) h
  exact ⟨_,a,inj,rfl⟩

private theorem bounded (q : Fin n → ℝ) : BddAbove (counts q) := by
  refine ⟨8^(3+n),?_⟩
  rintro _ ⟨a,_,rfl⟩
  simpa only [Fintype.card_fin] using (isolated_equilibria_finite a q).2

theorem record_le (hq : ∀ i, q i ≠ 0) : record q ≤ maxCount n := by
  obtain ⟨a,ha,eq⟩ := Nat.sSup_mem (nonempty q) (bounded q)
  have h := isolated_le_maxCount ha hq
  rwa [← (isolated_equilibria_finite a q).1.cast_ncard_eq,ENat.coe_le_coe,eq] at h

theorem isolated_le (hp : Function.Injective p) (q : Fin n → ℝ) :
    (isolatedLocus p q).encard ≤ record q := by
  rw [← (isolated_equilibria_finite p q).1.cast_ncard_eq,ENat.coe_le_coe]
  exact le_csSup (bounded q) ⟨p,hp,rfl⟩

theorem regular_le (hp : Function.Injective p)
    (h : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    (equilibria q p).encard ≤ record q :=
  (encard_mono (le_isolated _ (fun _ hx =>
    mem_nondegenerate_iff.mpr (h _ (mem_iff.mp hx))))).trans (isolated_le hp q)

/-- The extremum with exactly these strengths has a rational, fully
regular representative with nonzero dipole, even for neutral charges. -/
theorem maximum (hn : 0 < n) (hq : ∀ i, q i ≠ 0) :
    ∃ a, Realizes a q (record q) ∧ RationalSites a ∧ RegularPosition a q := by
  obtain ⟨p,hp,eq⟩ := Nat.sSup_mem (nonempty q) (bounded q)
  letI := (isolated_equilibria_finite p q).1.fintype
  let e := (Fintype.equivFinOfCardEq (fintypeCard_eq_ncard (isolatedLocus p q))).symm
  obtain ⟨a,ha,gp,rat,dip,reg,y,inj,roots⟩ := rational_sites hn hp hq e.toEmbedding
  have card : (equilibria q a).encard = record q := by
    refine le_antisymm (regular_le ha reg) ?_
    have h := encard_of_injection (inj.comp e.symm.injective) (T := equilibria q a)
      fun i => mem_iff.mpr (roots (e.symm i)).1
    rwa [← (isolated_equilibria_finite p q).1.cast_ncard_eq,eq] at h
  exact ⟨a,⟨⟨ha,hq,.inr dip⟩,reg,card⟩,rat,.of_regular ha hq gp dip reg⟩

theorem Admissible.size (h : Admissible p q) : 0 < n := by
  by_contra! fail
  have := Nat.eq_zero_of_le_zero fail
  subst n
  simpa using h.far

theorem Realizes.size_eq (h : Realizes p q k) : {x | Equilibrium p q x}.ncard = k := by
  rw [show {x | Equilibrium p q x} = equilibria q p from Set.ext fun _ => mem_iff.symm,
    ncard,h.count,ENat.toNat_coe]

theorem Realizes.lower (h : Realizes p q k) : baseline q ≤ k := by
  rw [← h.size_eq,baseline]
  split_ifs with net
  · exact neutral_lower h.inj h.active net (h.far.resolve_left (not_not.mpr net)) h.reg
  exact Mountain.nonneutral h.inj h.active net h.reg

theorem Realizes.upper (h : Realizes p q k) : k ≤ record q :=
  ENat.coe_le_coe.mp (h.count.ge.trans (regular_le h.inj h.reg))

theorem Realizes.parity (h : Realizes p q k) : k%2 = baseline q%2 := by
  obtain ⟨S,all,par⟩ := parity_of_far h.inj h.active h.far h.reg
  have eq := h.count
  change (equilibria q p).encard = k at eq
  rw [← all,encard_coe_eq_coe_finsetCard,Nat.cast_inj] at eq
  have hn := h.toAdmissible.size
  unfold baseline
  split_ifs at * with net
  · have hn' : 2 ≤ n := by
      by_contra! low
      obtain rfl : n = 1 := by omega
      exact h.active 0 (by simpa using net)
    omega
  omega

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
