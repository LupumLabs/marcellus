import Max.Hypotheses.PolyMax.Challenge.Density
import Max.Hypotheses.PolyMax.Challenge.Gluing.Sample
import Max.Hypotheses.PolyMax.Challenge.Stability

/-! # Exact integer representatives of regular counts -/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology Set Realization

set_option autoImplicit false
noncomputable section

variable {n k : ℕ}

/-- The certificate itself verifies a lower bound. Global regularity and
the equality for the full count are proved separately. -/
structure Exact (h : ℕ) (C : Certificate n k) : Prop where
  valid : C.Valid
  position : RegularPosition (sites C) (charges C)
  sums : DistinctSums h (charges C)
  net : ∑ j, charges C j ≠ 0
  count : (equilibria (charges C) (sites C)).encard = k

theorem Sample.of_exact {h : ℕ} {C : Certificate n k} (exactC : Exact h C) :
    ∃ A : Sample n k, A.p = sites C ∧ A.q = charges C := by
  have eq : {x | Equilibrium (sites C) (charges C) x} = equilibria (charges C) (sites C) :=
    Set.ext fun _ => mem_iff.symm
  refine ⟨⟨sites C,charges C,exactC.position.injective,exactC.position.active,
    exactC.net,exactC.position.nondegenerate,?_⟩,rfl,rfl⟩
  rw [eq, ncard, exactC.count, ENat.toNat_coe]

/-- Produce boxes at the given integer sites and strengths, without rescaling. -/
theorem valid_at (hn : 0 < n) {a : Fin n → Fin 3 → ℤ} {w : Fin n → ℤ}
    (hp : Function.Injective (latticeSite ∘ a)) (hq : ∀ i, (w i : ℝ) ≠ 0)
    (reg : ∀ x, Equilibrium (latticeSite ∘ a) (fun i => (w i : ℝ)) x →
      Nondegenerate (latticeSite ∘ a) (fun i => (w i : ℝ)) x)
    (card : (equilibria (fun i => (w i : ℝ)) (latticeSite ∘ a)).encard = k) :
    ∃ C : Certificate n k, C.Valid ∧ C.sites = a ∧ C.charges = w := by
  let U := {x | Equilibrium (latticeSite ∘ a) (fun i => (w i : ℝ)) x}
  have ek : U.encard = k := (congrArg Set.encard
    (show U = equilibria (fun i => (w i : ℝ)) (latticeSite ∘ a) from
      Set.ext fun _ => mem_iff.symm)).trans card
  letI := (encard_ne_top_iff.mp (ek.trans_ne (ENat.coe_ne_top _))).fintype
  let e := (Fintype.equivFinOfCardEq (show Fintype.card U = k by
    rw [fintypeCard_eq_ncard,ncard,ek,ENat.toNat_coe])).symm
  obtain ⟨boxes,pass,sep⟩ := Witness.complete (p := a) (q := w)
    (Subtype.val_injective.comp e.injective) (fun i => reg _ (e i).property)
  exact ⟨⟨a,w,boxes⟩,⟨hn,Function.Injective.of_comp hp,
    fun i => Int.cast_ne_zero.mp (hq i),pass,sep⟩,rfl,rfl⟩

theorem certify_at {h : ℕ} (hn : 0 < n) {a : Fin n → Fin 3 → ℤ} {w : Fin n → ℤ}
    (gp : RegularPosition (latticeSite ∘ a) (fun i => (w i : ℝ)))
    (sums : DistinctSums h (fun i => (w i : ℝ))) (net : ∑ i, (w i : ℝ) ≠ 0)
    (fin : {x | Equilibrium (latticeSite ∘ a) (fun i => (w i : ℝ)) x}.Finite)
    (card : {x | Equilibrium (latticeSite ∘ a) (fun i => (w i : ℝ)) x}.ncard = k) :
    ∃ C : Certificate n k, Exact h C ∧ C.sites = a ∧ C.charges = w := by
  have eq : equilibria (fun i => (w i : ℝ)) (latticeSite ∘ a) =
      {x | Equilibrium (latticeSite ∘ a) (fun i => (w i : ℝ)) x} := Set.ext fun _ => mem_iff
  have size := (congrArg Set.encard eq).trans (fin.cast_ncard_eq.symm.trans (congrArg Nat.cast card))
  obtain ⟨C,v,rfl,rfl⟩ := valid_at hn gp.injective gp.active gp.nondegenerate size
  exact ⟨C,⟨v,gp,sums,net,size⟩,rfl,rfl⟩

/-- Perturb within a region of exact stability before changing the units.
This preserves every strength sign and the entire equilibrium count. -/
theorem Sample.integer (A : Sample n k) (h : ℕ) :
    ∃ C : Certificate n k, Exact h C ∧ ∀ i, 0 < charges C i * A.q i := by
  have keep := joint_stability A.inj A.active A.net A.reg isOpen_univ (subset_univ _)
  have signs : ∀ᶠ z in 𝓝 (A.p,A.q), ∀ i, 0 < z.2 i * A.q i := by
    refine eventually_all.mpr fun i => ?_
    exact (((continuous_apply i).comp continuous_snd).mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr (A.active i)))
  obtain ⟨z,⟨gp,sums,net,a,b,ha,hb,w,u,site,str⟩,⟨fin,card,_,_⟩,sign⟩ :=
    ((frequently_position h A.size A.p A.q).and_eventually (keep.and signs)).exists
  have aa : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have bb : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have gp' := gp.smul aa bb
  have sums' := sums.smul bb.ne'
  have net' := dilate_mass bb.ne' net
  have fin' := dilate_finite aa bb.ne' fin
  have card' := (dilate_count (p := z.1) (q := z.2) aa bb.ne').trans (card.trans A.count)
  rw [← site,← str] at gp' fin' card'
  rw [← str] at sums' net'
  obtain ⟨C,pass,_,eq⟩ := certify_at A.size gp' sums' net' fin' card'
  refine ⟨C,pass,fun i => ?_⟩
  change 0 < (C.charges i : ℝ) * _
  rw [eq,congrFun str i,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact mul_pos bb (sign i)

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
