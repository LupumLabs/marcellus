import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelCommon

/-! # Simultaneous integer extremizers on both target cubes

The nonzero biased count at the original signing is maximal. For every
signing the complete fibers at that bias and at zero are regular. The
same site array and magnitudes work for all of them. An arbitrary real
common chamber can be replaced by an integer one with exactly the same
two profiles. This is an existence result without a size bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelLattice

open Electrostatics LevelMean LevelChamber LevelCommon Filter Topology
open Height (parameters)
open Challenge.Chamber (AllGood spectrum)
open Sheet (charges polarity_ne Signs)
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {t : ℝ}

theorem scale_zero (ht : 0 < t) (h : AllGood (parameters p q)) :
    AllGood (parameters (t • p) (t^2 • q)) ∧
    spectrum (parameters (t • p) (t^2 • q)) = spectrum (parameters p q) := by
  have same (s : Signs n) : charges (t^2 • q) s = t^2 • charges q s := by
    funext i
    simp [charges,mul_left_comm]
  have nz := (pow_pos ht 2).ne'
  constructor
  · intro s
    change Challenge.Chamber.Good (parameters (t • p) (charges (t^2 • q) s))
    rw [same]
    exact ⟨(smul_right_injective Space ht.ne').comp (h s).injective,
      fun i => mul_ne_zero nz ((h s).active i),Realization.dilate_mass nz (h s).mass,
      Realization.dilate_regular ht nz (h s).regular⟩
  funext s
  have eq (a : Fin n → Space) (b : Fin n → ℝ) :
      spectrum (parameters a b) s = {x | Equilibrium a (charges b s) x}.encard :=
    congrArg Set.encard (Set.ext fun _ => Challenge.mem_iff)
  rw [eq,eq,same,Realization.dilate_equilibria ht nz,
    (smul_right_injective Space ht.ne').encard_image]

theorem scale (ht : 0 < t) (h : Common p q c) :
    Common (t • p) (t^2 • q) c ∧ count (t • p) (t^2 • q) c = count p q c ∧
    spectrum (parameters (t • p) (t^2 • q)) = spectrum (parameters p q) := by
  let e := LinearIsometryEquiv.refl ℝ Space
  have nz := (pow_pos ht 2).ne'
  have eq := simultaneous h.inj h.live h.good e ht nz
  rw [div_self nz,show LevelMove.shift e 1 c = c by change (1:ℝ) • c = c; rw [one_smul]] at eq
  have zero := scale_zero ht h.zero
  exact ⟨⟨⟨(smul_right_injective Space ht.ne').comp h.inj,fun i => mul_ne_zero nz (h.active i),
    h.live,eq.1,(eq.2 _).trans h.record⟩,zero.1⟩,funext eq.2,zero.2⟩

structure Record (c : Space) (k : ℕ) (a : Fin n → Fin 3 → ℤ) (b : Fin n → ℤ) : Prop where
  common : Common (latticeSite ∘ a) (fun i => (b i : ℝ)) c
  position : Challenge.RegularPosition (latticeSite ∘ a) (fun i => (b i : ℝ))
  sums : Challenge.DistinctSums k (fun i => (b i : ℝ))

theorem integer (k : ℕ) (hn : 0 < n) (h : Common p q c) :
    ∃ (a : Fin n → Fin 3 → ℤ) (b : Fin n → ℤ),
      let r := latticeSite ∘ a
      let w := fun i => (b i : ℝ)
      Record c k a b ∧ count r w c = count p q c ∧
      spectrum (parameters r w) = spectrum (parameters p q) ∧ ∀ i, 0 < q i * w i := by
  have ct : Tendsto (fun d : (Fin n → Space) × (Fin n → ℝ) => (d.1,d.2,c))
      (𝓝 (p,q)) (𝓝 (p,q,c)) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_const)
  obtain ⟨d,⟨gp,sums,_,A,B,ha,hb,w,r,site,charge⟩,common,old,both,sign⟩ :=
    ((Challenge.frequently_position k hn p q).and_eventually
      (ct.eventually (LevelCommon.chamber h))).exists
  obtain ⟨t,ht,a,b,site',charge'⟩ := LevelInteger.denominators ha hb site charge
  obtain ⟨ok,first,second⟩ := scale ht common
  refine ⟨a,b,?_⟩
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · rw [site',charge']
      exact ok
    · rw [site',charge']
      exact gp.smul ht (pow_pos ht 2)
    · rw [charge']
      exact sums.smul (pow_pos ht 2).ne'
  · rw [site',charge']
    exact first.trans old
  · rw [site',charge']
    exact second.trans both
  intro i
  have e := congrFun charge' i
  change (b i : ℝ) = t^2 * d.2 i at e
  rw [e,mul_left_comm]
  exact mul_pos (sq_pos_of_pos ht) (sign i)

theorem realize (k : ℕ) (hn : 0 < n) (hc : c ≠ 0) :
    ∃ (a : Fin n → Fin 3 → ℤ) (b : Fin n → ℤ), Record c k a b := by
  obtain ⟨p,q,h⟩ := LevelChamber.realize hn hc
  obtain ⟨r,w,common,_⟩ := LevelCommon.realize hn h
  obtain ⟨a,b,data,_⟩ := integer k hn common
  exact ⟨a,b,data⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelLattice
