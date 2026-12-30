import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelChamber
import Max.Hypotheses.PolyMax.Challenge.Height.Sheets

/-! # A common chamber for zero and nonzero targets

Every peak signing profile at c ≠ 0 is compatible with simultaneous global
regularity at zero for all signings. First separate the bounded strength
sums. A single arbitrarily small displacement then regularizes the entire
zero cube without changing one count at c. At the resulting configuration
both complete count functions are locally constant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelCommon

open Electrostatics LevelBranch LevelMean LevelRecord LevelChamber Filter Topology MeasureTheory
open Height (parameters)
open Challenge.Chamber (AllGood spectrum)
open Sheet (charges polarity_ne Signs)
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

theorem near (h : Peak p q c) :
    ∀ᶠ t in 𝓝 (p,q,c), Peak t.1 t.2.1 t.2.2 ∧ count t.1 t.2.1 t.2.2 = count p q c ∧
      ∀ i, 0 < q i * t.2.1 i := by
  have move := stable h.inj h.active h.live h.good
  have sites : ∀ᶠ t in 𝓝 (p,q,c), Function.Injective t.1 :=
    eventually_injective_family (g := fun i (t : Param (Fin n)) => t.1 i)
      (fun i => ((continuous_apply i).comp continuous_fst).continuousAt) h.inj
  have signs : ∀ᶠ t in 𝓝 (p,q,c), ∀ i, 0 < q i * t.2.1 i := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_const.mul
      ((continuous_apply i).comp continuous_snd.fst)).continuousAt.eventually
        (lt_mem_nhds (mul_self_pos.mpr (h.active i)))
  have nz : ∀ᶠ t in 𝓝 (p,q,c), t.2.2 ≠ 0 := continuousAt_snd.snd.eventually_ne h.live
  filter_upwards [move,sites,signs,nz] with t ht inj live bias
  exact ⟨⟨inj,fun i => right_ne_zero_of_mul (live i).ne',bias,ht.1,
    (ht.2 _).trans (h.record.trans (any_target h.live bias n))⟩,funext ht.2,live⟩

theorem fixed (h : Peak p q c) :
    ∀ᶠ t in 𝓝 (p,q), Peak t.1 t.2 c ∧ count t.1 t.2 c = count p q c ∧
      ∀ i, 0 < q i * t.2 i := by
  have ct : Tendsto (fun d : (Fin n → Space) × (Fin n → ℝ) => (d.1,d.2,c))
      (𝓝 (p,q)) (𝓝 (p,q,c)) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_const)
  exact ct.eventually (near h)

structure Common (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) : Prop
    extends Peak p q c where
  zero : AllGood (parameters p q)

theorem move_one (hn : 0 < n) (h : Peak p q c) (sums : Challenge.DistinctSums 1 q)
    (i : Fin n) :
    ∃ᶠ v in 𝓝 (0 : Space), Common (OneSite.move p i v) q c ∧
      count (OneSite.move p i v) q c = count p q c := by
  have family : ∀ᵐ v : Space ∂volume, ∀ s : Signs n, ∀ x,
      Equilibrium (OneSite.move p i v) (charges q s) x →
        Nondegenerate (OneSite.move p i v) (charges q s) x :=
    ae_all_iff.mpr fun s => OneSite.ae_regular p (q := charges q s)
      (mul_ne_zero (polarity_ne _) (h.active i))
  have ct : Tendsto (fun v => (OneSite.move p i v,q)) (𝓝 0) (𝓝 (p,q)) := by
    have motion := (continuous_pi (OneSite.continuous_move p i)).tendsto 0
    rw [OneSite.move_zero] at motion
    exact motion.prodMk_nhds tendsto_const_nhds
  have often := mem_closure_iff_frequently.mp (Measure.dense_of_ae family (0:Space))
  apply (often.and_eventually (ct.eventually (fixed h))).mono
  rintro v ⟨good,peak,eq,_⟩
  refine ⟨⟨peak,fun s => ?_⟩,eq⟩
  exact ⟨peak.inj,fun j => mul_ne_zero (polarity_ne _) (h.active j),
    Challenge.Sheets.signed_mass hn sums s,good s⟩

theorem realize (hn : 0 < n) (h : Peak p q c) :
    ∃ (r : Fin n → Space) (w : Fin n → ℝ), Common r w c ∧
      count r w c = count p q c ∧ ∀ i, 0 < q i * w i := by
  obtain ⟨d,⟨_,sums,_⟩,peak,eq,sign⟩ :=
    ((Challenge.frequently_position 1 hn p q).and_eventually (fixed h)).exists
  obtain ⟨v,both,same⟩ := (move_one hn peak sums ⟨0,hn⟩).exists
  exact ⟨_,_,both,same.trans eq,sign⟩

theorem chamber (h : Common p q c) :
    ∀ᶠ t in 𝓝 (p,q,c), Common t.1 t.2.1 t.2.2 ∧
      count t.1 t.2.1 t.2.2 = count p q c ∧
      spectrum (parameters t.1 t.2.1) = spectrum (parameters p q) ∧
      ∀ i, 0 < q i * t.2.1 i := by
  let f (t : Param (Fin n)) := parameters t.1 t.2.1
  have ct : Continuous f := by
    refine continuous_pi fun ⟨i,k⟩ => ?_
    cases k with
    | none => exact (continuous_apply i).comp continuous_snd.fst
    | some j =>
      exact (EuclideanSpace.proj j).continuous.comp ((continuous_apply i).comp continuous_fst)
  filter_upwards [near h.toPeak,(ct.tendsto (p,q,c)).eventually h.zero.near] with t a b
  exact ⟨⟨a.1,b.1⟩,a.2.1,b.2.1,a.2.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelCommon
