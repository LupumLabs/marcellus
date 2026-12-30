import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelMove
import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelFar
import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelEscape
import Max.Hypotheses.PolyMax.Challenge.Maximum

/-! # The nonzero-level record differs by at most one site

At every specified nonzero target and positive site count the largest number
of regular inverse images lies between maxCount n + 1 and maxCount (n + 1).
The extra inverse image for the lower bound uses a nonneutral maximizer.
The upper bound uses a single remote site, leaving all given sites untouched.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelRecord

open Electrostatics Level Challenge Filter Topology
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {c d : Space} {p : Fin n → Space} {q : Fin n → ℝ}

/-- The set of lower bounds witnessed by finite arrays on one level. -/
def totals (c : Space) (n : ℕ) : Set ℕ :=
  {k | ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin k → Space),
    Function.Injective p ∧ (∀ i, q i ≠ 0) ∧ Sample p q c z}

def maximum (c : Space) (n : ℕ) : ℕ := sSup (totals c n)

theorem member {J : Type} [Fintype J] {z : J → Space} (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q c z) :
    Fintype.card J ∈ totals c n := by
  let e := (Fintype.equivFin J).symm
  exact ⟨p,q,z ∘ e,hp,hq,s.inj.comp e.injective,fun i => s.reg (e i)⟩

theorem same (hc : c ≠ 0) (hd : d ≠ 0) (n : ℕ) : totals c n = totals d n := by
  have sub (u v : Space) (hu : u ≠ 0) (hv : v ≠ 0) : totals u n ⊆ totals v n := by
    rintro _ ⟨a,b,z,ha,hb,s⟩
    obtain ⟨r,w,y,inj,pos,hit⟩ := LevelMove.normalize hu hv ha hb s
    exact ⟨r,w,y,inj,fun i => right_ne_zero_of_mul (pos i).ne',hit⟩
  exact Set.Subset.antisymm (sub c d hc hd) (sub d c hd hc)

theorem any_target (hc : c ≠ 0) (hd : d ≠ 0) (n : ℕ) :
    maximum c n = maximum d n := congrArg sSup (same hc hd n)

theorem max_bound (hc : c ≠ 0) : Level.Bound c (fun n => maxCount (n+1)) :=
  LevelFar.upper ((bound_iff_regular _).mp
    ((bound_iff_maxCount _).mpr fun _ _ => le_rfl)) hc

theorem cap (hn : 0 < n) (hc : c ≠ 0) (hm : m ∈ totals c n) : m ≤ maxCount (n+1) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨a,b,z,ha,hb,s⟩ := hm
  simpa only [Fintype.card_fin] using max_bound hc a b z ha hb s

theorem exceeds (hn : 0 < n) (hc : c ≠ 0) : maxCount n + 1 ∈ totals c n := by
  obtain ⟨C,_,pos,_,net,size⟩ := maxCount_certified 0 hn
  let a := sites C
  let b := charges C
  let E := equilibria b a
  letI : Fintype E := (Set.encard_ne_top_iff.mp (size.trans_ne (ENat.coe_ne_top _))).fintype
  have card : Fintype.card E = maxCount n := by
    rw [Set.fintypeCard_eq_ncard,Set.ncard,size,ENat.toNat_coe]
  have s : Sample a b 0 (Subtype.val : E → Space) :=
    ⟨Subtype.val_injective,fun j => Level.zero_iff.mpr
      (pos.nondegenerate _ (mem_iff.mp j.property))⟩
  let u : Space := EuclideanSpace.single 0 1
  have unit : ‖u‖ = 1 := by simp [u]
  have live : (∑ i, b i) • u ≠ 0 :=
    smul_ne_zero net (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))
  obtain ⟨g,f,_,_,_,_,near⟩ := LevelEscape.more net unit s
  obtain ⟨t,⟨hit,_,_⟩,ht⟩ := (near.and self_mem_nhdsWithin).exists
  have inj : Function.Injective (t • a) :=
    (smul_right_injective Space (show 0 < t from ht).ne').comp pos.injective
  have mem := member inj pos.active hit
  rwa [Fintype.card_option,card,same live hc] at mem

theorem attain (hn : 0 < n) (hc : c ≠ 0) : maximum c n ∈ totals c n :=
  Nat.sSup_mem ⟨_,exceeds hn hc⟩ ⟨_,fun _ => cap hn hc⟩

theorem le (hn : 0 < n) (hc : c ≠ 0) (hm : m ∈ totals c n) : m ≤ maximum c n :=
  le_csSup ⟨_,fun _ => cap hn hc⟩ hm

theorem compare (hn : 0 < n) (hc : c ≠ 0) :
    maxCount n + 1 ≤ maximum c n ∧ maximum c n ≤ maxCount (n+1) :=
  ⟨le hn hc (exceeds hn hc),cap hn hc (attain hn hc)⟩

/-- Every positive exponential rate is eventually an upper bound. -/
def Subexp (f : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, f n ≤ 2^(n/d)

theorem equivalent (hc : c ≠ 0) : Subexp maxCount ↔ Subexp (maximum c) := by
  constructor
  · intro h k hk
    have tend : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
    filter_upwards [tend.eventually (h (2*k) (by omega)),eventually_gt_atTop 0]
      with n hnext hn
    apply ((compare hn hc).2.trans hnext).trans
    have step := Nat.div_le_div_right (c := 2*k) (show n+1 ≤ 2*n by omega)
    rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 2)] at step
    exact Nat.pow_le_pow_right (by decide) step
  intro h k hk
  filter_upwards [h k hk,eventually_gt_atTop 0] with n hmax hn
  exact (Nat.le_succ _).trans ((compare hn hc).1.trans hmax)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelRecord
