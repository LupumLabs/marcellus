import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSaturated
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCarry

/-! # Exhaustion before the first reached loss

All original starts persist at every earlier time on this very merge,
and exhaust the full physical equilibrium set at that time. A common
positive margin rules out all singular equilibria under arbitrary
perturbations of positions and strengths over any compact earlier
interval. The margin can depend on the interval.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSafe

open Electrostatics Challenge SignSpread Set
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteFirst
open JointWeakDeleteGeneric JointWeakDeleteArrival JointWeakDeleteIndex
open JointWeakDeleteStops JointWeakDeleteSaturated

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {t : unitInterval} {x y : Space}

def Before (r : Ready p q) (d : Directed q i j) (t : unitInterval) :=
  t < 1 ∧ ∀ u ∈ events r d, t < u.1

def At (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t : unitInterval) (x y : Space) :=
  ∃ h : Nondegenerate p q x, (t,y) ∈ arc h (merge q i j)

theorem survives {r : Ready p q} {d : Directed q i j} (early : Before r d t)
    (root : Equilibrium p q x) : ∃ y, At p q i j t x y := by
  let h := r.prepared.initial x root
  have hit : t ∈ Prod.fst '' arc h (merge q i j) := by
    rcases classify h (compact r.prepared.inj r.prepared.active r.net d h) with
      ⟨z,fin⟩ | ⟨s,z,fin⟩
    · exact reach (subset_closure fin) early.1
    apply reach fin.1
    rcases place r d fin with e|⟨rfl,_⟩
    · exact early.2 (s,z) ((mem r d).mpr ⟨e,x,h,fin⟩)
    exact early.1
  obtain ⟨⟨s,y⟩,hy,eq⟩ := hit
  change s = t at eq
  subst s
  exact ⟨y,h,hy⟩

theorem slice {r : Ready p q} {d : Directed q i j} (early : Before r d t)
    (full : DeleteStart.Full p q) :
    Saturated p (w q (merge q i j) t) ∧
      ∀ y, Equilibrium p (w q (merge q i j) t) y → ∃ x, At p q i j t x y := by
  have live : w q (merge q i j) t i ≠ 0 :=
    JointWeakDeleteSpine.nonzero r.prepared.active d ⟨t.2.1,early.1⟩ i
  choose g hg using fun x : all p q =>
    survives early ((JointWeakDeletePartition.member r.prepared.initial).mp x.property)
  have inj : Function.Injective g := by
    intro a b eq
    obtain ⟨_,ha⟩ := hg a
    obtain ⟨_,hb⟩ := hg b
    rw [eq] at ha
    exact Subtype.ext (separate ha hb)
  have reg (a) : Nondegenerate p (w q (merge q i j) t) (g a) := by
    obtain ⟨_,ha⟩ := hg a
    exact JointWeakDeleteRoute.regular ha
  have card : Fintype.card (all p q) = maxCount n := by
    rw [Fintype.card_coe]
    exact (ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨⟨⟨i,live⟩,g ∘ e,inj.comp e.injective,fun u => reg (e u)⟩,?_⟩
  intro y hy
  obtain ⟨a,rfl⟩ := exhaustive live inj reg card hy
  exact ⟨a,hg a⟩

theorem no_birth {r : Ready p q} {d : Directed q i j} (early : Before r d t)
    (full : DeleteStart.Full p q) :
    ∃ ε > (0:ℝ), ∀ s : unitInterval, s ≤ t → ∀ B : Path.P n,
      dist B (p,w q (merge q i j) s) ≤ ε →
        Saturated B.1 B.2 ∧ ∀ y, Equilibrium B.1 B.2 y → Nondegenerate B.1 B.2 y := by
  let a (s) : Path.P n := (p,w q (merge q i j) s)
  have ct : Continuous a := continuous_const.prodMk (cont _ _)
  obtain ⟨ε,pos,good⟩ := uniform (isClosed_Iic (a := t)).isCompact ct.continuousOn
    (fun s hs => (slice (r := r) (d := d)
      ⟨lt_of_le_of_lt hs early.1,fun u hu => lt_of_le_of_lt hs (early.2 u hu)⟩ full).1)
  exact ⟨ε,pos,fun s hs B small => ⟨good s hs B small,
    fun _ => JointWeakDeleteSaturated.regular (good s hs B small)⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSafe
