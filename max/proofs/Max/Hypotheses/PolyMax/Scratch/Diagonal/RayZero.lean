import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCount

/-! # Start at the unbiased equilibria

Escape is impossible at the initial time of an individual regular
component. This permits a direct comparison from any finite regular sample
at zero, even in the presence of unselected singular equilibria or zero
net charge. The target only needs to avoid zero after the initial time.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZero

open Electrostatics Level LevelPeak Set Filter Topology SignSpread RayChart RayEnd RayCount
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n m k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : unitInterval → Space}
  {z : Fin m → Space} {w : Fin k → Space} {a : locus p q v}

theorem no_escape (cv : Continuous v) (a : locus p q v) :
    ¬ Escape.Far (arc a) (time a) := by
  letI : Nonempty (locus p q v) := ⟨a⟩
  let C := connectedComponent a
  let g := Function.invFunOn time C
  have map := chart (p := p) (q := q) cv
  have patch : SignSpread.Sheet.Patch time C :=
    ⟨Interval.components map a,isPreconnected_connectedComponent,SignSpread.Sheet.injective map a⟩
  have mem : time a ∈ time '' C := ⟨_,mem_connectedComponent,rfl⟩
  have ct : ContinuousAt g (time a) := (SignSpread.Sheet.inverse map patch).continuousAt
    ((map.isOpenMap _ patch.op).mem_nhds mem)
  let R := ‖point (g (time a))‖ + 1
  have near : ∀ᶠ t in 𝓝 (time a), ‖point (g t)‖ < R :=
    (spatial.continuousAt.comp ct).norm.eventually (gt_mem_nhds (lt_add_one _))
  intro far
  obtain ⟨t,⟨y,⟨b,hb,eq⟩,big⟩,small⟩ := ((far R).and_eventually near).exists
  have back : g t = b := by
    rw [← show time b = t from congrArg Prod.fst eq]
    exact patch.inj.leftInvOn_invFunOn hb
  rw [back,show point b = y from congrArg Prod.snd eq] at small
  exact big.not_ge small.le

theorem lost_iff (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (cv : Continuous v) (live : ∀ t, 0 < t → v t ≠ 0) (start : time a = 0) :
    ¬ IsCompact (arc a) ↔ Stops a := by
  rw [classify hp hq cv]
  refine ⟨fun h => h.resolve_right ?_,Or.inl⟩
  rintro ⟨t,eq,far⟩
  have same : time a = t := start.trans
    (le_antisymm (unitInterval.nonneg _) (not_lt.mp (fun h => live t h eq)))
  exact no_escape cv a (same.symm ▸ far)

def events (v : unitInterval → Space) (s : Sample p q (v 0) z) :=
  Finset.univ.filter fun j => Stops (starts v s j)

def both {j : ℕ} (u : Fin j → Space) (p : Fin n → Space) (q : Fin n → ℝ)
    (D : Finset (Fin j)) (b : Bool) :=
  D.filter fun i => side b (LevelBalance.volume p q u i)

theorem partition (s : Sample p q (v 0) z) (D : Finset (Fin m)) :
    (both z p q D true).card + (both z p q D false).card = D.card := by
  have eq : both z p q D false =
      D.filter fun j => ¬side true (LevelBalance.volume p q z j) := by
    apply Finset.filter_congr
    intro j _
    have ne : LevelBalance.volume p q z j ≠ 0 := (det_ne_iff_bijective _).mpr (s.reg j).bij
    simp only [side,Bool.false_eq_true,if_false,if_true,not_lt]
    exact ⟨LT.lt.le,fun le => lt_of_le_of_ne le ne⟩
  rw [eq]
  exact Finset.card_filter_add_card_filter_not _

theorem each (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (cv : Continuous v) (live : ∀ t, 0 < t → v t ≠ 0)
    (s : Sample p q (v 0) z) (e : Exact p q (v 1) w) (b : Bool) :
    (both z p q Finset.univ b).card ≤
      (both w p q Finset.univ b).card + (both z p q (events v s) b).card := by
  have eq : lost v s b = both z p q (events v s) b := by
    ext j
    simp only [lost,both,group,events,Finset.mem_filter,Finset.mem_univ,true_and,
      lost_iff hp hq cv live (show time (starts v s j) = 0 from rfl),and_comm]
  rw [← eq]
  exact compare cv s e b

theorem count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (cv : Continuous v) (live : ∀ t, 0 < t → v t ≠ 0)
    (s : Sample p q (v 0) z) (e : Exact p q (v 1) w) :
    m ≤ k + (events v s).card := by
  have h := Nat.add_le_add (each hp hq cv live s e true) (each hp hq cv live s e false)
  have a := partition s Finset.univ
  have b := partition (v := fun _ => v 1) e.toSample Finset.univ
  have d := partition s (events v s)
  rw [Finset.card_univ,Fintype.card_fin] at a b
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZero
