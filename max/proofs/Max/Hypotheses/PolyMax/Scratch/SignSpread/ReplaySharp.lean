import Max.Hypotheses.PolyMax.Scratch.SignSpread.LocalCapacity
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayRational

/-! # Exact incoming capacity at one physical fold

The conclusion counts the entire set of starting roots having this
event in their own regular component closure. Both bounds concern the
same array, label, time and spatial endpoint.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySharp

open Set Filter Electrostatics Challenge Folds EndMap ReplaySites ReplayRational

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin n → Space} {b : Fin n → ℝ}
  {i : Fin n} {t : unitInterval} {z v : Space}

theorem exact_pair (live : b i ≠ 0)
    (fold : Fold (Prepared.line a b i) (Prepared.time b i t) z v)
    {x y : Space} (ne : x ≠ y) (hx : Ends a b i x t z) (hy : Ends a b i y t z) :
    {w | Ends a b i w t z} = {x,y} := by
  classical
  have sm : ContDiff ℝ 1 (Prepared.line a b i) := contDiff_const.add (Generic.smooth i)
  have off : ∀ j, z ≠ (Prepared.line a b i (Prepared.time b i t)).1 j := by
    rw [Prepared.path]
    exact hx.1.1.1
  have onto := fold.onto_force sm off
  ext w
  constructor
  · intro hw
    by_contra no
    let T : Finset Space := {w,x,y}
    have bound : T.card ≤ 2 := by
      apply LocalCapacity.two live hx.1 onto
      intro s hs
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl
      · exact hw
      · exact hx
      exact hy
    have miss : w ∉ ({x,y} : Finset Space) := by simpa using no
    rw [show T = insert w {x,y} from rfl,Finset.card_insert_of_notMem miss,
      Finset.card_pair_eq_two_iff.mpr ne] at bound
    omega
  intro h
  rcases h with rfl|h
  · exact hx
  rwa [show w = y from h]

theorem sharp : ∀ᶠ N : ℕ in atTop,
    let u := strength N
    let t := ReplayReach.time u 0
    let line := Prepared.line p (q u) 0
    let k := Prepared.time (q u) 0 t
    (t:ℝ) = 1/(2*((N:ℝ)+2)) ∧ Critical (line k) 0 axis ∧ Fold line k 0 axis ∧
      {x | Ends p (q u) 0 x t 0}.encard = 2 := by
  filter_upwards [ReplayRational.two] with N h
  obtain ⟨eq,crit,fold,x,y,ne,hx,hy⟩ := h
  have live := active (lt_trans zero_lt_one (big N)) 0
  exact ⟨eq,crit,fold,by rw [exact_pair live fold ne hx hy,encard_pair ne]⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySharp
