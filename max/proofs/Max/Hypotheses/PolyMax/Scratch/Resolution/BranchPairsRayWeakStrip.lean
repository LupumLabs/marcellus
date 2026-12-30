import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakMove
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakPlan
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayCell
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayArea

/-! # Replaying the strip with a prescribed signed tolerance

Choose m and a depth first. Every start in the local packet and
the entire common spatial zone are weak at this depth. The data
remain generic, all sites are distinct, and the field compared
with signed rows can separately be made as small as desired.
One shared shipment plan controls the shifted comparison as well.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakStrip

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open BranchPairsGeneric BranchPairsRayBasin BranchPairsRayTrap BranchPairsRayWeak
open BranchPairsRayWeakPlan Filter Topology Metric
open BranchPairsScale (size)

set_option autoImplicit false
noncomputable section

variable {m d : ℕ} {u : Idx m → Space} {P : Joint (N m) → Prop}

def Replay (P : Joint (N m) → Prop) (a : Data (N m)) (B R h δ : ℝ) :=
  Trapped a B R h δ ∧ ∀ y ∈ zone m h, P (a,y)

def Series (P : Joint (N m) → Prop) :=
  ∃ u : Idx m → Space, Good u ∧ ∃ R > 0, ∃ K > 0, ∀ B : ℝ,
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∃ᶠ a in 𝓝 (data u w), Replay P a B R w.2 (K*size m w.1 w.2)

theorem common (mp : 0 < m) (good : Good u) (ok : ∀ᶠ z in 𝓝 (base u,0), P z) :
    ∃ R > 0, ∃ c > 0, ∃ K > 0, ∀ B : ℝ,
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
        ∀ a ∈ ball (data u w) (c*size m w.1 w.2),
          Generic a → Replay P a B R w.2 (K*size m w.1 w.2) := by
  obtain ⟨R,rp,c,cp,K,kp,safe⟩ := BranchPairsRayTrap.common mp good
  refine ⟨R,rp,c,cp,K,kp,fun B => ?_⟩
  filter_upwards [safe B,BranchPairsRayLow.transfer ok c] with w trap pass tp hp a ha ga
  exact ⟨trap tp hp a ha ga,fun y hy => pass a ha y (by simpa [zone] using hy)⟩

theorem series (mp : 0 < m) (good : Good u) (ok : ∀ᶠ z in 𝓝 (base u,0), P z) :
    Series P := by
  obtain ⟨R,rp,c,cp,K,kp,safe⟩ := common mp good ok
  have hn : 4 ≤ N m := by unfold N; omega
  refine ⟨u,good,R,rp,K,kp,fun B => ?_⟩
  filter_upwards [safe B,(close u).eventually (signs u).eventually_nhds]
    with w main near tp hp
  have bound := ball_mem_nhds (data u w) (mul_pos cp (BranchPairsMargin.positive m tp hp))
  refine ((SignSpread.GenericDense.full hn (data u w)).and_eventually (near.and bound)).mono ?_
  rintro a ⟨⟨prep,gp,all⟩,same,inside⟩
  exact main tp hp a inside ⟨prep,gp,all,same⟩

/-- The same numerical precision applies to every position and direction. -/
def Quiet (d : ℕ) (z : Joint (N m)) := Weak d z ∧ Cheap d z

theorem family (m d : ℕ) (mp : 0 < m) : Series (m := m) (Quiet d) := by
  have ok : ∀ᶠ z in 𝓝 (BranchPairsRayWeakMove.reference (fun _ : Idx m => 1)), Quiet d z :=
    (BranchPairsRayWeakLocal.uniform mp d).and (cheap mp d)
  obtain ⟨u,good,ev⟩ := BranchPairsRayWeakMove.select (fun _ => zero_le_one) ok
  exact series mp good ev

theorem actual (m d : ℕ) (mp : 0 < m) (B : ℝ) :
    ∃ (a : Data (N m)) (R h δ : ℝ),
      0 < R ∧ 0 < h ∧ 0 < δ ∧ Replay (Quiet d) a B R h δ := by
  obtain ⟨u,_,R,rp,K,kp,main⟩ := family m d mp
  have near : Tendsto (fun t : ℝ => (t,t)) (𝓝[>] (0:ℝ)) (𝓝 (0 : ℝ × ℝ)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,pass,gt⟩ := ((near.eventually (main B)).and self_mem_nhdsWithin).exists
  have tp : 0 < t := gt
  obtain ⟨a,ha⟩ := (pass tp tp).exists
  exact ⟨a,R,t,_,rp,tp,mul_pos kp (BranchPairsMargin.positive m tp tp),ha⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakStrip
