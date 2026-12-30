import Max.Hypotheses.PolyMax.Annulus.Sample.Excess
import Max.Hypotheses.PolyMax.Annulus.Sample.Transfer
import Max.Hypotheses.PolyMax.Annulus.Fractional.Geometry
import Max.Hypotheses.PolyMax.Annulus.Survival.Anchor
import Max.Hypotheses.PolyMax.Annulus.Physical

/-! # Uniform comparison through the multiplicative annulus -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Electrostatics Fractional Survival Lift

variable {n m k : ℕ} {M δ : ℝ} {p : Fin n → Space}
    {u : Fin m ↪ Fin n} {q : Fin n → ℝ}

def scaleCost (n k : ℕ) (M δ : ℝ) := (δ*n + 1 + k) * (1600*Real.log M)

def gapCost (k : ℕ) (M : ℝ) := 1616*k * Real.log M + 12

/-- The two costs of a low-crossing path. The lower estimate requires
only the real pair bound, even if the nearest site has tiny strength. -/
private theorem costs (hm : 0 < m) (hd : 0 ≤ δ) (h : Tracks p u δ)
    {e : Equiv.Perm (Fin n)} (ord : QuarticOrder p e k) (two : 2 ≤ M)
    (geom : Geometry p (M^2)) (x : Fin 3 → ℂ) (r : Fin n → ℂ)
    (sq : ∀ i, r i ^ 2 = quad x (p i)) (nz : ∀ i, r i ≠ 0)
    (spread : ∀ j i, ‖r i‖^2 ≤ M^800 * ‖r (u j)‖^2) :
    (excess (r ∘ e) (reference u r) ≤ scaleCost n k M δ ∧
      change (fun i => r (e i)^2) ≤ gapCost k M) ∧
    ((∀ i j, i ≠ j → ‖r (u ⟨0,hm⟩)‖^2 ≤ M^800 * max (‖r i‖^2) (‖r j‖^2)) →
      -scaleCost n k M δ ≤ excess (r ∘ e) (reference u r)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt (u ⟨0,hm⟩).isLt
  obtain ⟨j,_,high⟩ := Finset.exists_max_image Finset.univ (fun i => ‖r i‖^2)
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  let B := ‖r j‖^2
  let b := B/M^1600
  have pm : 0 < M := by linarith
  have pb : 0 < B := pow_pos (norm_pos_iff.mpr (nz j)) _
  have low : 0 < b := by unfold b; positivity
  have le : b ≤ B := div_le_self pb.le (one_le_pow₀ (by linarith))
  have hi (i) : ‖r i‖^2 ≤ B := high _ (Finset.mem_univ _)
  have lo (i) : b ≤ ‖r (u i)‖^2 := by
    rw [show b = B/M^1600 from rfl,div_le_iff₀ (by positivity),mul_comm]
    exact (spread i j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (by decide)) (sq_nonneg _))
  have peak := excess_bounds hn hm hd h e ord.ordered x r sq nz low le hi lo
  have ratio : Real.log (B/b) = 1600 * Real.log M := by
    rw [show B/b = M^1600 by unfold b; field_simp,Real.log_pow]
    norm_num
  simp only [ratio] at peak
  refine ⟨⟨peak.1,?_⟩,fun real => peak.2 fun i j' ne => ?_⟩
  · have v := (geom.oscillation hn ord (x := x) (r := r ∘ e)
      (fun i => sq _) (fun i => nz _)).2
    rw [Real.log_pow] at v
    push_cast at v
    unfold gapCost
    exact v.trans_eq (by ring)
  rw [show b = B/M^1600 from rfl,div_le_iff₀ (by positivity),mul_comm]
  refine (spread ⟨0,hm⟩ j).trans ((mul_le_mul_of_nonneg_left (real i j' ne)
    (by positivity : 0 ≤ M^800)).trans_eq ?_)
  rw [← mul_assoc,← pow_add]

private theorem anchors (h : Controlled p q u M) (i : Fin m) : Anchor p q (u i) M :=
  ⟨h.two,h.size,h.sites,fun _ => h.margin i,fun _ => h.active i,fun j _ => h.spread j i⟩

/-- The samples can be selected before the strengths and retained while
one site moves. The order of the full path is chosen after the move. -/
theorem regular (hm : 0 < m) (ctrl : Controlled p q u M) (g : Geometry p M) :
    ∀ᶠ w in 𝓝 p, ∀ {δ : ℝ}, 0 ≤ δ → Tracks w u δ →
      ∀ {e : Equiv.Perm (Fin n)} {k : ℕ}, QuarticOrder w e k →
      ∀ {J : Type} [Fintype J] {x : J → Space}, Function.Injective x →
        (∀ j, Nondegenerate w q (x j)) → ∀ {a T : ℝ}, 0 < a → 0 < T →
        (Fintype.card J : ℝ) ≤ 128*(n:ℝ)^3 * Real.exp
          (4 + 2*a*scaleCost n k M δ + n*fee a T + (T+2*a)*gapCost k M) := by
  have hn : 0 < n := Nat.zero_lt_of_lt (u ⟨0,hm⟩).isLt
  have near := eventually_all.mpr fun i => (anchors ctrl i).near
  filter_upwards [near,g.nearby] with w hw gw δ hd h e k ord J _ x inj reg a T ha hT
  have box := eventually_all.mpr fun i => (hw i).1
  have full {b c : Fin n → ℂ} (hb : ∀ i, ∀ c, Box n b c → ∀ z, system w c z = 0 →
      ∀ j, ‖radii z j‖^2 ≤ M^800 * ‖radii z (u i)‖^2)
      (box : Box n b c) (z : Point n) (hz : system w c z = 0) :=
    costs hm hd h ord ctrl.two gw (z ∘ Sum.inl) (radii z)
      (squares hz) (nonzero hz) (fun i => hb i c box z hz)
  refine Sample.positive hn e u ha hT ?_ ((physical_injective w).comp inj)
    (fun j => simple (reg j).1 (reg j).2.1) ?_ ?_
  · filter_upwards [box] with b hb c hc z hz using (full hb hc z hz).1
  · intro j
    refine (full box.self_of_nhds (Box.self _ (by exact_mod_cast hn)) _
      (simple (reg j).1 (reg j).2.1).root).2 ?_
    rw [radii_physical (reg j).1]
    intro i l ne
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_norm,dist_eq_norm] using
      (hw ⟨0,hm⟩).2 (x j) i l ne
  intro j
  refine ⟨fun i => ‖x j - w (e i)‖,fun i =>
    norm_pos_iff.mpr (sub_ne_zero.mpr ((reg j).1.1 _)),?_⟩
  rw [Function.comp_apply,radii_physical (reg j).1]
  rfl

end
end Max.Hypotheses.PolyMax.Annulus.Sample
