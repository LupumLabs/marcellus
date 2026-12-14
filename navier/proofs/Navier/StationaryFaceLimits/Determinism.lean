import Navier.StationaryFaceLimits.Dynamics

/-! A checked panel word gives the unique continued finish among valid panel passages. -/

namespace Navier.StationaryFaceLimits

open Set

private theorem Arc.Valid.normal_ne_zero {a : Arc} (valid : a.Valid) {t : ℝ}
    (live : t ∈ Ioo 0 a.duration) : (a.stateAt t).z ≠ 0 := by
  intro zero
  have strict := valid.normal_inside live
  rw [zero] at strict
  exact strict.ne' ((FirstGateTransferSource.AffineFlow.directed_eq_zero_iff _ _).2 rfl)

private theorem no_stay_and_cross {p : Panel} {a : State} {side : Side} {h k m : ℝ}
    (stay : (Arc.mk p side a h).Valid) (stayExit : (Arc.mk p side a h).finish.x = p.right)
    (head : (Arc.mk p side a k).Valid) (face : (Arc.mk p side a k).finish.z = 0)
    (tail : (Arc.mk p side.flip (Arc.mk p side a k).finish m).Valid)
    (tailExit : (Arc.mk p side.flip (Arc.mk p side a k).finish m).finish.x = p.right) : False := by
  let last : Arc := ⟨p, side.flip, (Arc.mk p side a k).finish, m⟩
  have before : (last.stateAt 0).x < last.finish.x := tail.axial_increasing tail.duration_pos
  rw [Arc.stateAt_zero] at before
  have early : (Arc.mk p side a k).finish.x < p.right := before.trans_le tailExit.le
  have earlier : k < h := stay.axial_increasing.lt_iff_lt.mp (early.trans_eq stayExit.symm)
  exact stay.normal_ne_zero ⟨head.duration_pos, earlier⟩ face

private theorem crossing_time_unique {p : Panel} {a : State} {side : Side} {h k : ℝ}
    (first : (Arc.mk p side a h).Valid) (firstFace : (Arc.mk p side a h).finish.z = 0)
    (second : (Arc.mk p side a k).Valid) (secondFace : (Arc.mk p side a k).finish.z = 0) : h = k := by
  rcases lt_trichotomy h k with earlier | same | later
  · exact (second.normal_ne_zero ⟨first.duration_pos, earlier⟩ firstFace).elim
  · exact same
  · exact (first.normal_ne_zero ⟨second.duration_pos, later⟩ secondFace).elim

theorem Panel.Pass.deterministic {p : Panel} {a b b' : State} {T T' : ℝ}
    (first : p.Pass a T b) (second : p.Pass a T' b') : T = T' ∧ b = b' := by
  obtain ⟨_, _, first⟩ := first
  obtain ⟨_, _, second⟩ := second
  cases first with
  | @stay s _ _ off stay stop =>
    cases second with
    | @stay r _ _ _ stay' stop' =>
      have same : s = r := Side.eq_of_closed_sign off stay.start_side stay'.start_side
      subst r
      have time : T = T' := stay.axial_increasing.injective (stop.trans stop'.symm)
      exact ⟨time, congrArg (fun t => (Arc.mk p s a t).finish) time⟩
    | @cross r k m _ _ head face _ tail stop' =>
      have same : s = r := Side.eq_of_closed_sign off stay.start_side head.start_side
      subst r
      exact (no_stay_and_cross stay stop head face tail stop').elim
  | @cross s h k _ off head face _ tail stop =>
    cases second with
    | @stay r m _ _ stay stop' =>
      have same : s = r := Side.eq_of_closed_sign off head.start_side stay.start_side
      subst r
      exact (no_stay_and_cross stay stop' head face tail stop).elim
    | @cross r h' k' _ _ head' face' _ tail' stop' =>
      have same : s = r := Side.eq_of_closed_sign off head.start_side head'.start_side
      subst r
      have time := crossing_time_unique head face head' face'
      subst h'
      have time : k = k' := tail.axial_increasing.injective (stop.trans stop'.symm)
      exact ⟨congrArg (fun t => h + t) time,
        congrArg (fun t => (Arc.mk p s.flip (Arc.mk p s a h).finish t).finish) time⟩

theorem Travel.deterministic {ps : List Panel} {a b b' : State} {T T' : ℝ}
    (first : Travel ps a T b) (second : Travel ps a T' b') : T = T' ∧ b = b' := by
  obtain ⟨path, cuts, first⟩ := first
  obtain ⟨path', cuts', second⟩ := second
  induction first generalizing b' T' path' cuts' with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | single first =>
    cases second with
    | single second => exact Panel.Pass.deterministic ⟨_, _, first⟩ ⟨_, _, second⟩
  | cons head _ ih =>
    cases second with
    | cons head' tail' =>
      obtain ⟨rfl, rfl⟩ := Panel.Pass.deterministic ⟨_, _, head⟩ ⟨_, _, head'⟩
      obtain ⟨eqk, eqc⟩ := ih _ _ tail'
      exact ⟨by rw [eqk], eqc⟩

theorem Reaches.label_unique {ps : List Panel} {a : State} {X D lower upper : ℝ} {l k : Label}
    (first : Reaches ps a X D lower upper l) (second : Reaches ps a X D lower upper k) : l = k := by
  obtain ⟨_, _, _, _, run, _, label⟩ := first
  obtain ⟨_, _, _, _, run', _, label'⟩ := second
  obtain ⟨rfl, rfl⟩ := run.deterministic run'
  exact label.symm.trans label'

end Navier.StationaryFaceLimits
