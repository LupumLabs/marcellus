import Max.Hypotheses.PolyMax.Challenge.Folds.Generic
import Max.Hypotheses.PolyMax.Challenge.Folds.Count

/-! # Singular events on a generic path

* `Folds.ae_simple` translates a path in the joint space of positions and strengths.
  For almost every translation, at each time satisfying `Path.Good`, at most one
  equilibrium is singular and its normalized kernel equations are regular.
* `Folds.Simple.local_count` bounds the variation of the total number of equilibria
  near such a time by two. Every sufficiently close distinct time is regular.

The geometric step in excluding simultaneous events is `Folds.Match.ratio`.
Matching the value and gradient of two dipoles forces the same ratio of
distances at every pole. The spatial kernel at one equilibrium and the
support condition then exclude a common conormal.
-/
