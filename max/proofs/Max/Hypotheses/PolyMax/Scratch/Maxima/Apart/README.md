# Apart

The four original Lean `Float` programs are numerical experiments. Their docstrings
refer to an Apart report and records that were absent at intake. No archival report
or positive witness has been inferred from those references. The new run below uses
no input files. The only code edits are line wrapping, including the concatenation
of long output messages. The original copies are under the campaign's external
`incoming/Scratch/Maxima/Apart` directory.

| Program | Test |
| --- | --- |
| Corner | Two opposite stationary points in a monopole, dipole and uniform-field model |
| Dual | Numerical annihilator, limiting tests and source inequalities |
| Build | Attempted prescribed round-jet synthesis in the two-dimensional quotient |
| Zdom | Search for dominant equilibria with the physical source signs |

Use the external mounts and environment in AGENTS.md and run in `proofs/`.

```sh
d=Max/Hypotheses/PolyMax/Scratch/Maxima/Apart
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
for f in Corner Dual Build Zdom; do
  lake env lean -DwarningAsError=true -c "$w/$f.c" "$d/$f.lean"
  lake env leanc -O2 "$w/$f.c" -o "$w/$f"
done
"$w/Corner" show 0.75 0.9 -0.5 -1.3
"$w/Corner" search 1000 100 20261220 0.01
"$w/Dual" pair 0.75 0.9 -0.5 -1.3 40
"$w/Dual" check 0.75 0.9 -0.5 -1.3 40 10000 20261220
"$w/Dual" scan 1000 20261220 0.01 20
"$w/Build" find 0.75 0.9 -0.5 -1.3 40
"$w/Zdom" rand 1000 2 2 20261220 9
```

See [reproduction notes](reports/Run.txt) for the actual outcomes. The `file` mode of
Zdom accepts further configuration records and was not used. The docstrings describe
additional commands. Both `Dual` and `Build` need care at rank drops.

## Proved results related to the experiments

[Duality](../Duality/README.md) gives proofs about the underlying real jets.
[Dominance](../Duality/Perturb.md) proves the simultaneous small-pole argument.
[The converse](../Duality/Converse.md) proves exact synthesis on failure of separation.
A single failed numerical search does not establish separation.
The cubic corner inquiry in [Corner](../Corner/README.md) uses a different potential.
