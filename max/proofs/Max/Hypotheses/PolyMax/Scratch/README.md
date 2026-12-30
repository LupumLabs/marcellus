# PolyMax scratch

Research work in progress for PolyMax, kept in the tree so that it survives the session:
Lean statements and proofs not yet in the library, Lean `Float` programs whose output is
evidence only, the configurations they read, and the reports of the agents that wrote them.
Nothing outside `Scratch` imports a scratch module. A result moves into the library in its own
gated slice.

One directory per inquiry, each with a `README.md` that maps every claim to its program, its
records and the command that produced it:

- `Census/`: crests of two negative charges among m positive ones; records with 2m − 1
  (fifteenth session). Subdirectories `Climb/`, `Gadget/`, `Lift/`, `Random/`, one per search
  agent and its verifier, and the recount program `Census.lean`.
- `Maxima/`: M ≤ m, local maxima of the potential of coplanar charges in their plane
  (fifteenth session). Round one: `Search/`, `Lobes/`, `Flow/`, `Sheets/`, `Analysis/`; round two:
  `Support/`, `Convex/`, `Rim/`, `Sides/`, `Hunt/`, `Bridge/`; one per agent and its verifier.

## Conventions

- Every `.lean` file under `proofs/Max` is built by the default target with warnings as errors
  (`lakefile.toml`, glob `Max.+`). So a scratch file compiles clean: no `sorry` and no warnings.
  An open statement is a `def` of type `Prop` with a docstring; a proof of it is a theorem
  about that `def`. Check a file with
  `cd proofs && lake env lean -DwarningAsError=true <file>`.
- In `.lean` and `README.md` files lines are at most 100 characters. No file has trailing
  spaces, and every file ends in one newline.
- A proof file may import Mathlib, library modules and files of its own directory; nothing
  outside `Scratch` imports a scratch file.
- Every file puts its definitions in the namespace of its module name, for example
  `Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Cap` for `Maxima/Flow/Cap.lean`. A program ends
  with a top-level `def main (args : List String) : IO Unit`, which the module docstring
  documents with its arguments, and imports nothing beyond the Lean core and `Std`. Compile from
  `proofs/` to a binary under `$TMPDIR`, never in the tree:
  `lake env lean -c $TMPDIR/x.c <file>` and then
  `$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $TMPDIR/x.c -o $TMPDIR/x`.
- Records are plain text in `records/`, in the form the inquiry's `README.md` names: lines
  `CFG x y z q x y z q ...` (one configuration per line, so these can run past 100 characters),
  rows `x y z q`, or `site x y z q`, the negative sites first, comments after `#`. Each
  directory keeps a copy of every record its commands read, so a test bed can appear in several
  directories.
- Reports are in `reports/`, with the agents' words unchanged. Some directories folded their
  long lines at spaces and others kept them as written; the directory's `README.md` says which.
  Paths in the reports name the external scratch directories where the work ran
  (`/Volumes/helio-clytie/scratch/max/tmp/max.*`); the inquiry's `README.md` says where each
  program and record now lives.
- Compiled binaries and long logs stay under `$TMPDIR`.
