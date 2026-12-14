import Lake
open Lake DSL

package replay_io

target defectRecordIO pkg : System.FilePath := do
  let source ← inputTextFile (pkg.dir / "DefectRecordIO.c")
  let output := pkg.buildDir / "DefectRecordIO.o"
  let flags := #["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
  if System.Platform.isWindows then
    buildLeanO output source #[] flags
  else
    buildO output source #["-I", (← getLeanIncludeDir).toString] (flags.push "-fPIC")
