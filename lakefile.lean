import Lake
open Lake DSL

package cubical

lean_lib Cubical where
  globs := #[.submodules `Cubical]

lean_lib Kernel2

@[default_target]
lean_exe tests where
  root := `Tests


