import Lake
open Lake DSL

package «lean-all-papers» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib LeanAllPapers where
