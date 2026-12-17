namespace LeanAllPapers.Records

/-!
Inventory-level record formalization.

The golden-window mathematical formalization already exists elsewhere and
is intentionally not duplicated here.  This module records only the
coverage classification used by the accompanying report.
-/

inductive Coverage where
  | formalizedCore
  | conditionalCore
  | existingFormalization
  | notFormalizableAsStated
deriving DecidableEq, Repr

structure WorkRecord where
  title : String
  coverage : Coverage

def goldenWindowExisting : WorkRecord where
  title := "Golden-window conjecture resolution (existing Lean formalization)"
  coverage := .existingFormalization

theorem golden_window_not_duplicated :
    goldenWindowExisting.coverage = .existingFormalization := rfl

/-- A work is counted as covered by this project only when its core was
formalized here or already had a Lean formalization.  Conditional cores
are reported separately in the correspondence table. -/
def Covered (w : WorkRecord) : Prop :=
  w.coverage = .formalizedCore ∨ w.coverage = .existingFormalization

theorem existing_formalization_is_covered : Covered goldenWindowExisting :=
  Or.inr rfl

end LeanAllPapers.Records
