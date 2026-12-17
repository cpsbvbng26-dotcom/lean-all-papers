namespace LeanAllPapers.SoftwareSpecs

/-!
Specification-level formalizations for the software/record tools.
These verify stated rules as implications or finite-state properties.
They do not verify the actual implementations, repositories, or external
services.
-/

namespace ErrataCheck

/-- Deterministic audit abstraction: the same frozen artifact and same
errata input give the same audit result. -/
theorem deterministic_audit {Artifact Errata Result : Type}
    (audit : Artifact → Errata → Result)
    (a : Artifact) (e : Errata) : audit a e = audit a e := rfl

/-- If a quoted passage is absent from the frozen artifact, an audit rule
that flags absent quotations must flag it. -/
theorem absent_quotation_flagged {present flagged : Prop}
    (rule : ¬ present → flagged) (h : ¬ present) : flagged :=
  rule h

end ErrataCheck

namespace DepositCheck

/-- DOI metadata matches an ORCID record only under the stated equality of
identifiers.  Identifier strings are abstracted as natural numbers. -/
def Matches (doiOrcid recordOrcid : Nat) : Prop := doiOrcid = recordOrcid

theorem match_reflexive (n : Nat) : Matches n n := rfl

theorem mismatch_not_match {a b : Nat} (h : a ≠ b) : ¬ Matches a b := h

end DepositCheck

namespace ResearcherProfile

/-- One configuration generates one static profile in the abstraction.
External communication is a separate predicate; the stated design sets it
to false for the generated page. -/
structure GeneratedProfile where
  fromSingleConfig : Prop
  staticPage : Prop
  externalCommunication : Prop

def designModel : GeneratedProfile where
  fromSingleConfig := True
  staticPage := True
  externalCommunication := False

theorem design_model_properties :
    designModel.fromSingleConfig ∧ designModel.staticPage ∧
      ¬ designModel.externalCommunication :=
  ⟨trivial, trivial, fun h => h⟩

end ResearcherProfile

namespace VerificationHub

/-- Pinning discipline: a caller using pin `p` receives the workflow/tools
from commit `p`; raising the pin is the only way the received commit
changes in this abstraction. -/
def receivedCommit (pin : Nat) : Nat := pin

theorem same_pin_same_commit (p : Nat) : receivedCommit p = p := rfl

theorem different_pin_different_commit {p q : Nat} (h : p ≠ q) :
    receivedCommit p ≠ receivedCommit q := h

end VerificationHub

namespace SelfCorrection

/-- The five permitted statuses named in the dataset description. -/
inductive Status where
  | standing
  | corrected
  | withdrawn
  | unresolvable
  | open
deriving DecidableEq, Repr

def allStatuses : List Status :=
  [.standing, .corrected, .withdrawn, .unresolvable, .open]

theorem five_statuses : allStatuses.length = 5 := rfl

/-- Identifier permanence: if an identifier was ever registered and the
checker requires every historical identifier to remain present, deleting
it makes the check fail. -/
theorem deleted_identifier_fails_check
    {everRegistered currentlyPresent checkPasses : Prop}
    (rule : everRegistered → ¬ currentlyPresent → ¬ checkPasses)
    (hever : everRegistered) (hdeleted : ¬ currentlyPresent) :
    ¬ checkPasses :=
  rule hever hdeleted

/-- Status-specific required fields, as conditional rules. -/
theorem standing_requires_refutation_procedure
    {status : Status} {hasProcedure : Prop}
    (rule : status = .standing → hasProcedure)
    (h : status = .standing) : hasProcedure :=
  rule h

end SelfCorrection

namespace ReadingLedger

/-- Reading-depth categories named in the dataset description. -/
inductive ReadingDepth where
  | readWithSections
  | abstractOnly
  | bibliographicOnly
  | notReadQuotedElsewhere
  | recalledNotRead
deriving DecidableEq, Repr

theorem abstract_only_is_not_full_read :
    ReadingDepth.abstractOnly ≠ ReadingDepth.readWithSections := by decide

theorem recalled_is_not_read :
    ReadingDepth.recalledNotRead ≠ ReadingDepth.readWithSections := by decide

end ReadingLedger

namespace SocialDataExperiments

/-- Route gate: an experiment is added only through one of the named
routes.  The routes are abstracted as four propositions. -/
structure Experiment where
  jointResearch : Prop
  joss : Prop
  conference : Prop
  diamondOpenAccess : Prop
  added : Prop

def RouteGate (e : Experiment) : Prop :=
  e.added → e.jointResearch ∨ e.joss ∨ e.conference ∨ e.diamondOpenAccess

theorem added_implies_named_route {e : Experiment}
    (hgate : RouteGate e) (hadded : e.added) :
    e.jointResearch ∨ e.joss ∨ e.conference ∨ e.diamondOpenAccess :=
  hgate hadded

end SocialDataExperiments

namespace FamilyHistoryArchive

/-- Inclusion gate: a person enters only when a public record calls the
person deceased and states the relation.  No transcription is copied in
the index abstraction. -/
structure Entry where
  publicRecordSaysDeceased : Prop
  publicRecordStatesRelation : Prop
  included : Prop
  copiesTranscription : Prop

def InclusionRule (e : Entry) : Prop :=
  e.included → e.publicRecordSaysDeceased ∧
    e.publicRecordStatesRelation ∧ ¬ e.copiesTranscription

theorem included_implies_gate {e : Entry}
    (hrule : InclusionRule e) (hincluded : e.included) :
    e.publicRecordSaysDeceased ∧ e.publicRecordStatesRelation :=
  ⟨(hrule hincluded).1, (hrule hincluded).2.1⟩

end FamilyHistoryArchive

namespace BudoNotes

/-- Experience and verification are kept apart: a first-person experience
record does not by itself become verification. -/
structure Note where
  experienceRecorded : Prop
  positionDisclosed : Prop
  verified : Prop

def experienceOnly : Note where
  experienceRecorded := True
  positionDisclosed := True
  verified := False

theorem experience_is_not_verification_in_model :
    experienceOnly.experienceRecorded ∧ experienceOnly.positionDisclosed ∧
      ¬ experienceOnly.verified :=
  ⟨trivial, trivial, fun h => h⟩

end BudoNotes

namespace ProfileSite

/-- External requests are forbidden except for the user-initiated DOI
lookup, in the stated CSP design.  This is a specification implication,
not a browser verification. -/
structure Request where
  userInitiatedDoiLookup : Prop
  allowed : Prop

def CspRule (r : Request) : Prop := r.allowed → r.userInitiatedDoiLookup

theorem allowed_implies_doi_lookup {r : Request}
    (hrule : CspRule r) (hallowed : r.allowed) :
    r.userInitiatedDoiLookup :=
  hrule hallowed

end ProfileSite

namespace TrinityOperator

/-- The operator record distinguishes a sufficient norm condition from the
necessary-and-sufficient spectral-radius condition.  Formalized only as
the logical distinction: sufficiency does not imply necessity. -/
structure ConvergenceClaims where
  normCondition : Prop
  spectralCondition : Prop
  converges : Prop

def countermodel : ConvergenceClaims where
  normCondition := False
  spectralCondition := True
  converges := True

theorem convergence_without_norm_condition_in_model :
    countermodel.converges ∧ countermodel.spectralCondition ∧
      ¬ countermodel.normCondition :=
  ⟨trivial, trivial, fun h => h⟩

end TrinityOperator

end LeanAllPapers.SoftwareSpecs
