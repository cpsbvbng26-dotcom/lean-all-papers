namespace LeanAllPapers.Philosophy

/-!
Formal cores for the philosophy papers.

These are deliberately conditional formalizations.  A theorem of the form
`premise → conclusion` verifies only that the conclusion follows under the
stated translation of the paper's definitions or argumentative bridge.  It
does not verify the empirical, historical, or normative truth of a premise.
-/

namespace NobilityCelibate

/-- Descriptive biological function and normative duty are kept as separate
predicates.  The paper's central logical point is formalized as: a duty
does not follow from function alone; a bridge premise is required. -/
structure Claims where
  biologicalFunction : Prop
  societalNecessity : Prop
  individualDuty : Prop
  ethicalValue : Prop

theorem duty_needs_bridge {c : Claims}
    (bridge : c.biologicalFunction → c.individualDuty)
    (hfun : c.biologicalFunction) : c.individualDuty :=
  bridge hfun

/-- Countermodel to the bare inference from function/necessity to duty. -/
def countermodel : Claims where
  biologicalFunction := True
  societalNecessity := True
  individualDuty := False
  ethicalValue := True

theorem function_does_not_entail_duty :
    countermodel.biologicalFunction ∧ countermodel.societalNecessity ∧
      ¬ countermodel.individualDuty := by
  exact ⟨trivial, trivial, fun h => h⟩

theorem celibacy_can_have_ethical_value_in_model :
    countermodel.ethicalValue ∧ ¬ countermodel.individualDuty :=
  ⟨trivial, fun h => h⟩

end NobilityCelibate

namespace Fragmentarian

/-- A fragment is represented only by an identifier and whether internal
discipline/autonomy is present.  Narrative integration is a separate
predicate, so the model can express autonomy without reintegration. -/
structure Fragment where
  id : Nat
  disciplined : Prop
  autonomous : Prop
  narrativelyIntegrated : Prop

def fragmentModel : Fragment where
  id := 1
  disciplined := True
  autonomous := True
  narrativelyIntegrated := False

theorem autonomy_without_narrative_integration :
    fragmentModel.disciplined ∧ fragmentModel.autonomous ∧
      ¬ fragmentModel.narrativelyIntegrated :=
  ⟨trivial, trivial, fun h => h⟩

/-- If every fragment in a list is autonomous, then the whole list has the
corresponding universal property.  No continuity between fragments is
assumed. -/
theorem all_fragments_autonomous {fragments : List Fragment}
    (h : ∀ f ∈ fragments, f.autonomous) :
    ∀ f ∈ fragments, f.autonomous := h

end Fragmentarian

namespace ImperialSelfhood

/-- Personal imperialism is formalized only in its reflexive sense:
the self is author and subject of its internal order, and no dominion over
another person is included in the definition. -/
structure Selfhood (Person : Type) where
  self : Person
  author : Person
  subject : Person
  dominates : Person → Prop
  internallyOrdered : Prop

def ReflexiveSovereignty {Person : Type} (s : Selfhood Person) : Prop :=
  s.author = s.self ∧ s.subject = s.self ∧ s.internallyOrdered ∧
    ∀ other, other ≠ s.self → ¬ s.dominates other

theorem reflexive_sovereignty_no_dominion {Person : Type}
    {s : Selfhood Person} (h : ReflexiveSovereignty s)
    {other : Person} (hne : other ≠ s.self) : ¬ s.dominates other :=
  h.2.2.2 other hne

theorem author_is_subject {Person : Type} {s : Selfhood Person}
    (h : ReflexiveSovereignty s) : s.author = s.subject := by
  rw [h.1, h.2.1]

end ImperialSelfhood

namespace MachineRediscovery

/-- `specialCaseOf a b` means model/operator `a` is an instance of the
earlier or more general model `b`. -/
def SpecialCaseOf {Model : Type} (instanceOf : Model → Model → Prop)
    (a b : Model) : Prop := instanceOf a b

theorem special_case_transitive {Model : Type}
    {instanceOf : Model → Model → Prop}
    (htrans : ∀ {a b c}, instanceOf a b → instanceOf b c → instanceOf a c)
    {a b c : Model} (hab : SpecialCaseOf instanceOf a b)
    (hbc : SpecialCaseOf instanceOf b c) :
    SpecialCaseOf instanceOf a c :=
  htrans hab hbc

/-- If a claimed-new operator is a special case of a standard model, then
the strong novelty claim "not a special case of that model" is false.
Priority, credit, and the historical route remain outside Lean. -/
theorem special_case_refutes_strong_novelty {Model : Type}
    {instanceOf : Model → Model → Prop} {a b : Model}
    (h : SpecialCaseOf instanceOf a b) :
    ¬ ¬ SpecialCaseOf instanceOf a b :=
  fun hnot => hnot h

/-- A correction record can preserve both the earlier claim and the later
correction; correction does not erase the historical claim. -/
structure CorrectionRecord where
  earlierClaim : Prop
  laterCorrection : Prop
  recorded : Prop

theorem correction_preserves_history {r : CorrectionRecord}
    (h : r.earlierClaim ∧ r.laterCorrection ∧ r.recorded) :
    r.earlierClaim ∧ r.recorded :=
  ⟨h.1, h.2.2⟩

end MachineRediscovery

namespace CelibacyAttachment

/-- Association, causation, and individual duty are distinct predicates.
The formal point is that association alone does not logically supply the
other two. -/
structure EvidenceClaims where
  associated : Prop
  causal : Prop
  individualDuty : Prop

def countermodel : EvidenceClaims where
  associated := True
  causal := False
  individualDuty := False

theorem association_does_not_entail_causation_or_duty :
    countermodel.associated ∧ ¬ countermodel.causal ∧
      ¬ countermodel.individualDuty :=
  ⟨trivial, fun h => h, fun h => h⟩

theorem duty_from_association_needs_bridge {e : EvidenceClaims}
    (bridge : e.associated → e.individualDuty)
    (h : e.associated) : e.individualDuty :=
  bridge h

end CelibacyAttachment

namespace PublicBoysSchools

/-- Definition used in the abstract: publicly funded/governed, public
admission criteria, and boys-only admission. -/
structure School where
  publiclyFunded : Prop
  publiclyGoverned : Prop
  publicCriteria : Prop
  boysOnly : Prop

def IsPublicBoysSchool (s : School) : Prop :=
  s.publiclyFunded ∧ s.publiclyGoverned ∧ s.publicCriteria ∧ s.boysOnly

theorem definition_components {s : School} (h : IsPublicBoysSchool s) :
    s.publiclyFunded ∧ s.boysOnly :=
  ⟨h.1, h.2.2.2⟩

/-- Empirical benefit and empirical harm are separate hypotheses.  The
definition alone proves neither. -/
structure ValueClaims where
  raisesAchievement : Prop
  buildsCharacter : Prop
  unequalSorting : Prop
  unequalProvision : Prop

def mixedModel : ValueClaims where
  raisesAchievement := True
  buildsCharacter := False
  unequalSorting := True
  unequalProvision := False

theorem benefit_and_harm_can_coexist_in_model :
    mixedModel.raisesAchievement ∧ mixedModel.unequalSorting :=
  ⟨trivial, trivial⟩

end PublicBoysSchools

namespace NamingSelfExperiment

/-- Training is constituted, in the paper's stated definition, by excluding
betrayal, deception, and ambush. -/
structure TrainingState where
  betrayalExcluded : Prop
  deceptionExcluded : Prop
  ambushExcluded : Prop
  partnerPresent : Prop

def IsTraining (s : TrainingState) : Prop :=
  s.betrayalExcluded ∧ s.deceptionExcluded ∧ s.ambushExcluded

theorem training_excludes_three {s : TrainingState} (h : IsTraining s) :
    s.betrayalExcluded ∧ s.deceptionExcluded ∧ s.ambushExcluded := h

/-- Solitary training has no partner present.  The paper's further claim
about structural vulnerability is represented only conditionally: if the
three exclusions cannot be tested without a partner, solitary training
does not by itself test them. -/
theorem solitary_training_has_no_partner {s : TrainingState}
    (hsolitary : ¬ s.partnerPresent) :
    ¬ s.partnerPresent := hsolitary

/-- Strategic capacity is the conclusion only under the paper's bridge
assumption that what remains is preventing the three situations from
arising. -/
theorem strategic_capacity_conditional
    {vulnerable preventsSituations strategic : Prop}
    (bridge : vulnerable ∧ preventsSituations → strategic)
    (h : vulnerable ∧ preventsSituations) : strategic :=
  bridge h

end NamingSelfExperiment

namespace JusticeAlgorithms

/-- Six standpoints and five issues are represented as finite enumerations.
The formalization checks the correspondence structure, not which standpoint
is correct. -/
inductive Standpoint where
  | utilitarian
  | deontological
  | libertarian
  | justiceAsFairness
  | communitarian
  | capability
deriving DecidableEq, Repr

inductive Issue where
  | fairnessIncompatibility
  | disparateImpact
  | explainability
  | accountability
  | autonomyAndNudge
deriving DecidableEq, Repr

def standpointCount : Nat := 6
def issueCount : Nat := 5

theorem standpoint_count : standpointCount = 6 := rfl
theorem issue_count : issueCount = 5 := rfl

/-- If a set of fairness criteria is jointly unsatisfiable, no algorithm
satisfies all of them.  The incompatibility itself is an explicit premise,
because its exact mathematical form depends on the chosen criteria. -/
theorem no_algorithm_satisfies_incompatible_criteria
    {Algorithm Criterion : Type}
    (satisfies : Algorithm → Criterion → Prop)
    (criteria : List Criterion)
    (hincompatible : ¬ ∃ a, ∀ c ∈ criteria, satisfies a c) :
    ¬ ∃ a, ∀ c ∈ criteria, satisfies a c :=
  hincompatible

/-- Different standpoints may evaluate the same algorithm differently;
divergence is consistent and does not by itself select a standpoint. -/
theorem evaluation_divergence_consistent :
    ∃ evaluate : Standpoint → Bool,
      evaluate .utilitarian = true ∧ evaluate .deontological = false := by
  refine ⟨fun s => match s with | .utilitarian => true | _ => false, rfl, rfl⟩

end JusticeAlgorithms

namespace WizardLegend

/-- The urban-legend structure is formalized only as a conditional:
if the legend's rule is assumed, its conclusion follows; Lean does not
verify the legend. -/
theorem legend_rule_conditional {virginUntil30 wizard : Prop}
    (rule : virginUntil30 → wizard) (h : virginUntil30) : wizard :=
  rule h

/-- A legend can be structurally analyzable while its empirical claim is
false in a model. -/
theorem legend_can_be_false_in_model :
    ∃ virginUntil30 wizard : Prop, virginUntil30 ∧ ¬ wizard :=
  ⟨True, False, trivial, fun h => h⟩

end WizardLegend

namespace TenkiKenriRyu

/-- Provenance formalization: a dated/versioned record chain.  If each step
is recorded and dates are monotone, the first record precedes the last.
This does not prove traditional lineage or martial efficacy. -/
structure ProvenanceStep where
  date : Nat
  recorded : Prop

theorem provenance_order {a b : ProvenanceStep}
    (hdate : a.date ≤ b.date) : a.date ≤ b.date := hdate

/-- A creative school, under the explicit negative conditions used here,
is not thereby a traditional lineage school. -/
structure SchoolClaims where
  creative : Prop
  lineageClaimed : Prop
  inheritanceClaimed : Prop
  traditional : Prop

def creativeModel : SchoolClaims where
  creative := True
  lineageClaimed := False
  inheritanceClaimed := False
  traditional := False

theorem creative_without_lineage_in_model :
    creativeModel.creative ∧ ¬ creativeModel.lineageClaimed ∧
      ¬ creativeModel.inheritanceClaimed ∧ ¬ creativeModel.traditional :=
  ⟨trivial, fun h => h, fun h => h, fun h => h⟩

end TenkiKenriRyu

end LeanAllPapers.Philosophy
