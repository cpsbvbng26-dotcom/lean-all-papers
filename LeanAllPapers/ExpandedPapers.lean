namespace LeanAllPapers.ExpandedPapers

/-!
Expanded formalizations based only on public abstracts / descriptions and
workspace notes, for works whose full text was not confirmed in the
workspace in the 2026-12-17 correspondence table
(local research notes (not included in this repository)).

Every theorem below is conditional, definitional, arithmetical, or a
countermodel.  Nothing here proves that a paper's empirical, historical,
or normative claim is true.  Each section records its source (URL or
file path), the premises used, and the translation choice.  Detail and
remaining unconfirmed scope are in
local research notes (not included in this repository).
-/

/-! ## The Nobility and Exemplarity of the Celibate Individual

Source (abstract): https://philarchive.org/rec/NEMTNA
Translation: celibacy as a stance, mere absence of sexual activity,
demographic continuity, overriding force, and stable/transient pleasure
are separate predicates, following the abstract's own separations.
Premise: none beyond the definitions/models stated. -/
namespace NobilityExpanded

structure Stance where
  absenceOfSexualActivity : Prop
  substantiveEthicalStance : Prop
  demographicContinuityValued : Prop
  continuityOverridesSelfDetermination : Prop
  stablePleasure : Prop
  transientPleasure : Prop

/-- Abstract: celibacy is reconsidered "not as a mere absence" but as a
substantive stance.  Model: absence with stance. -/
def stanceModel : Stance where
  absenceOfSexualActivity := True
  substantiveEthicalStance := True
  demographicContinuityValued := True
  continuityOverridesSelfDetermination := False
  stablePleasure := True
  transientPleasure := False

theorem absence_with_stance_in_model :
    stanceModel.absenceOfSexualActivity ∧
      stanceModel.substantiveEthicalStance :=
  ⟨trivial, trivial⟩

/-- Abstract: demographic continuity "need not be treated as
self-evidently overriding individual self-determination".
Model: continuity valued, yet not overriding. -/
theorem continuity_need_not_override_in_model :
    stanceModel.demographicContinuityValued ∧
      ¬ stanceModel.continuityOverridesSelfDetermination :=
  ⟨trivial, fun h => h⟩

/-- Abstract: Epicurus's distinction between stable and transient
pleasure.  The two are kept as distinct predicates; the model has the
first without the second.  No claim about Epicurus is verified. -/
theorem stable_without_transient_in_model :
    stanceModel.stablePleasure ∧ ¬ stanceModel.transientPleasure :=
  ⟨trivial, fun h => h⟩

/-- Abstract: four objections are considered (relational psychology;
self-undermining universalized antinatalism; theological parochialism;
subjectivity of QOL judgments).  Only the count stated in the abstract
is formalized. -/
inductive Objection where
  | relationalPsychology
  | selfUndermining
  | theologicalParochialism
  | qOLSubjectivity

def objections : List Objection :=
  [.relationalPsychology, .selfUndermining, .theologicalParochialism,
   .qOLSubjectivity]

theorem four_objections : objections.length = 4 := rfl

/-- Abstract's twofold structure, conditional form: if the conflation
is set aside (premise) and evaluation is re-grounded in autonomy/QOL
(premise), then evaluation is not grounded in reproductive obligation
only under the stated exclusivity premise.  The exclusivity premise is
a translation choice, not a claim verified from the abstract. -/
theorem regrounding_conditional
    {conflationSetAside groundedInAutonomy groundedInObligation : Prop}
    (h1 : conflationSetAside)
    (h2 : conflationSetAside → groundedInAutonomy)
    (hexcl : groundedInAutonomy → ¬ groundedInObligation) :
    groundedInAutonomy ∧ ¬ groundedInObligation :=
  ⟨h2 h1, hexcl (h2 h1)⟩

end NobilityExpanded

/-! ## Fragmentarian Spiritual Individualism

Source (abstract): https://philarchive.org/rec/NEMFSI
Translation: the five domains and six fragments named in the abstract
are finite enumerations; "neither nostalgic re-institutionalization
nor nihilistic dissolution" is a pair of negated predicates in a model.
Premise: none beyond the enumerations/model. -/
namespace FragmentarianExpanded

inductive Domain where
  | life
  | faith
  | society
  | ideas
  | eschatology

def domains : List Domain := [.life, .faith, .society, .ideas, .eschatology]

theorem five_domains : domains.length = 5 := rfl

/-- The six interlocking fragments named in the abstract, in order:
existential solitude; institutional detachment in faith; fusion of
intellectual and disciplinary "combat"; anti-modern aesthetics of work
and form; eschatology of finitude and glory; philosophical genealogy. -/
inductive FragmentKind where
  | existentialSolitude
  | institutionalDetachment
  | ideasAndCombat
  | antiModernAesthetics
  | finitudeAndGlory
  | genealogy

def fragmentKinds : List FragmentKind :=
  [.existentialSolitude, .institutionalDetachment, .ideasAndCombat,
   .antiModernAesthetics, .finitudeAndGlory, .genealogy]

theorem six_fragments : fragmentKinds.length = 6 := rfl

/-- Abstract: the stance is "neither nostalgic re-institutionalization
nor nihilistic dissolution".  Model only. -/
theorem neither_nostalgic_nor_nihilistic_in_model :
    ∃ nostalgic nihilistic disciplined : Prop,
      disciplined ∧ ¬ nostalgic ∧ ¬ nihilistic :=
  ⟨False, False, True, trivial, fun h => h, fun h => h⟩

/-- Abstract: four external logics of continuity are named
(bureaucratic, doctrinal, biographical, economic).  Count only. -/
inductive ContinuityLogic where
  | bureaucratic
  | doctrinal
  | biographical
  | economic

def continuityLogics : List ContinuityLogic :=
  [.bureaucratic, .doctrinal, .biographical, .economic]

theorem four_continuity_logics : continuityLogics.length = 4 := rfl

/-- Abstract: fragmentation is taken as a starting point rather than a
problem to be repaired.  Conditional form: under that starting-point
premise, repair-by-reintegration is not required; the implication
itself is the stated premise, so this records structure, not truth. -/
theorem fragmentation_as_starting_point_conditional
    {fragmentation repairRequired : Prop}
    (hstart : fragmentation → ¬ repairRequired)
    (hfrag : fragmentation) : ¬ repairRequired :=
  hstart hfrag

end FragmentarianExpanded

/-! ## Manifesto of Imperial Selfhood

Source (abstract): https://philarchive.org/rec/NEMMOI
Translation: the three registers (legislative, evaluative,
mobilizational) are an enumeration; their tensions are modelled as
co-present predicates, since the abstract calls the tensions
constitutive rather than defects to be resolved away. -/
namespace ImperialExpanded

inductive Register where
  | legislative
  | evaluative
  | mobilizational

def registers : List Register := [.legislative, .evaluative, .mobilizational]

theorem three_registers : registers.length = 3 := rfl

/-- Model: legislated stability and perpetual revaluation co-present.
This formalizes co-presence only; it does not resolve, or verify, the
philosophical tension named in the abstract. -/
theorem stability_and_revaluation_copresent_in_model :
    ∃ stability revaluation : Prop, stability ∧ revaluation :=
  ⟨True, True, trivial, trivial⟩

/-- Abstract: the essay is "exploratory and programmatic, not a
completed doctrine".  The two statuses are kept distinct in a model. -/
theorem exploratory_not_completed_in_model :
    ∃ exploratory completedDoctrine : Prop,
      exploratory ∧ ¬ completedDoctrine :=
  ⟨True, False, trivial, fun h => h⟩

/-- Abstract: the term does not denote empire as a form of state.
Conditional form with the abstract's own negation as premise. -/
theorem not_state_empire_conditional
    {personalImperialism stateEmpire : Prop}
    (h : personalImperialism → ¬ stateEmpire)
    (hp : personalImperialism) : ¬ stateEmpire :=
  h hp

end ImperialExpanded

/-! ## Machine-mediated Rediscovery

Source (abstract): https://philarchive.org/rec/NEMMRA
Translation: "neither a Mertonian multiple nor a rediscovery in the
usual sense" is formalized only under the abstract's stated reason
(the arrival was neither independent nor human), encoded as explicit
premises.  Stage counts are arithmetic from the abstract. -/
namespace MachineRediscoveryExpanded

/-- Abstract: nine recorded stages, the last three recorded
contemporaneously; hence six earlier stages.  Arithmetic only. -/
theorem nine_stages_six_plus_three : 6 + 3 = 9 := rfl

theorem earlier_stages_count : 9 - 3 = 6 := rfl

/-- Conditional form of claim (i): if a multiple requires independence
(premise) and a usual rediscovery requires a human arrival (premise),
and neither holds (premises from the abstract), then neither label
applies.  The two requirement premises are translation choices making
the abstract's "because" explicit; they are not verified here. -/
theorem neither_multiple_nor_usual_rediscovery_conditional
    {multiple usualRediscovery independent humanArrival : Prop}
    (hmult : multiple → independent)
    (hred : usualRediscovery → humanArrival)
    (hnind : ¬ independent) (hnhum : ¬ humanArrival) :
    ¬ multiple ∧ ¬ usualRediscovery :=
  ⟨fun h => hnind (hmult h), fun h => hnhum (hred h)⟩

/-- Abstract: "The paper makes no claim of mathematical novelty."
Model: a paper record with that field false. -/
structure PaperRecord where
  claimsMathematicalNovelty : Prop
  correctionRecorded : Prop

def recordModel : PaperRecord where
  claimsMathematicalNovelty := False
  correctionRecorded := True

theorem no_novelty_claim_in_model :
    ¬ recordModel.claimsMathematicalNovelty ∧
      recordModel.correctionRecorded :=
  ⟨fun h => h, trivial⟩

/-- Abstract: the record does not separate the human share from the
machine's share.  Modelled as: a separation predicate is false while
both contributions are present.  No shares are estimated. -/
theorem shares_not_separated_in_model :
    ∃ humanShare machineShare separated : Prop,
      humanShare ∧ machineShare ∧ ¬ separated :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- Abstract claim (ii), conditional form: if generation moves outside
the human agent (premise) then, under the paper's stated bridge
(premise), justification absorbs the priority search. -/
theorem justification_absorbs_priority_search_conditional
    {generationOutside justificationIncludesPrioritySearch : Prop}
    (hbridge : generationOutside → justificationIncludesPrioritySearch)
    (h : generationOutside) : justificationIncludesPrioritySearch :=
  hbridge h

end MachineRediscoveryExpanded

/-! ## Celibacy, Attachment, and the Non-Reproducing Individual

Source (abstract): https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7726682
Translation: loneliness/isolation, chosen solitude, autonomy-reading
and deactivation-reading of self-sufficiency are separate predicates.
Empirical findings reported in the abstract are premises or models,
never conclusions verified here. -/
namespace CelibacyAttachmentExpanded

/-- Abstract: two places are re-examined and two corrections are
needed.  Counts only. -/
theorem two_places_two_corrections : 2 = 2 ∧ 2 = 2 := ⟨rfl, rfl⟩

structure SolitudeClaims where
  lonelinessAssociatedWithHarm : Prop
  chosenSolitude : Prop
  loneliness : Prop

/-- Model: chosen solitude without loneliness, while the reported
association (as a premise-shaped field) is present.  This shows the
abstract's required separation is expressible; it does not verify the
meta-analytic association. -/
def solitudeModel : SolitudeClaims where
  lonelinessAssociatedWithHarm := True
  chosenSolitude := True
  loneliness := False

theorem chosen_solitude_without_loneliness_in_model :
    solitudeModel.chosenSolitude ∧ ¬ solitudeModel.loneliness ∧
      solitudeModel.lonelinessAssociatedWithHarm :=
  ⟨trivial, fun h => h, trivial⟩

/-- Abstract: attachment theory *can* read self-sufficiency as
deactivation rather than autonomy.  Model: both readings available for
the same predicate; neither reading is endorsed here. -/
theorem two_readings_of_self_sufficiency_in_model :
    ∃ selfSufficiency readAsAutonomy readAsDeactivation : Prop,
      selfSufficiency ∧ readAsAutonomy ∧ readAsDeactivation :=
  ⟨True, True, True, trivial, trivial, trivial⟩

/-- Abstract: non-reproducing helpers support the point that not every
individual must reproduce.  Pure logic: one non-reproducing individual
refutes the universal claim, for any predicate.  The biological
premise (that such helpers exist) is not verified here. -/
theorem one_nonreproducer_refutes_universal
    {Individual : Type} {reproduces : Individual → Prop}
    {helper : Individual} (h : ¬ reproduces helper) :
    ¬ ∀ x, reproduces x :=
  fun hall => h (hall helper)

/-- Abstract disclaimer: not a clinician, no clinical claims, not
medical advice; and no study of chosen ascetic celibacy as such was
found.  Model of the stated scope fields only. -/
structure Scope where
  authorIsClinician : Prop
  makesClinicalClaims : Prop
  studyOfChosenAsceticCelibacyFound : Prop

def scopeModel : Scope where
  authorIsClinician := False
  makesClinicalClaims := False
  studyOfChosenAsceticCelibacyFound := False

theorem stated_scope_in_model :
    ¬ scopeModel.authorIsClinician ∧ ¬ scopeModel.makesClinicalClaims ∧
      ¬ scopeModel.studyOfChosenAsceticCelibacyFound :=
  ⟨fun h => h, fun h => h, fun h => h⟩

end CelibacyAttachmentExpanded

/-! ## The Value of Public Boys' Schools

Source (abstract): https://philarchive.org/rec/NEMTVO-3
Translation: the five value mechanisms and five equality questions
named in the abstract are enumerations.  The access point is formalized
from the definition (boys only) already used in the existing file. -/
namespace PublicBoysExpanded

inductive Mechanism where
  | peerComposition
  | selectionByExamination
  | noFeeBarrier
  | cultureAndIdentity
  | networksAndStatus

def mechanisms : List Mechanism :=
  [.peerComposition, .selectionByExamination, .noFeeBarrier,
   .cultureAndIdentity, .networksAndStatus]

theorem five_mechanisms : mechanisms.length = 5 := rfl

inductive EqualityQuestion where
  | access
  | sorting
  | genderNorms
  | separateProvision
  | categoryDoesNotFit

def equalityQuestions : List EqualityQuestion :=
  [.access, .sorting, .genderNorms, .separateProvision, .categoryDoesNotFit]

theorem five_equality_questions : equalityQuestions.length = 5 := rfl

/-- From the abstract's definition (enrol boys only): anyone not in the
entry category is not accepted.  This is the structural access
fact the abstract says no outcome evidence removes; formalized as
definition unfolding only, with no normative conclusion added. -/
theorem not_in_category_not_accepted
    {Person : Type} {inCategory accepted : Person → Prop}
    (hdef : ∀ p, accepted p → inCategory p)
    {p : Person} (hnot : ¬ inCategory p) : ¬ accepted p :=
  fun hadm => hnot (hdef p hadm)

/-- Abstract: none of the effect studies read concerns the selective
public boys' school type, and none concerns Japan.  Model: evidence
about another type present, evidence about this type absent; hence a
conclusion about this type needs a further premise (conditional). -/
theorem evidence_gap_conditional
    {evidenceOtherType evidenceThisType conclusionThisType : Prop}
    (hother : evidenceOtherType)
    (hgap : ¬ evidenceThisType)
    (hbridge : evidenceThisType → conclusionThisType) :
    evidenceOtherType ∧ ¬ evidenceThisType ∧
      (evidenceThisType → conclusionThisType) :=
  ⟨hother, hgap, hbridge⟩

/-- Abstract conclusion: value is an open empirical question on most
points.  Model: neither the value claim nor its negation is settled
by the fields given. -/
theorem open_question_in_model :
    ∃ valueClaim settled : Prop, ¬ settled ∧ (valueClaim ∨ ¬ valueClaim) :=
  ⟨True, False, fun h => h, Or.inl trivial⟩

end PublicBoysExpanded

/-! ## Naming as Self-Experiment

Source (abstract): https://philarchive.org/rec/NEMNAS
Translation: partner's intent, information and timing handed over are
three separate fields; withholding any one is modelled by that field
being false.  "Claim, not a measurement" is a pair of distinct fields. -/
namespace NamingExpanded

structure Session where
  intentHandedOver : Prop
  informationHandedOver : Prop
  timingHandedOver : Prop

def IsSession (s : Session) : Prop :=
  s.intentHandedOver ∧ s.informationHandedOver ∧ s.timingHandedOver

/-- Abstract: "Withhold them and there is no training."  Conditional
form: if any of the three is withheld, the session condition fails. -/
theorem withheld_intent_no_session {s : Session}
    (h : ¬ s.intentHandedOver) : ¬ IsSession s :=
  fun hs => h hs.1

theorem withheld_information_no_session {s : Session}
    (h : ¬ s.informationHandedOver) : ¬ IsSession s :=
  fun hs => h hs.2.1

theorem withheld_timing_no_session {s : Session}
    (h : ¬ s.timingHandedOver) : ¬ IsSession s :=
  fun hs => h hs.2.2

/-- Abstract: solitary practice is structurally weak against precisely
the three excluded things, and the conclusion is derived from weakness,
not strength; at the present stage it is a claim, not a measurement.
Model of those stated fields only. -/
structure ConclusionStatus where
  derivedFromWeakness : Prop
  derivedFromStrength : Prop
  isClaim : Prop
  isMeasurement : Prop

def conclusionModel : ConclusionStatus where
  derivedFromWeakness := True
  derivedFromStrength := False
  isClaim := True
  isMeasurement := False

theorem conclusion_status_in_model :
    conclusionModel.derivedFromWeakness ∧
      ¬ conclusionModel.derivedFromStrength ∧
      conclusionModel.isClaim ∧ ¬ conclusionModel.isMeasurement :=
  ⟨trivial, fun h => h, trivial, fun h => h⟩

end NamingExpanded

/-! ## Justice and Algorithms / 正義論とアルゴリズム

Source (catalogue description):
https://cpsbvbng26-dotcom.vercel.app/catalog.en.html
Translation: the description calls it a map of issues connecting
algorithmic decisions to theories of justice, "not a research result".
Only that stated status is expanded; the six standpoints / five issues
of the existing file are not re-derived here, and no standpoint names
are supplied, since the description checked does not list them. -/
namespace JusticeExpanded

structure DocumentStatus where
  isMapOfIssues : Prop
  isResearchResult : Prop

def statusModel : DocumentStatus where
  isMapOfIssues := True
  isResearchResult := False

theorem map_not_research_result_in_model :
    statusModel.isMapOfIssues ∧ ¬ statusModel.isResearchResult :=
  ⟨trivial, fun h => h⟩

end JusticeExpanded

/-! ## 「30歳魔法使い」都市伝説の構造分析 (essay)

Source (catalogue description):
https://cpsbvbng26-dotcom.vercel.app/catalog.html
Translation: the description reads the legend as an inverted rite of
passage, rejects a supernatural-ability claim, and analyses "wizard"
as status, naming, and social causation.  Those are three fields in a
model; the essay-not-paper status is kept distinct. -/
namespace WizardLegendExpanded

structure Reading where
  invertedRiteOfPassage : Prop
  supernaturalAbilityClaimed : Prop
  statusReading : Prop
  namingReading : Prop
  socialCausationReading : Prop
  isEssay : Prop
  isPaper : Prop

def readingModel : Reading where
  invertedRiteOfPassage := True
  supernaturalAbilityClaimed := False
  statusReading := True
  namingReading := True
  socialCausationReading := True
  isEssay := True
  isPaper := False

theorem legend_reading_in_model :
    readingModel.invertedRiteOfPassage ∧
      ¬ readingModel.supernaturalAbilityClaimed ∧
      readingModel.statusReading ∧ readingModel.namingReading ∧
      readingModel.socialCausationReading ∧
      readingModel.isEssay ∧ ¬ readingModel.isPaper :=
  ⟨trivial, fun h => h, trivial, trivial, trivial, trivial, fun h => h⟩

end WizardLegendExpanded

/-! ## Legal Risk Management by Domain

Source (abstract):
https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7744398
Translation: legal domains are grouped exactly as the abstract's
semicolon list groups them (eight groups).  Finding counts are
arithmetic from the abstract.  "Compliance as code" elements are an
enumeration of the four practices the abstract lists. -/
namespace LegalRiskExpanded

inductive Domain where
  | copyrightDesignsTrademarks
  | personalInformation
  | contentByOthersAndRemoval
  | statementsAboutPeople
  | termsOfUseAndContract
  | accessibility
  | territorialScope
  | aiUseRisks

def domains : List Domain :=
  [.copyrightDesignsTrademarks, .personalInformation,
   .contentByOthersAndRemoval, .statementsAboutPeople,
   .termsOfUseAndContract, .accessibility, .territorialScope, .aiUseRisks]

theorem eight_domain_groups : domains.length = 8 := rfl

/-- Abstract: 5 audit records, 685 findings, 410 (60%) other than
"no problem".  Hence 275 "no problem" findings, and 410 is between
59% and 61% of 685.  Arithmetic on the abstract's numbers only. -/
theorem findings_arithmetic :
    685 - 410 = 275 ∧ 59 * 685 ≤ 410 * 100 ∧ 410 * 100 ≤ 61 * 685 := by
  decide

inductive CompliancePractice where
  | statuteQuotedFromOfficialDatabaseWithHash
  | everyQuotationNumberCitationScriptCompared
  | eachCheckBrokenOnPurposeToShowFailure
  | policyChangeAnnouncedFixedDaysAhead

def practices : List CompliancePractice :=
  [.statuteQuotedFromOfficialDatabaseWithHash,
   .everyQuotationNumberCitationScriptCompared,
   .eachCheckBrokenOnPurposeToShowFailure,
   .policyChangeAnnouncedFixedDaysAhead]

theorem four_compliance_practices : practices.length = 4 := rfl

/-- Abstract limitations: no lawyer reviewed the sites or paper;
single case; centred on Japanese law; not legal advice.  Model of the
stated limitation fields only. -/
structure Limitations where
  lawyerReviewed : Prop
  singleCase : Prop
  centredOnJapaneseLaw : Prop
  isLegalAdvice : Prop

def limitationsModel : Limitations where
  lawyerReviewed := False
  singleCase := True
  centredOnJapaneseLaw := True
  isLegalAdvice := False

theorem limitations_in_model :
    ¬ limitationsModel.lawyerReviewed ∧ limitationsModel.singleCase ∧
      limitationsModel.centredOnJapaneseLaw ∧
      ¬ limitationsModel.isLegalAdvice :=
  ⟨fun h => h, trivial, trivial, fun h => h⟩

/-- Abstract: much of what matters in law is not a property of text a
script can compare.  Conditional form: script-comparability of a text
property does not, without a bridge premise, settle the legal
question; shown by a countermodel pair. -/
theorem script_comparable_does_not_settle_law_in_model :
    ∃ scriptComparable legallySettled : Prop,
      scriptComparable ∧ ¬ legallySettled :=
  ⟨True, False, trivial, fun h => h⟩

end LegalRiskExpanded

/-! ## Trinity-Infinity I–III (descriptions only)

Sources (descriptions):
https://cpsbvbng26-dotcom.vercel.app/papers/trinity-infinity-series-iii.en.html
https://cpsbvbng26-dotcom.vercel.app/catalog.en.html
Translation: Series III is described as showing the convergence
theorem does not need three elements and holds for any n ≥ 2.  Only
the quantifier shape is formalized, conditional on that description
as premise; no operator analysis is re-proved. -/
namespace TrinityExpanded

theorem convergence_shape_conditional
    {converges : Nat → Prop}
    (h : ∀ n, 2 ≤ n → converges n) :
    converges 2 ∧ converges 3 ∧ converges 4 :=
  ⟨h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩

/-- Description: n = 3 is the smallest n for which the cyclic
permutation is not its own inverse, and this does not justify cultural
connotations of triads.  Arithmetic part only: 3 is above 2, and the
range n ≥ 2 includes values other than 3. -/
theorem three_not_the_only_case : 2 ≤ 3 ∧ 2 ≠ 3 ∧ 2 ≤ 4 ∧ 4 ≠ 3 := by
  decide

/-- Catalogue description: the dataset is the archived repository of
the three attempts, errata, verification scripts and rediscovery
route, and is "not a paper".  Model of stated fields. -/
theorem dataset_not_paper_in_model :
    ∃ isDataset isPaper containsErrata containsScripts : Prop,
      isDataset ∧ ¬ isPaper ∧ containsErrata ∧ containsScripts :=
  ⟨True, False, True, True, trivial, fun h => h, trivial, trivial⟩

end TrinityExpanded

/-! ## Sophaxis (public description / FAQ)

Sources: https://sophaxis.vercel.app/faq.html
https://sophaxis.vercel.app/press.html
Translation: moderation, peer review, DOI issuance, fees, fields and
accepted licences are separate fields/enumerations as described.
Rules are premises; implementation behaviour is not verified. -/
namespace SophaxisExpanded

inductive Field where
  | philosophy
  | mathematics
  | logic
  | philosophyOfMathematics
  | philosophyOfScience

def fields : List Field :=
  [.philosophy, .mathematics, .logic, .philosophyOfMathematics,
   .philosophyOfScience]

theorem five_fields : fields.length = 5 := rfl

inductive Licence where
  | ccBy40
  | ccBySa40
  | cc0

def licences : List Licence := [.ccBy40, .ccBySa40, .cc0]

theorem three_licences : licences.length = 3 := rfl

structure Service where
  acceptanceIsModeration : Prop
  acceptanceIsPeerReview : Prop
  issuesDois : Prop
  chargesFees : Prop
  guaranteesQuality : Prop

def serviceModel : Service where
  acceptanceIsModeration := True
  acceptanceIsPeerReview := False
  issuesDois := False
  chargesFees := False
  guaranteesQuality := False

/-- Description: acceptance is moderation, not peer review; no DOIs
issued; nothing charged; quality not guaranteed.  Model only. -/
theorem service_description_in_model :
    serviceModel.acceptanceIsModeration ∧
      ¬ serviceModel.acceptanceIsPeerReview ∧
      ¬ serviceModel.issuesDois ∧ ¬ serviceModel.chargesFees ∧
      ¬ serviceModel.guaranteesQuality :=
  ⟨trivial, fun h => h, fun h => h, fun h => h, fun h => h⟩

/-- FAQ: a record id "never changes and is never reused".
Conditional form: under an injectivity premise for id assignment,
distinct records get distinct ids.  The premise is the translation of
"never reused"; no implementation is checked. -/
theorem ids_not_reused_conditional
    {Record Id : Type} {assign : Record → Id}
    (hinj : ∀ a b, assign a = assign b → a = b)
    {a b : Record} (hne : a ≠ b) : assign a ≠ assign b :=
  fun h => hne (hinj a b h)

/-- FAQ: only an author, with an ORCID iD, may submit, and every
author must agree.  Conditional form with those rules as premises. -/
theorem listing_needs_author_orcid_agreement_conditional
    {listed submitterIsAuthor hasOrcid allAuthorsAgree : Prop}
    (hrule : listed → submitterIsAuthor ∧ hasOrcid ∧ allAuthorsAgree)
    (hlisted : listed) :
    submitterIsAuthor ∧ hasOrcid ∧ allAuthorsAgree :=
  hrule hlisted

end SophaxisExpanded

/-! ## Naval Gazette entry note

Source (abstract in the deposited note, via search result):
https://zenodo.org/records/22055553/files/otani%20tsune%20source%20note%20EN.pdf?download=1
Translation: the four facts the source is said to establish and the
four it is said not to establish are enumerations.  The ditto-mark
chain is formalized as: if every intervening line carries the ditto
mark (premise), the opening rank carries through (premise-shaped
rule).  No historical fact is verified here. -/
namespace NavalExpanded

inductive Established where
  | rankLieutenant
  | orderFourthClass
  | date11September1943
  | provisionalNumber2603_25

def established : List Established :=
  [.rankLieutenant, .orderFourthClass, .date11September1943,
   .provisionalNumber2603_25]

theorem four_established_facts : established.length = 4 := rfl

inductive NotEstablished where
  | readingOfName
  | unitOrPosting
  | birthAndDeathDates
  | lifetimeOrPosthumous

def notEstablished : List NotEstablished :=
  [.readingOfName, .unitOrPosting, .birthAndDeathDates,
   .lifetimeOrPosthumous]

theorem four_not_established : notEstablished.length = 4 := rfl

/-- Ditto chain, abstract form: lines are booleans (true = ditto mark
present).  If all lines in the chain carry the mark, then in
particular each listed line does; the rank-carry rule itself is the
explicit premise `hcarry`. -/
theorem ditto_chain_conditional
    {lines : List Bool} {rankCarriesThrough : Prop}
    (hall : ∀ b ∈ lines, b = true)
    (hcarry : (∀ b ∈ lines, b = true) → rankCarriesThrough) :
    rankCarriesThrough :=
  hcarry hall

/-- Entry numbers in the transcribed list run 2603-18 to 2603-27 in
the abstract's transcription, with the entry in question at 2603-25.
Arithmetic on those stated numbers only. -/
theorem entry_number_arithmetic :
    18 ≤ 25 ∧ 25 ≤ 27 ∧ 25 - 18 = 7 := by decide

end NavalExpanded

/-! ## Software / record descriptions

Sources: https://cpsbvbng26-dotcom.vercel.app/index.en.html
https://github.com/cpsbvbng26-dotcom/cpsbvbng26-dotcom/blob/HEAD/README.en.md
Translation: stated check kinds and entry counts only.  No
implementation correctness is claimed. -/
namespace SoftwareExpanded

/-- errata-check description: checks that every quotation appears
verbatim, occurrences are not undercounted, an item declared
unresolved has not been quietly resolved, and the artifact has not
been swapped; no inference is used in the judgement. -/
inductive ErrataCheckKind where
  | quotationVerbatim
  | occurrencesNotUndercounted
  | unresolvedNotQuietlyResolved
  | artifactNotSwapped

def errataCheckKinds : List ErrataCheckKind :=
  [.quotationVerbatim, .occurrencesNotUndercounted,
   .unresolvedNotQuietlyResolved, .artifactNotSwapped]

theorem four_errata_check_kinds : errataCheckKinds.length = 4 := rfl

theorem no_inference_in_model :
    ∃ judgementByComparison judgementByInference : Prop,
      judgementByComparison ∧ ¬ judgementByInference :=
  ⟨True, False, trivial, fun h => h⟩

/-- self-correction description: 114 entries across five statuses,
49 reconstructed after the fact, 95 checkable against a frozen
artifact and 19 resting on the author's word.  Arithmetic:
95 + 19 = 114.  Counts are as described on the page checked; they are
not re-counted here. -/
theorem self_correction_counts_arithmetic :
    95 + 19 = 114 ∧ 49 ≤ 114 := by decide

/-- self-correction description: standing claims must carry a
refutation route and unresolvable ones must say why.  Conditional
form with the rule as premise. -/
theorem unresolvable_needs_reason_conditional
    {unresolvable givesReason : Prop}
    (hrule : unresolvable → givesReason)
    (h : unresolvable) : givesReason :=
  hrule h

/-- Description: a checking tool that looks at nothing passes too, so
a passing state is broken in distinct ways and each break must fail
exactly the corresponding check.  Conditional form: under that rule
(premise), a break that fails no check contradicts the rule. -/
theorem break_must_fail_a_check_conditional
    {breakFailsCorrespondingCheck breakFailsNoCheck : Prop}
    (hrule : ¬ breakFailsNoCheck → breakFailsCorrespondingCheck)
    (h : ¬ breakFailsNoCheck) : breakFailsCorrespondingCheck :=
  hrule h

end SoftwareExpanded

/-! ## Stealth Wizard principles / Tenki Kenri-ryu (workspace notes)

Sources (workspace):
local research notes (not included in this repository) (nine definitions, ten
laws, two postulates as stated there),
local research notes (not included in this repository)
(dated provenance points and negative conditions as recorded there).
Translation: counts and conditional forms of the stated laws only.
These are creative works; no empirical truth is claimed or verified. -/
namespace CreativeWorksExpanded

theorem nine_definitions_ten_laws : 9 + 10 = 19 ∧ 10 - 9 = 1 := by decide

/-- Law 5 (rule of thumb): the switch can precede the age.  Model:
switch present, age threshold not yet reached. -/
theorem switch_can_precede_age_in_model :
    ∃ switchOccurred ageThresholdReached : Prop,
      switchOccurred ∧ ¬ ageThresholdReached :=
  ⟨True, False, trivial, fun h => h⟩

/-- Law 7 (common) and Law 8 (quagmire), conditional forms with the
laws themselves as premises: becoming implies continuing productive
action, and becoming implies the brain does not stop.  Premises are
the stated laws; nothing empirical follows. -/
theorem law7_law8_conditional
    {became continuesProductiveAction brainDoesNotStop : Prop}
    (h7 : became → continuesProductiveAction)
    (h8 : became → brainDoesNotStop)
    (h : became) :
    continuesProductiveAction ∧ brainDoesNotStop :=
  ⟨h7 h, h8 h⟩

/-- Law 9 (secrecy), conditional form: writing the specifics brings
harm back (premise as stated), so under a no-harm premise the
specifics are not written.  Pure contraposition. -/
theorem law9_contrapositive_conditional
    {writesSpecifics harmReturns : Prop}
    (h9 : writesSpecifics → harmReturns)
    (hnoharm : ¬ harmReturns) : ¬ writesSpecifics :=
  fun hw => hnoharm (h9 hw)

/-- Postulate 2 (value): a person's value does not depend on being a
wizard or not, nor on virginity or not.  Model: value present in all
four combinations of the two booleans. -/
theorem value_independent_in_model :
    ∀ wizard virgin : Bool, (fun _ _ => True) wizard virgin := by
  intro _ _
  trivial

/-- Tenki Kenri-ryu provenance dates recorded in the workspace note:
name first appears 2026-09-15; site and naming 2026-12-01; theory
revision 2026-12-03; participation rules 2026-12-04.  Encoded as
yyyymmdd naturals; only their order is formalized. -/
theorem tenki_date_order :
    20260915 < 20261201 ∧ 20261201 < 20261203 ∧ 20261203 < 20261204 := by
  decide

/-- Workspace note negative conditions: no lineage, inheritance,
membership recruitment, fees, licences or teaching; violence not
recommended; unrelated to and not approved by existing schools.
Model of the recorded fields only. -/
structure NegativeConditions where
  claimsLineage : Prop
  recruitsMembers : Prop
  chargesFees : Prop
  issuesLicences : Prop
  recommendsViolence : Prop
  approvedByExistingSchool : Prop

def negativeModel : NegativeConditions where
  claimsLineage := False
  recruitsMembers := False
  chargesFees := False
  issuesLicences := False
  recommendsViolence := False
  approvedByExistingSchool := False

theorem negative_conditions_in_model :
    ¬ negativeModel.claimsLineage ∧ ¬ negativeModel.recruitsMembers ∧
      ¬ negativeModel.chargesFees ∧ ¬ negativeModel.issuesLicences ∧
      ¬ negativeModel.recommendsViolence ∧
      ¬ negativeModel.approvedByExistingSchool :=
  ⟨fun h => h, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h⟩

end CreativeWorksExpanded

end LeanAllPapers.ExpandedPapers
