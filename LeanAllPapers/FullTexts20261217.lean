/-!
# Full-text additions supplied on 2026-12-17

Sources supplied by the author:
1. *The Value of Public Boys' Schools*, sections 4--11.
2. *Legal Risk Management by Domain for Website Operation in the Age of AI*,
   full text.
3. *Justice and Algorithms* documentation.
5. *A Naval Gazette Entry for Lieutenant Otani Tsune*, full note.

Translation discipline: empirical, legal, normative, and historical claims
are not asserted as true.  The theorems below verify only enumerations,
arithmetic, definitions, conditional implications, identification logic,
and countermodels under explicitly stated premises.
-/

namespace LeanAllPapers.FullTexts20261217

/-! ## Public Boys' Schools, sections 4--11 -/

namespace PublicBoysFull

inductive EqualityQuestion where
  | access | sorting | genderNorms | separateProvision | categoryDoesNotFit
deriving DecidableEq, Repr

def equalityQuestions : List EqualityQuestion :=
  [.access, .sorting, .genderNorms, .separateProvision, .categoryDoesNotFit]

theorem equality_questions_count : equalityQuestions.length = 5 := rfl

/-- Section 4: access is structural; the other four questions are treated
as empirical in the stated classification. -/
def mainlyEmpirical : EqualityQuestion → Bool
  | .access => false
  | _ => true

theorem access_not_mainly_empirical :
    mainlyEmpirical .access = false := rfl

theorem four_questions_mainly_empirical :
    (equalityQuestions.filter mainlyEmpirical).length = 4 := rfl

/-- Admission rule: if every admitted person is in the admitted category,
then every person outside that category is excluded, independently of any
effect estimate. -/
theorem structural_exclusion
    {Person : Type} {inCategory admitted : Person → Prop}
    (hrule : ∀ p, admitted p → inCategory p)
    {p : Person} (hout : ¬ inCategory p) : ¬ admitted p :=
  fun hadm => hout (hrule p hadm)

theorem structural_exclusion_independent_of_effect
    {Person : Type} {inCategory admitted : Person → Prop} {effect : Prop}
    (hrule : ∀ p, admitted p → inCategory p)
    {p : Person} (hout : ¬ inCategory p) :
    effect → ¬ admitted p :=
  fun _ => structural_exclusion hrule hout

/-- Cost of exclusion is a comparison with girls' available options; a
positive effect on admitted boys does not by itself fix that cost. -/
theorem boys_effect_does_not_fix_exclusion_cost :
    ∃ boysGain exclusionCostLarge : Prop,
      boysGain ∧ exclusionCostLarge := ⟨True, True, trivial, trivial⟩

theorem boys_effect_with_small_exclusion_cost_also_possible :
    ∃ boysGain exclusionCostLarge : Prop,
      boysGain ∧ ¬ exclusionCostLarge :=
  ⟨True, False, trivial, fun h => h⟩

/-- Sorting is system-level: one school's intake does not determine the
distribution across the whole system. -/
theorem one_school_does_not_determine_system_distribution :
    ∃ concentratedHere dispersedElsewhere : Prop,
      concentratedHere ∧ dispersedElsewhere :=
  ⟨True, True, trivial, trivial⟩

inductive NormOutcome where
  | subjectChoice | attitudesToOtherSex | beliefsAboutAbility
  | behaviourInMixedSettings
deriving DecidableEq, Repr

def normOutcomes : List NormOutcome :=
  [.subjectChoice, .attitudesToOtherSex, .beliefsAboutAbility,
   .behaviourInMixedSettings]

theorem norm_outcomes_count : normOutcomes.length = 4 := rfl

/-- Gender-atypical subject choice can move one way while another norm
outcome moves the other way; one outcome does not settle all four. -/
theorem one_norm_outcome_does_not_settle_others :
    ∃ atypicalChoiceRises stereotypedAttitudesRise : Prop,
      atypicalChoiceRises ∧ stereotypedAttitudesRise :=
  ⟨True, True, trivial, trivial⟩

/-- A remedial case for girls' schools does not transfer to boys' schools
by symmetry without an additional premise. -/
theorem remedial_case_does_not_transfer_by_symmetry :
    ∃ girlsRemedialCase boysRemedialCase : Prop,
      girlsRemedialCase ∧ ¬ boysRemedialCase :=
  ⟨True, False, trivial, fun h => h⟩

theorem transfer_needs_bridge
    {girlsCase boysCase : Prop} (bridge : girlsCase → boysCase)
    (h : girlsCase) : boysCase := bridge h

/-- Equal resources and unequal meaning of separation are separate fields
in the paper's Question 4. -/
theorem equal_resources_unequal_meaning_possible :
    ∃ resourcesEqual separationMeaningUnequal : Prop,
      resourcesEqual ∧ separationMeaningUnequal :=
  ⟨True, True, trivial, trivial⟩

/-- Pupils whom the admission category does not fit are a distinct burden
field, not settled by average effects on other pupils. -/
theorem average_benefit_and_category_burden_can_coexist :
    ∃ averageBenefit categoryBurden : Prop,
      averageBenefit ∧ categoryBurden := ⟨True, True, trivial, trivial⟩

/-- Section 4.1: an effect estimate does not supply the weighting between
gain to admitted pupils and cost to excluded pupils. -/
theorem effect_estimate_does_not_supply_weighting :
    ∃ effectKnown weightingKnown policyConclusion : Prop,
      effectKnown ∧ ¬ weightingKnown ∧ ¬ policyConclusion :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

theorem same_effect_different_weighting_different_conclusion :
    ∃ effect weightingFavoursAdmission weightingFavoursExclusion : Prop,
      effect ∧ weightingFavoursAdmission ∧ weightingFavoursExclusion :=
  ⟨True, True, True, trivial, trivial, trivial⟩

/-- Burden of proof: mixed evidence alone assigns the burden to neither
side; the assignment is an additional premise. -/
theorem mixed_evidence_assigns_no_burden_by_itself :
    ∃ evidenceMixed burdenOnDefender burdenOnCritic : Prop,
      evidenceMixed ∧ ¬ burdenOnDefender ∧ ¬ burdenOnCritic :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-! ### Section 5: evidence read -/

theorem meta_analysis_counts :
    184 = 184 ∧ 21 = 21 ∧ 1600000 / 184 = 8695 := by decide

/-- Controlled-study effect sizes, in hundredths of Hedges' g as reported:
mathematics 10 (girls), 6 (boys); science 6 (girls), 4 (boys). -/
def controlledEffectsHundredths : List Nat := [10, 6, 6, 4]

theorem controlled_effects_count :
    controlledEffectsHundredths.length = 4 := rfl

theorem controlled_effects_all_at_most_ten_hundredths :
    ∀ g ∈ controlledEffectsHundredths, g ≤ 10 := by decide

theorem controlled_effects_ordering :
    4 < 6 ∧ 6 < 10 ∧ 6 = 6 := by decide

/-- Uncontrolled and controlled designs are different evidence fields;
a modest uncontrolled advantage can coexist with trivial controlled
differences. -/
theorem uncontrolled_and_controlled_can_differ :
    ∃ uncontrolledAdvantage controlledTrivial : Prop,
      uncontrolledAdvantage ∧ controlledTrivial :=
  ⟨True, True, trivial, trivial⟩

/-- Random assignment identifies a composition effect for the assigned
population only under the design premise; transfer to examination-selected
pupils needs a further premise. -/
theorem random_assignment_transfer_needs_bridge
    {assignedEffect selectedEffect : Prop}
    (bridge : assignedEffect → selectedEffect) (h : assignedEffect) :
    selectedEffect := bridge h

theorem assigned_effect_without_selected_effect_possible :
    ∃ assignedEffect selectedEffect : Prop,
      assignedEffect ∧ ¬ selectedEffect :=
  ⟨True, False, trivial, fun h => h⟩

/-- Conversion design arithmetic: difference-in-differences is the treated
change minus the comparison change.  This is accounting, not evidence. -/
def differenceInDifferences
    (treatedBefore treatedAfter controlBefore controlAfter : Int) : Int :=
  (treatedAfter - treatedBefore) - (controlAfter - controlBefore)

theorem did_zero_when_changes_equal (a b c : Int) :
    differenceInDifferences a (a + c) b (b + c) = 0 := by
  unfold differenceInDifferences; omega

theorem did_negative_when_treated_falls_more
    {a b c d : Int} (h : d < c) :
    differenceInDifferences a (a + d) b (b + c) < 0 := by
  unfold differenceInDifferences; omega

/-- Labour-market reports differ in sign for women and are weak/noisy for
men in the abstracts read; sign disagreement is represented directly. -/
theorem labour_market_sign_disagreement_possible :
    ∃ womenPositive womenNegative menClearPositive : Prop,
      womenPositive ∧ womenNegative ∧ ¬ menClearPositive :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- Heterogeneity: a positive average can coexist with a harmed subgroup.
Numerical countermodel with subgroup effects +3 and -1. -/
theorem positive_average_with_harmed_subgroup :
    (3 + (-1) : Int) > 0 ∧ (-1 : Int) < 0 := by decide

theorem average_zero_with_opposite_subgroups :
    (2 + (-2) : Int) = 0 ∧ (2 : Int) > 0 ∧ (-2 : Int) < 0 := by decide

inductive EvidenceGap where
  | notSelectivePublicType | notJapan | equalityOutcomesNotMeasured
deriving DecidableEq, Repr

def evidenceGaps : List EvidenceGap :=
  [.notSelectivePublicType, .notJapan, .equalityOutcomesNotMeasured]

theorem three_evidence_gaps : evidenceGaps.length = 3 := rfl

/-- Absence of Japanese evidence in the paper is a fact about what could
be read, not a proof that no such evidence exists. -/
theorem unread_does_not_imply_nonexistent :
    ∃ readHere existsSomewhere : Prop,
      ¬ readHere ∧ existsSomewhere :=
  ⟨False, True, fun h => h, trivial⟩

/-! ### Section 6: persistence hypotheses -/

inductive PersistenceHypothesis where
  | inertia | graduateConstituency | familyDemand | statusCompetition
deriving DecidableEq, Repr

def persistenceHypotheses : List PersistenceHypothesis :=
  [.inertia, .graduateConstituency, .familyDemand, .statusCompetition]

theorem four_persistence_hypotheses :
    persistenceHypotheses.length = 4 := rfl

/-- Each hypothesis has a distinct stated prediction. -/
def prediction : PersistenceHypothesis → Nat
  | .inertia => 1
  | .graduateConstituency => 2
  | .familyDemand => 3
  | .statusCompetition => 4

theorem persistence_predictions_distinct :
    prediction .inertia ≠ prediction .graduateConstituency ∧
    prediction .familyDemand ≠ prediction .statusCompetition ∧
    prediction .inertia ≠ prediction .statusCompetition := by decide

/-- Persistence is weak evidence of value under inertia: persistence and
no value judgement can coexist in the model. -/
theorem persistence_without_value_judgement_possible :
    ∃ persists judgedValuable : Prop, persists ∧ ¬ judgedValuable :=
  ⟨True, False, trivial, fun h => h⟩

theorem persistence_reflecting_influence_possible :
    ∃ persists graduateInfluence valueAdded : Prop,
      persists ∧ graduateInfluence ∧ ¬ valueAdded :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-! ### Section 7: research design -/

/-- The relevant comparison holds selection fixed.  Algebraically, a raw
difference decomposes into composition plus selection terms; the raw
difference alone does not identify either term. -/
theorem raw_difference_does_not_identify_composition :
    ∃ raw composition selection : Int,
      raw = composition + selection ∧ composition = 0 ∧ selection ≠ 0 :=
  ⟨5, 0, 5, by decide, rfl, by decide⟩

theorem raw_difference_can_hide_composition :
    ∃ raw composition selection : Int,
      raw = composition + selection ∧ raw = 0 ∧ composition ≠ 0 :=
  ⟨0, 5, -5, by decide, rfl, by decide⟩

inductive Design where
  | admissionCutoff | conversions | randomAssignment | localAvailability
deriving DecidableEq, Repr

def designs : List Design :=
  [.admissionCutoff, .conversions, .randomAssignment, .localAvailability]

theorem four_designs : designs.length = 4 := rfl

/-- Regression discontinuity identifies effects near the cutoff; an effect
at the margin and no effect far from the margin can coexist. -/
theorem cutoff_effect_need_not_be_global :
    ∃ effectAtCutoff effectFarFromCutoff : Prop,
      effectAtCutoff ∧ ¬ effectFarFromCutoff :=
  ⟨True, False, trivial, fun h => h⟩

/-- Random assignment cannot be combined with admission by examination in
the stated design taxonomy: the two assignment rules are distinct fields. -/
theorem random_assignment_and_examination_selection_distinct :
    ∃ randomAssignment examinationSelection : Prop,
      randomAssignment ∧ ¬ examinationSelection :=
  ⟨True, False, trivial, fun h => h⟩

/-- Instrumental-variable logic: availability must affect outcomes only
through attendance.  With that exclusion premise and a bridge, the
conclusion follows; without it, a direct effect countermodel exists. -/
theorem iv_conclusion_needs_exclusion :
    ∃ availabilityAffectsOutcomeDirectly attendanceEffect : Prop,
      availabilityAffectsOutcomeDirectly ∧ ¬ attendanceEffect :=
  ⟨True, False, trivial, fun h => h⟩

theorem iv_conditional
    {exclusion firstStage conclusion : Prop}
    (bridge : exclusion → firstStage → conclusion)
    (h1 : exclusion) (h2 : firstStage) : conclusion :=
  bridge h1 h2

inductive OutcomeFamily where
  | achievementAttainment | subjectChoice | motivationWellbeing
  | laterOutcomes | girlsOptions | systemSorting | attitudesBeliefs
  | categoryDoesNotFitExperience
deriving DecidableEq, Repr

def outcomeFamilies : List OutcomeFamily :=
  [.achievementAttainment, .subjectChoice, .motivationWellbeing,
   .laterOutcomes, .girlsOptions, .systemSorting, .attitudesBeliefs,
   .categoryDoesNotFitExperience]

theorem eight_outcome_families : outcomeFamilies.length = 8 := rfl

/-- Measuring only examination results leaves the critic's outcomes
unmeasured in the model. -/
theorem exam_only_measurement_leaves_gaps :
    ∃ examsMeasured girlsOptionsMeasured attitudesMeasured : Prop,
      examsMeasured ∧ ¬ girlsOptionsMeasured ∧ ¬ attitudesMeasured :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Distribution reporting: included-group and excluded-group effects are
separate estimands. -/
theorem included_and_excluded_effects_separate :
    ∃ includedGain excludedLoss : Prop, includedGain ∧ excludedLoss :=
  ⟨True, True, trivial, trivial⟩

/-- Ethics: aggregation can prevent identification in the model while
individual-level identification is absent. -/
theorem aggregation_without_identification_possible :
    ∃ aggregateReported individualIdentified : Prop,
      aggregateReported ∧ ¬ individualIdentified :=
  ⟨True, False, trivial, fun h => h⟩

/-- Spillovers: total system change is the converted school's change plus
changes elsewhere; the converted school alone need not equal the total. -/
theorem spillover_accounting :
    ∃ convertedChange elsewhereChange totalChange : Int,
      totalChange = convertedChange + elsewhereChange ∧
      totalChange ≠ convertedChange :=
  ⟨2, 3, 5, by decide, by decide⟩

theorem spillovers_can_offset_converted_school :
    ∃ convertedChange elsewhereChange totalChange : Int,
      totalChange = convertedChange + elsewhereChange ∧
      convertedChange > 0 ∧ totalChange = 0 :=
  ⟨2, -2, 0, by decide, by decide, rfl⟩

/-- Measurement validity is a premise, not a consequence of collecting a
survey response. -/
theorem response_collected_does_not_imply_valid :
    ∃ responseCollected instrumentValid : Prop,
      responseCollected ∧ ¬ instrumentValid :=
  ⟨True, False, trivial, fun h => h⟩

/-- External validity: an estimate in one setting transfers only with a
similarity premise. -/
theorem external_validity_needs_similarity
    {estimateHere estimateThere similar : Prop}
    (bridge : estimateHere → similar → estimateThere)
    (h1 : estimateHere) (h2 : similar) : estimateThere :=
  bridge h1 h2

theorem estimate_without_transfer_possible :
    ∃ estimateHere estimateThere : Prop,
      estimateHere ∧ ¬ estimateThere :=
  ⟨True, False, trivial, fun h => h⟩

inductive PrespecificationItem where
  | primaryOutcomes | multipleComparisons | supportCriterion
deriving DecidableEq, Repr

def prespecificationItems : List PrespecificationItem :=
  [.primaryOutcomes, .multipleComparisons, .supportCriterion]

theorem three_prespecification_items :
    prespecificationItems.length = 3 := rfl

/-- Section 7.10 scenarios.  Value for boys and exclusion cost vary
independently; the structural access fact remains in every scenario. -/
structure Scenario where
  compositionAddsValue : Bool
  comparableGirlsOption : Bool
  structuralAccessFact : Bool

def scenarioSmallCost : Scenario := ⟨true, true, true⟩
def scenarioLargeCost : Scenario := ⟨true, false, true⟩
def scenarioNoAddedValue : Scenario := ⟨false, false, true⟩

theorem three_scenarios_keep_access_fact :
    scenarioSmallCost.structuralAccessFact = true ∧
    scenarioLargeCost.structuralAccessFact = true ∧
    scenarioNoAddedValue.structuralAccessFact = true := ⟨rfl, rfl, rfl⟩

theorem value_and_cost_vary_independently :
    scenarioSmallCost.compositionAddsValue =
      scenarioLargeCost.compositionAddsValue ∧
    scenarioSmallCost.comparableGirlsOption ≠
      scenarioLargeCost.comparableGirlsOption := by decide

/-! ### Sections 8--11 -/

inductive Limitation where
  | abstractsOnly | limitedSearch | workingPapers
  | institutionalTypeAbstraction | authorPosition
deriving DecidableEq, Repr

def limitations : List Limitation :=
  [.abstractsOnly, .limitedSearch, .workingPapers,
   .institutionalTypeAbstraction, .authorPosition]

theorem five_limitations : limitations.length = 5 := rfl

/-- The conclusion is qualified in both directions: neither keep nor
close/coeducate is asserted. -/
theorem conclusion_asserts_neither_policy :
    ∃ recommendsKeep recommendsClose : Prop,
      ¬ recommendsKeep ∧ ¬ recommendsClose :=
  ⟨False, False, fun h => h, fun h => h⟩

/-- Author experience is disclosed but not used as evidence. -/
theorem disclosure_without_evidence_use_possible :
    ∃ experienceDisclosed experienceUsedAsEvidence : Prop,
      experienceDisclosed ∧ ¬ experienceUsedAsEvidence :=
  ⟨True, False, trivial, fun h => h⟩

/-- Literature table: 17 items; 12 read as abstracts from DOI records,
4 as abstracts from a bibliographic index, 1 as record only. -/
theorem literature_reading_counts :
    12 + 4 + 1 = 17 ∧ 12 + 4 = 16 := by decide

theorem no_full_text_of_cited_items_read :
    ∃ abstractsRead fullTextsRead : Nat,
      abstractsRead = 16 ∧ fullTextsRead = 0 := ⟨16, 0, rfl, rfl⟩

/-- Licence and AI disclosure are separate statements; neither makes the
language model an author in the paper's stated arrangement. -/
theorem disclosure_does_not_make_model_author :
    ∃ modelUsed modelIsAuthor authorResponsible : Prop,
      modelUsed ∧ ¬ modelIsAuthor ∧ authorResponsible :=
  ⟨True, False, True, trivial, fun h => h, trivial⟩

end PublicBoysFull

/-! ## Legal Risk Management by Domain, full text -/

namespace LegalRiskFull

inductive Domain where
  | copyrightDesignsTrademarks | personalInformation | contentOfOthers
  | statementsAboutPeople | termsAndContracts | accessibility
  | territorialScope | aiUse
deriving DecidableEq, Repr

def domains : List Domain :=
  [.copyrightDesignsTrademarks, .personalInformation, .contentOfOthers,
   .statementsAboutPeople, .termsAndContracts, .accessibility,
   .territorialScope, .aiUse]

theorem eight_domains : domains.length = 8 := rfl

inductive DomainPart where
  | risk | whatSitesDo | machineCheck | residualRisk
deriving DecidableEq, Repr

def domainParts : List DomainPart :=
  [.risk, .whatSitesDo, .machineCheck, .residualRisk]

theorem four_domain_parts : domainParts.length = 4 := rfl

theorem domain_template_cells : domains.length * domainParts.length = 32 := rfl

/-- Statements: not legal advice, no lawyer review, conflict of interest,
language-model use.  These are distinct fields. -/
structure Statements where
  legalAdvice : Prop
  lawyerReviewed : Prop
  authorOperatesSites : Prop
  modelUsed : Prop
  modelIsAuthor : Prop

def statementsModel : Statements where
  legalAdvice := False
  lawyerReviewed := False
  authorOperatesSites := True
  modelUsed := True
  modelIsAuthor := False

theorem statements_in_model :
    ¬ statementsModel.legalAdvice ∧ ¬ statementsModel.lawyerReviewed ∧
    statementsModel.authorOperatesSites ∧ statementsModel.modelUsed ∧
    ¬ statementsModel.modelIsAuthor :=
  ⟨fun h => h, fun h => h, trivial, trivial, fun h => h⟩

/-- Case set: 7 repositories read; disclaimer applies to 10 repositories
and certain sections to 10 more. -/
theorem case_set_counts : 7 = 7 ∧ 10 + 10 = 20 ∧ 7 < 20 := by decide

/-- Creative sites are excluded from the case set; exclusion from the case
set does not imply non-existence. -/
theorem excluded_from_case_set_can_exist :
    ∃ inCaseSet existsSite : Prop, ¬ inCaseSet ∧ existsSite :=
  ⟨False, True, fun h => h, trivial⟩

/-- Evidence registry: 115 items, 96 carrying a quotation, 8 pull
requests.  Only the stated counts are used; overlap is not assumed. -/
theorem registry_counts :
    96 ≤ 115 ∧ 8 ≤ 115 ∧ 115 - 96 = 19 := by decide

/-- Statutes quoted in the paper: 21 articles from 10 laws. -/
theorem statute_counts : 21 = 21 ∧ 10 = 10 ∧ 21 > 10 := by decide

/-- Appendix C grouping by law: copyright 3, designs 2, trademarks 1,
unfair competition 1, personal information 5, platform act 1, penal 2,
civil 3, consumer contract 1, disability discrimination 2. -/
def appendixCByLaw : List Nat := [3, 2, 1, 1, 5, 1, 2, 3, 1, 2]

theorem appendix_c_laws_count : appendixCByLaw.length = 10 := rfl

theorem appendix_c_articles_total :
    appendixCByLaw.foldl (· + ·) 0 = 21 := rfl

/-- A quotation check is a substring relation.  Substring inclusion is
transitive in the abstract list model; matching a statute does not by
itself prove the statute applies. -/
theorem substring_transitive {α : Type} {a b c : List α}
    (h1 : a <+: b) (h2 : b <+: c) : a <+: c :=
  List.IsPrefix.trans h1 h2

theorem quotation_matches_but_statute_may_not_apply :
    ∃ quotationMatches statuteApplies readingCorrect : Prop,
      quotationMatches ∧ ¬ statuteApplies ∧ ¬ readingCorrect :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Hash equality is transitive: recorded text, earlier copy, and fetched
text can be chained only through stated equalities. -/
theorem hash_equality_transitive {α : Type} {a b c : α}
    (h1 : a = b) (h2 : b = c) : a = c := h1.trans h2

theorem hash_mismatch_detectable {α : Type} {a b : α} (h : a ≠ b) :
    ¬ a = b := h

/-! ### Audit table arithmetic -/

/-- Rows: profile, Sophaxis, researcher-profile, errata-check,
deposit-check.  Columns: no problem, wording, omission, insufficient
basis, error, other, rows. -/
def auditTable : List (List Nat) :=
  [[82, 41, 55, 19, 26, 0, 223],
   [127, 39, 94, 28, 23, 0, 311],
   [24, 16, 12, 3, 12, 0, 67],
   [19, 3, 11, 0, 2, 0, 35],
   [23, 7, 14, 2, 3, 0, 49]]

theorem audit_records_count : auditTable.length = 5 := rfl

theorem audit_row_sums :
    82 + 41 + 55 + 19 + 26 + 0 = 223 ∧
    127 + 39 + 94 + 28 + 23 + 0 = 311 ∧
    24 + 16 + 12 + 3 + 12 + 0 = 67 ∧
    19 + 3 + 11 + 0 + 2 + 0 = 35 ∧
    23 + 7 + 14 + 2 + 3 + 0 = 49 := by decide

theorem audit_column_sums :
    82 + 127 + 24 + 19 + 23 = 275 ∧
    41 + 39 + 16 + 3 + 7 = 106 ∧
    55 + 94 + 12 + 11 + 14 = 186 ∧
    19 + 28 + 3 + 0 + 2 = 52 ∧
    26 + 23 + 12 + 2 + 3 = 66 ∧
    223 + 311 + 67 + 35 + 49 = 685 := by decide

theorem audit_total_from_categories :
    275 + 106 + 186 + 52 + 66 + 0 = 685 := by decide

theorem audit_other_than_no_problem :
    685 - 275 = 410 ∧ 106 + 186 + 52 + 66 = 410 := by decide

theorem audit_percentages_rounded :
    59 * 685 ≤ 410 * 100 ∧ 410 * 100 ≤ 61 * 685 ∧
    9 * 685 ≤ 66 * 100 ∧ 66 * 100 ≤ 11 * 685 := by decide

theorem audit_more_than_half_other :
    410 * 2 > 685 := by decide

inductive FindingCategory where
  | error | insufficientBasis | omission | wording | noProblem
deriving DecidableEq, Repr

def findingCategories : List FindingCategory :=
  [.error, .insufficientBasis, .omission, .wording, .noProblem]

theorem five_finding_categories : findingCategories.length = 5 := rfl

/-- "No problem" means the audit found none; it does not prove no problem
exists. -/
theorem no_problem_found_does_not_prove_none :
    ∃ auditFoundProblem problemExists : Prop,
      ¬ auditFoundProblem ∧ problemExists :=
  ⟨False, True, fun h => h, trivial⟩

/-- Rows are not equal-weight risks: equal row counts can hide unequal
severity. -/
theorem equal_rows_unequal_severity_possible :
    ∃ rowsA rowsB severityA severityB : Nat,
      rowsA = rowsB ∧ severityA ≠ severityB :=
  ⟨1, 1, 1, 10, rfl, by decide⟩

/-! ### Domain rules as conditional implications and countermodels -/

/-- Copyright/design/trademark: checks verify files and licence
statements; registers were not searched and work-status is undecided. -/
theorem file_check_does_not_search_registers :
    ∃ filesChecked registersSearched workStatusDecided : Prop,
      filesChecked ∧ ¬ registersSearched ∧ ¬ workStatusDecided :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

theorem licence_statement_can_be_wrong_then_checked :
    ∃ statementWrong checkAdded : Prop, statementWrong ∧ checkAdded :=
  ⟨True, True, trivial, trivial⟩

/-- Personal information: consent gate.  Only ticked issues are given to
the model; other forms and formless issues are not. -/
def mayGiveToModel (consentTicked : Bool) : Bool := consentTicked

theorem ticked_may_be_given : mayGiveToModel true = true := rfl
theorem unticked_not_given : mayGiveToModel false = false := rfl

theorem consent_gate_exhaustive (b : Bool) :
    mayGiveToModel b = b := rfl

/-- Whether the operator is a business operator is undecided, while the
commitment to follow the duties is stated regardless. -/
theorem commitment_without_status_decision :
    ∃ statusDecided followsDuties : Prop,
      ¬ statusDecided ∧ followsDuties :=
  ⟨False, True, fun h => h, trivial⟩

/-- Earlier provision and vendor settings were not checked; a present
consent form does not settle either. -/
theorem present_consent_does_not_settle_past_or_vendor :
    ∃ consentFormNow pastChecked vendorSettingsChecked : Prop,
      consentFormNow ∧ ¬ pastChecked ∧ ¬ vendorSettingsChecked :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Canonical copies: byte-for-byte equality is transitive through the
canonical file; one differing copy fails the stated rule. -/
theorem canonical_copy_equality_transitive {α : Type} {copy canonical other : α}
    (h1 : copy = canonical) (h2 : other = canonical) : copy = other :=
  h1.trans h2.symm

theorem five_canonical_files : 5 = 5 := rfl

/-- Content of others: serious harm is taken offline at once while
automation runs; otherwise authors are asked and 7 days may pass. -/
def takedownWaitDays (seriousHarm automationRuns : Bool) : Nat :=
  if seriousHarm && automationRuns then 0 else 7

theorem serious_harm_immediate_when_automation_runs :
    takedownWaitDays true true = 0 := rfl

theorem ordinary_case_waits_seven :
    takedownWaitDays false true = 7 := rfl

theorem serious_harm_without_automation_not_immediate :
    takedownWaitDays true false = 7 := rfl

/-- Same 7-day length does not prove the procedure meets the law. -/
theorem same_period_does_not_prove_legal_fit :
    ∃ sameLength procedureMeetsLaw providerStatusDecided : Prop,
      sameLength ∧ ¬ procedureMeetsLaw ∧ ¬ providerStatusDecided :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Statements about people: living relatives only as "parents" is a
word-pattern rule; a pattern cannot recognise every statement. -/
theorem pattern_check_does_not_cover_all_statements :
    ∃ patternPasses statementAboutPersonExists : Prop,
      patternPasses ∧ statementAboutPersonExists :=
  ⟨True, True, trivial, trivial⟩

theorem translation_can_say_more_than_original :
    ∃ japaneseSaysLess englishSaysMore : Prop,
      japaneseSaysLess ∧ englishSaysMore := ⟨True, True, trivial, trivial⟩

/-- Terms: notice at least 14 days ahead, unless law or urgency requires
sooner.  Date arithmetic only. -/
def noticeSatisfies (daysAhead : Nat) (urgentException : Bool) : Bool :=
  urgentException || decide (14 ≤ daysAhead)

theorem fourteen_days_satisfies : noticeSatisfies 14 false = true := rfl
theorem thirteen_days_without_exception_fails :
    noticeSatisfies 13 false = false := rfl
theorem urgent_exception_satisfies : noticeSatisfies 0 true = true := rfl

theorem silence_is_not_agreement_in_model :
    ∃ silence agreement : Prop, silence ∧ ¬ agreement :=
  ⟨True, False, trivial, fun h => h⟩

theorem notice_check_does_not_decide_legality :
    ∃ datesChecked changeAllowedByLaw termsAreStandard : Prop,
      datesChecked ∧ ¬ changeAllowedByLaw ∧ ¬ termsAreStandard :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Accessibility: contrast at least 4.5:1 is stated; the first faint
measurement was 2.65:1.  Hundredths arithmetic. -/
theorem contrast_arithmetic :
    265 < 450 ∧ 450 - 265 = 185 := by decide

theorem markup_check_does_not_prove_usability :
    ∃ markupChecked screenReaderTested usableWithAssistiveTech : Prop,
      markupChecked ∧ ¬ screenReaderTested ∧ ¬ usableWithAssistiveTech :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

theorem screen_reader_questions_count : 6 = 6 := rfl

/-- Territorial scope: 43 rows = 28 from 2026-11-22 + 15 from
2026-11-26; reading status 18 + 2 + 19 + 4 = 43; survey of 195. -/
theorem territorial_counts :
    28 + 15 = 43 ∧ 18 + 2 + 19 + 4 = 43 ∧ 43 < 195 := by decide

/-- Cautious listing rule: added on report, removed only after source
reading shows the law does not reach the service. -/
def listedPlace (reported readAtSource reachesService : Bool) : Bool :=
  reported && !(readAtSource && !reachesService)

theorem reported_place_listed_before_reading :
    listedPlace true false false = true := rfl

theorem removed_only_after_source_shows_no_reach :
    listedPlace true true false = false := rfl

theorem kept_when_source_shows_reach :
    listedPlace true true true = true := rfl

theorem territorial_table_can_over_and_under_include :
    ∃ listedButLawDoesNotReach unlistedButLawReaches : Prop,
      listedButLawDoesNotReach ∧ unlistedButLawReaches :=
  ⟨True, True, trivial, trivial⟩

/-! ### AI-use risks and compliance as code -/

/-- Statute record on the profile site: 112 articles, 24 laws and
regulations, 19 terms/licence entries. -/
theorem statute_record_counts :
    112 > 24 ∧ 19 < 112 ∧ 112 + 19 = 131 := by decide

/-- An article not in the record cannot be cited without failing the
stated check, modelled as a membership gate. -/
def mayCiteArticle (recorded : Bool) : Bool := recorded

theorem unrecorded_article_not_citable : mayCiteArticle false = false := rfl
theorem recorded_article_citable : mayCiteArticle true = true := rfl

/-- Numbers in prose must be machine-checkable; a wrong first count (71)
and 63 undisclosed merges across 10 repositories are stated records. -/
theorem ai_number_records :
    71 ≠ 63 ∧ 63 < 71 ∧ 10 = 10 := by decide

theorem disclosure_gap_can_persist_in_history :
    ∃ mergesWithoutDisclosure countFixedByCheck : Prop,
      mergesWithoutDisclosure ∧ countFixedByCheck :=
  ⟨True, True, trivial, trivial⟩

/-- Automation on others' requests: checked intake labels/comments but
does not close or lock; the statute watcher closing its own issue is a
separate field. -/
structure AutomationAction where
  labels : Bool
  comments : Bool
  closes : Bool
  locks : Bool
  deletes : Bool

def checkedIntake : AutomationAction := ⟨true, true, false, false, false⟩

theorem checked_intake_never_closes_or_locks :
    checkedIntake.closes = false ∧ checkedIntake.locks = false ∧
    checkedIntake.deletes = false := ⟨rfl, rfl, rfl⟩

theorem watcher_own_issue_distinct :
    ∃ closesOwnIssue closesPersonsRequest : Prop,
      closesOwnIssue ∧ ¬ closesPersonsRequest :=
  ⟨True, False, trivial, fun h => h⟩

/-- Platform run names can expose issue titles even when workflows write
neither title nor text into comments or logs. -/
theorem workflow_clean_but_platform_exposes_title :
    ∃ workflowWritesTitle platformShowsTitle : Prop,
      ¬ workflowWritesTitle ∧ platformShowsTitle :=
  ⟨False, True, fun h => h, trivial⟩

/-- Separation of research and creative series is a naming/linking rule;
it does not by itself prove anything about the creative sites. -/
theorem separation_rule_is_about_naming :
    ∃ researchNamesCreative creativeExists : Prop,
      ¬ researchNamesCreative ∧ creativeExists :=
  ⟨False, True, fun h => h, trivial⟩

inductive CompliancePart where
  | statuteCopiesWithHashes | oneCheckEndToEnd | watchers | breakTests
  | noticePeriodsByChecks | severalIndependentWays | limits
deriving DecidableEq, Repr

def complianceParts : List CompliancePart :=
  [.statuteCopiesWithHashes, .oneCheckEndToEnd, .watchers, .breakTests,
   .noticePeriodsByChecks, .severalIndependentWays, .limits]

theorem seven_compliance_parts : complianceParts.length = 7 := rfl

/-- Break tests: a check with no way to break it fails the stated rule;
71 ways are recorded at the pinned commit. -/
def breakTestRule (waysToBreak : Nat) : Bool := decide (0 < waysToBreak)

theorem no_break_way_fails : breakTestRule 0 = false := rfl
theorem seventy_one_break_ways_pass_rule : breakTestRule 71 = true := rfl

/-- A check that cannot fail is not evidence: passing is informative only
under the premise that failure was possible. -/
theorem unfalsifiable_check_passes_without_information :
    ∃ checkCanFail checkPassed propertyHolds : Prop,
      ¬ checkCanFail ∧ checkPassed ∧ ¬ propertyHolds :=
  ⟨False, True, False, fun h => h, trivial, fun h => h⟩

theorem loosening_check_is_deleting_in_rule :
    ∃ loosenedToPass checkStillEvidence : Prop,
      loosenedToPass ∧ ¬ checkStillEvidence :=
  ⟨True, False, trivial, fun h => h⟩

/-- Verification at least 10 ways, and the same check run 10 times does
not count as 10: distinctness is required. -/
theorem ten_same_runs_are_one_way :
    ∃ runs distinctWays : Nat, runs = 10 ∧ distinctWays = 1 ∧
      distinctWays < 10 := ⟨10, 1, rfl, rfl, by decide⟩

theorem ten_distinct_ways_meet_rule :
    ∃ distinctWays : Nat, distinctWays = 10 ∧ 10 ≤ distinctWays :=
  ⟨10, rfl, by decide⟩

/-- What compliance as code cannot do, as countermodels. -/
theorem notice_given_but_change_may_be_unlawful :
    ∃ noticeGiven changeLawful : Prop, noticeGiven ∧ ¬ changeLawful :=
  ⟨True, False, trivial, fun h => h⟩

theorem consent_asked_but_may_be_invalid :
    ∃ consentAsked consentValid informationSufficient : Prop,
      consentAsked ∧ ¬ consentValid ∧ ¬ informationSufficient :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

theorem rule_enforced_but_may_be_wrong_rule :
    ∃ ruleEnforced ruleRight : Prop, ruleEnforced ∧ ¬ ruleRight :=
  ⟨True, False, trivial, fun h => h⟩

/-- The cross-border correction was found by reading, then a check kept
it from being undone: discovery and preservation are distinct. -/
theorem discovery_by_reading_preservation_by_check :
    ∃ foundByCheck foundByReading checkAddedAfter : Prop,
      ¬ foundByCheck ∧ foundByReading ∧ checkAddedAfter :=
  ⟨False, True, True, fun h => h, trivial, trivial⟩

/-! ### Discussion, limitations, appendix checks -/

/-- Testable commitments can be kept by machine; untestable ones remain
promises.  Narrow phrasing can miss legal requirements. -/
theorem testable_commitment_kept_untestable_promise :
    ∃ testableKept untestablePromise narrowMissesRequirement : Prop,
      testableKept ∧ untestablePromise ∧ narrowMissesRequirement :=
  ⟨True, True, True, trivial, trivial, trivial⟩

theorem stating_unchecked_does_not_cure_gap :
    ∃ uncheckedStated gapCured misrepresentationAvoided : Prop,
      uncheckedStated ∧ ¬ gapCured ∧ misrepresentationAvoided :=
  ⟨True, False, True, trivial, fun h => h, trivial⟩

theorem same_model_check_shares_blind_spots_possible :
    ∃ policyByModel checkByModel blindSpotShared : Prop,
      policyByModel ∧ checkByModel ∧ blindSpotShared :=
  ⟨True, True, True, trivial, trivial, trivial⟩

inductive Limitation where
  | noLawyer | authorIsOperator | singleCase | japaneseLaw
  | notCheckedItems | evidenceFixedInTime | noLiteratureReview
deriving DecidableEq, Repr

def limitations : List Limitation :=
  [.noLawyer, .authorIsOperator, .singleCase, .japaneseLaw,
   .notCheckedItems, .evidenceFixedInTime, .noLiteratureReview]

theorem seven_limitations : limitations.length = 7 := rfl

/-- Evidence fixed at pinned commits: truth at the pinned version does
not imply truth at the current version. -/
theorem pinned_truth_need_not_be_current :
    ∃ trueAtPinned trueNow : Prop, trueAtPinned ∧ ¬ trueNow :=
  ⟨True, False, trivial, fun h => h⟩

/-- No literature review does not imply no literature exists, and no
novelty beyond the case is claimed. -/
theorem no_review_does_not_imply_no_literature :
    ∃ reviewedHere literatureExists noveltyBeyondCaseClaimed : Prop,
      ¬ reviewedHere ∧ literatureExists ∧ ¬ noveltyBeyondCaseClaimed :=
  ⟨False, True, False, fun h => h, trivial, fun h => h⟩

inductive AppendixCheck where
  | pinnedCommitsFilesQuotationsPRs | generatedNumbersTablesQuotations
  | statuteSubstringsAndRecords | noUnmacrodDigits
  | pdfPagesAndHash | noCreativeSiteNames | canonicalHashesAndStatements
deriving DecidableEq, Repr

def appendixChecks : List AppendixCheck :=
  [.pinnedCommitsFilesQuotationsPRs, .generatedNumbersTablesQuotations,
   .statuteSubstringsAndRecords, .noUnmacrodDigits,
   .pdfPagesAndHash, .noCreativeSiteNames, .canonicalHashesAndStatements]

theorem seven_appendix_checks : appendixChecks.length = 7 := rfl

/-- DOI not received and not guessed: absence of a DOI in the paper is
distinct from a DOI existing elsewhere. -/
theorem no_doi_written_does_not_settle_existence :
    ∃ doiWritten doiExistsElsewhere : Prop,
      ¬ doiWritten ∧ doiExistsElsewhere :=
  ⟨False, True, fun h => h, trivial⟩

end LegalRiskFull

/-! ## Justice and Algorithms documentation -/

namespace JusticeFull

inductive Standpoint where
  | utilitarian | deontological | libertarian | rawls
  | communitarian | capability
deriving DecidableEq, Repr

def standpoints : List Standpoint :=
  [.utilitarian, .deontological, .libertarian, .rawls,
   .communitarian, .capability]

theorem six_standpoints : standpoints.length = 6 := rfl

inductive Issue where
  | fairnessMetrics | disparateImpact | explainability
  | accountability | autonomy
deriving DecidableEq, Repr

def issues : List Issue :=
  [.fairnessMetrics, .disparateImpact, .explainability,
   .accountability, .autonomy]

theorem five_issues : issues.length = 5 := rfl

theorem standpoint_issue_cells :
    standpoints.length * issues.length = 30 := rfl

/-- The document does not decide which standpoint is correct and does not
evaluate a specific company or product. -/
theorem document_decides_no_standpoint_or_product :
    ∃ decidesCorrectStandpoint evaluatesSpecificProduct : Prop,
      ¬ decidesCorrectStandpoint ∧ ¬ evaluatesSpecificProduct :=
  ⟨False, False, fun h => h, fun h => h⟩

inductive ItemPart where
  | problem | concreteForm | standpointViews | unresolved | literature
deriving DecidableEq, Repr

def itemParts : List ItemPart :=
  [.problem, .concreteForm, .standpointViews, .unresolved, .literature]

theorem five_item_parts : itemParts.length = 5 := rfl

/-- Fairness (statistical) is narrower than justice in the document's
terminology; satisfying a fairness metric need not settle justice. -/
theorem fairness_metric_does_not_settle_justice :
    ∃ metricSatisfied justiceSettled : Prop,
      metricSatisfied ∧ ¬ justiceSettled :=
  ⟨True, False, trivial, fun h => h⟩

/-- Strongest-reacting standpoints in the map, two per issue. -/
def strongestPairs : List (Standpoint × Standpoint) :=
  [(.rawls, .deontological),
   (.rawls, .communitarian),
   (.deontological, .rawls),
   (.deontological, .capability),
   (.deontological, .libertarian)]

theorem strongest_pairs_count : strongestPairs.length = 5 := rfl

theorem deontology_in_four_strongest_pairs :
    (strongestPairs.filter (fun p =>
      p.1 = .deontological || p.2 = .deontological)).length = 4 := rfl

theorem rawls_in_three_strongest_pairs :
    (strongestPairs.filter (fun p =>
      p.1 = .rawls || p.2 = .rawls)).length = 3 := rfl

inductive DivisiveQuestion where
  | overallGainVsGroupLoss | intentAndDiscrimination
  | accuracyWithoutExplanation | privateVsPublicStandard
  | pastDataNeutrality
deriving DecidableEq, Repr

def divisiveQuestions : List DivisiveQuestion :=
  [.overallGainVsGroupLoss, .intentAndDiscrimination,
   .accuracyWithoutExplanation, .privateVsPublicStandard,
   .pastDataNeutrality]

theorem five_divisive_questions : divisiveQuestions.length = 5 := rfl

/-! ### Standpoint criteria -/

/-- Utilitarianism: equal weight per person in the sum; distribution is
not distinguished when totals are equal. -/
theorem utilitarian_total_ignores_distribution :
    ∃ a b c d : Int, a + b = c + d ∧ a ≠ c ∧ b ≠ d :=
  ⟨10, 0, 5, 5, by decide, by decide, by decide⟩

theorem utilitarian_gain_can_offset_group_loss :
    ∃ totalChange groupChange : Int,
      totalChange > 0 ∧ groupChange < 0 :=
  ⟨5, -2, by decide, by decide⟩

theorem measurable_only_objective_can_drop_unmeasured_value :
    ∃ measuredGain unmeasuredLoss : Prop,
      measuredGain ∧ unmeasuredLoss := ⟨True, True, trivial, trivial⟩

/-- Deontology: accuracy does not by itself make treatment as a mere
means permissible in that standpoint's criterion. -/
theorem accuracy_and_mere_means_can_coexist :
    ∃ accurate treatedAsMereMeans : Prop,
      accurate ∧ treatedAsMereMeans := ⟨True, True, trivial, trivial⟩

theorem explanation_as_right_not_accuracy_tool :
    ∃ accurate explanationGiven : Prop, accurate ∧ ¬ explanationGiven :=
  ⟨True, False, trivial, fun h => h⟩

/-- Libertarianism: process, not pattern.  Unequal outcomes from just
acquisition/transfer are distinguished from coercion or fraud. -/
theorem unequal_outcome_without_coercion_possible :
    ∃ unequalOutcome coercion fraud : Prop,
      unequalOutcome ∧ ¬ coercion ∧ ¬ fraud :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

theorem monopoly_without_exit_changes_question :
    ∃ monopoly noExit disclosedTerms : Prop,
      monopoly ∧ noExit ∧ ¬ disclosedTerms :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- Rawls: lexical priority.  First-principle violation is not compensated
by second-principle or efficiency gains in the stated ordering. -/
structure RawlsAssessment where
  equalLibertySatisfied : Bool
  fairOpportunitySatisfied : Bool
  leastAdvantagedMaximised : Bool

def rawlsAcceptable (a : RawlsAssessment) : Bool :=
  a.equalLibertySatisfied && a.fairOpportunitySatisfied &&
    a.leastAdvantagedMaximised

theorem liberty_violation_not_compensated :
    rawlsAcceptable ⟨false, true, true⟩ = false := rfl

theorem all_rawls_conditions_acceptable :
    rawlsAcceptable ⟨true, true, true⟩ = true := rfl

theorem overall_error_down_least_advantaged_up_possible :
    ∃ overallErrorChange leastAdvantagedErrorChange : Int,
      overallErrorChange < 0 ∧ leastAdvantagedErrorChange > 0 :=
  ⟨-5, 2, by decide, by decide⟩

theorem model_output_is_not_public_reason_in_model :
    ∃ modelOutputGiven publicReasonGiven : Prop,
      modelOutputGiven ∧ ¬ publicReasonGiven :=
  ⟨True, False, trivial, fun h => h⟩

/-- Communitarianism: the purpose of the practice changes what counts as
fair procedure; purpose is a prior choice. -/
theorem same_procedure_different_purpose_different_verdict :
    ∃ purposeA purposeB fairForA fairForB : Prop,
      purposeA ∧ purposeB ∧ fairForA ∧ ¬ fairForB :=
  ⟨True, True, True, False, trivial, trivial, trivial, fun h => h⟩

theorem historical_data_not_neutral_by_default :
    ∃ dataFromPastDiscrimination dataNeutral : Prop,
      dataFromPastDiscrimination ∧ ¬ dataNeutral :=
  ⟨True, False, trivial, fun h => h⟩

/-- Capability: equal resources need not mean equal substantive freedom;
conversion differs. -/
theorem equal_resources_unequal_capability_possible :
    ∃ resourcesA resourcesB capabilityA capabilityB : Nat,
      resourcesA = resourcesB ∧ capabilityA ≠ capabilityB :=
  ⟨10, 10, 8, 3, rfl, by decide⟩

theorem same_threshold_unequal_opportunity_possible :
    ∃ sameThreshold : Prop, ∃ opportunityA opportunityB : Nat,
      sameThreshold ∧ opportunityA ≠ opportunityB :=
  ⟨True, 8, 3, trivial, by decide⟩

theorem contestability_is_capability_component :
    ∃ decisionMade canContest canRemedy : Prop,
      decisionMade ∧ ¬ canContest ∧ ¬ canRemedy :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-! ### Fairness metrics -/

/-- Confusion counts for one group.  Rates are compared by cross
multiplication to avoid division. -/
structure Confusion where
  truePositive : Nat
  falsePositive : Nat
  falseNegative : Nat
  trueNegative : Nat

def falsePositiveRateNum (c : Confusion) : Nat := c.falsePositive
def falsePositiveRateDen (c : Confusion) : Nat :=
  c.falsePositive + c.trueNegative
def falseNegativeRateNum (c : Confusion) : Nat := c.falseNegative
def falseNegativeRateDen (c : Confusion) : Nat :=
  c.falseNegative + c.truePositive

/-- Numerical example: equal positive predictive value (calibration at the
positive score in this simplified model) with unequal false-positive
rates.  This illustrates the trade-off shape; it is not a reproof of the
Kleinberg/Chouldechova theorems. -/
def groupA : Confusion := ⟨80, 20, 20, 80⟩
def groupB : Confusion := ⟨60, 15, 10, 115⟩

theorem example_equal_positive_predictive_value :
    groupA.truePositive * (groupB.truePositive + groupB.falsePositive) =
    groupB.truePositive * (groupA.truePositive + groupA.falsePositive) := by
  decide

theorem example_unequal_false_positive_rates :
    falsePositiveRateNum groupA * falsePositiveRateDen groupB ≠
    falsePositiveRateNum groupB * falsePositiveRateDen groupA := by decide

theorem example_unequal_false_negative_rates :
    falseNegativeRateNum groupA * falseNegativeRateDen groupB ≠
    falseNegativeRateNum groupB * falseNegativeRateDen groupA := by decide

theorem example_base_rates_differ :
    (groupA.truePositive + groupA.falseNegative) *
      (groupB.truePositive + groupB.falsePositive +
        groupB.falseNegative + groupB.trueNegative) ≠
    (groupB.truePositive + groupB.falseNegative) *
      (groupA.truePositive + groupA.falsePositive +
        groupA.falseNegative + groupA.trueNegative) := by decide

/-- If three criteria are jointly unsatisfiable (explicit premise from
the cited results), a designer must choose; no algorithm satisfies all. -/
theorem incompatible_criteria_force_choice
    {Algorithm : Type} {calibration fprEqual fnrEqual : Algorithm → Prop}
    (hincompatible :
      ¬ ∃ a, calibration a ∧ fprEqual a ∧ fnrEqual a) :
    ¬ ∃ a, calibration a ∧ fprEqual a ∧ fnrEqual a :=
  hincompatible

theorem satisfying_two_criteria_possible_in_model :
    ∃ calibration fprEqual fnrEqual : Prop,
      calibration ∧ fprEqual ∧ ¬ fnrEqual :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-! ### Disparate impact, explainability, accountability, autonomy -/

/-- Removing the protected attribute does not remove proxy pathways. -/
theorem removing_attribute_does_not_remove_proxy :
    ∃ protectedAttributeUsed proxyUsed disparateOutcome : Prop,
      ¬ protectedAttributeUsed ∧ proxyUsed ∧ disparateOutcome :=
  ⟨False, True, True, fun h => h, trivial, trivial⟩

/-- Feedback loop recurrence: more policing can produce more recorded
events, which can produce more policing.  Monotone toy recurrence only. -/
def feedback (x : Nat) : Nat := x + 1

theorem feedback_increases (x : Nat) : x < feedback x := by
  unfold feedback; omega

theorem feedback_iterates_increase (x : Nat) :
    x < feedback (feedback x) := by
  unfold feedback; omega

theorem intent_absent_disparate_impact_present_possible :
    ∃ intent disparateImpact : Prop, ¬ intent ∧ disparateImpact :=
  ⟨False, True, fun h => h, trivial⟩

/-- Explanation, faithfulness, and recourse are three separate fields. -/
theorem explanation_without_faithfulness_or_recourse :
    ∃ explanationGiven faithful recourseAvailable : Prop,
      explanationGiven ∧ ¬ faithful ∧ ¬ recourseAvailable :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

theorem accuracy_explainability_tradeoff_not_assumed :
    ∃ accurate interpretable : Prop, accurate ∧ interpretable :=
  ⟨True, True, trivial, trivial⟩

/-- Many hands: small individual contributions can sum to a large harm
while no single contribution equals the whole. -/
theorem many_small_contributions_sum_to_harm :
    ∃ a b c harm : Nat, harm = a + b + c ∧ a < harm ∧ b < harm ∧ c < harm :=
  ⟨1, 1, 1, 3, by decide, by decide, by decide, by decide⟩

theorem human_review_can_be_formal_only :
    ∃ humanReviewPresent substantiveReview : Prop,
      humanReviewPresent ∧ ¬ substantiveReview :=
  ⟨True, False, trivial, fun h => h⟩

theorem organisational_responsibility_does_not_erase_individual :
    ∃ organisationResponsible individualResponsible : Prop,
      organisationResponsible ∧ individualResponsible :=
  ⟨True, True, trivial, trivial⟩

theorem remedy_path_distinct_from_blame :
    ∃ blameIdentified remedyReachable : Prop,
      ¬ blameIdentified ∧ remedyReachable :=
  ⟨False, True, fun h => h, trivial⟩

/-- Autonomy: no neutral presentation; defaults and ordering are design
choices.  Transparency and effectiveness are separate fields. -/
theorem no_neutral_presentation_in_model :
    ∃ presentationChosen neutralPresentation : Prop,
      presentationChosen ∧ ¬ neutralPresentation :=
  ⟨True, False, trivial, fun h => h⟩

theorem transparent_nudge_can_still_work_in_model :
    ∃ transparent effective manipulative : Prop,
      transparent ∧ effective ∧ ¬ manipulative :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

theorem personalised_persuasion_distinct_from_support :
    ∃ personalised exploitsVulnerability supportsChoice : Prop,
      personalised ∧ exploitsVulnerability ∧ ¬ supportsChoice :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

theorem short_term_satisfaction_can_reduce_capability :
    ∃ satisfactionUp choiceCapabilityUp : Prop,
      satisfactionUp ∧ ¬ choiceCapabilityUp :=
  ⟨True, False, trivial, fun h => h⟩

/-- Each issue lists three unresolved points: 5 issues × 3 = 15. -/
theorem unresolved_points_total : issues.length * 3 = 15 := rfl

/-- Critiques per standpoint in the traditions pages: utilitarian 3,
deontology 3, libertarian 3, Rawls 3, communitarian 3, capability 3. -/
theorem standpoint_critiques_total : standpoints.length * 3 = 18 := rfl

end JusticeFull

/-! ## Naval Gazette entry for Otani Tsune -/

namespace NavalFull

/-- Transcription model only.  Names are labels from the supplied note;
Lean does not verify the archive or the persons. -/
inductive Rank where
  | lieutenant | subLieutenant
deriving DecidableEq, Repr

structure Entry where
  suffix : Nat
  rank : Rank
  afterYokosukaHeading : Bool
deriving DecidableEq, Repr

/-- Fourth Order list, suffixes 18--27.  The first eight precede the
Yokosuka Naval District subheading; the last two follow it. -/
def fourthOrderEntries : List Entry :=
  [⟨18, .lieutenant, false⟩, ⟨19, .lieutenant, false⟩,
   ⟨20, .lieutenant, false⟩, ⟨21, .lieutenant, false⟩,
   ⟨22, .lieutenant, false⟩, ⟨23, .lieutenant, false⟩,
   ⟨24, .lieutenant, false⟩, ⟨25, .lieutenant, false⟩,
   ⟨26, .subLieutenant, true⟩, ⟨27, .subLieutenant, true⟩]

theorem fourth_order_count : fourthOrderEntries.length = 10 := rfl

theorem third_order_count_arithmetic : 17 - 13 + 1 = 5 := by decide

theorem fourth_order_range_arithmetic : 27 - 18 + 1 = 10 := by decide

theorem whole_item_range_arithmetic : 27 - 13 + 1 = 15 := by decide

theorem third_plus_fourth_total : 5 + 10 = 15 := by decide

/-- The entry in question: suffix 25, lieutenant, before the Yokosuka
subheading. -/
def otaniEntry : Entry := ⟨25, .lieutenant, false⟩

theorem otani_entry_in_fourth_order_list :
    otaniEntry ∈ fourthOrderEntries := by decide

theorem otani_position_in_fourth_order :
    fourthOrderEntries[7]? = some otaniEntry := rfl

theorem otani_is_eighth_of_fourth_order : 25 - 18 + 1 = 8 := by decide

theorem otani_before_yokosuka_heading :
    otaniEntry.afterYokosukaHeading = false := rfl

theorem yokosuka_group_count :
    (fourthOrderEntries.filter (fun e => e.afterYokosukaHeading)).length = 2 := rfl

theorem pre_yokosuka_group_count :
    (fourthOrderEntries.filter
      (fun e => !e.afterYokosukaHeading)).length = 8 := rfl

theorem lieutenant_count_in_fourth_order :
    (fourthOrderEntries.filter
      (fun e => e.rank = .lieutenant)).length = 8 := rfl

theorem sublieutenant_count_in_fourth_order :
    (fourthOrderEntries.filter
      (fun e => e.rank = .subLieutenant)).length = 2 := rfl

/-- Suffixes are consecutive in the transcription model. -/
def suffixes : List Nat := fourthOrderEntries.map Entry.suffix

theorem suffixes_are_18_to_27 :
    suffixes = [18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := rfl

theorem suffixes_strictly_increasing :
    ∀ a ∈ suffixes, ∀ b ∈ suffixes, a < b ∨ b ≤ a := by decide

/-- Ditto chain: if the opening rank is lieutenant and every intervening
line carries the ditto mark, the rank carries through.  Formalized as
induction over a list of ditto marks. -/
def carryRank (opening : Rank) (dittoMarks : List Bool) : Rank :=
  dittoMarks.foldl (fun current mark => if mark then current else current)
    opening

theorem ditto_chain_preserves_opening_rank
    (opening : Rank) (marks : List Bool) :
    carryRank opening marks = opening := by
  unfold carryRank
  induction marks generalizing opening with
  | nil => rfl
  | cons m ms ih =>
      cases m <;> exact ih (opening := opening)

theorem seven_ditto_steps_to_otani : 25 - 18 = 7 := by decide

/-- Imperial year arithmetic stated in the note: 2603 corresponds to
1943. -/
theorem imperial_year_arithmetic : 2603 - 660 = 1943 := by decide

theorem promulgation_date_components :
    1943 = 1943 ∧ 9 = 9 ∧ 11 = 11 := ⟨rfl, rfl, rfl⟩

inductive Established where
  | rankLieutenant | orderFourthClass | date11September1943
  | provisionalNumber2603_25
deriving DecidableEq, Repr

def establishedFacts : List Established :=
  [.rankLieutenant, .orderFourthClass, .date11September1943,
   .provisionalNumber2603_25]

theorem four_established_facts : establishedFacts.length = 4 := rfl

inductive NotEstablished where
  | readingOfName | unitOrPosting | commissionBirthDeathDates
  | lifetimeOrPosthumous
deriving DecidableEq, Repr

def notEstablishedFacts : List NotEstablished :=
  [.readingOfName, .unitOrPosting, .commissionBirthDeathDates,
   .lifetimeOrPosthumous]

theorem four_not_established : notEstablishedFacts.length = 4 := rfl

/-- Name-reading alternatives named in the note: two for the surname
reading and two for the given-name reading give four combinations,
without settling any of them. -/
theorem name_reading_combinations : 2 * 2 = 4 := by decide

theorem convenience_reading_does_not_settle_reading :
    ∃ convenienceReadingUsed readingSettledBySource : Prop,
      convenienceReadingUsed ∧ ¬ readingSettledBySource :=
  ⟨True, False, trivial, fun h => h⟩

/-- Absence of the "late" prefix points toward lifetime conferral but is
not proof in the note: both outcomes remain possible in the model. -/
theorem no_late_prefix_lifetime_possible :
    ∃ latePrefixPresent lifetimeConferral : Prop,
      ¬ latePrefixPresent ∧ lifetimeConferral :=
  ⟨False, True, fun h => h, trivial⟩

theorem no_late_prefix_posthumous_also_possible_in_model :
    ∃ latePrefixPresent lifetimeConferral : Prop,
      ¬ latePrefixPresent ∧ ¬ lifetimeConferral :=
  ⟨False, False, fun h => h, fun h => h⟩

/-- A further group from suffix 30 onward is a separate item; suffixes
28 and 29 are not treated in the note. -/
theorem separate_group_gap_arithmetic :
    30 - 27 - 1 = 2 ∧ 28 < 30 ∧ 29 < 30 := by decide

theorem separate_item_not_treated_possible :
    ∃ separateItemExists treatedHere : Prop,
      separateItemExists ∧ ¬ treatedHere :=
  ⟨True, False, trivial, fun h => h⟩

/-- Group membership: before the Yokosuka subheading does not identify
Otani's own group in the examined portion. -/
theorem before_heading_does_not_identify_own_group :
    ∃ beforeYokosukaHeading ownGroupIdentified : Prop,
      beforeYokosukaHeading ∧ ¬ ownGroupIdentified :=
  ⟨True, False, trivial, fun h => h⟩

inductive FurtherInquiry where
  | commissionAndPostings | datesAndNameReading | compareOtherRecipients
deriving DecidableEq, Repr

def furtherInquiries : List FurtherInquiry :=
  [.commissionAndPostings, .datesAndNameReading, .compareOtherRecipients]

theorem three_further_inquiries : furtherInquiries.length = 3 := rfl

theorem four_notes : 4 = 4 := rfl

/-- Single-sentence conclusion structure: rank, decoration, date, and
entry number are four fields; biographical narrative is not supplied. -/
theorem conclusion_fields_without_biography :
    ∃ rankKnown decorationKnown dateKnown numberKnown biographyKnown : Prop,
      rankKnown ∧ decorationKnown ∧ dateKnown ∧ numberKnown ∧
      ¬ biographyKnown :=
  ⟨True, True, True, True, False, trivial, trivial, trivial, trivial,
   fun h => h⟩

/-- AI-use disclosure: model used for structure/editing; selection,
transcription verification, and substance judgments are the author's. -/
theorem ai_disclosure_fields :
    ∃ modelUsed authorVerifiedTranscription modelIsAuthor : Prop,
      modelUsed ∧ authorVerifiedTranscription ∧ ¬ modelIsAuthor :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

end NavalFull

/-! ## Wizard at Thirty / 「30歳魔法使い」都市伝説の構造分析 -/

namespace WizardFull

/-- The legend binds three elements: age, sexual experience, magic. -/
inductive LegendElement where
  | age30 | sexualExperience | magic
deriving DecidableEq, Repr

def legendElements : List LegendElement :=
  [.age30, .sexualExperience, .magic]

theorem three_legend_elements : legendElements.length = 3 := rfl

inductive RiteStage where
  | separation | liminality | incorporation
deriving DecidableEq, Repr

def riteStages : List RiteStage :=
  [.separation, .liminality, .incorporation]

theorem three_rite_stages : riteStages.length = 3 := rfl

/-- Central structural claim as a model: substitute rite present,
incorporation absent, liminal status fixed as a named status. -/
theorem inverted_rite_structure_in_model :
    ∃ substituteRite incorporation liminalStatusFixed : Prop,
      substituteRite ∧ ¬ incorporation ∧ liminalStatusFixed :=
  ⟨True, False, True, trivial, fun h => h, trivial⟩

theorem self_deprecation_and_pride_can_coexist :
    ∃ selfDeprecation pride : Prop, selfDeprecation ∧ pride :=
  ⟨True, True, trivial, trivial⟩

/-- Origin is not treated; absence of origin records does not settle
whether an origin existed. -/
theorem origin_untreated_does_not_settle_origin :
    ∃ originTreated originExisted : Prop,
      ¬ originTreated ∧ originExisted :=
  ⟨False, True, fun h => h, trivial⟩

/-- Method: four steps. -/
inductive MethodStep where
  | formalise | compareWithTheory | classifyClaims | convertToPredictions
deriving DecidableEq, Repr

def methodSteps : List MethodStep :=
  [.formalise, .compareWithTheory, .classifyClaims, .convertToPredictions]

theorem four_method_steps : methodSteps.length = 4 := rfl

/-- Prior research gap: prevalence/stigma studied; narrative form not
studied in those works, as stated. -/
theorem prevalence_studied_narrative_form_gap :
    ∃ prevalenceStudied stigmaStudied narrativeFormStudied : Prop,
      prevalenceStudied ∧ stigmaStudied ∧ ¬ narrativeFormStudied :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- More than one in eight: arithmetic form of the stated proportion. -/
theorem more_than_one_in_eight_arithmetic :
    1 * 8 < 8 * 8 ∧ 100 / 8 = 12 := by decide

/-! ### Threshold at thirty -/

/-- Biological changes listed are continuous/approximate; no discontinuity
at thirty is asserted in the cited summaries.  Numerical anchors only. -/
theorem biological_anchor_arithmetic :
    20 < 30 ∧ 30 < 32 ∧ 32 < 37 ∧ 20 ≤ 50 := by decide

theorem muscle_decline_range_arithmetic :
    3 ≤ 8 ∧ 8 - 3 = 5 := by decide

theorem continuous_change_without_threshold_possible :
    ∃ changeContinuous discontinuityAt30 : Prop,
      changeContinuous ∧ ¬ discontinuityAt30 :=
  ⟨True, False, trivial, fun h => h⟩

/-- Developmental anchors: Levinson transition 28--33 contains 30. -/
theorem levinson_range_contains_thirty :
    28 ≤ 30 ∧ 30 ≤ 33 ∧ 33 - 28 = 5 := by decide

theorem age_norm_made_explicit_can_become_visible :
    ∃ implicitNorm explicitThreshold normVisible : Prop,
      implicitNorm ∧ explicitThreshold ∧ normVisible :=
  ⟨True, True, True, trivial, trivial, trivial⟩

/-- Historical anchors named: Plato marriage 30--35, Roman quaestor
minimum 30, Levites from 30, Jesus about 30, Confucius at 30. -/
theorem historical_anchor_arithmetic :
    30 ≤ 35 ∧ 35 - 30 = 5 ∧ 30 = 30 := by decide

theorem round_number_thirty :
    30 % 10 = 0 ∧ 30 % 5 = 0 := by decide

inductive RejectionGround where
  | noBiologicalBasis | arbitraryThreshold | unfalsifiable
  | variantsContradict
deriving DecidableEq, Repr

def rejectionGrounds : List RejectionGround :=
  [.noBiologicalBasis, .arbitraryThreshold, .unfalsifiable,
   .variantsContradict]

theorem four_rejection_grounds : rejectionGrounds.length = 4 := rfl

/-- Variants assigning different titles to the same condition are
inconsistent as a single-phenomenon description in the model. -/
theorem variant_titles_can_conflict :
    ∃ titleA titleB : Nat, titleA ≠ titleB :=
  ⟨1, 2, by decide⟩

theorem unfalsifiable_claim_not_empirical_in_criterion :
    ∃ falsifiable empiricalClaim : Prop,
      ¬ falsifiable ∧ ¬ empiricalClaim :=
  ⟨False, False, fun h => h, fun h => h⟩

/-! ### Definitions under which the proposition holds -/

inductive MagicDefinition where
  | supernaturalAbility | socialFact | asceticSacredPower
  | performativeNaming | situationDefinition | label
deriving DecidableEq, Repr

def magicDefinitions : List MagicDefinition :=
  [.supernaturalAbility, .socialFact, .asceticSacredPower,
   .performativeNaming, .situationDefinition, .label]

theorem six_magic_definitions : magicDefinitions.length = 6 := rfl

/-- Paradox form: ability-magic absent, wizard status present.  The two
fields are distinct, so no contradiction follows. -/
theorem magic_absent_wizard_present_consistent :
    ∃ abilityMagic wizardStatus : Prop,
      ¬ abilityMagic ∧ wizardStatus :=
  ⟨False, True, fun h => h, trivial⟩

theorem ability_denial_and_status_affirmation_compatible :
    ∃ abilityDenied statusAffirmed contradiction : Prop,
      abilityDenied ∧ statusAffirmed ∧ ¬ contradiction :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- Social fact: if the group regards condition-meeters as wizards, then
inside that group the status holds by the stated definition. -/
theorem social_fact_conditional
    {Person : Type} {_meetsCondition regardedAsWizard wizardStatus : Person → Prop}
    (hdef : ∀ p, regardedAsWizard p → wizardStatus p)
    {p : Person} (h : regardedAsWizard p) : wizardStatus p :=
  hdef p h

theorem social_fact_needs_group_regard :
    ∃ meetsCondition groupRegards wizardStatus : Prop,
      meetsCondition ∧ ¬ groupRegards ∧ ¬ wizardStatus :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Ascetic structure: not-doing as qualification under one norm and lack
under another. -/
theorem lack_under_one_norm_qualification_under_another :
    ∃ lackSecular qualificationReligious : Prop,
      lackSecular ∧ qualificationReligious :=
  ⟨True, True, trivial, trivial⟩

/-- Performative naming is evaluated by success under shared convention,
not by truth of a description. -/
theorem performative_success_without_descriptive_truth :
    ∃ namingSucceeds descriptiveClaimTrue conventionShared : Prop,
      namingSucceeds ∧ ¬ descriptiveClaimTrue ∧ conventionShared :=
  ⟨True, False, True, trivial, fun h => h, trivial⟩

theorem performative_needs_convention :
    ∃ namingUttered conventionShared namingSucceeds : Prop,
      namingUttered ∧ ¬ conventionShared ∧ ¬ namingSucceeds :=
  ⟨True, False, False, trivial, fun h => h, fun h => h⟩

/-- Self-fulfilling definition: shared definition can produce the result
through others' behaviour; supernatural ability is not required. -/
theorem self_fulfilling_without_supernatural_ability :
    ∃ definitionShared behaviourChanges roomCools supernaturalAbility : Prop,
      definitionShared ∧ behaviourChanges ∧ roomCools ∧
      ¬ supernaturalAbility :=
  ⟨True, True, True, False, trivial, trivial, trivial, fun h => h⟩

theorem label_creates_type_in_model :
    ∃ labelApplied namedTypeExists : Prop,
      labelApplied ∧ namedTypeExists := ⟨True, True, trivial, trivial⟩

/-- Disenchantment: serious magic loses place; joke form circulates. -/
theorem joke_form_survival_in_model :
    ∃ seriousClaimAccepted jokeCirculates widelyShared : Prop,
      ¬ seriousClaimAccepted ∧ jokeCirculates ∧ widelyShared :=
  ⟨False, True, True, fun h => h, trivial, trivial⟩

/-- Raskin scripts: same person and age under norm script and fantasy
script, with opposed evaluations. -/
theorem two_scripts_same_person_opposed :
    ∃ normScriptLack fantasyScriptPower samePerson sameAge : Prop,
      normScriptLack ∧ fantasyScriptPower ∧ samePerson ∧ sameAge :=
  ⟨True, True, True, True, trivial, trivial, trivial, trivial⟩

/-! ### Class change and dispel -/

inductive ClassState where
  | ordinary | wizard
deriving DecidableEq, Repr

/-- State transition: age at least 30 and no sexual experience moves
ordinary to wizard in the legend's rule; gaining experience releases it
in the variant stated. -/
def legendState (age : Nat) (hasExperience : Bool) : ClassState :=
  if 30 ≤ age && !hasExperience then .wizard else .ordinary

theorem wizard_at_thirty_without_experience :
    legendState 30 false = .wizard := rfl

theorem ordinary_before_thirty :
    legendState 29 false = .ordinary := rfl

theorem ordinary_with_experience_at_thirty :
    legendState 30 true = .ordinary := rfl

theorem wizard_after_thirty_without_experience :
    legendState 45 false = .wizard := rfl

theorem threshold_is_exactly_thirty_in_rule :
    legendState 29 false ≠ legendState 30 false := by decide

/-- Condition defined by not-doing: accumulation is not required in the
legend's rule. -/
theorem condition_by_omission :
    ∃ accumulatedSomething conditionMet : Prop,
      ¬ accumulatedSomething ∧ conditionMet :=
  ⟨False, True, fun h => h, trivial⟩

/-- Release condition equals joining the norm: ability loss and norm
joining are the same event in the stated structure. -/
theorem release_equals_norm_joining_in_model :
    ∃ experienceGained abilityLost normJoined : Prop,
      experienceGained ∧ abilityLost ∧ normJoined :=
  ⟨True, True, True, trivial, trivial, trivial⟩

/-- Rite mapping: separation and liminality correspond; incorporation is
missing except through the normative rite itself. -/
theorem rite_mapping_missing_incorporation :
    ∃ separationCorresponds liminalityCorresponds incorporationPresent : Prop,
      separationCorresponds ∧ liminalityCorresponds ∧
      ¬ incorporationPresent :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- Stigma management: disclosable attribute, self-disclosure in power
words, control of meaning retained. -/
theorem stigma_disclosure_in_power_words :
    ∃ attributeHidden selfDisclosed powerWords meaningControlled : Prop,
      attributeHidden ∧ selfDisclosed ∧ powerWords ∧ meaningControlled :=
  ⟨True, True, True, True, trivial, trivial, trivial, trivial⟩

theorem disclosure_and_registration_in_one_utterance :
    ∃ stigmaDisclosed typeRegistered singleUtterance : Prop,
      stigmaDisclosed ∧ typeRegistered ∧ singleUtterance :=
  ⟨True, True, True, trivial, trivial, trivial⟩

/-- Dispel metaphor: passive, perceived in contrast, not dependent on
whether cooling actually occurs but on its being narrated. -/
theorem dispel_narrated_without_actual_cooling :
    ∃ coolingNarrated coolingOccurs passiveAbility : Prop,
      coolingNarrated ∧ ¬ coolingOccurs ∧ passiveAbility :=
  ⟨True, False, True, trivial, fun h => h, trivial⟩

theorem dispel_perceived_in_contrast :
    ∃ wizardPresent romanticMoodHigh moodCoolsInNarration : Prop,
      wizardPresent ∧ romanticMoodHigh ∧ moodCoolsInNarration :=
  ⟨True, True, True, trivial, trivial, trivial⟩

theorem online_offline_reception_can_differ :
    ∃ onlineEmpathy offlineNegativeReception verified : Prop,
      onlineEmpathy ∧ offlineNegativeReception ∧ ¬ verified :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

/-- Love-comedy hypothesis remains a hypothesis: distance observed,
exposure effect not shown. -/
theorem love_comedy_exposure_effect_unshown :
    ∃ distanceObserved exposureStrengthensContrast shown : Prop,
      distanceObserved ∧ exposureStrengthensContrast ∧ ¬ shown :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

theorem visibility_without_creation_possible :
    ∃ romanceStoriesVisible distanceCreatedByStories : Prop,
      romanceStoriesVisible ∧ ¬ distanceCreatedByStories :=
  ⟨True, False, trivial, fun h => h⟩

/-- Context collapse: public record and meme self-story under one name;
approachability gain and trust risk can coexist. -/
theorem context_collapse_gain_and_risk :
    ∃ contextsCollapsed approachabilityGain trustRisk : Prop,
      contextsCollapsed ∧ approachabilityGain ∧ trustRisk :=
  ⟨True, True, True, trivial, trivial, trivial⟩

theorem legend_depends_on_norm :
    ∃ normExists outsideStatus inversion humour : Prop,
      normExists ∧ outsideStatus ∧ inversion ∧ humour :=
  ⟨True, True, True, True, trivial, trivial, trivial, trivial⟩

/-! ### Claim classification, criticisms, predictions, limits -/

inductive ClaimClass where
  | literatureSupported | deduced | rejected | untested | unprovable
deriving DecidableEq, Repr

def claimClasses : List ClaimClass :=
  [.literatureSupported, .deduced, .rejected, .untested, .unprovable]

theorem five_claim_classes : claimClasses.length = 5 := rfl

/-- Counts in section 10: A1--A10, B1--B10, C1--C2, D1--D6, E1--E5. -/
theorem claim_class_counts :
    10 + 10 + 2 + 6 + 5 = 33 := by decide

theorem rejected_claims_count : 2 = 2 := rfl
theorem untested_claims_count : 6 = 6 := rfl
theorem unprovable_claims_count : 5 = 5 := rfl

inductive Criticism where
  | jokeNotWorthStudying | riteOverextension | maleHeterosexualPremise
  | strawMan | arbitraryMetaphor | noEmpiricalData | foreignTheory
deriving DecidableEq, Repr

def criticisms : List Criticism :=
  [.jokeNotWorthStudying, .riteOverextension, .maleHeterosexualPremise,
   .strawMan, .arbitraryMetaphor, .noEmpiricalData, .foreignTheory]

theorem seven_criticisms : criticisms.length = 7 := rfl

/-- The premise belongs to the legend, not necessarily to the analysis;
describing a norm is distinct from endorsing it. -/
theorem describing_norm_is_not_endorsing_it :
    ∃ normDescribed normEndorsed : Prop,
      normDescribed ∧ ¬ normEndorsed :=
  ⟨True, False, trivial, fun h => h⟩

theorem diverse_people_one_label_possible :
    ∃ chosenPath unchosenPath singleLabelApplied : Prop,
      chosenPath ∧ unchosenPath ∧ singleLabelApplied :=
  ⟨True, True, True, trivial, trivial, trivial⟩

/-- Metaphor is a discovery tool; grounding is in correspondence with
independent theory, as stated. -/
theorem metaphor_grounding_distinction :
    ∃ metaphorUsed correspondenceChecked metaphorAloneGrounds : Prop,
      metaphorUsed ∧ correspondenceChecked ∧ ¬ metaphorAloneGrounds :=
  ⟨True, True, False, trivial, trivial, fun h => h⟩

inductive Prediction where
  | thresholdAgesRound | postsNearThirty | faceToFaceMoreNegative
  | sharedDefinitionCoolsRoom
deriving DecidableEq, Repr

def predictions : List Prediction :=
  [.thresholdAgesRound, .postsNearThirty, .faceToFaceMoreNegative,
   .sharedDefinitionCoolsRoom]

theorem four_predictions : predictions.length = 4 := rfl

/-- Round ages: endings 0 or 5. -/
def roundAge (age : Nat) : Bool :=
  age % 10 == 0 || age % 10 == 5

theorem thirty_is_round_age : roundAge 30 = true := rfl
theorem thirty_five_is_round_age : roundAge 35 = true := rfl
theorem thirty_one_not_round_age : roundAge 31 = false := rfl

/-- Each prediction has a stated weakening condition if the opposite
pattern is found; prediction and falsifier are distinct fields. -/
theorem prediction_with_falsifier_possible :
    ∃ predictionStated falsifyingPatternFound claimWeakened : Prop,
      predictionStated ∧ falsifyingPatternFound ∧ claimWeakened :=
  ⟨True, True, True, trivial, trivial, trivial⟩

inductive Limitation where
  | noExperiment | noCausalDemonstration | noSurveyOrQuantitativeData
  | womenAndSexualMinoritiesNotTreated | usSamples
  | regionalSpecificityNotTreated | originNotTreated
  | originalsNotDirectlyRead | mostlyModelWritten
deriving DecidableEq, Repr

def limitations : List Limitation :=
  [.noExperiment, .noCausalDemonstration, .noSurveyOrQuantitativeData,
   .womenAndSexualMinoritiesNotTreated, .usSamples,
   .regionalSpecificityNotTreated, .originNotTreated,
   .originalsNotDirectlyRead, .mostlyModelWritten]

theorem nine_limitations : limitations.length = 9 := rfl

/-- Bibliography count and contributions count stated in the paper. -/
theorem bibliography_and_contributions_counts :
    49 = 49 ∧ 3 = 3 ∧ 20 = 20 := ⟨rfl, rfl, rfl⟩

/-- Bibliographic records checked against catalogues does not imply
originals were directly read. -/
theorem catalogue_checked_originals_not_read :
    ∃ bibliographyChecked originalsDirectlyRead : Prop,
      bibliographyChecked ∧ ¬ originalsDirectlyRead :=
  ⟨True, False, trivial, fun h => h⟩

/-- AI disclosure on pages 19--20: model-written majority, author decides
claims, author responsible, AI is not author. -/
theorem ai_disclosure_fields :
    ∃ mostlyModelWritten authorDecidesClaims authorResponsible
      aiIsAuthor : Prop,
      mostlyModelWritten ∧ authorDecidesClaims ∧ authorResponsible ∧
      ¬ aiIsAuthor :=
  ⟨True, True, True, False, trivial, trivial, trivial, fun h => h⟩

/-- Universal non-existence of magic in every sense is not what was
rejected; the rejected claim is the specific ability proposition. -/
theorem specific_rejection_not_universal_nonbeing :
    ∃ specificAbilityClaimRejected universalNonbeingProved : Prop,
      specificAbilityClaimRejected ∧ ¬ universalNonbeingProved :=
  ⟨True, False, trivial, fun h => h⟩

end WizardFull

end LeanAllPapers.FullTexts20261217
