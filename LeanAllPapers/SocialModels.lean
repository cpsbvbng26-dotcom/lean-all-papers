namespace LeanAllPapers.SocialModels

namespace TrinityInfinity

/-- Abstract contraction uniqueness.  The metric-like distance is supplied
as a function into `Nat` only to keep this module dependency-free; the
real analytic statement belongs to the existing mathematical work and is
not reproved here.  The logical core is: if two fixed points have distance
`d` and the contraction assumption gives `d < d` whenever `d ≠ 0`, then
the fixed points coincide under the stated separation assumption. -/
theorem fixed_point_unique_abstract {State : Type}
    (step : State → State) (dist : State → State → Nat)
    (hcontract : ∀ {a b}, a ≠ b → dist (step a) (step b) < dist a b)
    {a b : State} (ha : step a = a) (hb : step b = b) : a = b := by
  by_cases h : a = b
  · exact h
  · have hlt := hcontract h
    rw [ha, hb] at hlt
    exact absurd hlt (Nat.lt_irrefl _)

/-- The dataset description states that the surviving argument is a single
contraction argument and that the number three does not contribute to it.
Formalized conditionally: if a proof depends only on contraction, adding
a three-element label does not change the conclusion. -/
theorem three_label_irrelevant_conditional {contraction conclusion label : Prop}
    (proof : contraction → conclusion) (h : contraction) :
    conclusion ∧ (label → conclusion) :=
  ⟨proof h, fun _ => proof h⟩

end TrinityInfinity

namespace LegalRisk

/-- Domain-by-domain legal-risk management, formalized as a classification
discipline: a risk conclusion for a domain requires the premises for that
domain.  Lean does not verify Japanese law or any site's compliance. -/
structure DomainAssessment where
  domainIdentified : Prop
  applicableRuleIdentified : Prop
  factsChecked : Prop
  riskConclusion : Prop

theorem risk_conclusion_needs_domain_premises {d : DomainAssessment}
    (bridge : d.domainIdentified → d.applicableRuleIdentified →
      d.factsChecked → d.riskConclusion)
    (h1 : d.domainIdentified) (h2 : d.applicableRuleIdentified)
    (h3 : d.factsChecked) : d.riskConclusion :=
  bridge h1 h2 h3

end LegalRisk

namespace Sophaxis

/-- Overlay-server rule from the public description: Sophaxis holds no
manuscripts of its own; a listing is by DOI and ORCID after moderation. -/
structure Submission where
  hasDOI : Prop
  hasORCID : Prop
  moderated : Prop
  listed : Prop
  manuscriptHeldBySophaxis : Prop

def ListingRule (s : Submission) : Prop :=
  s.listed → s.hasDOI ∧ s.hasORCID ∧ s.moderated ∧
    ¬ s.manuscriptHeldBySophaxis

theorem listed_implies_doi_orcid_moderation {s : Submission}
    (hrule : ListingRule s) (hlisted : s.listed) :
    s.hasDOI ∧ s.hasORCID ∧ s.moderated :=
  ⟨(hrule hlisted).1, (hrule hlisted).2.1, (hrule hlisted).2.2.1⟩

theorem listed_implies_no_manuscript_held {s : Submission}
    (hrule : ListingRule s) (hlisted : s.listed) :
    ¬ s.manuscriptHeldBySophaxis :=
  (hrule hlisted).2.2.2

end Sophaxis

namespace NavalHistory

/-- Provenance distinction in the Naval Gazette dataset: a rank may be
directly written or inherited through the ditto mark.  The formal point is
that inherited provenance is not direct provenance. -/
inductive RankSource where
  | direct
  | inherited
deriving DecidableEq, Repr

theorem inherited_is_not_direct : RankSource.inherited ≠ RankSource.direct := by
  decide

/-- Historical identification is conditional on source premises.  Lean
checks the implication, not the archive. -/
theorem identification_conditional
    {sourceRecord identityMatch conclusion : Prop}
    (bridge : sourceRecord → identityMatch → conclusion)
    (h1 : sourceRecord) (h2 : identityMatch) : conclusion :=
  bridge h1 h2

end NavalHistory

namespace SelfCultivation

/-- The three-preprint collection is represented by its three stated
themes.  This checks the collection structure only. -/
inductive Theme where
  | celibateSelfCultivation
  | personalImperialism
  | fragmentDiscipline
deriving DecidableEq, Repr

def themes : List Theme :=
  [.celibateSelfCultivation, .personalImperialism, .fragmentDiscipline]

theorem three_themes : themes.length = 3 := rfl

end SelfCultivation

end LeanAllPapers.SocialModels
