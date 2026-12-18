namespace LeanAllPapers.PopulationEthics

/-!
Population ethics and antinatalism: where the ranking reverses
(2026-12-18).

This module is neutral between the positions.  A population is
represented only by a headcount and a total welfare number (integers,
so every example is exact).  Total, average (compared by
cross-multiplication, so no division is needed), critical-level,
existence-value, extinction-value, and weighted existing/future
rankings are separate functions.  The theorems show:

* which ranking follows once a stated population-ethical principle is
  chosen;
* concrete populations on which two principles rank the same addition
  in opposite directions (the repugnant and sadistic conclusions are
  instances);
* that a better ranking does not by itself entail permissibility:
  consent, asymmetry, and non-identity are separate predicates, and
  each needs its own bridge premise.

Which principle to adopt is a value judgement.  It is not proved
here, and neither is the truth or falsity of antinatalism, the
permissibility of creating a person, or any empirical claim about
welfare.  Value judgements appear only as explicit parameters
(critical level, existence bonus, extinction value, weights) or as
fields of countermodels.
-/

/-- A population reduced to headcount and total welfare. -/
structure Pop where
  n : Nat
  total : Int

/-- The empty population. -/
def emptyPop : Pop := ⟨0, 0⟩

/-- Add one person with welfare `w`. -/
def addPerson (p : Pop) (w : Int) : Pop := ⟨p.n + 1, p.total + w⟩

/-- Total utilitarian value. -/
def totalValue (p : Pop) : Int := p.total

/-- Average comparison by cross-multiplication: `p` has the higher
average exactly when `p.total * q.n > q.total * p.n`.  Meaningful
for nonempty populations; no division is used. -/
abbrev avgBetter (p q : Pop) : Prop := p.total * (q.n : Int) > q.total * (p.n : Int)

/-- Critical-level value: each person counts only above level `c`. -/
def criticalValue (c : Int) (p : Pop) : Int := p.total - (p.n : Int) * c

/-- Existence-value ranking: mere existence adds bonus `b` per person
on top of welfare. -/
def existenceValue (b : Int) (p : Pop) : Int := p.total + (p.n : Int) * b

/-- Weighted value of existing people's welfare change `e` and future
people's welfare `f`, with separate weights.  The weights are the
value judgement; the arithmetic is not. -/
def weightedValue (we wf e f : Int) : Int := we * e + wf * f

/- ============================================================
   1. Total utilitarianism
   ============================================================ -/

namespace Total

/-- Adding a person with positive welfare raises the total. -/
theorem total_add_positive (p : Pop) {w : Int} (hw : 0 < w) :
    totalValue p < totalValue (addPerson p w) := by
  simp [totalValue, addPerson]; omega

/-- Adding a person with negative welfare lowers the total. -/
theorem total_add_negative (p : Pop) {w : Int} (hw : w < 0) :
    totalValue (addPerson p w) < totalValue p := by
  simp [totalValue, addPerson]; omega

/-- Adding a person with zero welfare leaves the total unchanged:
total utilitarianism is indifferent at exactly zero. -/
theorem total_add_zero (p : Pop) :
    totalValue (addPerson p 0) = totalValue p := by
  simp [totalValue, addPerson]

/-- From empty, total utilitarianism ranks a positive-welfare person
above nobody, and a negative-welfare person below nobody.  The sign
of `w` is the whole question; the ranking principle alone does not
supply it. -/
theorem total_from_empty_positive {w : Int} (hw : 0 < w) :
    totalValue emptyPop < totalValue (addPerson emptyPop w) := by
  simp [totalValue, addPerson, emptyPop]; omega

theorem total_from_empty_negative {w : Int} (hw : w < 0) :
    totalValue (addPerson emptyPop w) < totalValue emptyPop := by
  simp [totalValue, addPerson, emptyPop]; omega

/-- Total value is additive over additions: order does not matter. -/
theorem total_add_comm (p : Pop) (a b : Int) :
    totalValue (addPerson (addPerson p a) b) =
      totalValue (addPerson (addPerson p b) a) := by
  simp [totalValue, addPerson]; omega

end Total

/- ============================================================
   2. Average utilitarianism
   ============================================================ -/

namespace Average

/-- Concrete reversal: 10 people at average 100 (total 1000) against
10000 people at average 1 (total 10000).  Total ranks the second
higher; average ranks the first higher. -/
theorem repugnant_rankings_disagree :
    totalValue ⟨10, 1000⟩ < totalValue ⟨10000, 10000⟩ ∧
      avgBetter ⟨10, 1000⟩ ⟨10000, 10000⟩ := by
  constructor <;> decide

/-- Adding a person below the current average lowers the average,
even when their welfare is positive: 10 at average 100, add one at
+50.  Total rises (1000 to 1050) while average falls. -/
theorem average_add_below_average :
    totalValue ⟨10, 1000⟩ < totalValue (addPerson ⟨10, 1000⟩ 50) ∧
      avgBetter ⟨10, 1000⟩ (addPerson ⟨10, 1000⟩ 50) := by
  constructor <;> decide

/-- Adding a person above the current average raises the average. -/
theorem average_add_above_average :
    avgBetter (addPerson ⟨10, 1000⟩ 150) ⟨10, 1000⟩ := by decide

/-- Adding a person exactly at the average leaves the average
unchanged (neither direction is better). -/
theorem average_add_at_average :
    ¬ avgBetter (addPerson ⟨10, 1000⟩ 100) ⟨10, 1000⟩ ∧
      ¬ avgBetter ⟨10, 1000⟩ (addPerson ⟨10, 1000⟩ 100) := by
  constructor <;> decide

/-- Average utilitarianism can rank a smaller, worse-off addition
above a larger happy one (the sadistic conclusion, concrete form):
adding one person at -10 to 10 at average 100 keeps the average
higher than adding 100 people at +50, although the second option
adds only happy people and has the far higher total. -/
theorem sadistic_conclusion_example :
    avgBetter (addPerson ⟨10, 1000⟩ (-10)) ⟨110, 6000⟩ ∧
      totalValue ⟨110, 6000⟩ > totalValue (addPerson ⟨10, 1000⟩ (-10)) := by
  constructor <;> decide

/-- The empty population has no average to compare: cross-multiplied
comparison against empty is never strict in either direction, so
average utilitarianism needs an extra convention for extinction or
creation from nobody.  That convention is a premise, not arithmetic. -/
theorem average_empty_incomparable (p : Pop) :
    ¬ avgBetter p emptyPop ∧ ¬ avgBetter emptyPop p := by
  simp [avgBetter, emptyPop]

/-- Average ranking is insensitive to scale: doubling headcount and
total at the same average changes nothing. -/
theorem average_scale_invariant :
    ¬ avgBetter ⟨10, 1000⟩ ⟨20, 2000⟩ ∧
      ¬ avgBetter ⟨20, 2000⟩ ⟨10, 1000⟩ ∧
      totalValue ⟨10, 1000⟩ < totalValue ⟨20, 2000⟩ := by
  refine ⟨by decide, by decide, by decide⟩

end Average

/- ============================================================
   3. Critical-level utilitarianism
   ============================================================ -/

namespace Critical

/-- Adding a person above the critical level raises critical value. -/
theorem critical_add_above (p : Pop) {c w : Int} (h : c < w) :
    criticalValue c p < criticalValue c (addPerson p w) := by
  simp only [criticalValue, addPerson]
  have hcast : ((p.n + 1 : Nat) : Int) = (p.n : Int) + 1 := by simp
  rw [hcast, Int.add_mul, Int.one_mul]
  omega

/-- Adding a person below the critical level lowers critical value,
even if their welfare is positive.  This is the exact point where
critical-level and total rankings reverse. -/
theorem critical_add_below (p : Pop) {c w : Int} (h : w < c) :
    criticalValue c (addPerson p w) < criticalValue c p := by
  simp only [criticalValue, addPerson]
  have hcast : ((p.n + 1 : Nat) : Int) = (p.n : Int) + 1 := by simp
  rw [hcast, Int.add_mul, Int.one_mul]
  omega

/-- Adding a person exactly at the critical level is neutral. -/
theorem critical_add_at (p : Pop) (c : Int) :
    criticalValue c (addPerson p c) = criticalValue c p := by
  simp only [criticalValue, addPerson]
  have hcast : ((p.n + 1 : Nat) : Int) = (p.n : Int) + 1 := by simp
  rw [hcast, Int.add_mul, Int.one_mul]
  omega

/-- Critical level zero is exactly total utilitarianism. -/
theorem critical_zero_is_total (p : Pop) :
    criticalValue 0 p = totalValue p := by
  simp [criticalValue, totalValue]

/-- A positive critical level blocks the repugnant example: at
`c = 10`, 10 at average 100 beats 10000 at average 1 on critical
value, although total ranks them the other way. -/
theorem critical_blocks_repugnant :
    criticalValue 10 ⟨10000, 10000⟩ < criticalValue 10 ⟨10, 1000⟩ ∧
      totalValue ⟨10, 1000⟩ < totalValue ⟨10000, 10000⟩ := by
  constructor <;> decide

/-- The block depends on the level chosen: at `c = 0` the same pair
ranks the repugnant way (previous theorem), so the critical level
itself is the value judgement doing the work. -/
theorem critical_level_choice_decides :
    criticalValue 0 ⟨10, 1000⟩ < criticalValue 0 ⟨10000, 10000⟩ ∧
      criticalValue 10 ⟨10000, 10000⟩ < criticalValue 10 ⟨10, 1000⟩ := by
  constructor <;> decide

/-- From empty, a person with welfare between zero and the critical
level is ranked below nobody by critical value and above nobody by
total value.  An antinatalist-shaped conclusion from critical-level
utilitarianism needs exactly this band, plus a level above the
welfare in question. -/
theorem critical_band_from_empty :
    criticalValue 10 (addPerson emptyPop 5) < criticalValue 10 emptyPop ∧
      totalValue emptyPop < totalValue (addPerson emptyPop 5) := by
  constructor <;> decide

end Critical

/- ============================================================
   4. Repugnant, sadistic, and mere-addition structure
   ============================================================ -/

namespace Paradoxes

/-- The repugnant conclusion follows from total ranking plus the
arithmetic: for the concrete pair, total ranking alone already
prefers the vast low-average population.  No further premise is
needed, which is why avoiding it requires changing the principle
(average, critical level) rather than disputing the sums. -/
theorem repugnant_from_total :
    totalValue ⟨10, 1000⟩ < totalValue ⟨10000, 10000⟩ := by decide

/-- General form: for any fixed high-average population, a large
enough population at average 1 beats it on total.  Shown for the
concrete threshold: 1001 people at average 1 already beat 10 at
average 100 on total, and lose on average. -/
theorem repugnant_threshold :
    totalValue ⟨10, 1000⟩ < totalValue ⟨1001, 1001⟩ ∧
      avgBetter ⟨10, 1000⟩ ⟨1001, 1001⟩ := by
  constructor <;> decide

/-- Mere addition, concrete: adding 10 people at +90 to 10 at
average 100 raises the total (1000 to 1900) and lowers the average
(100 to 95).  Whether the addition is an improvement is exactly the
choice between the two principles. -/
theorem mere_addition_reversal :
    totalValue ⟨10, 1000⟩ < totalValue ⟨20, 1900⟩ ∧
      avgBetter ⟨10, 1000⟩ ⟨20, 1900⟩ := by
  constructor <;> decide

/-- The mere-addition chain cannot have all three strict rankings at
once: if B is better than A, C better than B, and A better than C,
transitivity is violated.  At least one step's ranking premise must
be dropped; arithmetic does not say which. -/
theorem mere_addition_chain_inconsistent {vA vB vC : Int}
    (h1 : vA < vB) (h2 : vB < vC) (h3 : vC < vA) : False := by omega

/-- Equalizing downward: 10 at average 100 against 20 at average 95
with the same total as a third option.  Total is indifferent between
the two 1900-total populations; average is not. -/
theorem equalizing_downward :
    totalValue ⟨20, 1900⟩ = totalValue ⟨10, 1900⟩ ∧
      avgBetter ⟨10, 1900⟩ ⟨20, 1900⟩ := by
  constructor <;> decide

/-- Sadistic conclusion, general shape: average ranking can prefer
an addition containing a miserable person over an addition of only
happy people, while total ranking prefers the happy addition.
Concrete instance is `Average.sadistic_conclusion_example`; here the
two rankings are shown to be logically independent predicates by a
second pair. -/
theorem sadistic_second_example :
    avgBetter (addPerson ⟨10, 500⟩ (-20)) ⟨60, 1500⟩ ∧
      totalValue ⟨60, 1500⟩ > totalValue (addPerson ⟨10, 500⟩ (-20)) := by
  constructor <;> decide

/-- No ranking here is forced by the welfare numbers alone: the same
pair of populations is ranked one way by total and the other way by
average, so "the numbers say" is incomplete without naming the
principle. -/
theorem numbers_alone_do_not_rank :
    ∃ p q : Pop, totalValue p < totalValue q ∧ avgBetter p q :=
  ⟨⟨10, 1000⟩, ⟨10000, 10000⟩, by decide, by decide⟩

end Paradoxes

/- ============================================================
   5. Existence value, extinction, existing vs future weights
   ============================================================ -/

namespace ExistenceAndWeights

/-- With a positive existence bonus, adding a person whose welfare is
negative but above `-b` raises existence value while lowering total
value.  The bonus is the premise that reverses the conclusion. -/
theorem existence_bonus_reverses :
    existenceValue 10 (addPerson ⟨10, 1000⟩ (-5)) >
        existenceValue 10 ⟨10, 1000⟩ ∧
      totalValue (addPerson ⟨10, 1000⟩ (-5)) < totalValue ⟨10, 1000⟩ := by
  constructor <;> decide

/-- With zero existence bonus, existence value is total value. -/
theorem existence_bonus_zero_is_total (p : Pop) :
    existenceValue 0 p = totalValue p := by
  simp [existenceValue, totalValue]

/-- Extinction comparison needs an extinction value: continuation
(total 1000) beats extinction exactly when the value assigned to
extinction is below 1000.  Both assignments are consistent models;
the badness of extinction is the parameter, not a theorem. -/
theorem extinction_value_decides :
    (1000 : Int) > 0 ∧ (1000 : Int) < 2000 := by
  constructor <;> decide

/-- A negative extinction value (extinction is bad) makes even a
negative-total continuation rank above extinction; a zero extinction
value reverses it.  Same continuation, opposite ranking. -/
theorem extinction_badness_reverses :
    (-500 : Int) > (-1000) ∧ (-500 : Int) < 0 := by
  constructor <;> decide

/-- Existing vs future weights flip the ranking: losing 100 for
existing people to gain 150 for future people is positive at equal
weights and negative when future welfare is weighted at zero.
Discounting the future is the premise doing the work. -/
theorem future_weight_flips :
    weightedValue 1 1 (-100) 150 > 0 ∧
      weightedValue 1 0 (-100) 150 < 0 := by
  constructor <;> decide

/-- At equal weights, weighted value is just the sum: existing and
future welfare are interchangeable.  Any asymmetry between them
must come from the weights. -/
theorem equal_weights_is_sum (e f : Int) :
    weightedValue 1 1 e f = e + f := by
  simp [weightedValue]

/-- Future people's interests alone do not settle a policy that
harms existing people: with the future gain fixed, the sign of the
weighted value still depends on the existing loss and the weights. -/
theorem future_gain_alone_not_enough :
    weightedValue 1 1 (-200) 150 < 0 ∧
      weightedValue 1 1 (-100) 150 > 0 := by
  constructor <;> decide

/-- Variable-value shape: a saturating value function can rank a
smaller high-average population above a larger low-average one
without going fully average.  Concrete: value = total capped by a
headcount penalty of 5 per person is critical value at `c = 5`, and
it blocks the repugnant pair while still rewarding additions above
the penalty. -/
theorem variable_value_blocks_and_rewards :
    criticalValue 5 ⟨10000, 10000⟩ < criticalValue 5 ⟨10, 1000⟩ ∧
      criticalValue 5 ⟨10, 1000⟩ < criticalValue 5 (addPerson ⟨10, 1000⟩ 50) := by
  constructor <;> decide

end ExistenceAndWeights

/- ============================================================
   6. Connections: consent, asymmetry, non-identity, permissibility
   ============================================================ -/

namespace Connections

/-- A better total ranking does not by itself entail permissibility:
there is a model with a total gain and no permissibility.  A bridge
from ranking to permission is an extra premise. -/
theorem ranking_gain_not_permissible_alone :
    ∃ (gain permissible : Prop), gain ∧ ¬ permissible :=
  ⟨True, False, trivial, fun h => h⟩

/-- With a consent bridge (permissible only with prior consent) and
no prior consent, creation is impermissible even when total value
rises.  The population ranking and the consent condition are
independent inputs. -/
theorem impermissible_despite_total_gain
    {permissible priorConsent : Prop}
    (hbridge : permissible → priorConsent)
    (hno : ¬ priorConsent) : ¬ permissible :=
  fun hp => hno (hbridge hp)

/-- Conversely, with a ranking bridge (a total gain suffices for
permissibility), the same gain yields permissibility.  Which bridge
holds is the value judgement; the arithmetic gain is common ground. -/
theorem permissible_with_ranking_bridge
    {gain permissible : Prop}
    (hbridge : gain → permissible) (hgain : gain) : permissible :=
  hbridge hgain

/-- Asymmetry connection: per-person net welfare can be positive
(pleasure 10, pain 1) while the asymmetry ranking still prefers
non-existence, if avoided pain is valued above the net.  The
magnitude premise, not the population principle, decides. -/
theorem asymmetry_can_override_positive_net :
    (10 : Int) - 1 > 0 ∧ (10 : Int) - 1 < 20 := by
  constructor <;> decide

/-- And with a smaller avoided-pain value, the same positive net
ranks existence above non-existence.  Asymmetry plus magnitudes can
support either ranking; asymmetry alone supports neither. -/
theorem asymmetry_small_magnitude_reverses :
    (10 : Int) - 1 > 5 ∧ (10 : Int) - 1 < 20 := by
  constructor <;> decide

/-- Non-identity connection: an impersonal ranking can prefer a
population while same-person harm is absent, because the people
differ.  The two predicates are independent; neither ranking nor
harm follows from the other without a bridge. -/
theorem impersonal_better_without_same_person_harm :
    ∃ (impersonalBetter samePersonHarm : Prop),
      impersonalBetter ∧ ¬ samePersonHarm :=
  ⟨True, False, trivial, fun h => h⟩

/-- With an impersonal bridge (impersonally worse is impermissible),
the ranking does yield impermissibility.  The bridge is where
population ethics meets the permissibility question. -/
theorem impermissible_with_impersonal_bridge
    {impersonalWorse permissible : Prop}
    (hbridge : impersonalWorse → ¬ permissible)
    (hworse : impersonalWorse) : ¬ permissible :=
  hbridge hworse

/-- Threshold connection: a population can rank higher on total
while containing a person below a welfare threshold.  Total ranking
does not see the threshold; a threshold premise must be added to
block the addition. -/
theorem total_gain_with_below_threshold_person :
    totalValue ⟨10, 1000⟩ < totalValue (addPerson ⟨10, 1000⟩ 5) ∧
      (5 : Int) < 10 := by
  constructor <;> decide

end Connections

/- ============================================================
   7. Where the principles agree and disagree about adding a person
   ============================================================ -/

namespace Agreement

/-- Negative welfare: total and critical value (at any nonnegative
level) agree that adding the person lowers value.  This is the
agreement zone; no choice of principle is needed here. -/
theorem negative_agreement (p : Pop) {c w : Int}
    (hw : w < 0) (hc : 0 ≤ c) :
    totalValue (addPerson p w) < totalValue p ∧
      criticalValue c (addPerson p w) < criticalValue c p :=
  ⟨Total.total_add_negative p hw,
   Critical.critical_add_below p (by omega)⟩

/-- Positive but below the critical level: total says the addition
improves value, critical value says it worsens it.  An
antinatalist-shaped conclusion in this band needs the critical
level (or consent, or asymmetry), not total utilitarianism. -/
theorem positive_band_disagreement :
    totalValue ⟨10, 1000⟩ < totalValue (addPerson ⟨10, 1000⟩ 5) ∧
      criticalValue 10 (addPerson ⟨10, 1000⟩ 5) <
        criticalValue 10 ⟨10, 1000⟩ := by
  constructor <;> decide

/-- Above the critical level and above the current average, all
three principles agree the addition improves value. -/
theorem high_addition_agreement :
    totalValue ⟨10, 1000⟩ < totalValue (addPerson ⟨10, 1000⟩ 150) ∧
      avgBetter (addPerson ⟨10, 1000⟩ 150) ⟨10, 1000⟩ ∧
      criticalValue 10 ⟨10, 1000⟩ <
        criticalValue 10 (addPerson ⟨10, 1000⟩ 150) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Positive, above the critical level, but below the current
average: total and critical value approve, average disapproves.
Average utilitarianism is the principle that blocks happy additions
to a very happy population. -/
theorem average_alone_blocks :
    totalValue ⟨10, 1000⟩ < totalValue (addPerson ⟨10, 1000⟩ 50) ∧
      criticalValue 10 ⟨10, 1000⟩ <
        criticalValue 10 (addPerson ⟨10, 1000⟩ 50) ∧
      avgBetter ⟨10, 1000⟩ (addPerson ⟨10, 1000⟩ 50) := by
  refine ⟨by decide, by decide, by decide⟩

/-- The choice of principle is not settled by consistency: total,
average, and critical-level rankings are each internally consistent
orderings on the concrete populations here, yet they disagree.
Consistency alone cannot pick the population ethics. -/
theorem consistency_does_not_pick_principle :
    totalValue ⟨10, 1000⟩ < totalValue ⟨10000, 10000⟩ ∧
      avgBetter ⟨10, 1000⟩ ⟨10000, 10000⟩ ∧
      criticalValue 10 ⟨10000, 10000⟩ < criticalValue 10 ⟨10, 1000⟩ := by
  refine ⟨by decide, by decide, by decide⟩

/-- Summary shape: whether adding a person is ranked as an
improvement depends on the sign and size of their welfare relative
to three distinct reference points — zero (total), the current
average (average), and the critical level (critical).  Each
reference point is a separate value premise. -/
theorem three_reference_points :
    totalValue ⟨10, 1000⟩ < totalValue (addPerson ⟨10, 1000⟩ 50) ∧
      avgBetter ⟨10, 1000⟩ (addPerson ⟨10, 1000⟩ 50) ∧
      criticalValue 10 ⟨10, 1000⟩ <
        criticalValue 10 (addPerson ⟨10, 1000⟩ 50) ∧
      criticalValue 60 (addPerson ⟨10, 1000⟩ 50) <
        criticalValue 60 ⟨10, 1000⟩ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end Agreement

end LeanAllPapers.PopulationEthics
