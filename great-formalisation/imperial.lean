/-
Reconstruction of the argument of Takuya Nemoto, "Manifesto of Imperial Selfhood: An
Exploratory Essay on Personal Imperialism and Spiritual Sovereignty" (revised, 2026), Zenodo,
doi:10.5281/zenodo.22057583.
Ported to GreatFormalisation.Core from the modules LeanAllPapers.Philosophy.ImperialSelfhood
and LeanAllPapers.Universalization.ImperialUniversal of
https://github.com/cpsbvbng26-dotcom/lean-all-papers, written with Claude Code (Anthropic).

MIT License. Copyright (c) 2026 Takuya Nemoto.
Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction,
including without limitation the rights to use, copy, modify, merge, publish, distribute,
sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions: The above copyright notice and this
permission notice shall be included in all copies or substantial portions of the Software.
THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT
OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
import GreatFormalisation.Core

namespace GreatFormalisation.Ethics.NemotoImperialSelfhood

open GreatFormalisation.Core
open GreatFormalisation.Core.Proposition

/-! ## 1. Reflexive sovereignty -/

/-- A self, with who authors its internal order, who is subject to it, whether the order holds
at a world, and a relation of domination between individuals. -/
structure Selfhood (W E : Type) where
  self : E
  author : E
  subject : E
  internallyOrdered : Proposition W
  dominates : Relation W E

/-- Personal imperialism in its strictly reflexive sense: the self is the author of its order
and the subject of it, the order holds, and the self dominates nobody else. -/
def ReflexiveSovereignty {W E : Type} (s : Selfhood W E) : Proposition W :=
  fun w => s.author = s.self ∧ s.subject = s.self ∧ s.internallyOrdered w ∧
    ∀ other, other ≠ s.self → ¬ s.dominates s.self other w

/-- Reflexive sovereignty excludes dominion over anyone else. -/
theorem reflexive_sovereignty_no_dominion {W E : Type} {s : Selfhood W E} {w : W}
    (h : ReflexiveSovereignty s w) {other : E} (hne : other ≠ s.self) :
    ¬ s.dominates s.self other w :=
  h.2.2.2 other hne

/-- Under reflexive sovereignty the author of the order is its subject. -/
theorem author_is_subject {W E : Type} {s : Selfhood W E} {w : W}
    (h : ReflexiveSovereignty s w) : s.author = s.subject :=
  h.1.trans h.2.1.symm

/-! ## 2. Sovereignty universalized -/

/-- Everyone sovereign and nobody dominating anyone is consistent: universalized sovereignty
is not self-undermining. -/
theorem universal_sovereignty_consistent :
    ∃ (sovereign : Property Unit Nat) (dominates : Relation Unit Nat),
      (∀ p, sovereign p ()) ∧ ∀ p q, ¬ dominates p q () :=
  ⟨fun _ _ => True, fun _ _ _ => False, fun _ => trivial, fun _ _ h => h⟩

/-- Main theorem. If sovereignty excludes being dominated and everyone is sovereign at a world,
there is no hierarchy there in which one person dominates another. The contradiction comes from
the hierarchy premise, not from universality. -/
theorem sovereignty_contradicts_hierarchy {W E : Type} (sovereign : Property W E)
    (dominates : Relation W E) (w : W)
    (nonDomination : ∀ p q, sovereign q w → ¬ dominates p q w)
    (hall : ∀ p, sovereign p w)
    (hierarchy : ∃ p q, p ≠ q ∧ dominates p q w) : False :=
  match hierarchy with
  | ⟨p, q, _, hdom⟩ => nonDomination p q (hall q) hdom

/-- Universal sovereignty does not entail equal outcomes. -/
theorem universal_sovereignty_not_equal_outcomes :
    ∃ (sovereign : Property Unit Nat) (dominates : Relation Unit Nat) (outcome : Nat → Nat),
      (∀ p, sovereign p ()) ∧ (∀ p q, ¬ dominates p q ()) ∧ outcome 0 ≠ outcome 1 :=
  ⟨fun _ _ => True, fun _ _ _ => False, fun p => p, fun _ => trivial, fun _ _ h => h,
    by decide⟩

/-- An internal order for everyone does not entail a shared order. -/
theorem universal_internal_order_not_shared_order :
    ∃ order : Nat → Nat, order 0 ≠ order 1 :=
  ⟨fun p => p, by decide⟩

/-- The reflexive definition needs no recognition by others: everyone sovereign, nobody
recognized, is consistent. -/
theorem recognition_dependence_is_added_premise :
    ∃ sovereign recognized : Property Unit Nat,
      (∀ p, sovereign p ()) ∧ ∀ p, ¬ recognized p () :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ => trivial, fun _ h => h⟩

/-- If recognition is made sufficient for sovereignty, universal recognition yields universal
sovereignty. The dependence is an added bridge premise. -/
theorem sovereignty_with_recognition_bridge {W E : Type} (sovereign recognized : Property W E)
    (bridge : ∀ p, Entails (recognized p) (sovereign p)) (w : W)
    (h : ∀ p, recognized p w) : ∀ p, sovereign p w :=
  fun p => bridge p w (h p)

end GreatFormalisation.Ethics.NemotoImperialSelfhood
