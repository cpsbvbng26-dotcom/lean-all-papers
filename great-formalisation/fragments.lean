/-
Reconstruction of the argument of Takuya Nemoto, "Fragmentarian Spiritual Individualism:
A Philosophy of Fragments for Solitary Spiritual Autonomy" (2026), Zenodo,
doi:10.5281/zenodo.22064241.
Ported to GreatFormalisation.Core from the modules LeanAllPapers.Philosophy.Fragmentarian
and LeanAllPapers.Universalization.FragmentarianUniversal of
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

namespace GreatFormalisation.Ontology.NemotoFragments

open GreatFormalisation.Core
open GreatFormalisation.Core.Proposition

/-! Fragments of a life are individuals; being disciplined, autonomous, narratively
integrated and coordinated are properties of fragments at a world. -/

/-- A fragment can be disciplined and autonomous without being integrated into a narrative. -/
theorem autonomy_without_narrative_integration :
    ∃ disciplined autonomous integrated : Property Unit Nat,
      disciplined 1 () ∧ autonomous 1 () ∧ ¬ integrated 1 () :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ _ => False, trivial, trivial, fun h => h⟩

/-- Every fragment autonomous and none integrated is consistent: universal autonomy does not
force integration. -/
theorem universal_autonomy_without_integration :
    ∃ autonomous integrated : Property Unit Nat,
      (∀ f, autonomous f ()) ∧ ∀ f, ¬ integrated f () :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ => trivial, fun _ h => h⟩

/-- Main theorem. If every fragment is autonomous and unintegrated, every fragment is
coordinated, and coordination requires integration, then there is no fragment. The tension is
created by the bridge from coordination to integration, not by autonomy. -/
theorem tension_needs_coordination_bridge {W E : Type}
    (autonomous integrated coordinated : Property W E) (w : W)
    (hall : ∀ f, autonomous f w ∧ ¬ integrated f w)
    (bridge : ∀ f, coordinated f w → integrated f w)
    (coordination : ∀ f, coordinated f w) : E → False :=
  fun f => (hall f).2 (bridge f (coordination f))

/-- Without that bridge, autonomy, non-integration and coordination coexist. -/
theorem autonomy_coordination_consistent :
    ∃ autonomous integrated coordinated : Property Unit Nat,
      ∀ f, autonomous f () ∧ ¬ integrated f () ∧ coordinated f () :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ _ => True, fun _ => ⟨trivial, fun h => h, trivial⟩⟩

/-- Autonomy of every fragment does not entail autonomy of the whole person. -/
theorem fragment_autonomy_not_whole_autonomy :
    ∃ (fragmentAutonomous : Property Unit Nat) (wholeAutonomous : Proposition Unit),
      (∀ f, fragmentAutonomous f ()) ∧ ¬ wholeAutonomous () :=
  ⟨fun _ _ => True, fun _ => False, fun _ => trivial, fun h => h⟩

/-- With a composition bridge, autonomy of every fragment yields autonomy of the whole. -/
theorem whole_autonomy_with_composition_bridge {W E : Type} (fragmentAutonomous : Property W E)
    (wholeAutonomous : Proposition W) (w : W)
    (bridge : (∀ f, fragmentAutonomous f w) → wholeAutonomous w)
    (h : ∀ f, fragmentAutonomous f w) : wholeAutonomous w :=
  bridge h

/-- Universal fragmentation does not entail nihilism: every fragment autonomous, none
integrated, and meaning present. -/
theorem universal_fragmentation_not_nihilism :
    ∃ (autonomous integrated : Property Unit Nat) (meaning : Proposition Unit),
      (∀ f, autonomous f () ∧ ¬ integrated f ()) ∧ meaning () :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ => True, fun _ => ⟨trivial, fun h => h⟩, trivial⟩

end GreatFormalisation.Ontology.NemotoFragments
