namespace LeanAllPapers.BurnsidePlatonic

/-!
# Burnside's lemma and the Platonic-solid classification (Lean core only)

This module is deliberately dependency-free: the project has no Mathlib
dependency (see `lakefile.lean`), so finite sets are represented by
duplicate-free enumeration lists, sums and counts are defined directly on
lists, and all counting lemmas are proved from scratch.  No `sorry`,
`admit`, or project-local `axiom` is used.

## What is proved

1. **Burnside's lemma** for a finite group acting on a finite set.  The
   group is given by operations `mulG`, `oneG`, `invG` satisfying the group
   axioms, the action by `act` satisfying `act oneG x = x` and
   `act (mulG g h) x = act g (act h x)`, and finiteness by duplicate-free
   lists `gs`, `xs` containing every group element / every point.
   The main identity is stated in the unambiguous multiplied-out form

       gs.length * orbitCount gs act xs
         = sumOver gs (fun g => fixCount act g xs)

   i.e. `|G| * (number of orbits) = Σ_g |Fix(g)|`, together with the
   divisibility form and the natural-number division form
   `orbitCount = (Σ_g |Fix(g)|) / |G|`.  (A rational-number form is not
   stated because `Rat` is not available in this toolchain's Lean core;
   the division form is exact because divisibility is proved.)
   `orbitCount` is the length of an explicit list of orbit representatives,
   and we prove that list is a transversal: every point is in the orbit of
   a representative, representatives lie in the list, are duplicate-free,
   and no two distinct representatives are in the same orbit.  We also
   prove the orbit count does not depend on the chosen enumeration of the
   point set.  The proof is the classical double count, organised as
   induction removing one orbit at a time; the key step is that over a
   single orbit the fixed-point counts sum to `|G|`, via
   orbit–stabiliser (fibres of `g ↦ g • x` all have stabiliser size, and
   stabiliser size is constant on an orbit by conjugation).

2. **Platonic solids, combinatorial classification.**  A
   `PlatonicData` records `(p, q, V, E, F)` where faces are `p`-gons and
   `q` faces meet at each vertex.  Under the combinatorial premises
   `3 ≤ p`, `3 ≤ q`, `p * F = 2 * E`, `q * V = 2 * E`, and Euler's formula
   `V + F = E + 2` (equivalently `V - E + F = 2`), we prove:
   - the key identity `p * q * E + 2 * (p * q) = 2 * p * E + 2 * q * E`;
   - hence `p * q < 2 * p + 2 * q`, equivalently `(p - 2) * (q - 2) < 4`;
   - hence `(p, q)` is one of `(3,3), (3,4), (4,3), (3,5), (5,3)`;
   - and in fact `(p, q, V, E, F)` is one of the five classical tuples
     (tetrahedron, octahedron, cube, icosahedron, dodecahedron), so the
     numerical data are uniquely determined by the premises;
   - the same five candidates follow from the vertex angle condition
     `q * (p - 2) < 2 * p` alone (the scaled form of "the interior angles
     at a vertex sum to less than `360°`");
   - the five examples satisfy the premises, with their `(V, E, F)`
     values, Euler characteristic `2`, angle sums `< 360°`, and duality
     (cube ↔ octahedron, dodecahedron ↔ icosahedron, tetrahedron
     self-dual); duality preserves the premises in general.

## What is *not* proved (remaining scope)

- Euler's formula itself for a geometric polyhedron, and the counting
  relations `p * F = 2 * E`, `q * V = 2 * E` from an actual polyhedron:
  these are premises of the combinatorial classification, not derived
  from a geometric definition of polyhedron (none is formalised here).
- Geometric realisation: that each of the five combinatorial types is
  realised by a regular polyhedron in Euclidean 3-space, and uniqueness
  up to congruence / similarity.  Only the numerical data of the five
  examples are verified.
- Burnside's lemma is proved for the list-enumeration encoding of
  finiteness described above, not for Mathlib `Fintype`/`Finset`
  (Mathlib is not a dependency of this project).
-/

/-! ## Finite counting on lists -/

section Counting

variable {α β : Type}

/-- Sum of `f` over a list.  For a duplicate-free list this is the sum
over the finite set it enumerates. -/
def sumOver : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + sumOver l f

/-- Number of elements of a list satisfying a boolean predicate. -/
def countOver (l : List α) (p : α → Bool) : Nat :=
  sumOver l (fun a => if p a then 1 else 0)

theorem sumOver_congr {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : sumOver l f = sumOver l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumOver]
    rw [h a (List.mem_cons_self a l),
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem countOver_congr {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : countOver l p = countOver l q :=
  sumOver_congr (fun a ha => by rw [h a ha])

theorem sumOver_add (l : List α) (f g : α → Nat) :
    sumOver l (fun a => f a + g a) = sumOver l f + sumOver l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumOver]; rw [ih]; omega

theorem sumOver_const (l : List α) (c : Nat) :
    sumOver l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumOver]
  | cons a l ih =>
    simp only [sumOver, List.length_cons]
    rw [ih, Nat.add_mul, Nat.one_mul]; omega

theorem sumOver_append (l₁ l₂ : List α) (f : α → Nat) :
    sumOver (l₁ ++ l₂) f = sumOver l₁ f + sumOver l₂ f := by
  induction l₁ with
  | nil => simp [sumOver]
  | cons a l₁ ih =>
    show sumOver (a :: (l₁ ++ l₂)) f = sumOver (a :: l₁) f + sumOver l₂ f
    simp only [sumOver]; rw [ih]; omega

theorem sumOver_map (l : List α) (φ : α → β) (f : β → Nat) :
    sumOver (l.map φ) f = sumOver l (fun a => f (φ a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, sumOver]; rw [ih]

theorem sumOver_filter_add (l : List α) (p : α → Bool) (f : α → Nat) :
    sumOver l f
      = sumOver (l.filter p) f + sumOver (l.filter (fun a => !p a)) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases ha : p a = true
    · simp [ha, sumOver]
      rw [ih]; omega
    · have hpa : p a = false := by
        cases h : p a with
        | false => rfl
        | true => exact absurd h ha
      simp [hpa, sumOver]
      rw [ih]; omega

theorem countOver_filter_add (l : List α) (p q : α → Bool) :
    countOver l q
      = countOver (l.filter p) q + countOver (l.filter (fun a => !p a)) q :=
  sumOver_filter_add l p (fun a => if q a then 1 else 0)

theorem countOver_add_not (l : List α) (p : α → Bool) :
    countOver l p + countOver l (fun a => !p a) = l.length := by
  have h1 : countOver l p + countOver l (fun a => !p a)
      = sumOver l (fun a => (if p a then 1 else 0) + (if !p a then 1 else 0)) :=
    (sumOver_add l _ _).symm
  have h2 : sumOver l (fun a => (if p a then 1 else 0) + (if !p a then 1 else 0))
      = sumOver l (fun _ => 1) := by
    apply sumOver_congr
    intro a _
    cases p a <;> rfl
  rw [h1, h2, sumOver_const, Nat.mul_one]

theorem countOver_eq_length_filter (l : List α) (p : α → Bool) :
    countOver l p = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : p a = true
    · simp only [ha, if_true, List.length_cons]
      show (if p a then 1 else 0) + countOver l p = (l.filter p).length + 1
      have h1 : (if p a then 1 else 0) = 1 := by simp [ha]
      rw [h1, ih]; omega
    · have hpa : p a = false := by
        cases h : p a with
        | false => rfl
        | true => exact absurd h ha
      simp only [ha, if_false]
      show (if p a then 1 else 0) + countOver l p = (l.filter p).length
      have h0 : (if p a then 1 else 0) = 0 := by simp [hpa]
      rw [h0, ih, Nat.zero_add]

theorem countOver_filter (l : List α) (p q : α → Bool) :
    countOver (l.filter q) p = countOver l (fun a => q a && p a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : q a = true
    · simp only [ha, if_true]
      show (if p a then 1 else 0) + countOver (l.filter q) p
          = (if q a && p a then 1 else 0) + countOver l (fun a => q a && p a)
      rw [ih]; simp [ha]
    · have hqa : q a = false := by
        cases h : q a with
        | false => rfl
        | true => exact absurd h ha
      simp only [ha, if_false]
      show countOver (l.filter q) p
          = (if q a && p a then 1 else 0) + countOver l (fun a => q a && p a)
      rw [ih]; simp [hqa]

/-- Double counting: summing over a rectangle in either order. -/
theorem sumOver_comm (l : List α) (m : List β) (f : α → β → Nat) :
    sumOver l (fun a => sumOver m (fun b => f a b))
      = sumOver m (fun b => sumOver l (fun a => f a b)) := by
  induction l with
  | nil =>
    simp only [sumOver]
    induction m with
    | nil => rfl
    | cons b m ih => simp only [sumOver]; rw [← ih]
  | cons a l ih =>
    simp only [sumOver]
    rw [ih, ← sumOver_add]

/-- In a duplicate-free list every element occurs at most once. -/
theorem count_eq_indicator_of_nodup [DecidableEq α] {l : List α}
    (hl : l.Nodup) (a : α) :
    List.count a l = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.count_cons, ih hl.2]
    by_cases hab : a = b
    · subst hab
      simp [hl.1]
    · have hba : (b == a) = false := by
        simp [hab, Ne.symm hab]
      by_cases hal : a ∈ l <;> simp [hal, hab, hba]

/-- Duplicate-free lists with the same elements are permutations. -/
theorem perm_of_nodup_mem_eq [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    l₁.Perm l₂ := by
  rw [List.perm_iff_count]
  intro a
  rw [count_eq_indicator_of_nodup h₁, count_eq_indicator_of_nodup h₂]
  by_cases h : a ∈ l₁
  · simp [h, (hmem a).mp h]
  · have h2 : a ∉ l₂ := fun h2 => h ((hmem a).mpr h2)
    simp [h, h2]

theorem sumOver_perm {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Nat) :
    sumOver l₁ f = sumOver l₂ f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sumOver]; rw [ih]
  | swap a b l => simp only [sumOver]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- Sums over duplicate-free lists depend only on the enumerated set. -/
theorem sumOver_eq_of_nodup_mem_eq [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂)
    (f : α → Nat) : sumOver l₁ f = sumOver l₂ f :=
  sumOver_perm (perm_of_nodup_mem_eq h₁ h₂ hmem) f

theorem countOver_eq_of_nodup_mem_eq [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂)
    (p : α → Bool) : countOver l₁ p = countOver l₂ p :=
  sumOver_eq_of_nodup_mem_eq h₁ h₂ hmem _

theorem length_eq_of_nodup_mem_eq [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    l₁.length = l₂.length := by
  have h := sumOver_eq_of_nodup_mem_eq h₁ h₂ hmem (fun _ => 1)
  rwa [sumOver_const, sumOver_const, Nat.mul_one, Nat.mul_one] at h

theorem nodup_map_of_injective {l : List α} {φ : α → β}
    (hinj : ∀ a b, φ a = φ b → a = b) (hl : l.Nodup) :
    (l.map φ).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons]
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hφ⟩ := hmem
      exact hl.1 (hinj a b hφ.symm ▸ hb)
    · exact ih hl.2

/-- Reindexing a sum over a complete duplicate-free list by a bijection
does not change it. -/
theorem sumOver_bijection [DecidableEq α] {l : List α}
    (hl : l.Nodup) (hcomplete : ∀ a, a ∈ l)
    {φ ψ : α → α} (hφψ : ∀ a, φ (ψ a) = a) (hψφ : ∀ a, ψ (φ a) = a)
    (f : α → Nat) :
    sumOver l f = sumOver l (fun a => f (φ a)) := by
  have hinj : ∀ a b, φ a = φ b → a = b := by
    intro a b hab
    have := congrArg ψ hab
    rwa [hψφ, hψφ] at this
  have hmap_nodup : (l.map φ).Nodup := nodup_map_of_injective hinj hl
  have hmem : ∀ a, a ∈ l.map φ ↔ a ∈ l := by
    intro a
    constructor
    · intro _; exact hcomplete a
    · intro _
      rw [List.mem_map]
      exact ⟨ψ a, hcomplete (ψ a), hφψ a⟩
  calc sumOver l f = sumOver (l.map φ) f :=
        (sumOver_eq_of_nodup_mem_eq hmap_nodup hl hmem f).symm
    _ = sumOver l (fun a => f (φ a)) := sumOver_map l φ f

theorem countOver_bijection [DecidableEq α] {l : List α}
    (hl : l.Nodup) (hcomplete : ∀ a, a ∈ l)
    {φ ψ : α → α} (hφψ : ∀ a, φ (ψ a) = a) (hψφ : ∀ a, ψ (φ a) = a)
    (p : α → Bool) :
    countOver l p = countOver l (fun a => p (φ a)) :=
  sumOver_bijection hl hcomplete hφψ hψφ (fun a => if p a then 1 else 0)

/-- Fibre counting: the elements of `l` are partitioned by their image
under `f`, as long as every image lies in the duplicate-free list `ys`. -/
theorem length_eq_sumOver_fibres [DecidableEq β] {f : α → β} :
    ∀ (ys : List β) (l : List α), ys.Nodup → (∀ a ∈ l, f a ∈ ys) →
      l.length = sumOver ys (fun y => countOver l (fun a => decide (f a = y))) := by
  intro ys
  induction ys with
  | nil =>
    intro l _ hmem
    cases l with
    | nil => rfl
    | cons a l =>
      have := hmem a (List.mem_cons_self a l)
      simp at this
  | cons y ys ih =>
    intro l hnodup hmem
    rw [List.nodup_cons] at hnodup
    obtain ⟨hy_notin, hys_nodup⟩ := hnodup
    -- Split `l` into the fibre over `y` and the rest.
    have hsplit : l.length
        = countOver l (fun a => decide (f a = y))
          + (l.filter (fun a => !decide (f a = y))).length := by
      have h := countOver_add_not l (fun a => decide (f a = y))
      rw [countOver_eq_length_filter, countOver_eq_length_filter] at h
      rw [countOver_eq_length_filter]
      omega
    have hrest_mem : ∀ a ∈ l.filter (fun a => !decide (f a = y)), f a ∈ ys := by
      intro a ha
      rw [List.mem_filter] at ha
      have hne : f a ≠ y := by
        intro hfa
        simp [hfa] at ha
      have hfa := hmem a ha.1
      simp only [List.mem_cons] at hfa
      rcases hfa with hfa | hfa
      · exact absurd hfa hne
      · exact hfa
    have hrest := ih (l.filter (fun a => !decide (f a = y)))
      hys_nodup hrest_mem
    have hcongr : sumOver ys (fun y' => countOver l (fun a => decide (f a = y')))
        = sumOver ys (fun y' =>
            countOver (l.filter (fun a => !decide (f a = y)))
              (fun a => decide (f a = y'))) := by
      apply sumOver_congr
      intro y' hy'
      have hyy' : y' ≠ y := fun h => hy_notin (h ▸ hy')
      rw [countOver_filter]
      apply countOver_congr
      intro a _
      by_cases hfa : f a = y'
      · have hne : f a ≠ y := by
          rw [hfa]; exact hyy'
        simp [hfa, hne, hyy']
      · simp [hfa]
    simp only [sumOver]
    omega

theorem sumOver_eq_zero_of_forall {l : List α} {f : α → Nat}
    (h : ∀ a ∈ l, f a = 0) : sumOver l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumOver]
    rw [h a (List.mem_cons_self a l),
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

end Counting

/-! ## Burnside's lemma -/

section Burnside

set_option linter.unusedSectionVars false

variable {G X : Type} [DecidableEq G] [DecidableEq X]
variable {mulG : G → G → G} {oneG : G} {invG : G → G} {act : G → X → X}
variable {gs : List G}

/-- The group axioms, action axioms, and finiteness of the group
(enumeration `gs` duplicate-free and complete), bundled as one
hypothesis.  Theorems below take this as an explicit argument `ax`. -/
structure GroupActionAxioms {G X : Type} (mulG : G → G → G) (oneG : G)
    (invG : G → G) (act : G → X → X) (gs : List G) : Prop where
  mul_assoc : ∀ a b c, mulG (mulG a b) c = mulG a (mulG b c)
  one_mul : ∀ a, mulG oneG a = a
  mul_one : ∀ a, mulG a oneG = a
  inv_mul : ∀ a, mulG (invG a) a = oneG
  mul_inv : ∀ a, mulG a (invG a) = oneG
  act_one : ∀ x, act oneG x = x
  act_mul : ∀ g h x, act (mulG g h) x = act g (act h x)
  gs_nodup : gs.Nodup
  gs_complete : ∀ g, g ∈ gs

/-- `x` and `y` lie in the same orbit. -/
def sameOrbit (act : G → X → X) (x y : X) : Prop :=
  ∃ g, act g x = y

/-- Boolean version of `sameOrbit`, decided by searching the enumeration
`gs` of the group. -/
def sameOrbitB (gs : List G) (act : G → X → X) (x y : X) : Bool :=
  gs.any (fun g => decide (act g x = y))

/-- Explicit list of orbit representatives: take the head, discard its
whole orbit, and recurse. -/
def orbitReps (gs : List G) (act : G → X → X) : List X → List X
  | [] => []
  | x :: rest =>
    x :: orbitReps gs act (rest.filter (fun y => !sameOrbitB gs act x y))
termination_by l => l.length
decreasing_by
  have h := List.length_filter_le (fun y => !sameOrbitB gs act x y) rest
  simp only [List.length_cons]
  omega

/-- Number of orbits, as the length of the representative list. -/
def orbitCount (gs : List G) (act : G → X → X) (xs : List X) : Nat :=
  (orbitReps gs act xs).length

/-- `|Fix(g)|` counted inside the list `ys`. -/
def fixCount (act : G → X → X) (g : G) (ys : List X) : Nat :=
  countOver ys (fun x => decide (act g x = x))

/-- `|Stab(x)|`, counted over the enumeration `gs`. -/
def stabCount (gs : List G) (act : G → X → X) (x : X) : Nat :=
  countOver gs (fun g => decide (act g x = x))

theorem orbitReps_nil : orbitReps gs act ([] : List X) = [] := by
  rw [orbitReps]

theorem orbitReps_cons (x : X) (rest : List X) :
    orbitReps gs act (x :: rest)
      = x :: orbitReps gs act (rest.filter (fun y => !sameOrbitB gs act x y)) := by
  rw [orbitReps]

theorem sameOrbit_refl (ax : GroupActionAxioms mulG oneG invG act gs) (x : X) : sameOrbit act x x :=
  ⟨oneG, ax.act_one x⟩

theorem act_inv_act (ax : GroupActionAxioms mulG oneG invG act gs) (g : G) (x : X) : act (invG g) (act g x) = x := by
  rw [← ax.act_mul, ax.inv_mul, ax.act_one]

theorem sameOrbit_symm (ax : GroupActionAxioms mulG oneG invG act gs) {x y : X} (h : sameOrbit act x y) :
    sameOrbit act y x := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨invG g, act_inv_act ax g x⟩

theorem sameOrbit_trans (ax : GroupActionAxioms mulG oneG invG act gs) {x y z : X} (h₁ : sameOrbit act x y)
    (h₂ : sameOrbit act y z) : sameOrbit act x z := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨h, hh⟩ := h₂
  exact ⟨mulG h g, by rw [ax.act_mul, hg, hh]⟩

theorem sameOrbitB_iff (ax : GroupActionAxioms mulG oneG invG act gs) {x y : X} :
    sameOrbitB gs act x y = true ↔ sameOrbit act x y := by
  simp only [sameOrbitB, List.any_eq_true, decide_eq_true_eq, sameOrbit]
  constructor
  · rintro ⟨g, -, hg⟩
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, ax.gs_complete g, hg⟩

theorem sameOrbitB_refl (ax : GroupActionAxioms mulG oneG invG act gs) (x : X) : sameOrbitB gs act x x = true :=
  (sameOrbitB_iff ax).mpr
    (sameOrbit_refl ax x)

/-- Conjugation: `g` fixes `h • x` iff `h⁻¹ g h` fixes `x`. -/
theorem act_eq_iff_conj (ax : GroupActionAxioms mulG oneG invG act gs) (g h : G) (x : X) :
    act g (act h x) = act h x
      ↔ act (mulG (mulG (invG h) g) h) x = x := by
  constructor
  · intro hfix
    have h2 := congrArg (act (invG h)) hfix
    rw [act_inv_act ax] at h2
    -- `h2 : act (invG h) (act g (act h x)) = x`; regroup the left side.
    have h3 : act (invG h) (act g (act h x))
        = act (mulG (mulG (invG h) g) h) x := by
      rw [← ax.act_mul g h x, ← ax.act_mul (invG h) (mulG g h) x,
        ← ax.mul_assoc (invG h) g h]
    rw [h3] at h2
    exact h2
  · intro hfix
    have h2 := congrArg (act h) hfix
    have h3 : act h (act (mulG (mulG (invG h) g) h) x) = act g (act h x) := by
      rw [← ax.act_mul h (mulG (mulG (invG h) g) h) x]
      have hgrp : mulG h (mulG (mulG (invG h) g) h) = mulG g h := by
        simp only [← ax.mul_assoc]
        rw [ax.mul_inv, ax.one_mul]
      rw [hgrp, ax.act_mul]
    rw [h3] at h2
    exact h2

/-- Stabiliser size is constant on an orbit (conjugation bijection). -/
theorem stabCount_eq_of_sameOrbit (ax : GroupActionAxioms mulG oneG invG act gs) {x y : X} (h : sameOrbit act x y) :
    stabCount gs act y = stabCount gs act x := by
  obtain ⟨h, rfl⟩ := h
  have hstep : stabCount gs act (act h x)
      = countOver gs (fun g => decide (act (mulG (mulG (invG h) g) h) x = x)) := by
    apply countOver_congr
    intro g _
    simp only [decide_eq_decide]
    exact act_eq_iff_conj ax g h x
  have hbij : countOver gs (fun k => decide (act k x = x))
      = countOver gs (fun g => decide (act (mulG (mulG (invG h) g) h) x = x)) := by
    apply countOver_bijection ax.gs_nodup ax.gs_complete
      (φ := fun g => mulG (mulG (invG h) g) h)
      (ψ := fun k => mulG (mulG h k) (invG h))
    · intro k
      simp only [← ax.mul_assoc]
      rw [ax.inv_mul, ax.one_mul, ax.mul_assoc, ax.inv_mul, ax.mul_one]
    · intro g
      simp only [← ax.mul_assoc]
      rw [ax.mul_inv, ax.one_mul, ax.mul_assoc, ax.mul_inv, ax.mul_one]
  rw [hstep, ← hbij]
  rfl

/-- Every fibre of `g ↦ g • x` over a point of the orbit of `x` has
stabiliser size (orbit–stabiliser, fibre form). -/
theorem fibre_count_eq_stabCount (ax : GroupActionAxioms mulG oneG invG act gs) {x y : X} (h : sameOrbit act x y) :
    countOver gs (fun g => decide (act g x = y)) = stabCount gs act x := by
  obtain ⟨h, rfl⟩ := h
  have hbij : countOver gs (fun g => decide (act g x = act h x))
      = countOver gs (fun k => decide (act (mulG h k) x = act h x)) := by
    apply countOver_bijection ax.gs_nodup ax.gs_complete
      (φ := fun k => mulG h k) (ψ := fun g => mulG (invG h) g)
    · intro g
      rw [← ax.mul_assoc, ax.mul_inv, ax.one_mul]
    · intro k
      rw [← ax.mul_assoc, ax.inv_mul, ax.one_mul]
  rw [hbij]
  apply countOver_congr
  intro k _
  rw [ax.act_mul]
  simp only [decide_eq_decide]
  constructor
  · intro hk
    have h2 := congrArg (act (invG h)) hk
    rwa [act_inv_act ax,
      act_inv_act ax] at h2
  · intro hk
    rw [hk]

/-- Over a single orbit, stabiliser sizes sum to `|G|`. -/
theorem orbit_stab_sum (ax : GroupActionAxioms mulG oneG invG act gs) {xs : List X} {x : X} (hxs_nodup : xs.Nodup)
    (hx : x ∈ xs) (hinv : ∀ g y, y ∈ xs → act g y ∈ xs) :
    sumOver (xs.filter (sameOrbitB gs act x)) (stabCount gs act) = gs.length := by
  obtain ⟨O, hO⟩ : ∃ O, O = xs.filter (sameOrbitB gs act x) := ⟨_, rfl⟩
  rw [← hO]
  have hO_nodup : O.Nodup := by rw [hO]; exact hxs_nodup.filter _
  have hmem_orbit : ∀ y ∈ O, sameOrbit act x y := by
    intro y hy
    rw [hO, List.mem_filter] at hy
    exact (sameOrbitB_iff ax).mp hy.2
  have hfibre : gs.length
      = sumOver O (fun y => countOver gs (fun g => decide (act g x = y))) := by
    apply length_eq_sumOver_fibres O gs hO_nodup
    intro g _
    rw [hO, List.mem_filter]
    exact ⟨hinv g x hx,
      (sameOrbitB_iff ax).mpr ⟨g, rfl⟩⟩
  have hfibre_const : sumOver O (fun y => countOver gs (fun g => decide (act g x = y)))
      = sumOver O (fun _ => stabCount gs act x) := by
    apply sumOver_congr
    intro y hy
    exact fibre_count_eq_stabCount ax (hmem_orbit y hy)
  have hstab_const : sumOver O (stabCount gs act)
      = sumOver O (fun _ => stabCount gs act x) := by
    apply sumOver_congr
    intro y hy
    exact stabCount_eq_of_sameOrbit ax (hmem_orbit y hy)
  rw [hstab_const, ← hfibre_const, ← hfibre]

/-- Over a single orbit, fixed-point counts sum to `|G|` (double count). -/
theorem orbit_fix_sum (ax : GroupActionAxioms mulG oneG invG act gs) {xs : List X} {x : X} (hxs_nodup : xs.Nodup)
    (hx : x ∈ xs) (hinv : ∀ g y, y ∈ xs → act g y ∈ xs) :
    sumOver gs (fun g => fixCount act g (xs.filter (sameOrbitB gs act x)))
      = gs.length := by
  have hdouble : sumOver gs (fun g => fixCount act g (xs.filter (sameOrbitB gs act x)))
      = sumOver (xs.filter (sameOrbitB gs act x)) (stabCount gs act) := by
    show sumOver gs (fun g => sumOver (xs.filter (sameOrbitB gs act x))
          (fun y => if decide (act g y = y) then 1 else 0))
        = sumOver (xs.filter (sameOrbitB gs act x))
          (fun y => sumOver gs (fun g => if decide (act g y = y) then 1 else 0))
    exact sumOver_comm gs _ _
  rw [hdouble]
  exact orbit_stab_sum ax hxs_nodup hx hinv

theorem mem_orbitReps_mem {ys : List X} {r : X}
    (h : r ∈ orbitReps gs act ys) : r ∈ ys := by
  induction ys using orbitReps.induct gs act generalizing r with
  | case1 => simp [orbitReps] at h
  | case2 x rest ih =>
    rw [orbitReps_cons] at h
    simp only [List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ((List.mem_filter.mp (ih h)).1)

theorem exists_rep_sameOrbit (ax : GroupActionAxioms mulG oneG invG act gs) (ys : List X) (y : X) (hy : y ∈ ys) :
    ∃ r, r ∈ orbitReps gs act ys ∧ sameOrbit act r y := by
  induction ys using orbitReps.induct gs act generalizing y with
  | case1 => simp at hy
  | case2 x rest ih =>
    by_cases hxy : sameOrbit act x y
    · exact ⟨x, by rw [orbitReps_cons]; exact List.mem_cons_self x _,
        hxy⟩
    · have hy_rest : y ∈ rest := by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact absurd (sameOrbit_refl ax y) hxy
        · exact hy
      have hy_filter : y ∈ rest.filter (fun z => !sameOrbitB gs act x z) := by
        rw [List.mem_filter]
        refine ⟨hy_rest, ?_⟩
        have hB : sameOrbitB gs act x y = false := by
          cases h : sameOrbitB gs act x y with
          | false => rfl
          | true =>
            exact absurd ((sameOrbitB_iff ax).mp h) hxy
        simp [hB]
      obtain ⟨r, hr, hry⟩ := ih y hy_filter
      exact ⟨r, by rw [orbitReps_cons]; exact List.mem_cons_of_mem x hr,
        hry⟩

theorem orbitReps_nodup (ax : GroupActionAxioms mulG oneG invG act gs) {ys : List X} (hys : ys.Nodup) :
    (orbitReps gs act ys).Nodup := by
  induction ys using orbitReps.induct gs act with
  | case1 => rw [orbitReps_nil]; exact List.nodup_nil
  | case2 x rest ih =>
    rw [List.nodup_cons] at hys
    rw [orbitReps_cons, List.nodup_cons]
    constructor
    · intro hx_mem
      have hx_filter := mem_orbitReps_mem hx_mem
      rw [List.mem_filter] at hx_filter
      have hrefl := sameOrbitB_refl ax x
      simp [hrefl] at hx_filter
    · exact ih (hys.2.filter _)

theorem orbitReps_pairwise_not_sameOrbit (ax : GroupActionAxioms mulG oneG invG act gs) {ys : List X} {r s : X}
    (hr : r ∈ orbitReps gs act ys) (hs : s ∈ orbitReps gs act ys)
    (hrs : r ≠ s) : ¬ sameOrbit act r s := by
  induction ys using orbitReps.induct gs act generalizing r s with
  | case1 => simp [orbitReps] at hr
  | case2 x rest ih =>
    rw [orbitReps_cons] at hr hs
    simp only [List.mem_cons] at hr hs
    have hnot : ∀ z ∈ orbitReps gs act (rest.filter (fun y => !sameOrbitB gs act x y)),
        ¬ sameOrbit act x z := by
      intro z hz hxz
      have hz_filter := mem_orbitReps_mem hz
      rw [List.mem_filter] at hz_filter
      have hB : sameOrbitB gs act x z = true :=
        (sameOrbitB_iff ax).mpr hxz
      simp [hB] at hz_filter
    rcases hr with rfl | hr <;> rcases hs with rfl | hs
    · exact absurd rfl hrs
    · exact hnot s hs
    · intro hrs_orbit
      exact hnot r hr (sameOrbit_symm ax hrs_orbit)
    · exact ih hr hs hrs

/-- Splitting fixed-point counts along one orbit and its complement. -/
theorem fixCount_split_orbit (ax : GroupActionAxioms mulG oneG invG act gs) (g : G) (x : X) (rest : List X) :
    fixCount act g (x :: rest)
      = fixCount act g ((x :: rest).filter (sameOrbitB gs act x))
        + fixCount act g (rest.filter (fun y => !sameOrbitB gs act x y)) := by
  have hrefl : sameOrbitB gs act x x = true :=
    sameOrbitB_refl ax x
  have hfilter : (x :: rest).filter (sameOrbitB gs act x)
      = x :: rest.filter (sameOrbitB gs act x) := by
    rw [List.filter_cons]
    simp [hrefl]
  have hsplit := countOver_filter_add rest (sameOrbitB gs act x)
    (fun y => decide (act g y = y))
  rw [hfilter]
  show (if decide (act g x = x) then 1 else 0)
        + countOver rest (fun y => decide (act g y = y))
      = ((if decide (act g x = x) then 1 else 0)
        + countOver (rest.filter (sameOrbitB gs act x))
            (fun y => decide (act g y = y)))
        + countOver (rest.filter (fun y => !sameOrbitB gs act x y))
            (fun y => decide (act g y = y))
  omega

/-- Burnside's lemma for an invariant duplicate-free list, by induction
on a fuel bound, removing one orbit at a time. -/
theorem burnside_invariant_aux (ax : GroupActionAxioms mulG oneG invG act gs) : ∀ (n : Nat) (ys : List X),
    ys.length ≤ n → ys.Nodup →
    (∀ g y, y ∈ ys → act g y ∈ ys) →
    gs.length * (orbitReps gs act ys).length
      = sumOver gs (fun g => fixCount act g ys) := by
  intro n
  induction n with
  | zero =>
    intro ys hlen _ _
    cases ys with
    | nil =>
      rw [orbitReps_nil]
      simp [sumOver_eq_zero_of_forall (l := gs)
        (f := fun g => fixCount act g ([] : List X)) (fun g _ => rfl)]
    | cons y ys => simp at hlen
  | succ n ih =>
    intro ys hlen hnodup hinv
    cases ys with
    | nil =>
      rw [orbitReps_nil]
      simp [sumOver_eq_zero_of_forall (l := gs)
        (f := fun g => fixCount act g ([] : List X)) (fun g _ => rfl)]
    | cons x rest =>
      obtain ⟨ys', hys'⟩ : ∃ ys', ys' = rest.filter (fun y => !sameOrbitB gs act x y) := ⟨_, rfl⟩
      have hlen' : ys'.length ≤ n := by
        have h1 := List.length_filter_le (fun y => !sameOrbitB gs act x y) rest
        simp only [List.length_cons] at hlen
        rw [hys']
        omega
      have hnodup' : ys'.Nodup := by
        rw [List.nodup_cons] at hnodup
        rw [hys']
        exact hnodup.2.filter _
      have hinv' : ∀ g y, y ∈ ys' → act g y ∈ ys' := by
        intro g y hy
        rw [hys', List.mem_filter] at hy
        obtain ⟨hy_rest, hy_not⟩ := hy
        have hnot_orbit : ¬ sameOrbit act x y := by
          intro hxy
          have hB : sameOrbitB gs act x y = true :=
            (sameOrbitB_iff ax).mpr hxy
          simp [hB] at hy_not
        have hgy_mem : act g y ∈ x :: rest :=
          hinv g y (List.mem_cons_of_mem x hy_rest)
        rw [hys', List.mem_filter]
        constructor
        · simp only [List.mem_cons] at hgy_mem
          rcases hgy_mem with hgy | hgy
          · -- `act g y = x` would put `y` in the orbit of `x`.
            exfalso
            apply hnot_orbit
            exact ⟨invG g, by
              rw [← hgy]
              exact act_inv_act ax g y⟩
          · exact hgy
        · have hnot_orbit' : ¬ sameOrbit act x (act g y) := by
            intro hxgy
            apply hnot_orbit
            apply sameOrbit_trans ax hxgy
            exact ⟨invG g, act_inv_act ax g y⟩
          have hB : sameOrbitB gs act x (act g y) = false := by
            cases h : sameOrbitB gs act x (act g y) with
            | false => rfl
            | true =>
              exact absurd ((sameOrbitB_iff ax).mp h)
                hnot_orbit'
          simp [hB]
      have hIH := ih ys' hlen' hnodup' hinv'
      have horbit := orbit_fix_sum ax
        (xs := x :: rest) (x := x) hnodup (List.mem_cons_self x rest) hinv
      have hsplit_sum : sumOver gs (fun g => fixCount act g (x :: rest))
          = sumOver gs (fun g =>
              fixCount act g ((x :: rest).filter (sameOrbitB gs act x)))
            + sumOver gs (fun g => fixCount act g ys') := by
        rw [← sumOver_add]
        apply sumOver_congr
        intro g _
        rw [hys']
        exact fixCount_split_orbit ax g x rest
      have hreps : (orbitReps gs act (x :: rest)).length
          = 1 + (orbitReps gs act ys').length := by
        rw [orbitReps_cons, ← hys', List.length_cons]
        omega
      rw [hreps, Nat.mul_add, Nat.mul_one, hsplit_sum, horbit, ← hIH]

/-- Burnside's lemma for an invariant duplicate-free list. -/
theorem burnside_invariant (ax : GroupActionAxioms mulG oneG invG act gs) {ys : List X} (hnodup : ys.Nodup)
    (hinv : ∀ g y, y ∈ ys → act g y ∈ ys) :
    gs.length * (orbitReps gs act ys).length
      = sumOver gs (fun g => fixCount act g ys) :=
  burnside_invariant_aux ax ys.length ys (Nat.le_refl _)
    hnodup hinv

/-- **Burnside's lemma**: `|G| * (number of orbits) = Σ_g |Fix(g)|`,
for a finite group (enumerated by the complete duplicate-free list `gs`)
acting on a finite set (enumerated by the complete duplicate-free list
`xs`). -/
theorem burnside (ax : GroupActionAxioms mulG oneG invG act gs) {xs : List X} (hxs_nodup : xs.Nodup)
    (hxs_complete : ∀ x, x ∈ xs) :
    gs.length * orbitCount gs act xs
      = sumOver gs (fun g => fixCount act g xs) :=
  burnside_invariant ax hxs_nodup
    (fun g y _ => hxs_complete (act g y))

theorem gs_length_pos (ax : GroupActionAxioms mulG oneG invG act gs) : 0 < gs.length := by
  have hone : oneG ∈ gs := ax.gs_complete oneG
  cases gs with
  | nil => simp at hone
  | cons g gs => simp

/-- Burnside's lemma, divisibility form: `|G|` divides `Σ_g |Fix(g)|`. -/
theorem burnside_dvd (ax : GroupActionAxioms mulG oneG invG act gs) {xs : List X} (hxs_nodup : xs.Nodup)
    (hxs_complete : ∀ x, x ∈ xs) :
    gs.length ∣ sumOver gs (fun g => fixCount act g xs) :=
  ⟨orbitCount gs act xs,
    (burnside ax hxs_nodup hxs_complete).symm⟩

/-- Burnside's lemma, division form:
`number of orbits = (Σ_g |Fix(g)|) / |G|`, exact natural division. -/
theorem burnside_div (ax : GroupActionAxioms mulG oneG invG act gs) {xs : List X} (hxs_nodup : xs.Nodup)
    (hxs_complete : ∀ x, x ∈ xs) :
    orbitCount gs act xs
      = sumOver gs (fun g => fixCount act g xs) / gs.length := by
  rw [← burnside ax hxs_nodup hxs_complete]
  exact (Nat.mul_div_cancel_left _
    (gs_length_pos ax)).symm

/-- The orbit count does not depend on the enumeration of the point set. -/
theorem orbitCount_eq_of_complete (ax : GroupActionAxioms mulG oneG invG act gs) {xs ys : List X}
    (hxs_nodup : xs.Nodup) (hxs_complete : ∀ x, x ∈ xs)
    (hys_nodup : ys.Nodup) (hys_complete : ∀ x, x ∈ ys) :
    orbitCount gs act xs = orbitCount gs act ys := by
  have hfix : sumOver gs (fun g => fixCount act g xs)
      = sumOver gs (fun g => fixCount act g ys) := by
    apply sumOver_congr
    intro g _
    exact countOver_eq_of_nodup_mem_eq hxs_nodup hys_nodup
      (fun x => ⟨fun _ => hys_complete x, fun _ => hxs_complete x⟩) _
  have h1 := burnside ax hxs_nodup hxs_complete
  have h2 := burnside ax hys_nodup hys_complete
  have hmul : gs.length * orbitCount gs act xs
      = gs.length * orbitCount gs act ys := by rw [h1, h2, hfix]
  exact Nat.eq_of_mul_eq_mul_left (gs_length_pos ax) hmul

end Burnside

/-! ## Platonic solids: combinatorial classification -/

section Platonic

/-- Numerical data of a would-be regular polyhedron: faces are `p`-gons,
`q` faces meet at each vertex, with `V` vertices, `E` edges, `F` faces. -/
structure PlatonicData where
  p : Nat
  q : Nat
  V : Nat
  E : Nat
  F : Nat
deriving DecidableEq, Repr

/-- The combinatorial premises of the classification: `p, q ≥ 3`, every
edge lies in two faces (`p * F = 2 * E`), every edge has two endpoints
counted at vertices (`q * V = 2 * E`), and Euler's formula
`V + F = E + 2`.  These are premises, not derived from geometry; see the
module header for the remaining geometric scope. -/
def IsPlatonicCombinatorial (d : PlatonicData) : Prop :=
  3 ≤ d.p ∧ 3 ≤ d.q ∧ d.p * d.F = 2 * d.E ∧ d.q * d.V = 2 * d.E
    ∧ d.V + d.F = d.E + 2

theorem PlatonicData.euler_characteristic {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) :
    (d.V : Int) - d.E + d.F = 2 := by
  obtain ⟨-, -, -, -, heuler⟩ := hd
  omega

theorem PlatonicData.edge_pos {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) : 0 < d.E := by
  obtain ⟨hp, hq, hface, hvertext, heuler⟩ := hd
  by_cases hE : d.E = 0
  · rw [hE] at hface hvertext heuler
    have hF : d.F = 0 := by
      cases hF : d.F with
      | zero => rfl
      | succ n =>
        rw [hF] at hface
        simp [Nat.mul_succ] at hface
        omega
    have hV : d.V = 0 := by
      cases hV : d.V with
      | zero => rfl
      | succ n =>
        rw [hV] at hvertext
        simp [Nat.mul_succ] at hvertext
        omega
    omega
  · omega

/-- The key identity obtained by multiplying Euler's formula by `p * q`
and substituting the counting relations. -/
theorem PlatonicData.key_identity {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) :
    d.p * d.q * d.E + 2 * (d.p * d.q) = 2 * d.p * d.E + 2 * d.q * d.E := by
  obtain ⟨hp, hq, hface, hvertext, heuler⟩ := hd
  have hV : (d.p * d.q) * d.V = 2 * d.p * d.E := by
    calc (d.p * d.q) * d.V = d.p * (d.q * d.V) := Nat.mul_assoc _ _ _
      _ = d.p * (2 * d.E) := by rw [hvertext]
      _ = 2 * d.p * d.E := by
          rw [← Nat.mul_assoc, Nat.mul_comm d.p 2]
  have hF : (d.p * d.q) * d.F = 2 * d.q * d.E := by
    calc (d.p * d.q) * d.F = d.q * (d.p * d.F) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm]
      _ = d.q * (2 * d.E) := by rw [hface]
      _ = 2 * d.q * d.E := by
          rw [← Nat.mul_assoc, Nat.mul_comm d.q 2]
  have heuler' : (d.p * d.q) * (d.V + d.F) = (d.p * d.q) * (d.E + 2) := by
    rw [heuler]
  rw [Nat.mul_add, Nat.mul_add, hV, hF] at heuler'
  have h2 : (d.p * d.q) * 2 = 2 * (d.p * d.q) := Nat.mul_comm _ _
  omega

/-- Hence `p * q < 2 * p + 2 * q` (the scaled form of
`1/p + 1/q > 1/2`). -/
theorem PlatonicData.pq_lt {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) :
    d.p * d.q < 2 * d.p + 2 * d.q := by
  have hkey := PlatonicData.key_identity hd
  have hE := PlatonicData.edge_pos hd
  obtain ⟨hp, hq, -, -, -⟩ := hd
  have hpq : 0 < d.p * d.q := Nat.mul_pos (by omega) (by omega)
  by_cases h : d.p * d.q < 2 * d.p + 2 * d.q
  · exact h
  · exfalso
    have hge : 2 * d.p + 2 * d.q ≤ d.p * d.q := by omega
    have hgeE : (2 * d.p + 2 * d.q) * d.E ≤ (d.p * d.q) * d.E :=
      Nat.mul_le_mul_right d.E hge
    rw [Nat.add_mul] at hgeE
    omega

/-- The inequality `p * q < 2 * p + 2 * q` with `p, q ≥ 3` leaves only
the five classical pairs. -/
theorem classification_pq_of_inequality {p q : Nat}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (h : p * q < 2 * p + 2 * q) :
    (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3)
      ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 3 := ⟨q - 3, by omega⟩
  have hexp : (a + 3) * (b + 3) = a * b + 3 * a + 3 * b + 9 := by
    simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hexp] at h
  have hab : a * b + a + b < 3 := by omega
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- The same five candidates from the vertex angle condition alone:
`q * (p - 2) < 2 * p` is `q * (interior angle of a regular `p`-gon)
< 360°` scaled by `p / 180`. -/
theorem classification_pq_of_angle {p q : Nat}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (h : q * (p - 2) < 2 * p) :
    (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3)
      ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 3 := ⟨q - 3, by omega⟩
  have hsub : a + 3 - 2 = a + 1 := by omega
  rw [hsub] at h
  have hexp : (b + 3) * (a + 1) = a * b + 3 * a + b + 3 := by
    simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hexp] at h
  have hab : a * b + a + b < 3 := by omega
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- `(p - 2) * (q - 2) < 4`, the defect form of the inequality. -/
theorem PlatonicData.defect_lt {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) :
    (d.p - 2) * (d.q - 2) < 4 := by
  have hpq := PlatonicData.pq_lt hd
  obtain ⟨hp, hq, -, -, -⟩ := hd
  obtain ⟨a, ha⟩ : ∃ a, d.p = a + 3 := ⟨d.p - 3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, d.q = b + 3 := ⟨d.q - 3, by omega⟩
  rw [ha, hb] at hpq ⊢
  have hexp1 : (a + 3) * (b + 3) = a * b + 3 * a + 3 * b + 9 := by
    simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hexp2 : (a + 3 - 2) * (b + 3 - 2) = a * b + a + b + 1 := by
    have h1 : a + 3 - 2 = a + 1 := by omega
    have h2 : b + 3 - 2 = b + 1 := by omega
    rw [h1, h2]
    simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hexp1] at hpq
  rw [hexp2]
  omega

/-- Classification of the pair `(p, q)` for combinatorial Platonic data. -/
theorem PlatonicData.classification_pq {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) :
    (d.p = 3 ∧ d.q = 3) ∨ (d.p = 3 ∧ d.q = 4) ∨ (d.p = 4 ∧ d.q = 3)
      ∨ (d.p = 3 ∧ d.q = 5) ∨ (d.p = 5 ∧ d.q = 3) := by
  have hpq := PlatonicData.pq_lt hd
  obtain ⟨hp, hq, -, -, -⟩ := hd
  exact classification_pq_of_inequality hp hq hpq

/-- Full numerical classification: `(p, q, V, E, F)` is one of the five
classical tuples, in the order tetrahedron, octahedron, cube,
icosahedron, dodecahedron.  In particular the premises determine all
five numbers. -/
theorem PlatonicData.classification {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) :
    (d.p = 3 ∧ d.q = 3 ∧ d.V = 4 ∧ d.E = 6 ∧ d.F = 4)
      ∨ (d.p = 3 ∧ d.q = 4 ∧ d.V = 6 ∧ d.E = 12 ∧ d.F = 8)
      ∨ (d.p = 4 ∧ d.q = 3 ∧ d.V = 8 ∧ d.E = 12 ∧ d.F = 6)
      ∨ (d.p = 3 ∧ d.q = 5 ∧ d.V = 12 ∧ d.E = 30 ∧ d.F = 20)
      ∨ (d.p = 5 ∧ d.q = 3 ∧ d.V = 20 ∧ d.E = 30 ∧ d.F = 12) := by
  have hclass := PlatonicData.classification_pq hd
  obtain ⟨hp, hq, hface, hvertext, heuler⟩ := hd
  rcases hclass with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1] at hface <;> rw [h2] at hvertext
  · exact Or.inl ⟨h1, h2, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h1, h2, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega, by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, by omega, by omega, by omega⟩)))

/-- The dual data: swap faces with vertices, i.e. swap `p ↔ q` and
`V ↔ F`. -/
def PlatonicData.dual (d : PlatonicData) : PlatonicData where
  p := d.q
  q := d.p
  V := d.F
  E := d.E
  F := d.V

theorem PlatonicData.isPlatonic_dual {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) :
    IsPlatonicCombinatorial d.dual := by
  obtain ⟨hp, hq, hface, hvertext, heuler⟩ := hd
  exact ⟨hq, hp, hvertext, hface, by show d.F + d.V = d.E + 2; omega⟩

theorem PlatonicData.dual_dual (d : PlatonicData) : d.dual.dual = d := by
  cases d
  rfl

/-! ### The five examples (numerical data) -/

def tetrahedron : PlatonicData where
  p := 3; q := 3; V := 4; E := 6; F := 4

def cube : PlatonicData where
  p := 4; q := 3; V := 8; E := 12; F := 6

def octahedron : PlatonicData where
  p := 3; q := 4; V := 6; E := 12; F := 8

def dodecahedron : PlatonicData where
  p := 5; q := 3; V := 20; E := 30; F := 12

def icosahedron : PlatonicData where
  p := 3; q := 5; V := 12; E := 30; F := 20

theorem tetrahedron_isPlatonic : IsPlatonicCombinatorial tetrahedron := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem cube_isPlatonic : IsPlatonicCombinatorial cube := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem octahedron_isPlatonic : IsPlatonicCombinatorial octahedron := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem dodecahedron_isPlatonic : IsPlatonicCombinatorial dodecahedron := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem icosahedron_isPlatonic : IsPlatonicCombinatorial icosahedron := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The five examples as a list. -/
def platonicExamples : List PlatonicData :=
  [tetrahedron, cube, octahedron, dodecahedron, icosahedron]

theorem platonicExamples_length : platonicExamples.length = 5 := rfl

theorem platonicExamples_isPlatonic :
    ∀ d ∈ platonicExamples, IsPlatonicCombinatorial d := by
  intro d hd
  simp only [platonicExamples, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact tetrahedron_isPlatonic
  · exact cube_isPlatonic
  · exact octahedron_isPlatonic
  · exact dodecahedron_isPlatonic
  · exact icosahedron_isPlatonic

/-- Every combinatorial Platonic datum has the same `(p, q, V, E, F)` as
one of the five examples. -/
theorem PlatonicData.eq_example {d : PlatonicData}
    (hd : IsPlatonicCombinatorial d) :
    d = tetrahedron ∨ d = octahedron ∨ d = cube
      ∨ d = icosahedron ∨ d = dodecahedron := by
  cases d with
  | mk p q V E F =>
    have hclass := PlatonicData.classification hd
    rcases hclass with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide

/-- Vertex angle sums of the five examples are `< 360°`, in the scaled
form `q * (p - 2) * 180 < 360 * p`. -/
theorem platonicExamples_angle_lt :
    ∀ d ∈ platonicExamples, d.q * ((d.p - 2) * 180) < 360 * d.p := by
  intro d hd
  simp only [platonicExamples, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide

theorem dual_cube : cube.dual = octahedron := rfl

theorem dual_octahedron : octahedron.dual = cube := rfl

theorem dual_dodecahedron : dodecahedron.dual = icosahedron := rfl

theorem dual_icosahedron : icosahedron.dual = dodecahedron := rfl

theorem dual_tetrahedron : tetrahedron.dual = tetrahedron := rfl

end Platonic

end LeanAllPapers.BurnsidePlatonic
