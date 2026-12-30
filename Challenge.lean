/-
Copyright 2025-2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter

open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos1134

/-- The smallest set containing $s$ and closed under $x \mapsto 2x$, $x \mapsto 3x+2$,
and $x \mapsto 6x+3$. -/
def klarnerOrbit (s : ℕ) : Set ℕ :=
  ⋂₀ {S : Set ℕ | s ∈ S ∧ ∀ x ∈ S, 2 * x ∈ S ∧ 3 * x + 2 ∈ S ∧ 6 * x + 3 ∈ S}

/-- Does the orbit starting from $1$ have positive lower density? Guy [Gu82] gives this
starting value and the first terms of OEIS A005658. Lagarias [La10, p. 4] states the question
using lower density.
Kalmynin [Ka26, Theorem 3] proves lower density zero for the orbit of every seed set of density
zero. Taking the singleton $\{1\}$ answers the question. Its bounded counting function also
satisfies the hypothesis of [Ka26, Theorem 4], giving natural density zero. -/
theorem erdos_1134.variants.klarner_seed_one : ¬ 0 < (klarnerOrbit 1).lowerDensity := by
  sorry

end Erdos1134
