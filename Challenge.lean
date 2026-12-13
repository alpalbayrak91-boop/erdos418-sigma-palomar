/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

namespace Set

/-- Partial natural density from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Lower natural density from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  Filter.atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Nat

/-- Untouchable numbers from `FormalConjecturesForMathlib/NumberTheory/Untouchable.lean`. -/
def IsUntouchable (m : ℕ) : Prop :=
  ¬ ∃ n : ℕ, ∑ d ∈ n.properDivisors, d = m

end Nat

namespace Erdos418

/-- Erdos [Er73b] showed that a positive lower density set of natural numbers are untouchable
(cannot be written as `σ(n) - n`). Verbatim theorem signature from
`FormalConjectures/ErdosProblems/418.lean`. -/
theorem erdos_418.variants.sigma :
    0 < {n : ℕ | n.IsUntouchable}.lowerDensity := by
  sorry

end Erdos418
