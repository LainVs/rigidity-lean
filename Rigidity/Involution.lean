/-
  Finite-combinatorics helper for the rigidity proof

  The rigidity argument never needs a general "odd involution has a fixed point"
  lemma.  It only uses the degenerate case: a self-map of a set of cardinality
  ONE fixes its unique element.  This file proves that single fact and nothing
  more.

  The relevance: hypothesis (i) says each edge has at most one common
  neighbour, and hypothesis (iii) says every pair shares a common neighbour, so
  each edge has a common-neighbour set of cardinality exactly one.  The
  involution `w ↦ s - w` maps that singleton into itself, hence fixes it.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace Rigidity

open Finset

/-- **A self-map of a singleton fixes its element.** -/
theorem exists_fixed_of_card_one {α : Type*} [DecidableEq α]
    {T : Finset α} {f : α → α}
    (hmaps : ∀ x ∈ T, f x ∈ T) (hT : T.card = 1) :
    ∃ x ∈ T, f x = x := by
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hT
  refine ⟨w, by simp, ?_⟩
  have h := hmaps w (by simp)
  simpa using h

end Rigidity
