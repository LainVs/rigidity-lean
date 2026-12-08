/-
  Cayley rigidity for the Gamma-Theta conjecture

  Pure statement and proof of the theorem that the main repository
  (conjecture-obstructions) states but does not formalise:

      If H = Cay(Gamma, S) is an abelian Cayley graph with
        (i)   every edge has at most one common neighbour,
        (ii)  every non-edge has at most two common neighbours,
        (iii) every pair of distinct vertices has a common neighbour,
      then H is strongly regular with parameters (v, k, 1, 2).

  Hypothesis (iii) is exactly `gamma(complement H) >= 3`; the equivalence is
  the pair-domination lemma formalised (without Mathlib) in the main
  repository.  Here it is taken as a hypothesis directly.

  ## Proof

  (i) + (iii): every edge has EXACTLY one common neighbour (at most one from
  (i), at least one from (iii)).

  **Doubling.**  Fix `s ∈ S`.  The common neighbours of `0` and `s` form a
  single point `w`.  The map `w ↦ s - w` carries this set into itself (using
  closure of `S` under negation), so it fixes `w`: `s - w = w`, i.e.
  `2w = s`.  Hence `S ⊆ 2S`.  Since `2S` is the image of `S` under doubling,
  `|2S| ≤ |S|`, so `2S = S`.

  **mu = 2.**  For a non-edge `x` (`x ∉ S`, `x ≠ 0`), (ii) gives at most two
  common neighbours and (iii) gives at least one, so the count is `1` or `2`.
  If it were `1`, the map `w ↦ x - w` would fix the unique common neighbour,
  giving `2w = x ∈ 2S = S`, contradicting `x ∉ S`.  Hence the count is `2`.

  ## Dependencies

  `Rigidity.Involution` (the singleton fixed-point lemma) and Mathlib's
  `Finset`.  Kept as a separate project so the main repository retains its
  no-Mathlib property.
-/

import Rigidity.Involution
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic

namespace Rigidity

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The connection set: does not contain `0`, closed under negation. -/
structure ConnectionSet (G : Type*) [AddCommGroup G] where
  S : Finset G
  zero_not_mem : (0 : G) ∉ S
  neg_mem : ∀ s ∈ S, -s ∈ S

/-- The involution `w ↦ s - w` (independent of the connection set). -/
def subInv (s w : G) : G := s - w

theorem subInv_invol (s w : G) : subInv s (subInv s w) = w := by
  unfold subInv; abel

namespace ConnectionSet

variable (C : ConnectionSet G)

/-- Cayley adjacency: `y - x ∈ S`. -/
def adj (x y : G) : Prop := y - x ∈ C.S

theorem adj_symm {x y : G} (h : C.adj x y) : C.adj y x := by
  unfold adj at *
  have hx : x - y = -(y - x) := by abel
  rw [hx]; exact C.neg_mem _ h

theorem adj_irrefl (x : G) : ¬ C.adj x x := by
  unfold adj; rw [sub_self]; exact C.zero_not_mem

/-- Common neighbours of `x` and `y` (predicate written directly so that
`DecidablePred` is found by instance search). -/
def commonNbrs (x y : G) : Finset G :=
  univ.filter (fun w => w - x ∈ C.S ∧ w - y ∈ C.S)

/-- **Key identification.**  Common neighbours of `0` and `s` are the `w ∈ S`
with `w - s ∈ S`. -/
theorem commonNbrs_zero (s : G) :
    C.commonNbrs 0 s = C.S.filter (fun w => w - s ∈ C.S) := by
  unfold commonNbrs
  ext w
  simp only [mem_filter, mem_univ, true_and, sub_zero]

/-- The involution preserves the common-neighbour set of `0` and `s`. -/
theorem subInv_maps (s : G) {w : G} (hw : w ∈ C.commonNbrs 0 s) :
    subInv s w ∈ C.commonNbrs 0 s := by
  rw [commonNbrs_zero] at hw ⊢
  simp only [mem_filter] at hw ⊢
  obtain ⟨hwS, hwSs⟩ := hw
  refine ⟨?_, ?_⟩
  · have h1 : subInv s w = -(w - s) := by unfold subInv; abel
    rw [h1]; exact C.neg_mem _ hwSs
  · have h2 : subInv s w - s = -w := by unfold subInv; abel
    rw [h2]; exact C.neg_mem _ hwS

/-! ### The three hypotheses -/

/-- Hypothesis (i): each edge has at most one common neighbour. -/
def LambdaLeOne : Prop := ∀ s ∈ C.S, (C.commonNbrs 0 s).card ≤ 1

/-- Hypothesis (ii): each non-edge has at most two common neighbours. -/
def MuLeTwo : Prop := ∀ x : G, x ∉ C.S → x ≠ 0 → (C.commonNbrs 0 x).card ≤ 2

/-- Hypothesis (iii): every pair of distinct vertices has a common neighbour. -/
def EveryPairCommon : Prop := ∀ x y : G, x ≠ y → (C.commonNbrs x y).Nonempty

/-- Under (i) and (iii), every edge has EXACTLY one common neighbour. -/
theorem commonNbrs_zero_card_one (h1 : C.LambdaLeOne) (h3 : C.EveryPairCommon)
    {s : G} (hs : s ∈ C.S) : (C.commonNbrs 0 s).card = 1 := by
  have hle : (C.commonNbrs 0 s).card ≤ 1 := h1 s hs
  have hne : (C.commonNbrs 0 s).Nonempty := by
    apply h3 0 s
    intro h; exact C.zero_not_mem (h.symm ▸ hs)
  have hpos : 0 < (C.commonNbrs 0 s).card := Finset.card_pos.mpr hne
  omega

/-! ### Step 2: the doubling lemma `2S = S` -/

/-- The doubling map. -/
def dbl (w : G) : G := w + w

/-- **Step 2a.**  Every element of `S` is twice an element of `S`. -/
theorem s_mem_dbl (h1 : C.LambdaLeOne) (h3 : C.EveryPairCommon)
    {s : G} (hs : s ∈ C.S) : ∃ w ∈ C.S, w + w = s := by
  have hcard := C.commonNbrs_zero_card_one h1 h3 hs
  obtain ⟨w, hwT, hfix⟩ := exists_fixed_of_card_one
    (f := subInv s) (fun x hx => C.subInv_maps s hx) hcard
  refine ⟨w, ?_, ?_⟩
  · rw [C.commonNbrs_zero] at hwT; exact (mem_filter.mp hwT).1
  · have h : subInv s w = w := hfix
    have := congrArg (· + w) h
    unfold subInv at this
    rw [sub_add_cancel] at this
    exact this.symm

/-- **Step 2.**  `2S = S`: the connection set is its own image under doubling. -/
theorem dbl_image_eq (h1 : C.LambdaLeOne) (h3 : C.EveryPairCommon) :
    C.S.image dbl = C.S := by
  have hsub : C.S ⊆ C.S.image dbl := by
    intro s hs
    obtain ⟨w, hw, hws⟩ := C.s_mem_dbl h1 h3 hs
    exact mem_image.mpr ⟨w, hw, by unfold dbl; exact hws⟩
  have heq : C.S = C.S.image dbl := Finset.eq_of_subset_of_card_le hsub card_image_le
  exact heq.symm

/-! ### Step 3: `μ = 2` -/

/-- **Step 3.**  Every non-edge has EXACTLY two common neighbours. -/
theorem commonNbrs_zero_card_two (h1 : C.LambdaLeOne) (h2 : C.MuLeTwo)
    (h3 : C.EveryPairCommon) {x : G} (hxS : x ∉ C.S) (hx0 : x ≠ 0) :
    (C.commonNbrs 0 x).card = 2 := by
  have hle : (C.commonNbrs 0 x).card ≤ 2 := h2 x hxS hx0
  have hne1 : (C.commonNbrs 0 x).card ≠ 1 := by
    intro hc
    obtain ⟨w, hwT, hfix⟩ := exists_fixed_of_card_one
      (f := subInv x) (fun y hy => C.subInv_maps x hy) hc
    have h2w : w + w = x := by
      have h : subInv x w = w := hfix
      have := congrArg (· + w) h
      unfold subInv at this
      rw [sub_add_cancel] at this
      exact this.symm
    rw [C.commonNbrs_zero] at hwT
    have hwS : w ∈ C.S := (mem_filter.mp hwT).1
    have himg : x ∈ C.S.image dbl :=
      mem_image.mpr ⟨w, hwS, by unfold dbl; exact h2w⟩
    rw [C.dbl_image_eq h1 h3] at himg
    exact hxS himg
  have hpos : 0 < (C.commonNbrs 0 x).card :=
    Finset.card_pos.mpr (h3 0 x (Ne.symm hx0))
  omega

/-! ### The rigidity conclusion -/

/-- **The rigidity theorem.**  Under (i), (ii), (iii): every edge has exactly one
common neighbour and every non-edge has exactly two.  That is, the Cayley graph
is strongly regular with parameters `(v, k, 1, 2)`. -/
theorem rigidity (h1 : C.LambdaLeOne) (h2 : C.MuLeTwo) (h3 : C.EveryPairCommon) :
    (∀ s ∈ C.S, (C.commonNbrs 0 s).card = 1) ∧
    (∀ x : G, x ∉ C.S → x ≠ 0 → (C.commonNbrs 0 x).card = 2) :=
  ⟨fun s hs => C.commonNbrs_zero_card_one h1 h3 hs,
   fun x hxS hx0 => C.commonNbrs_zero_card_two h1 h2 h3 hxS hx0⟩

end ConnectionSet

end Rigidity
