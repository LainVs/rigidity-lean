# rigidity-lean

A Lean 4 / Mathlib formalisation of the **Cayley rigidity theorem** that underpins
the classification in
[`conjecture-obstructions`](https://github.com/LainVs/conjecture-obstructions).

That main repository deliberately depends only on the Lean 4 core library (no
Mathlib), so the one genuinely algebraic step of its `γ`–`θ` classification was
stated there but never formalised. This project fills that gap, in a separate
repository so the main one keeps its no-dependency property.

## Provenance — a known theorem, not our discovery

The rigidity statement below is **not a new result.** It is the local-parameter
rigidity argument appearing in Petro–Phillips
([arXiv:2502.17845](https://arxiv.org/abs/2502.17845)) and in the 243-vertex
counterexample paper of Adamczewski–Klostermeyer and the Petro–Phillips group
([arXiv:2609.11500](https://arxiv.org/abs/2609.11500)). The mathematics is
theirs.

**Our contribution here is purely the formalisation**: a machine-checked Lean 4 +
Mathlib proof that the three hypotheses force `λ = 1, μ = 2`, with no `sorry` and
only the standard axioms. It carries no original mathematical claim.

## The theorem

Let `H = Cay(G, S)` be the Cayley graph of a finite abelian group `G` with
connection set `S` (`0 ∉ S`, `S = -S`). Write `commonNbrs x y` for the set of
common neighbours of `x` and `y`. Suppose:

1. **(λ ≤ 1)** every edge has at most one common neighbour;
2. **(μ ≤ 2)** every non-edge has at most two common neighbours;
3. **(pair)** every two distinct vertices have a common neighbour.

Then `H` is **strongly regular with parameters `(v, k, 1, 2)`**: every edge has
exactly one common neighbour and every non-edge has exactly two.

Hypothesis **(pair)** is precisely `γ(complement H) ≥ 3` — the equivalence is the
pair-domination lemma `GammaThetaRigidity.lean` in the main repository. Here it is
taken as a hypothesis so that this file is pure finite group combinatorics and
needs no graph theory from Mathlib.

## The proof

**(λ ≤ 1) + (pair) ⇒ every edge has exactly one common neighbour.**
At most one from (1); at least one from (3).

**Doubling: `2S = S`.**
Fix `s ∈ S`. The common neighbours of `0` and `s` are `{w ∈ S : w - s ∈ S}`, a set
of cardinality exactly one, say `{w}`. The map `w ↦ s - w` carries this set into
itself (closure of `S` under negation), so it fixes `w`: `s - w = w`, i.e.
`w + w = s`. Hence `S ⊆ 2S`. Since `2S` is the image of `S` under doubling,
`|2S| ≤ |S|`, so `2S = S`.

**μ = 2.**
For a non-edge `x` (`x ∉ S`, `x ≠ 0`), (2) gives at most two common neighbours and
(3) at least one, so the count is `1` or `2`. If it were `1`, the map `w ↦ x - w`
would fix the unique common neighbour, giving `w + w = x ∈ 2S = S`, contradicting
`x ∉ S`. So the count is exactly `2`.

The only "fixed point" input is the trivial fact that a self-map of a **singleton**
fixes its element (`Rigidity.exists_fixed_of_card_one`). No general
involution/parity argument is needed.

## Files

| file | contents |
|---|---|
| `Rigidity/Involution.lean` | `exists_fixed_of_card_one`: a self-map of a singleton fixes its element |
| `Rigidity/Rigidity.lean` | connection sets, common neighbours, the doubling lemma `2S = S`, `μ = 2`, and `rigidity` |
| `Rigidity.lean` | library root, imports the two modules |

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean-toolchain` to `leanprover/lean4:v4.36.0`, and Mathlib to the matching release
tag in `lakefile.toml`.

```
lake exe cache get     # fetch prebuilt Mathlib oleans (a few minutes)
lake build
```

## Status — what is and is not formalised

- **Formalised here:** the algebraic rigidity step: hypotheses (1)+(2)+(3) force
  `λ = 1`, `μ = 2`. No `sorry`, no custom axioms (`#print axioms rigidity` uses
  only the standard three: `propext`, `Classical.choice`, `Quot.sound`).
- **Not formalised here:** the equivalence `γ(complement H) ≥ 3 ⟺ (pair)`. That is
  pure graph theory and is formalised (without Mathlib) in the main repository as
  `GammaThetaRigidity.lean`. The two together give the full classification
  statement; neither alone does.

This project does **not** claim to prove or disprove the `γ`–`θ` conjecture. It
formalises one structural lemma used in the obstruction analysis.

## Versions

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: tag `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

`lake-manifest.json` is committed and pins Mathlib to that exact commit plus each
of its dependencies to the matching revisions, so the build is fully reproducible.
