# Domination and matching in triangle-free graphs

English · [简体中文](README.zh-CN.md) · [Lean source](MO519804Final.lean) · [Verification log](verification.txt)

This repository gives a Lean 4 proof of the main inequality asked by [Sylvain Le Coassin on MathOverflow, question 519804](https://mathoverflow.net/q/519804). For every finite, connected, triangle-free simple graph $G$ on at least three vertices,
$$
\gamma(G)+\delta(G)\leq \nu(G)+2.
$$

Here $\gamma$ is the minimum size of a dominating set, $\delta$ the minimum degree, and $\nu$ the maximum size of a matching. Thus triangle-freeness saves at least $\delta-2$ vertices over the bound $\gamma\leq\nu$ when $\delta>2$.

## Check the proof

Use Lean **4.37.1**. The file imports only `Std`. With [elan](https://github.com/leanprover/elan) installed, the `lean-toolchain` file selects the version. From the repository root, run:

```sh
lean --version
lean MO519804Final.lean
```

With a standalone installation, use the path to the matching Lean executable instead. No Lake build, Mathlib checkout, generated certificate or external solver is required. Check for exit status 0 and this final line:

```text
'DomMatching.mo519804_extrema' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The file prints the axiom dependencies of intermediate results as well. The final theorem uses the standard Lean axioms listed above. There are no `sorry` placeholders, custom axioms or calls to `native_decide`.

## How to read the formal statement

Start with [`DomMatching.mo519804_extrema`](MO519804Final.lean#L2493). The list `U` contains each vertex exactly once. Adjacency `A` is symmetric, irreflexive and triangle-free. `CutConnected` says that every nonempty proper vertex subset has an edge to its complement.

The input `d` can be **any** lower bound on all degrees. Choose the minimum degree. The conclusion supplies a shortest dominating list `D` and a largest matching `M`, with `D.length + d ≤ M.length + 2`. `Dom` means every vertex is selected or adjacent to a selected vertex. `Mat` requires actual edges with no repeated endpoints. A shortest dominating list cannot repeat a vertex, since deleting the duplicate preserves domination.

## Proof guide

1. `one_per_edge` gives the basic domination bound for graphs without isolated vertices. This suffices for minimum degree at most two.
2. `nearPerfectAll` handles a matching that misses at most one vertex. Counting and covering arguments reduce the difficult cases to three order–degree pairs: $(11,4)$, $(13,4)$ and $(19,6)$. The proof discharges all three.
3. For larger matching deficiency, `allOrderReduction` shows that a failure of the desired bound would rule out a suitable separator. `barrierExists` constructs such a separator using maximality of the matching **in size**. Thus no separator certificate is assumed as input.
4. [`mo519804`](MO519804Final.lean#L2470) produces witnesses. Passing to a minimum dominating set and a maximum matching can only improve the inequality, giving the final theorem.

## Scope and provenance

The target is the main inequality, not every auxiliary claim in the question. The proof was developed with AI assistance and checked locally with Lean. Kernel verification concerns the formal statement above; no claim of historical priority is made.
