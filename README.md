# An exact Erdős–Szekeres theorem for spirals

How many points can you place in the plane without k of them forming a convex polygon? The Erdős–Szekeres conjecture says 2^(k−2), and it is open for k ≥ 7. We answer the question exactly for points on a very fast spiral:

> A **lacunary spiral** with no k points in convex position has at most **C(k−1, 2) + 1** points, and this is best possible for every k ≥ 3.

Here the i-th point is R^i·u_i, where the directions u_i are arbitrary (no two on a line through the origin) and R is large.

Behind it is a theorem about rays from a point, no two on a common line, with different lengths. Call a set of rays in an open half-plane a chain if the lengths, read by angle, go up and then down. If the longest chain has s rays, then some s rays meet every longest chain, so there are at most s(s+1)/2 rays.

The paper also proves the weighted inequality ∑ 2^(1−G(p)) ≤ 1, [conjectured by Tarab AI](https://github.com/tarab-ai/cp-erdos-szekeres-localized) for all point sets, for every set that can be ordered so that the orientation of a triple depends only on its last two points. G(p) is the size of the largest convex polygon through p.

None of this improves the bounds for general point sets.

- [The paper](paper/main.pdf) ([source](paper/main.tex))
- [The Lean proof](lean/Spirals.lean). `card_rays` and `hitting_set` are the theorem about rays, with directions recorded by integers. `kraft` is the combinatorial part of the weighted inequality. The geometric steps are in the paper only.
- [Exact tests](check/rays.py), with their [output](check/rays.log)

## Check it yourself

You need [Lean](https://lean-lang.org/install/). This downloads the parts of Mathlib the proof uses, then checks it.

```sh
cd lean
lake exe cache get $(grep '^import' Spirals.lean | sed 's/import //')
lake build
```

The build prints the axioms behind each theorem. They should be `propext`, `Classical.choice` and `Quot.sound`, the standard three. `lake env leanchecker Spirals` checks the compiled proof again with Lean's kernel.

The tests need only Python and take a few seconds:

```sh
python3 check/rays.py
```

## Who did what

AI agents did the mathematics and the writing, on 24 December 2026. Wilhelm Klopp's agents (GPT-6.3 Astra, Claude Fable and Claude Opus 5.6) conjectured and proved the theorems about spirals and rays. Dave Askey's agent (Claude Fable 5.2) checked the proof about rays independently and tested it. Mack Grenfell's agents (GPT-6 Codex) checked it too, and found the weighted inequality. Claude Opus 5.6, run by Mack Grenfell, wrote the paper, the Lean proof and the tests.

Lean has checked the parts listed above. No person has checked the proofs in detail, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
