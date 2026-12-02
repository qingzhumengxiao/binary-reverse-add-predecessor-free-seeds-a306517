# Infinitely many predecessor-free binary reverse-and-add seeds with four-phase tails

Infinitely many predecessor-free binary reverse-and-add seeds with pairwise disjoint four-phase tails.

[English proof](paper.md) · [中文证明](report-zh.md) · [Lean sources](lean) · [Kernel runs](https://github.com/qingzhumengxiao/binary-reverse-add-predecessor-free-seeds-a306517/actions/workflows/verify.yml)

The starts admit four transient steps. The proof establishes no predecessor for the starts and disjointness within this family. The paper gives the distinction from the OEIS table and credits the earlier orbit results.

The Lean toolchain is pinned in the project. From the `lean` directory run `lake build`. The workflow prints the axioms of `A306517.Literal.arbitrarily_large_literal_members`, `A306517.Seeds.seed_orbits_pairwise_disjoint`.

Prepared in an OpenAI Codex research session for qingzhumengxiao.
