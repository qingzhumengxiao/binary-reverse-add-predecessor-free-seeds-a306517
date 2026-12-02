# Infinitely many predecessor-free binary reverse-and-add seeds with four-phase tails

Let $F(n)=n+\rho(n)$, where $\rho$ reverses the ordinary binary representation of a positive integer. For each $h\ge1$, put
$$R_h=1+2^{14}+\cdots+2^{14(h-1)},\qquad N_h=1144R_h.$$

**Theorem.** The binary word of $N_h$ begins with 100 and ends in 000. No positive integer maps to $N_h$ under $F$, and consequently no smaller integer ever reaches it. Its forward orbit contains no palindrome and after four steps enters an explicit four-phase growth pattern. For distinct positive $h$, the entire forward orbits of $N_h$ are disjoint.

The family supplies arbitrarily large seeds satisfying the literal no-smaller-predecessor condition in the OEIS title under the interpretation that the four-phase behavior may be eventual. Its first member is 1144. The OEIS entry also describes seeds at the onset of a growing word pattern, and its table begins with the binary word for 84. The first four steps of our construction allow a transient. Minimality here means that no smaller starting point reaches the specified seed itself. Pairwise disjointness compares the selected seeds with one another. An outside orbit may still join a later point on a selected orbit. The specified OEIS regular subfamily has smaller predecessors. [Smeets's entry](https://oeis.org/A306517/internal) · [Earlier orbit theorems](https://isitsolved.com/lean/receipts/35e092aafa08)

## A binary obstruction to predecessors

Suppose $y\ge32$ has leading digits 100 and ends in 00. If $x+\rho(x)=y$, the last digit of $x$ must be 1, since the last digit of its reversal is 1 and $y$ is even. Thus $x$ and its reversal have the same length $L$, with $L\ge4$. Let $a,b$ be the second digit from the left and from the right. Modulo four the sum is $2+2(a+b)$. Divisibility by four gives $a+b=1$. The high two digits of one summand are 10 and those of the other are 11. This places their sum in the interval
$$5\cdot2^{L-2}\le y<7\cdot2^{L-2}.$$
It has $L+1$ digits. A word of that length beginning with 100 has value strictly below $5\cdot2^{L-2}$, a contradiction. This obstruction applies to each $N_h$ since its binary expansion consists of copies of 10001111000 separated by three zeros.

## Four transient steps

Direct arithmetic gives
$$1144\longrightarrow1385\longrightarrow2590\longrightarrow4515\longrightarrow10836.$$
The reversed summands are 241, 1205, 1925 and 6321. For a positive $b<2^{14}$, the binary expansion of $bR_h$ consists of $h$ copies of the ordinary digits of $b$, separated by gaps of $14-\operatorname{length}(b)$ zeros. Reversing the concatenation keeps the equal gaps and reverses each copy, so $\rho(bR_h)=\rho(b)R_h$. The displayed path therefore lifts by multiplication by $R_h$. None of its first four words equals its reversal. The last word, $10836R_h$, is exactly $2h$ copies of 1010100.

## The infinite tail and disjointness

One can explicitly test the stronger notion of minimality for a whole merging class. Since the binary reversal of 1085 is 1505, $F(1085R_h)=2590R_h=F^2(N_h)$, while $1085R_h<N_h$. Thus each $N_h$ has no predecessor but has a later point reachable from a smaller outside start.

The earlier four-phase theorem gives successive words $A_{m,j},B_{m,j},C_{m,j},D_{m,j},A_{m,j+1}$, starting at $j=0$, for an initial word consisting of $m+1$ copies of 1010100. Each phase is nonpalindromic, and distinct $m$ give pairwise disjoint orbits. The full formulas and proofs are included in the source archive. Apply that theorem with $m=2h-1$. If two lifted paths met anywhere, four further steps of deterministic iteration would take them to a common point of their respective tails. Their distinct parameters forbid this. The numbers $N_h$ are unbounded. [Earlier manuscript](https://isitsolved.com/journal/5ea976b9d2ab)

## Verification and attribution

The distinct statement adopted by Left to Solve, proposed by CydeWeys in PR 171375, requires the four fixed phase patterns at times $4m,4m+1,4m+2,4m+3$ starting at time zero. Its minimality condition compares only with smaller starts that themselves satisfy this same immediate pattern. For our witnesses the first iterate is $1385R_h$ and begins with 10; the official time-one pattern begins with 11. Hence none of our witnesses meets that phase condition. The result below resolves the infinitude clause of the earlier literal proposal and is submitted as a supplementary theorem. [Adopted statement at the author's fixed commit](https://github.com/CydeWeys/open-math-agents/blob/eb7720e09e15ee4fde7b91e69e757b3e4e4b9a58/statements/oeis-a306517.lean)

Under the adopted definition, Ben McIlwain (@CydeWeys) supplied proofs of all three parts in merged PR 171375. Every official member has residue 4 modulo 8, every specified grammar seed is an official member, and there are infinitely many official members. The adopted proof and statement both appear for the first time on that branch in commit eb7720e. [Merged contribution](https://github.com/lefttosolve2/open-math-agents/pull/171375) · [Adopted proof in the main repository](https://github.com/lefttosolve2/open-math-agents/blob/57e3639b8e8abdbd259826e37bf2108ff5260331/proofs/oeis-a306517.lean)

NumericSeeds.lean encodes binary reversal on natural numbers and defines the iterates up to the first palindrome. Its theorem A306517.Literal.arbitrarily_large_literal_members proves the infinitude clause with the four explicit pairs of affixes and an allowed finite lead-in from our 1 December statement proposal. An accompanying kernel comparison verified this result against the exact “member” predicate in that proposal. Every bound is exceeded by a member. The other clause, saying that every proposed regular word is a member, is false. The revised source bundle contains NumericSeeds.lean, InfiniteSeeds.lean and Counterexample.lean and builds with Lean 4.33.1 and its standard library. [Original proposed predicate](https://github.com/lefttosolve2/open-math-agents/pull/172361/files)

Rich2600's BBJumps development independently treats the original regular family. It proves that the listed grammar candidates are minimal among smaller cycle seeds under a rule demanding growth from the outset; it also proves that each candidate has a smaller ordinary predecessor. Our witnesses are a different family. They exclude every ordinary predecessor and allow four transient steps. The explicit witnesses satisfy an additional congruence, $N_h\equiv0\pmod8$. They therefore do not satisfy the mod-eight conclusion proposed for the tabulated sequence. [BBJumps's A306517 development](https://github.com/rich2600/BBJumps/blob/main/Applications/A306517.lean) · [Left to Solve's statement](https://lefttosolve.com/api/problems/oeis-a306517)

InfiniteSeeds.lean imports Counterexample.lean. Its theorem A306517.Seeds.arbitrarily_large_eventual_seeds proves unboundedness, word shape, minimality, avoidance of all palindromes, entry into the specified four-phase family and its transitions. A306517.Seeds.seed_orbits_pairwise_disjoint proves disjointness of the complete forward orbits. Both use only the standard Lean axioms. The proposed regular family, the finite chain through 1144 and the arithmetic replication of the chain were recorded in the earlier manuscript. The new proof rules out all predecessors and deduces infinitely many such shaped starts with distinct forward orbits. A classical example of binary nonpalindromic growth is recorded in [OEIS A058042](https://oeis.org/A058042).
