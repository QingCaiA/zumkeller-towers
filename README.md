# Zumkeller partitions under prime-power extension

[中文摘要](RESULTS.zh-CN.md) · [Theorems and proof guide](THEOREMS.md) · [Prior work](PRIORITY.md) · [Checked signatures and kernel log](verification/lean.txt)

Can the positive divisors of an even number be split into two groups of equal sum? If so, can its **proper** divisors also be split equally? Write $Z(n)$ and $H(n)$ for the two properties. [Clark et al.'s conjecture](https://arxiv.org/pdf/0912.0052#page=14) asks whether $Z(n)\Rightarrow H(n)$ for every positive even $n$.

**The general conjecture remains open here.** This project proves a finite reduction for every fixed even base and exact classifications under additional hypotheses. All proofs are in Lean 4. The notation $mp^k$ always allows $k=0$.

## A finite test for infinitely many extensions

Fix any positive even $m$. Put $S=\sigma(m)$, take $w=S/2$ if $S$ is even and $w=S$ otherwise, and define

$$N_p=1+\left\lfloor\frac{w-1}{p-1}\right\rfloor.$$

To decide the implication for **all** primes $p\nmid m$ and **all** exponents $k\ge0$, it is necessary and sufficient to check it at $m$ and at

$$mp^k,\qquad p\nmid m,\quad p\le w,\quad 0\le k<N_p^2.$$

The base $m$ still varies freely. The theorem gives a finite problem for each fixed $m$. A reference Boolean test uses only divisor subsets of $m$ and a finite graph.

* [`base_test`](ZTower/Reduction.lean) and [`checkBase_correct`](ZTower/Checker.lean) give the reduction and its verified decision rule.
* [`tower_dichotomy`](ZTower/Spectrum.lean) explains the bound. If any proper balance exists in a fixed tower, the two properties agree at every exponent from $N_p^2$ onward. Otherwise every full balance repeats as a failure along an arithmetic progression. This second alternative can be vacuous.

## Where a missing sum matters

Suppose $m$ is even, and among integers from $0$ through $\lfloor S/2\rfloor$ exactly $h$ is missing from the subset sums of its divisors. Assume $m+2(h+1)\le S<3m$. For every prime $p\nmid m$ and every $k\ge0$, [`single_hole`](ZTower/Center.lean) proves

$$Z(mp^k)\iff H(mp^k)\iff
\left[\,S\text{ even}\ \lor\
(k\text{ odd}\ \land\ p\le S\ \land\ p+2h\ne S)\,\right].$$

For **every** $m=2\cdot5^a7^b$ with $a,b\ge1$, the classification holds with $h=4$ and no further hypothesis. Both full and proper divisor sets omit exactly $4$ and their respective total minus $4$. The exceptional prime can occur. For $m=61250$, $S=133551$, the prime $133543=S-8$ gives neither kind of partition at any height. See [`FiveSeven.tower` and `missing_prime`](ZTower/FiveSeven.lean).

## Further results

* [Local changes to a partition](ZTower/Prefix.lean) give [necessary conditions on every possible counterexample](ZTower/PrimeLimit.lean) and [on its terminal signed excess](ZTower/Defect.lean).
* For [OEIS A339979](https://oeis.org/A339979), the version with coreful divisors, the unrestricted equivalence [was already refuted](https://github.com/lefttosolve2/open-math-agents/pull/58444). [`Coreful.even_unbounded` and `Coreful.clark_iff`](ZTower/Coreful.lean) give arbitrarily large even counterexamples in both directions and prove that restriction to multiples of four is equivalent to Clark's ordinary conjecture.

## Reproduce

Use [Lean 4.19.0](lean-toolchain), Git and Python 3.10 or later. The [manifest](lake-manifest.json) pins mathlib and eight transitive packages. Run from the repository root with the pinned Lean toolchain on PATH.

```sh
lake exe cache get
lake build ZTower
lake env lean -DwarningAsError=true Audit.lean
lake env python verify.py
```

Use `python3` where appropriate. The last command rebuilds the proof sources in an empty directory, runs the statement audit and replays project declarations in a fresh kernel environment. [Verification notes](verification/README.md) explain the trust boundary and the use of `noncomputable`.

The proofs were developed with AI assistance. The results have not been independently peer reviewed. The [priority review](PRIORITY.md) identifies earlier proofs, including earlier Lean proofs of some ingredients. No claim of global priority is made.
