# Statement map and proof guide

All names below have prefix `ZTower.`. The [audit transcript](verification/lean.txt) contains the full signatures of the public theorems, including implicit parameters. All finite sets of divisors consist of positive, distinct integers. The word “tower” means the sequence $mp^k$ at fixed $m,p$.

## 1. Meaning of a balance

For a finite set $D$ put $T(D)=\sum_{d\in D}d$ and write $\Delta(D)$ for all values $T(D)-2T(U)$ with $U\subseteq D$. Here $U$ and its complement are the two parts. Write $D_m$ for the divisor set and $E_m=D_m\setminus\{m\}$. Use $\Delta_m=\Delta(D_m)$ and $\Delta_m^*=\Delta(E_m)$. Thus $Z(m)$ and $H(m)$ mean membership of zero in the respective sets.

* [Basic](ZTower/Basic.lean) defines `total`, `Diff`, `layer`, `Zum` and `Half`. The Boolean `false` selects $D$, and `true` selects $E$. [Signs](ZTower/Signs.lean) proves symmetry and the absolute bound. In all applications of ordinary $H$ the number is greater than one. `Half 1` alone would admit the empty partition.
* [Transfer](ZTower/Transfer.lean), `diff_transfer` proves $\Delta_m^*\subseteq\Delta_m$ for positive even $m$. Reverse the sign of $m/2$ and give $m$ the old sign of $m/2$. In particular `half_zum` proves $H\Rightarrow Z$ on this domain.

## 2. Finite reduction and the exponent sets

Here and in section 3 take any positive even $m$, any prime $p\nmid m$, and nonnegative exponents. Put $S=T(D_m)$, $d=2$ for even $S$ and $d=1$ otherwise, $w=S/d$, and $N=1+\lfloor(w-1)/(p-1)\rfloor$.

In [Blocks](ZTower/Blocks.lean), `diff_step` splits off $D_m$ from the remaining divisors, which are all divisible by $p$. The remaining part is a scaled copy of the preceding layer, with the same full or proper convention. For a target excess $z$ the recursion reads $z=x+py$ where $x\in\Delta_m$ and $y$ is an excess on the preceding layer.

[Carries](ZTower/Carries.lean), `folded_step`, `carry_walk` and `balance_walk` turn this into a directed graph. Vertices are the integers $0,\dots,N-1$. There is an edge $a\to c$ when at least one of $da-pdc$ and $da+pdc$ belongs to $\Delta_m$. For a current excess $da$, divisibility forces $d\mid y$ because $p$ is odd. Symmetry lets us use $c=|y|/d$. The bound $pc\le a+w$ keeps $c<N$ by the strict inequality $a(p-1)<w$. A walk of length $k$ starts at zero and ends at $c$ with $dc\in\Delta_m$ for $Z$, or $dc\in\Delta_m^*$ for $H$. This is an equivalence for each exponent. The graph need not use every state.

[Walk](ZTower/Walk.lean), `walk_short`, and [Spectrum](ZTower/Spectrum.lean) yield the following statements.

| Declaration | What is proved |
|---|---|
| `short_exponent`, `first_bound` | For either property at $k$ and any integer $r>0$, there is a successful $i\le k$ with $i\equiv k\pmod r$ and $i<Nr$. In particular a nonempty spectrum meets $[0,N)$. |
| `return_walk`, `prepend`, `extend_by` | Given $Z(mp^u)$, a return to state zero takes $L=u+1$ steps. Adding $tL$ to any successful exponent preserves its property for every $t\ge0$. |
| `residue_test`, `periodic_after` | For this $L$, success at $j$ is equivalent to success at some $i\le j$ in its residue class with $i<NL$. Each property has period $L$ from $NL$ on, with no minimality claim. |
| `agree_after` | Given $H(mp^h)$, $Z(mp^k)\iff H(mp^k)$ for $k\ge N(h+1)$. |
| `tower_dichotomy` | If some $H$ occurs, one occurs below $N$ and agreement holds from $N^2$ on. If no $H$ occurs, every $Z$ exponent $k$ supplies failures at $k+(k+1)t$ for all $t\ge0$. |
| `tower_test` | The implication at every height is equivalent to checking the heights below $N^2$. |

The shortening proof takes a shortest walk in a fixed length residue. A repeated vertex at the same residue would allow a deletion. For `agree_after` shorten the **full** walk modulo $h+1$. Enough steps have been freed for a final proper block of length $h+1$. Use the shortened full return first and fill any remaining complete blocks with the full version of that proper balance.

[Reduction](ZTower/Reduction.lean) proves the joint finite test `base_test` in the README. For $p>w$, `large_prime` gives both equivalences with the base. In `propagate` a hypothetical failure at $m$ gives failures at every exponent for a new prime larger than any prescribed bound. [Checker](ZTower/Checker.lean) proves `accepting_spec`, `checkPrime_correct` and `checkBase_correct`. The Boolean specification works backwards from both sets of terminal vertices.

## 3. Exact formulas

* [Window](ZTower/Window.lean) and `window_obstruction` in [Reduction](ZTower/Reduction.lean) handle odd $S\le3p-3$. The condition for $Z$ is odd $k$, $p\in\Delta_m$ and $1\in\Delta_m$. For $H$ change only the last condition to $1\in\Delta_m^*$. A failure requires the former discrepancy of one and the absence of the latter. The carry has absolute value at most two and its parity alternates. Conversely a two-step pattern suffices.
* [Center](ZTower/Center.lean), `central_criterion` assumes $S\bmod 2\in\Delta_m^*$ and, **if** $S$ is odd and $3p-3<S$, also $p\in\Delta_m$. Both properties are then equivalent to $S$ even or ($k$ odd and $p\in\Delta_m$).
* `interval_criterion` gives that same equivalence for every new prime if there exists an integer $t\ge0$ with $2t+m\le S<3m$ such that every integer in $[t,\lfloor S/2\rfloor]$ is a divisor subset sum. In particular $\lfloor(S-m)/2\rfloor<m$, so its representation uses only proper divisors. `single_hole` is the lower-half single-omission formula in the README. The excluded value follows by solving $S-2y=p$ for the required subset sum $y$.
* [FiveSeven](ZTower/FiveSeven.lean), `spectrum` and `tower` give the two missing sums and the classification in the README. The Lean parameters are shifted by one, so `base i j` is $2\cdot5^{i+1}7^{j+1}$. By `odd_sum` the sum $S$ is odd exactly when the two actual exponents of 5 and 7 are both even. The proof preserves both missing values as divisors are added and invokes `central_criterion`. The prime example `missing_prime` witnesses the necessity of the exceptional condition. It does not violate Clark's implication.
* [Delays](ZTower/Delays.lean), `delay_family` gives both properties at $2q3^k$ for prime $q>3$ exactly when $k$ is odd or $2q+3\le3^{k+2}$. `delay_unbounded` allows an arbitrarily long initial segment where only odd exponents succeed, although every sufficiently large exponent succeeds. This concerns the individual spectra, with no lower bound on the first Clark failure.

## 4. Local changes and obstructions

For positive even $a$ let $R(a,l)$ mean that each attainable **proper** subset sum below $l$ stays attainable after increasing it by $a/2$. Let $Q(a)$ mean all integers from $0$ through $T(E_a)$ are attainable. These are `Raises` and `QuasiPractical`. Write $s=\sigma(a)$, and let $b$ be any positive integer. No coprimality between $a$ and $b$ is needed.

* [Prefix](ZTower/Prefix.lean) proves $R(a,l)\Rightarrow R(ab,bl)$ by replacing only the part of a subset inside $bE_a$. A counterexample $ab$ must then have $\sigma(ab)\ge 2b(a+l)$. Under $Q(a)$ it must satisfy $\sigma(ab)\ge b(2s-a+2)$ by `practical_divisor_bound`.
* [Primes](ZTower/Primes.lean) and [PrimeLimit](ZTower/PrimeLimit.lean) use $P=\operatorname{minFac}(b)$ and $r=\omega(b)$, the number of distinct prime factors. For that counterexample under $Q(a)$, `practical_prime_bound`, `practical_prime_count` and `practical_prime_limit` give $P(s-a+2)\le r(2s-a+2)$, $P<3r$ and $5\max(P-2,0)<8r$. Lean has $\operatorname{minFac}(1)=1$. The general auxiliary `sigma_square_bound` needs only $a,b>0$ and every prime of $b$ at least $u+2$, with $u\ge0$. It gives $u\sigma(ab)^2\le(u+2r)(b\sigma(a))^2$.
* [Defect](ZTower/Defect.lean) handles $z\in\Delta_{ab}\setminus\Delta_{ab}^*$. The two lower bounds in the first bullet still hold with $\sigma(ab)+|z|$ in place of $\sigma(ab)$ under their respective hypotheses. Under $Q(a)$, a failure at $mp^k$ with $m=ab$ requires $b(2s-a+2)\le S+d(N-1)$. For odd $S\le3p-3$ the right side may be replaced by $S+1$.
* For $m=2\cdot5^a7^b$ from section 3, `FiveSeven.raises_iff` gives $R(m,l)$ exactly for $l\le T(E_m)-m/2-4$. If $mc$ is a counterexample, `FiveSeven.counter_bound` gives $\sigma(mc)\ge c(2S-m-8)$ for every positive $c$ in that statement. Exactness refers only to the local exchange range.

## 5. Divisors with the same prime support

[Coreful](ZTower/Coreful.lean) uses the literal filter on prime factor sets and requires a positive common sum. For $n>0$ put $q=n/\operatorname{rad}(n)$. The full property is $Z(q)$ and the proper property is $q>1\ \land\ H(q)$ (`full_iff`, `proper_iff`). For odd $q$ they cannot both hold (`odd_exclusion`). Multiplying by any new prime once preserves both (`fresh_prime`).

`full_only`, `proper_only` and `even_examples` give full only at 99225 and 198450, proper only at 3375 and 6750. `refutation` records the already known negative answer. `even_unbounded` proves both directions fail arbitrarily far out even on the even numbers. By `quotient_even`, $q$ is even precisely for $4\mid n$. In `clark_iff` the reverse construction takes $n=m\operatorname{rad}(m)$ to realize any positive even $m$ as such a quotient. This proves the exact equivalence of the two universal statements. See [the earlier proof and comments](PRIORITY.md) before attributing priority.
