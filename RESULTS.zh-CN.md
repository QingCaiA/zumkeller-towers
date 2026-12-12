# 偶 Zumkeller 数猜想的有限检验与分类

**一般猜想仍未解决。** 本轮证明了对任意固定偶底数的有限检验定理，并给出了若干无限族的充要条件。下文每个研究结论都对应仓库内已通过检查的 Lean 定理。

## 问题来源

设 $Z(n)$ 表示能将 $n$ 的全部正约数分成和相等的两组，$H(n)$ 表示去掉 $n$ 本身后仍能这样分组。Clark 等人在 2008 年 4 月 18 日的会议上提出，是否每个满足 $Z(n)$ 的正偶数都满足 $H(n)$？

该日期来自 [Bhaskara Rao 和 Peng 的参考文献 1](https://arxiv.org/pdf/0912.0052#page=27)。未找到会议原稿，直接核到的最早明确陈述是 [2009 年 12 月 1 日预印本的猜想 2](https://arxiv.org/pdf/0912.0052#page=14)。该文证明了若干约数和上界下的情形、实用数及其乘一个新素数幂的情形。[Jokar 2022 年论文第 7 节](https://arxiv.org/pdf/2207.09053#page=20)又处理了近完全数，最后一步沿用前文的界。两篇都没有解决任意正偶数的情形。

## 怎样用有限次检查覆盖所有新素数及指数

固定任意正偶数 $m$，记 $S=\sigma(m)$ 为正约数之和。若 $S$ 偶，令 $w=S/2$，否则令 $w=S$。对每个不整除 $m$ 的素数 $p$，定义

$$N_p=1+\left\lfloor\frac{w-1}{p-1}\right\rfloor.$$

[`base_test`](ZTower/Reduction.lean) 证明，猜想对所有 $mp^k$（$p\nmid m$ 为素数，$k\ge0$）成立，当且仅当它对 $m$ 以及以下有限范围成立。

$$p\le w,\qquad p\nmid m,\qquad 0\le k<N_p^2.$$

关键是把约数按 $p$ 的幂次分层，逐层记录两组之和的差。正负号可以互换，公因子可以约去，余下的偏差只需在有限图中追踪。两类划分共用这张图，区别只在最后一层是否允许使用 $m$。[`checkBase_correct`](ZTower/Checker.lean) 证明了一个布尔判据与原量词完全等价。它用枚举底数约数子集的方法定义，未提供高性能可执行程序。

[`tower_dichotomy`](ZTower/Spectrum.lean) 给出更精确的结论。只要有一次 $H(mp^h)$ 成立，从 $k\ge N_p^2$ 起，两种性质就始终等价。若从未出现 $H$，每个满足 $Z$ 的指数 $k$ 都会在 $k+(k+1)t$（$t\ge0$）处重复产生反例。后一分支允许 $Z$ 也从未出现。这里没有断言反例存在，也没有给出覆盖所有底数的统一有限上限。

## 缺一个子集和会产生什么影响

[`interval_criterion`](ZTower/Center.lean) 设 $m+2t\le S<3m$，且从 $t$ 到 $\lfloor S/2\rfloor$ 的每个整数都能用 $m$ 的不同约数相加得到。对任意新素数 $p$ 和 $k\ge0$，两种性质等价。它们成立的条件是 $S$ 为偶数，或者 $k$ 为奇数且可将 $m$ 的全部约数分成两组使两组之和相差 $p$。

进一步，若从 $0$ 到 $\lfloor S/2\rfloor$ 恰好缺少一个可表示值 $h$，且 $m+2(h+1)\le S<3m$，[`single_hole`](ZTower/Center.lean) 给出

$$Z(mp^k)\iff H(mp^k)\iff
\bigl[S\text{ 为偶数}\ \lor\ (k\text{ 为奇数},\ p\le S,\ p+2h\ne S)\bigr].$$

[`FiveSeven.tower`](ZTower/FiveSeven.lean) 对所有 $m=2\cdot5^a7^b$（$a,b\ge1$）证明上述分类取 $h=4$ 时成立，且无须另验范围条件。具体地，$m=61250$ 时 $S=133551$，$p=133543$ 是素数。此时任何 $k\ge0$ 都没有上述两种划分。这验证了例外项确实必要。这个例子没有反驳 Clark 猜想。

## 假如普通猜想有反例

将反例写作 $n=ab$。只要 $a$ 为正偶数，且它的真约数子集和能覆盖从零到真约数总和的每个整数，就有

$$\sigma(n)\ge b(2\sigma(a)-a+2).$$

这里不要求 $a,b$ 互素。若 $b>1$，以 $P$ 表示 $b$ 的最小素因子，以 $r$ 表示不同素因子个数，还有 $P<3r$ 及 $5(P-2)<8r$。证明见 [Prefix](ZTower/Prefix.lean)、[Primes](ZTower/Primes.lean) 和 [PrimeLimit](ZTower/PrimeLimit.lean)。[Defect](ZTower/Defect.lean) 给出特定偏差在去掉最大约数后消失时的推广。

## 相关猜想与优先权

[OEIS A339979](https://oeis.org/A339979) 只使用与原数具有相同质因子集合的约数。该等价猜想于 2026 年 6 月提出。[Left to Solve 于 11 月 29 日公开的 Lean 证明](https://github.com/lefttosolve2/open-math-agents/pull/58444) 已用 3375 反驳该猜想。本轮 [Coreful](ZTower/Coreful.lean) 补充了两个方向都存在任意大的偶数反例，并证明限制为 $4\mid n$ 时，等价命题与 2008 年的普通猜想等价。

[查新记录](PRIORITY.md) 逐项列出先例。完整约数的大素数约化、分块拼接、局部交换、进位自动机和一些具体实例已有公开工作，部分已有 Lean 形式化。现有检索没有找到覆盖本轮全部有限检验或单缺口分类的相同结果。数学结论、证明方法和首次形式化的全球优先权都未获确认。

## 复核

[完整检查记录](verification/lean.txt) 列出 93 个公开定理的签名及公理依赖。Lean 4.19.0 使用锁定的 mathlib 版本，重新编译 18 个模块和根文件后，在独立环境中重放了 397 个声明。公理依赖仅涉及 `propext`、`Classical.choice`、`Quot.sound`。这些计数包括辅助引理和自动生成的声明。复核方法见 [README](README.md#reproduce)，完整对应表见 [THEOREMS](THEOREMS.md)。
