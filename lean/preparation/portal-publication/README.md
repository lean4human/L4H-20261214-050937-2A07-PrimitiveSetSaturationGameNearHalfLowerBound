# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Near-Half Lower Bound Conjecture for the Primitive Set Saturation Game

## Original statement

    Can the player who aims to prolong the game guarantee nearly $n/2$ moves? For every real $\varepsilon>0$, is it true that $L(n)\ge (1-\varepsilon)n/2$ for all sufficiently large integers $n$?

## Source or original work

    Paul Erdős, Some of my forgotten problems in number theory, Hardy-Ramanujan Journal 15 (1992), printed p. 47. Erdős Problems entry 872 uses the same rules. The Prolonger-first convention comes from the discussion of entry 872.

## Definitions and assumptions

    Let $n\ge 2$ be an integer. Starting with an empty shared set, the two players alternate, each adding one previously unchosen integer from $\{2,3,\ldots,n\}$. After each move, no chosen integer may divide any other chosen integer. The game ends when no legal move remains. One player tries to maximize the total number of moves and the other tries to minimize it. Under the turn order used here, the player who aims to prolong the game moves first. Let $L(n)$ be the total number of moves when both players play optimally.

## Source attribution

Authors: Paul Erdős

Location: Printed p. 47, the final sentence of the paragraph introducing the number-theoretic modification of Hajnal’s game.

Paul Erdős posed the game and its lower-bound questions. The Formal Conjectures Authors gave the finite minimax formulation with Prolonger first.

Previous manuscript commit: `f8685a997dcf8f2646c95dfc761aadcd72de947d`

## 中文题名

原始集饱和博弈的近半下界猜想

## 中文题面

延长方能否保证接近 $n/2$ 的步数？对任意实数 $\varepsilon>0$，是否对所有充分大的整数 $n$ 都有 $L(n)\ge (1-\varepsilon)n/2$？

## 中文假设

设 $n\ge 2$ 为整数。两人从同一个空集开始，轮流从 $\{2,3,\ldots,n\}$ 中选一个尚未选过的整数加入该集合。新选的数与任何已选的数都不能有整除关系。没有合法选择时，游戏结束。一方要使总步数尽可能多，另一方要使总步数尽可能少。这里采用延长方先手的约定，记双方都采取最优策略时的总步数为 $L(n)$。

## 中文来源说明

Paul Erdős，《Some of my forgotten problems in number theory》，Hardy-Ramanujan Journal 第 15 卷（1992 年），印本第 47 页。Erdős Problems 第 872 题沿用该规则。延长方先手的约定来自第 872 题的讨论。
