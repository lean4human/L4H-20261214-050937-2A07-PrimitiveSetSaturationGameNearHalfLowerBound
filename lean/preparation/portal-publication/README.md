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
