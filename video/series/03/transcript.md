# What changes when trades run in reverse?

EP03 · §3 · Path geometry and existence of loss paths

[Watch this episode](https://siyuan-chat.github.io/market-crash-reachability/?episode=03#series) · [Read the paper](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L520)

## 00:00 · A sequential schedule

Here are nine transfers between three assets, executed one at a time. Each moves two cents. Watch what happens to asset B.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=03&at=0#series)

## 00:10 · B’s activity clock

Move right whenever B trades. Move up for a purchase and down for a sale. This curve tracks net purchases against B’s own trading activity.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=03&at=10.083#series)

## 00:21 · Adding signed areas

The balance returns to zero. Count the area above zero as positive and the area below as negative. Here the positive part is larger.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=03&at=21.958#series)

## 00:33 · Reversing time

Reverse the order without changing the direction of any transfer. The signed area changes sign exactly. At low turnover, that area gives the leading term in the log loss.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=03&at=33.917#series) · [Agrachev & Gamkrelidze (1979)](https://doi.org/10.1070/SM1979v035n06ABEH001623) (Cited in the paper)

## 00:47 · Area and exact loss

The area predicts a loss of four log basis points. The price equation gives about 3.77. The gap shrinks as the trades get smaller.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=03&at=47.792#series)

### Earlier work

Agrachev and Gamkrelidze developed tools for studying how the order of successive flows affects their composition.

### In this paper

For small closed transfers, a signed area gives the leading term of each log loss. Reversing the order flips the area exactly.

[Source 1](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L554) · [Source 2](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L594) · [Source 3](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L1575)
