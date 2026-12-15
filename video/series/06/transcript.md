# What if prices recover while trading stops?

EP06 · §6 · Robustness of the mechanism

[Watch this episode](https://siyuan-chat.github.io/market-crash-reachability/?episode=06#series) · [Read the paper](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L858)

## 00:00 · A price above its benchmark

Obizhaeva and Wang studied how liquidity recovers after a trade. Here a price rises above its benchmark. What happens when trading stops?

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=06&at=0#series) · [Obizhaeva & Wang (2013)](https://doi.org/10.1016/j.finmar.2012.09.001) (Cited in the paper) · [Large (2007)](https://doi.org/10.1016/j.finmar.2006.09.001) (Cited in the paper) · [Alfonsi, Fruth & Schied (2010)](https://doi.org/10.1080/14697680802595700) (Further reading)

## 00:11 · Two clocks during the pause

With activity alone, the price stands still. Add a calendar clock, and the gap shrinks during the pause. Does the possibility of a market-wide loss survive?

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=06&at=11.542#series)

## 00:22 · A vanishing calendar moment

Use one calendar rate for all assets. Cover the network with trading triangles. On each triangle, nine equal transfers at a constant rate cancel the calendar moment.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=06&at=22.792#series)

## 00:35 · Common recovery rates

Join the patterns. Every asset has positive area and can lose value. Minimum turnover still has the order of the square root of a small target.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=06&at=35.75#series)

## 00:46 · Two unequal clocks

Different recovery rates can change that conclusion. In this two-asset example, unequal clocks give a first-order effect. Both losses are now proportional to turnover at leading order.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=06&at=46.542#series)

### Earlier work

Obizhaeva and Wang study how the recovery of liquidity affects execution. Large measures how an electronic order book recovers after a shock.

### In this paper

The baseline clock measures gross trading in each asset. With a common calendar rate, the paper’s nine-transfer sequence on each triangle cancels the calendar moment in the quadratic term.

[Source 1](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L860) · [Source 2](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L889) · [Source 3](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L896)
