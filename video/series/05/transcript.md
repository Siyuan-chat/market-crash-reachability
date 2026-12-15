# How much trading does a loss require?

EP05 · §5 · Variational capacity and critical turnover

[Watch this episode](https://siyuan-chat.github.io/market-crash-reachability/?episode=05#series) · [Read the paper](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L736)

## 00:00 · Doubling each transfer

Suppose we want every asset to fall by a small amount. How much money has to move between assets? Start by doubling every transfer in one closed sequence.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=05&at=0#series)

## 00:12 · Area scales quadratically

Both axes of the trading path double. Its signed area grows by a factor of four. At low turnover, that gives roughly four times the loss.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=05&at=12.083#series)

## 00:23 · Which networks work?

Can every asset have positive signed area? With two-way trades the answer depends on the network. Each connected component must have at least three assets. That condition also suffices.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=05&at=23.125#series)

## 00:37 · Two square roots

Take positive capacity and no binding session rules. Minimum turnover scales with the square root of a small loss target. Four times the target takes about twice the turnover.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=05&at=37.375#series) · [Agrachev & Gamkrelidze (1979)](https://doi.org/10.1070/SM1979v035n06ABEH001623) (Cited in the paper) · [Bucci et al. (2019)](https://doi.org/10.1103/PhysRevLett.122.108302) (Further reading)

## 00:50 · Two-asset exceptions

For two assets at half coverage, the leading areas cancel in the mean. The exponent can change to one third or one quarter.

[Play this scene](https://siyuan-chat.github.io/market-crash-reachability/?episode=05&at=50.958#series)

### Earlier work

Bucci and coauthors measure how average market impact varies with order size.

### In this paper

Here we fix a small loss target and solve for the least turnover needed to reach it. The two square roots describe different relationships.

[Source 1](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L751) · [Source 2](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L781) · [Source 3](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L793) · [Source 4](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex#L839)
