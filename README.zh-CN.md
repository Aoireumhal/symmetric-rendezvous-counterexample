# Anderson–Weber 渐近最优性的九槽反例

[中文证明 PDF](paper/proof-v1.2.zh-CN.pdf)

[English](README.md) · [中文完整证明](paper/proof.zh-CN.md) · [Full proof in English](paper/proof.en.md)

在有 $`N`$ 个地点的完全图上，两人使用同一策略，各自独立抽签。九槽策略给出最优期望会合步数除以 $`N`$ 的全序列上极限界，约为 $`0.828738491583`$。优化后的 Anderson–Weber 系数约为 $`0.82888497`$。Lean 用精确不等式核验了两者的严格差距。

- [`all_sizes_below_aw` 与 `all_sizes_limsup`](CellAllSizes.lean) 分别将全序列的上极限与经典系数、九槽策略界比较。
- [`anderson_weber_asymptotic_refuted`](CellRefutation.lean) 直接陈述渐近最优性的否定。
- [`value`、`awConstant` 与 `asymptoticOptimality`](Target.lean) 定义固定编号模型与经典极限公式。
- [`finite_cost_tendsto` 与 `classical_probability_limit`](ClassicalFiniteBridge.lean) 从精确有限轮出发，证明任意固定守候概率对应 `awRatio`，其解析最优概率对应 `awConstant`。原策略逐轮更新守候点的历史续期论证见正文。[经典比较的范围](paper/proof.zh-CN.md#经典策略的系数)
- [`optimized_error` 与 `optimized_cost_tendsto`](ClassicalOptimize.lean) 允许在每个地点数分别优化守候概率。对 $`N\ge 50`$，归一化最优成本与 $`c_{\mathrm{AW}}`$ 相差至多 $`129/N`$。

## 复验

安装 [elan](https://github.com/leanprover/elan)、Git 和 Bash 后运行：

```sh
./verify.sh --cache
```

项目锁定 Lean 4.36.0、mathlib 及其依赖的版本。若依赖已有缓存，或希望从源码构建，可运行 `./verify.sh`。脚本编译主结果所需的全部模块，审计主要声明的公理，并用 `leanchecker` 逐个独立检查本仓库的 Lean 模块。

运行 `python3 -I -B check_protocol.py` 可独立复算数值。程序从十一条路线的 121 个有序配对重建极限系数，以有理数界定指数函数，并对每组仅有一个地点的模型逐项枚举。组规模增长时所需的一致估计由 Lean 证明。[独立复算程序](check_protocol.py)

本项目使用 AI 辅助推导和写作。复验记录列出机器检查的范围，本仓库发布研究稿。
