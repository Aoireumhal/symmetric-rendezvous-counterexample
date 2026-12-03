# 完全图上的对称会合：从九槽反例到十八槽上界

**AI 参与说明。** 证明推导、Lean 形式化、核验脚本和中英文稿件主要由 OpenAI 的 Codex 完成。项目发起人确定研究方向并提出后续研究要求。

[九槽反例的中文证明 PDF](paper/proof-v1.2.zh-CN.pdf)

[English](README.md) · [中文完整证明](paper/proof.zh-CN.md) · [Full proof in English](paper/proof.en.md)

在有 $`N`$ 个地点的完全图上，两人各用自己的地点编号，采用同一策略独立抽签。记 $`V_N`$ 为最优期望会合步数。18 槽策略给出

```math
\limsup_{N\to\infty}V_N/N < 0.82867653716.
```

优化后的 Anderson–Weber 渐近系数约为 0.828884973795。原九槽反例达到了约 0.828738491583。新策略每周期从 123 条路线中抽取一条，每槽可在家点等待或按独立随机次序巡游一组地点。三个余类的地点数都适用。[十八槽路线、构造与证明](long-period/long-period.zh-CN.md) · [英文研究稿 PDF](long-period/research-note.pdf)

## 路线表与有限规模

- 18 槽具体策略的极限系数位于 $`(0.82867653714,0.82867653716)`$。Lean 证明任意固定槽数下从路线到实际会合时间的转移、单槽积分和 18 槽多项式的不等式。独立 Python 核验从 15,129 个有序路线对重建两张整数系数表，并逐项比对 Lean 输入。[路线数据](long-period/routes-18.tsv) · [形式化范围](long-period/formalization.zh-CN.md) · [精确核验](long-period/verify_routes.py)
- 对每个 $`N\ge229848`$，18 槽策略严格优于在该规模重新优化的经典策略。当 $`N\ge441808`$ 时，归一化期望的改进至少为 $`1/10000`$。这些充分门槛由书面前缀概率估计和精确有理数计算给出。[同规模比较](long-period/classical-benchmark.zh-CN.md) · [逐对估计](long-period/pair-bounds.zh-CN.md)
- 固定路线策略还有随 $`(N-1)\bmod3`$ 改变的加性修正。例如 $`N=3L+1`$ 时，18 槽策略的期望为 $`c_{18}N+1.0359577668\ldots+O(1/N)`$，其中 $`c_{18}`$ 是该策略的极限系数。书面推导和有理数证书涵盖 9、12、15、18 槽菜单及三个余类。[首阶修正](long-period/finite-expansion.zh-CN.md) · [逐阶展开及一项二阶算例](long-period/higher-orders.zh-CN.md)
- 对原有 11 条九槽路线，合并等价路线、在固定菜单上全局重新配权，可把系数降低约 $`1.9\times10^{-8}`$。[固定菜单最优配权](long-period/nine-slot.zh-CN.md)

## 九槽反例与经典基准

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

在仓库根目录运行 `bash long-period/verify.sh` 可单独重算路线、有限规模比较和首阶系数，并核对有限棋盘与二阶算例。只需 Python 3 标准库。

## 发布与验证记录

CI 构建九槽主定理、经典比较和长周期转移，审计 51 项声明，并重算 12、15、18 槽证书。可用 `./verify.sh --ci` 复现。[自动核验记录](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/actions/workflows/lean.yml)

本项目以 GitHub 研究稿发布。仓库未列出本稿的 arXiv 编号或独立同行评审报告。以下提交可用于追溯公开版本。首次公开前的逐步推导仅在有同期记录时才能还原。

- [独立重算九槽策略的数值证书](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/4070456ae1eda48691d93758cde2cbb54078dc33)
- [将有限规模的经典轮次与 Anderson–Weber 系数接上](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/6102d142e925e505642245c7e6fdb5825eee8ba1)
- [证明经典策略逐规模优化后的收敛性](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/3c6fcf8cbe45ed2c6ef0d4fc961b40e58541c6d7)
- [记录全部 70 个模块的内核重放](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/d6e02ad343f9253cb849fcac9cf53507076f3e20)

[完整提交历史](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commits/main/) · [代码与稿件许可](LICENSE)

项目原创代码依 Apache-2.0 许可，原创论文、图和说明依 CC BY 4.0 许可。
