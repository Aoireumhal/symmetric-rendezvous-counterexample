# Anderson–Weber 渐近最优性的九槽反例

**AI 参与说明。** 证明推导、Lean 形式化、核验脚本和中英文稿件主要由 OpenAI 的 Codex 完成。项目发起人确定研究方向并提出后续研究要求。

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

## 发布与验证记录

CI 构建适用于所有规模的九槽上界及经典有限规模与渐近系数的比较，并审计 23 项声明。本地可运行 `./verify.sh --ci` 复现。 [查看自动验证记录](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/actions/workflows/lean.yml)

本项目以 GitHub 研究稿发布。仓库未列出本稿的 arXiv 编号或独立同行评审报告。以下提交可用于追溯公开版本。首次公开前的逐步推导仅在有同期记录时才能还原。

- [独立重算九槽策略的数值证书](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/4070456ae1eda48691d93758cde2cbb54078dc33)
- [将有限规模的经典轮次与 Anderson–Weber 系数接上](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/6102d142e925e505642245c7e6fdb5825eee8ba1)
- [证明经典策略逐规模优化后的收敛性](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/3c6fcf8cbe45ed2c6ef0d4fc961b40e58541c6d7)
- [记录全部 70 个模块的内核重放](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/d6e02ad343f9253cb849fcac9cf53507076f3e20)

[完整提交历史](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commits/main/) · [代码与稿件许可](LICENSE)

项目原创代码依 Apache-2.0 许可，原创论文、图和说明依 CC BY 4.0 许可。
