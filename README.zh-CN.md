# Laver 表与算术反射

[English](README.md) · [证明路线](docs/PROOF_MAP.md) · [验收记录](docs/WORK_LEDGER.md) · [中文论文](https://github.com/Rogerhu12/math-preprints/blob/3499dfb5e19eae8af91900e5fe8e4328da9d177f/laver-tables/lt-n-huge.pdf)

经典 Laver 表是一族有限运算表。把表取得足够大，第一行的周期能否超过任意给定的数？本仓库用 Lean 4 形式化了这个问题与集合论反射原理的等价性。**等价性本身有一阶皮亚诺算术（PA）中的证明。**

## 两个反射定理

记 $p_s$ 为大小为 $2^s$ 的表的首行最小正周期。命题 $\mathrm{LT}$ 表示对每个 $k$，都存在 $s\ge 1$ 使得 $p_s\ge 2^k$。算术反射断言，理论中可证的相应算术存在句有真实的见证。统一反射同时量化公式码、参数表和证明码。

$$
\mathsf{PA} \vdash \mathrm{LT} \longleftrightarrow \mathrm{RFN}^{\mathrm{arith}}_{\Sigma^0_1}(T_E).
$$

$$
\mathsf{PA} \vdash \mathrm{LT} \longleftrightarrow \mathrm{RFN}^{\mathrm{arith}}_{\Sigma^0_1}(T_H).
$$

- $T_E$ 在 ZF 上对每个数码分别加入公理 $E(\bar{m})$。它要求存在[秩层之间的初等嵌入](LTF/Integration/Compare.lean#L380-L397)，其临界序列的前 $m+1$ 项都在定义域内。
- $T_H$ 在 ZFC 上对每个正整数 $n$ 分别加入[测度公理](LTF/HUGE/Measure.lean) $H(\bar{n})$，断言存在 $n$ 阶巨大基数。各阶见证的起始基数可以不同。

PA 证明 $T_E$ 与 $T_H$ 对每个算术闭句的可证性相同。给 $T_E$ 加入选择公理后，所得的 $T_E+\mathrm{AC}$ 与 $T_H$ 甚至对每个纯集合论闭句的可证性也相同。这里的两个方案都逐个使用数码实例，不要求一个基数同时见证所有阶。

## 增长界

在 $\mathsf{PA}+\mathrm{LT}$ 中，令 $q(k)$ 为使 $p_s\ge 2^k$ 成立的最小正整数 $s$。如果一个寄存器程序在上述任一理论中有全性证明，那么程序对每个输入都停机。还可以**先选定一个阈值** $k_0\ge1$，使得对每个 $k\ge k_0$ 和每个 $x\le k$，都有一份原输入 $x$ 上的完整停机记录 $c$，其输出 $z$ 满足

$$
z \lt c \lt q(k)-1.
$$

同一输入的所有成功记录都给出同一个输出。取 $x=k$ 就得到最终支配性。对任意有界算术矩阵，另有保留原参数的[见证界](LTF/Transfer/Growth.lean)。

## 从哪里开始读

[`LT/`](LT/) 放 Laver 表与算术语言的基础定义，[`LTF/`](LTF/README.md) 在这些定义上证明反射等价、理论转移和增长界。定理里的 $\mathrm{LT}$ 指[首行周期无界的命题](LT/Orbit.lean#L11)或它的[算术编码](LTF/Integration/Compare.lean#L71)。

| 想核对的内容 | Lean 入口 |
| --- | --- |
| 独立题面与原反射定理 | [题面说明](src/Challenge/README.md) · [`LaverReflection.pa_equivalence`](src/Solution/LaverReflectionSolution.lean) |
| 三个理论的比较与逐阶巨大基数反射 | [`arithmetic`、`setSentences`、`reflection_iff`](LTF/Transfer/Equivalence.lean) |
| 有界矩阵和完整程序记录的界 | [`boundedWitness`、`totalProgram`](LTF/Transfer/Growth.lean) |
| 四个 PA 结论的合取 | [独立陈述](LTF/Transfer/Statement.lean) · [`LTF.Transfer.checked`](LTF/Transfer/Main.lean) |
| 直接从句码、矩阵和程序编号开始 | [`LTF.Transfer.fromInputs`](LTF/Transfer/Applications.lean) |

```lean
import LTF

#check LTF.TOPQUOT.proof
#check LTF.Transfer.checked
#check LTF.Transfer.fromInputs
```

原题由独立编译的题面和解答进行比较。扩展部分通过[四条定义等式](LTF/Transfer/Check.lean)逐一核对公式，再对全库进行[公理审计](Audit.lean)。[主线验收记录](https://github.com/Rogerhu12/laver-reflection/actions/runs/49555749669)提供对应版本的检查结果。

本项目覆盖[五块数学工作](LTF/Transfer/Plan.md#five-mathematical-inputs)。长稿中另列的 Wholeness 理论、其他反射和一致性变体不在本次范围内。

[共享队列](https://github.com/Rogerhu12/laver-reflection/blob/queue/QUEUE.md)已关闭，研究会话保持暂停。验收使用[现行工作流](docs/WORK_LEDGER.md#running-the-checks)，本地和 CI 均不运行内核回放。
