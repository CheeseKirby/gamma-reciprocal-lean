# Γ(1/n) 的超越性 · Lean 4 形式化证明

对任意整数 $n\ge 2$，实数 $\Gamma(1/n)$ 在 $\mathbb Q$ 上超越。换句话说，它不是任何非零有理系数多项式的根。

[主证明](GammaReciprocal.lean) · [上游定理的直接推论](EarlierProof.lean) · [扩展结论](QuarterConsequences.lean) · [核验入口](Check.lean)

```lean
theorem GammaReciprocal.transcendental_gamma_one_div (n : ℕ) (hn : 2 ≤ n) :
    Transcendental ℚ (Real.Gamma (1 / (n : ℝ)))
```

本仓库提供两条可同时导入的证明路径。两条路径都依赖 [OpenAI 公开的超越数理论](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence)。这里整理了针对整数倒数的贝塔积分推导、从已公开定理到原题的特化，以及若干推论。原题陈述见 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Transcendental.lean#L205)。

## 如何复核

安装 [Git](https://git-scm.com/) 和 [elan](https://github.com/leanprover/elan)，在终端执行以下命令。首次构建会下载固定版本的依赖并编译仓库中的 Lean 模块。

```sh
git clone https://github.com/CheeseKirby/gamma-reciprocal-lean.git
cd gamma-reciprocal-lean
lake exe cache get
lake build OAI QuarterConsequences EarlierProof
lake env lean -t0 -DautoImplicit=false Check.lean
```

[Check.lean](Check.lean) 用同一条命题分别检查两个证明，再用 `#print axioms` 列出主定理与扩展结论所依赖的公理。两条主定理只用到 Lean 的三项标准公理 `propext`、`Classical.choice`、`Quot.sound`。

如需在 Lean 内核中重放四个本地证明模块，可继续运行

```sh
lake env leanchecker -v GammaAssembly GammaReciprocal QuarterConsequences EarlierProof
```

工具链固定为 **Lean 4.34.1**，Mathlib 固定到 [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)。其余依赖版本见 [lake-manifest.json](lake-manifest.json)。

## 证明思路

### 路径一 · 把问题化为一个有限乘积

[GammaReciprocal.lean](GammaReciprocal.lean) 从贝塔函数恒等式 $B(x,y)=\Gamma(x)\Gamma(y)/\Gamma(x+y)$ 出发。固定 $x=1/n$，依次取 $y=j/n$，相邻的伽马因子相消，得到

$$
\prod_{j=1}^{n-1} B\!\left(\frac1n,\frac jn\right)
=\Gamma\!\left(\frac1n\right)^n.
$$

欧拉反射公式给出最后一个因子 $B(1/n,1-1/n)=\pi/\sin(\pi/n)$。移项后得到 `complete_product` 的结论

$$
\pi\prod_{j=1}^{n-2} B\!\left(\frac1n,\frac jn\right)
=\Gamma\!\left(\frac1n\right)^n\sin\!\left(\frac{\pi}{n}\right).
$$

当 $n=2$ 时，左边的空积取 1，公式正好化为 $\Gamma(1/2)^2=\pi$。

关键步骤是 `exists_period_weight`。它从上游复乘周期理论构造一个取有理数值的函数 $w$，满足

- 对非零的 $u,v$，有 $w(uv)=w(u)+w(v)$。
- 代数数的权重为 0，$\pi$ 的权重为 1。
- 若 $x,y$ 是正有理数且 $x+y<1$，则 $w(B(x,y))=0$。

因此等式左边的权重为 1。若 $\Gamma(1/n)$ 是代数数，由于 $\sin(\pi/n)$ 也是代数数，右边的权重便是 0，矛盾。

### 路径二 · 从有理点定理直接推出

[EarlierProof.lean](EarlierProof.lean) 调用上游的 `EP.GammaLabels.assembled`。它给出每个非整数有理点的复 Gamma 值在模去代数因子后的乘法类非零。取 $x=1/n$，由 $0<x<1$ 可知 $x$ 不是整数。再用 `Complex.Gamma_ofReal` 将复数结论转回实数，就得到同一命题。

## 进一步的结论

[QuarterConsequences.lean](QuarterConsequences.lean) 证明下列结果。这里的乘法类把相差非零代数因子的两个非零复数视作同一类，乘法在这个空间中写作加法。

| Lean 声明 | 数学内容 |
| --- | --- |
| `QuarterGamma.proper_eq_quarter` | 对正有理数 $x,y$ 且 $x+y<1$，全部 $B(x,y)$ 的乘法类张成的有理向量空间，等于 $0<t\le 1/4$ 的有理点 $B(t,t)$ 的乘法类张成的空间。 |
| `QuarterGamma.separation` | $\pi$ 的乘法类不在上述空间中。 |
| `GammaSquare.rational_gamma` | 每个非整数有理点的实 Gamma 值都超越。 |
| `GammaSquare.gamma_products` | 若所有参数都是 $(0,1)$ 内的有理数，则任意非空有限个 Gamma 值的乘积超越。 |
| `GammaSquare.no_inverse_pi` | 由代数数、$\pi$ 和有理参数 $0<x,y<1$ 的 $B(x,y)$ 生成的乘法幺半群不含 $1/\pi$。 |

## 来源与许可

- [OAI/](OAI/) 收录 [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 中所需的 1,187 个原始源码模块，保留原文。[MODULES.tsv](MODULES.tsv) 逐项列出模块名、字节数、Git 对象哈希和 SHA-256。
- [GammaAssembly.lean](GammaAssembly.lean) 收录两条路径共用的 14 段声明，[EarlierProof.lean](EarlierProof.lean) 另收录 3 段。它们均摘自上游 [ExponentialIndependence.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialIndependence.lean)。具体改编来源在各文件中标明。
- 正弦函数的代数性和正性引理参考了 [@Cameron-Lyons 的归约证明](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Transcendental.transcendental_gamma_one_div.R1.lean)。
- 工程采用 [Apache License 2.0](LICENSE)。原题库只提供命题陈述，编译本工程无需安装 Formal Conjectures。
