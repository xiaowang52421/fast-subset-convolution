# 任意环上的快速子集卷积 · Project B.II

王祎慜（xiaowang5242） · 6.3 Astra Algorithm Research · Project B · AI-assisted

**[第二版研究稿 2026-12-28.1](https://github.com/xiaowang52421/fast-subset-convolution/releases/tag/2026-12-28.1)，尚待外部同行评审。** 研究完成于 2026 年 12 月 27 日，次日发布。[第一版固定版本](https://github.com/xiaowang52421/fast-subset-convolution/tree/2026-12-27.1)保留原文与复现材料。建议先看[中文研究报告](pdf/第二轮研究报告.pdf)，再查[主稿](pdf/任意环上的子集卷积和多项式乘法.pdf)和[审计范围](Docs/audit.md)。

## 结论与边界

设 $N=2^n$，$n\ge1$。对任意有单位结合环，本稿给出一套确定的整数程序，以 $O(Nn\log(2+n))$ 次环运算计算所有 $h(S)=\sum_{T\subseteq S} f(T)g(S\setminus T)$。两输入按此顺序相乘。$n=0$ 直接相乘。单独计费的控制工作为同阶的 $O(n+1)$ 位地址字操作。加入附录 G 的构造，在同一渐近总费用内可限制含两个输入的乘法门为 $O(Nn)$ 个。普通乘法门计数不能代替总环运算数。

- 同一程序对每个固定 $\varepsilon>0$ 达到 $O_\varepsilon(Nn^{1+\varepsilon})$，也给出 $Nn^{1+o(1)}$。严格 $O(Nn)$ 的总费用仍需附录 H 中的额外假设。$O_\varepsilon(Nn^{1/2+\varepsilon})$ 仍未解。
- 固定有限环的 $O(N\log(2+n))$ 字时间使用具体打包模型。任意环的环运算上界没有给出任意表示下的位时间界。
- 主稿将基础的固定次对数证明、单对数改进及线性双线性乘法数分开。审阅者可按依赖逐项检查。常数与阈值很大，工程实测仅覆盖局部构造。
- 张量稿的若干下界带有分离、变形或读出假设。四位普通秩 36 项证书计算的是 $768T$，需要 768 可逆才能直接还原为 $T$。不声称 36 是最优值。

## 论文与证据

| 内容 | 中文 | English | TeX 入口 |
|---|---|---|---|
| 总览 | [报告](pdf/第二轮研究报告.pdf) | — | [报告](paper/report.tex) |
| 插入、任意环短乘法、算法与推广 | [主稿](pdf/任意环上的子集卷积和多项式乘法.pdf) | [Main paper](pdf/Subset-Convolution-and-Polynomial-Multiplication.pdf) | [中](paper/main-zh.tex) · [EN](paper/main.tex) |
| 普通秩与单端分离 | [二元型](pdf/二元对称张量乘积的秩与子集卷积.pdf) | [Binary tensors](pdf/Binary-Tensor-Ranks.pdf) | [中](paper/rank-zh.tex) · [EN](paper/binary.tex) |
| 最小一般点秩下的完整插值 | [变形次数](pdf/子集卷积的张量秩与最优单变量插值.pdf) | [Error degree](pdf/Error-Degree-and-Subset-Convolution.pdf) | [中](paper/arc-zh.tex) · [EN](paper/arc.tex) |
| 一般点秩有少量富余 | [近最小秩](pdf/接近最小秩的张量变形下界.pdf) | [Near-minimal rank](pdf/Nearly-Minimal-Rank-Deformations.pdf) | [中](paper/near-zh.tex) · [EN](paper/near.tex) |
| 可逆混合与标量对角层的宽度代价 | [奇异矩阵补记](pdf/奇异矩阵分解的临界宽度与精确层数.pdf) | [Summary](Docs/proofs.md#21-critical-width-and-capacity) | [中](paper/scratch-zh.tex) |

[创新性逐项对照](Docs/novelty.md) · [文献与版本](Docs/literature.md) · [证明笔记](Docs/proofs.md) · [复核文集](Docs/reviews/README.md) · [失败路线](Docs/failed_attempts.md) · [进程](Docs/progress.md) · [计划](Docs/plan.md)

## 复现

在本目录执行。参考环境为 Python 3.14.3、NumPy 2.4.0、SymPy 1.14.0 及支持 C++23 的 g++。Python 断言必须启用。

```sh
python -m pip install -r requirements.txt
python -B -X utf8 verification/run_all.py
```

仅运行 Python 部分可加 `--python-only`。入口对任何失败返回非零退出码，C++ 可执行文件在临时目录内编译。本轮的[有限检查输出](verification/test-results.txt)与 [Lean 内核复核](verification/lean-audit.txt)分别存档。Lean 4 的依赖和复建步骤见 [Lean 工程](lean/README.md)。这些实验没有生成或运行完整渐近规模的超集中器、模曲线算法或全部递推。

- [两路整数插入](src/insertion.py)、[带权网络](src/path_code.py)与 [tests](tests) 检验有零因子环、截断环及非交换乘法次序。
- [四位整数证书](certificates/W4-rank36.json)与[系数核验](verification/check_certificates.py)不依赖渐近上界。另含三位、五位及等边盒复核。
- [C++23](verification/packed.cpp) 仅检验打包归约。实际的主定理是数学构造和费用证明。
- 论文可在已安装 Tectonic 的环境从本目录构建。先创建独立的输出目录 `build`，例如运行 `tectonic -X compile --untrusted --outdir build paper/main-zh.tex`。上表其余入口同理。中英文使用 XeTeX 字体机制，中文支持 Windows 字体或 Fandol。
- [SHA256SUMS](SHA256SUMS) 为本目录所有其他文件的相对路径和散列。可从本目录使用 `sha256sum -c SHA256SUMS` 复验。修改文件或重跑后覆盖存档会使原散列失效。

引用请标明版本号和研究稿状态。见 [CITATION.cff](https://github.com/xiaowang52421/fast-subset-convolution/blob/2026-12-28.1/CITATION.cff)、[BibTeX](https://github.com/xiaowang52421/fast-subset-convolution/blob/2026-12-28.1/CITATION.bib) 和 [版权声明](https://github.com/xiaowang52421/fast-subset-convolution/blob/2026-12-28.1/COPYRIGHT.md)。

## English reading guide

The [main manuscript](pdf/Subset-Convolution-and-Polynomial-Multiplication.pdf) proposes a uniform division-free algorithm over arbitrary unital associative rings. It separates the operation count, ordered bilinear products, address control, and the packed model for fixed finite rings. The three tensor manuscripts are independent of the fastest operation bound. No external peer review, practical speedup or general circuit lower bound is claimed. The available Lean modules prove selected exact statements only.
