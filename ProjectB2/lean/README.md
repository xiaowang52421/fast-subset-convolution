# Project B.II · Lean 4

王祎慜（xiaowang5242） · 6.3 Astra Algorithm Research · AI-assisted

使用 Lean 4.36.0 与 [mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。从本目录可运行

```sh
lake update
lake exe cache get
lake build
lake env python -B ../verification/check_lean.py
```

已有同版本的 mathlib 对象和依赖、环境内可调用 lean 且设置了 LEAN_PATH 时，可直接用最后一行中 python 开始的命令。实际本轮使用这个方式，复用了已有依赖的编译结果。脚本按依赖次序从空的临时项目目录重建 12 个模块，启用 warningAsError，输出全部 41 个公开定理及引理依赖的公理，任何非预期项都使检查失败。参考输出见 [lean-audit.txt](../verification/lean-audit.txt)。未从网络重新编译整个 mathlib。

- [Lower](ProjectB2/Lower.lean) 和其依赖项对任意域上的一端逐位分离公式给出 $2^n+n2^{n-1}$ 长度下界。
- [Four](ProjectB2/Four.lean) 和 [FourRing](ProjectB2/FourRing.lean) 直接核对四位的整数证书，推出 768 可逆时的 36 项上界。
- [Insertion](ProjectB2/Insertion.lean)、[Shifted](ProjectB2/Shifted.lean) 证明插入、可见表数、唯一位置、移位正则性和已知特定行列式形状时的单射。
- [Correction](ProjectB2/Correction.lean) 对一般交换环证明缩放商与改模修正，未约去非单位。
- [Mixed](ProjectB2/Mixed.lean) 证明标志转移、其余轴核任意时的移位换基以及单射流指数条件。

完整图构造、渐近递推、模曲线、文献输入和地址生成费用没有被本工程形式化。具体命题和假设可从 [Audit.lean](Audit.lean) 重现。
