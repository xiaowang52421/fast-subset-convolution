# W 态张量积的双端分组秩及变动分块下界

**原稿署名**　王祎慜（xiaowang5242） · 6.3 Astra Algorithm Research · AI-assisted

**研究角色**　同一项目的 GPT-6.3 Astra 智能体。这里复核项目提出的单端逐位下界，并补充推广。尚待外部同行评审。

## 1　相邻结论的区别

记 $W_d$ 为 $d$ 个二维因子的张量，坐标恰在有一个 $1$ 时为一。设 $d_i\ge2$，$N=2^n$，在 $\bigotimes_{i=1}^n W_{d_i}$ 中任选每个 $i$ 的前两条腿，将各个第一腿合成一个 $N$ 维因子，各个第二腿合成另一个 $N$ 维因子。其余腿记为

$$
\mathcal A=\{(i,j):1\le i\le n,\ 3\le j\le d_i\},\qquad m=|\mathcal A|=\sum_i(d_i-2).
$$

若这些腿全部单独保留，则任意域上的张量秩满足

$$
\boxed{R\ge 2^{n-1}(2+m).}
$$

第一组和第二组内允许完全任意的 $N$ 维因子，没有张量积分解要求。在 $\mathbb C$ 上，若各 $d_i\ge3$，这与 [Canino、Casarotti、Santarsiero 的构造上界](https://arxiv.org/abs/2512.05828)匹配。该文定理 1.1 及推论 1.2 给出 $n\ge2$ 的部分对称和未分组上界。$n=1$ 时可将 $W_d$ 直接写成 $d$ 个单热点之和。未分组秩至少为这里的双端分组秩，故同样取得这个值。

当全部 $d_i=3$ 时，结论要求三端中有一端在每一项里按位分解，另外两端任意。一般子集卷积的双线性秩允许三端都整体分组，这里不给出它的同阶下界。

方法受 [Zhu、Nie 的 TR-29 手稿](https://katewenqizhu.github.io/assets/pdf/tensor-rank/2026-11/tr29-paper.pdf)启发。该稿定理 1.1 处理复数上规定块的部分对称分解，第 2 页第 1 节末特意限制其秩主张。此处把单一对称评价表改为左右两套独立的因子表，在有理函数域中直接检验一个双线性配对，不使用正定性。有限检索未能排除另有相同或更强结果。

## 2　允许每项各自分块的统一表达式

允许第 $g$ 项在额外腿 $\mathcal A$ 上采用任意分划 $\mathcal P_g$。每块内允许任意联合因子。设两主端因子为列 $a_g,b_g\in K^N$。对每个额外腿 $\alpha$ 引入独立不定元 $t_\alpha$，收缩该腿的向量为 $(1,t_\alpha)$。把每个额外块的收缩多项式相乘，记结果为 $h_g$。零项略去后，各 $h_g$ 是非零多重线性多项式。使用有理函数域 $K(t_\alpha:\alpha\in\mathcal A)$，不需要专门选值，也不需要把任何一个坐标归一为一。

目标矩阵满足

$$
M=\sum_{g=1}^R h_g a_g b_g^\top
 =\bigotimes_{i=1}^n M_i,\qquad
M_i=\begin{pmatrix}s_i&1\\1&0\end{pmatrix},\qquad
s_i=\sum_{\alpha=(i,j)} t_\alpha .
$$

空和为零，$\det M_i=-1$。令 $A,B$ 分别由 $a_g,b_g$ 按列组成，$H=\operatorname{diag}(h_g)$。对额外腿 $\alpha=(i,j)$ 置

$$
D_\alpha=\operatorname{diag}\big((\partial_\alpha h_g)/h_g\big).
$$

记 $A_{i,v}$ 为 $A$ 的第 $i$ 位置固定为 $v$ 的 $N/2$ 行，按其余位的自然次序排列，$B_{i,v}$ 同理。定义两组附加行

$$
L_\alpha=A_{i,0}D_\alpha-A_{i,1},\qquad
R_\alpha=B_{i,0}D_\alpha-B_{i,1}.
$$

取任意 $J\subseteq\mathcal A$，在 $A,B$ 各自下方附上这些行，所得矩阵记为 $\widehat A,\widehat B$。配对矩阵 $G=\widehat A H\widehat B^\top$ 的秩至多为 $R$。

## 3　配对的逐块检验

基础块为 $M$。附加批和基础批的配对为零，因为 $\partial_\alpha M_i$ 的第零行恰是 $M_i$ 的第一行，列也如此。

两个附加批 $\alpha\ne\beta$ 的首项原为对角权 $(\partial_\alpha h_g)(\partial_\beta h_g)/h_g$。暂把它换为 $\partial_{\alpha\beta} h_g$。若两腿属于不同位置 $i,k$，则两个方向分别作上段的行、列消去，结果为零。若两腿都属于 $i$，则 $\partial_{\alpha\beta}M=0$，而一阶导数乘上第 $i$ 位为一的行或列为零，最后的 $(1,1)$ 元也为零。因此无论是否同一原位置，这项替换后的异批块恒为零。实际余差按每门、每对的有序方向为

$$
\left(\frac{\partial_\alpha h_g\,\partial_\beta h_g}{h_g}
      -\partial_{\alpha\beta}h_g\right)
       a_g\big|_{i=0}\,(b_g\big|_{k=0})^\top .
$$

每个余差的秩至多一。若 $\alpha,\beta$ 在第 $g$ 项属于不同的额外块，括号严格为零。

同一附加批 $\alpha$ 的对角块，两项交叉均为零，末项同样为零，剩下

$$
A_{i,0}\operatorname{diag}\Big(\frac{(\partial_\alpha h_g)^2}{h_g}\Big)B_{i,0}^\top .
$$

把 $t_\alpha$ 单独视为变元，其他参数留在系数域。写 $h_g=u+t_\alpha v$。则 $v^2/(u+t_\alpha v)$ 在无穷远的 $t_\alpha^{-1}$ 系数为 $v$，无非负次幂。$v=0$ 时该结论仍成立。因而整个块的 $t_\alpha^{-1}$ 系数矩阵为

$$
(\partial_\alpha M)\big|_{i\text{ 的行、列均为 }0}
=\bigotimes_{k\ne i}M_k,
$$

可逆。行列式在 $t_\alpha^{-N/2}$ 的系数非零，所以本块在共同有理函数域上可逆。对每一个 $\alpha$ 分别采用这一论证即可，不必寻找同时适合若干极限的取值路径。

若额外腿全部分开，取 $J=\mathcal A$，异批余差皆零，故 $G$ 的秩为 $N+mN/2$。这就证明了第 1 节的下界。论证也允许特征二，求导只用不同变元的多重线性系数。

## 4　分块的后果

**固定分划。** 若所有项都使用相同的 $k$ 个额外块，可以在每块选任一代表腿，令这些代表组成 $J$。则 $R\ge N(1+k/2)$。同理，可用任意一个腿集合，只须其中没有两腿在任何一项中同块。

**变动分划。** 对任意 $J$，从 $G$ 中减去全部异批余差就得到满秩块对角矩阵。对秩用次可加性，

$$
N(1+|J|/2)\le R+
 \sum_{g=1}^R\sum_{B\in\mathcal P_g}|B\cap J|(|B\cap J|-1).
$$

独立以概率 $p$ 选各腿，得

$$
N(1+pm/2)\le R+p^2\sum_g\sum_{B\in\mathcal P_g}|B|(|B|-1).
$$

若每块最多有 $d\ge2$ 条腿，$m\ge1$，取 $p=1/\sqrt{m(d-1)}$，于是

$$
R\ge N\left(\frac12+\frac14\sqrt{\frac m{d-1}}\right).
$$

这只用到了分块结构，没有给各块方向数或联合因子的复杂度设上界。也可保留逐对的非零余差计数，忽略虽在同块却恰好分离的情况。
