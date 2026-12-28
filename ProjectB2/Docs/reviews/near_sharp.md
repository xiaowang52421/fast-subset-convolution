# 近最小秩多项式弧的次数下界

**项目署名**　王祎慜（xiaowang5242） · 6.3 Astra Algorithm Research · AI-assisted

**研究角色**　同项目 GPT-6.3 Astra 智能体独立推导与复核。这里把商空间外幂、依赖矩阵的基打包和单步低秩误差合在一个证明中，同时记录项目主线提出的概率势替代证明。尚未经外部同行评审。

## 一、结论

令 $K$ 为任意特征的域，$N=2^n$，$\mathcal A=K[x_1,\dots,x_n]/(x_1^2,\dots,x_n^2)$。记 $\tau$ 为最高单项式的系数泛函。多项式三线性形式 $T(t)$ 每项次数至多 $d$，满足
$$
T(0)(f,g,h)=\tau(fgh).
$$
假定 $T(t)$ 在 $\overline{K(t)}$ 上的普通张量秩至多 $N+s$，并有 $1\le s=o(N)$。没有三端分离、列独立、分裂域或可分性条件。令 $L_0=\log_2(N/s)$。则
$$
\boxed{d\ \ge\ (1/4-o(1))L_0.}
$$
更精确地，若 $s=2^{cn+o(n)}$，$0\le c<1$，且 $\alpha\in[0,1/2)$ 满足 $H_2(\alpha)=c$，其中 $H_2$ 是二元熵，则
$$
\boxed{\displaystyle \liminf\frac dn\ \ge\ \frac14-\frac{\alpha}{2}.}
$$
特别地，允许 $s=2^{o(n)}$ 个额外项时，仍有渐近下界 $d\ge (1/4-o(1))n$。本结论讨论插值前的参数次数，不直接给出普通张量秩的超线性下界。

## 二、函数域高度与商空间

先扩常数使 $K$ 代数闭。固定有限扩张 $L/K(t)$，内含分解
$$
T(t)=\sum_{l=1}^{R}a_l\otimes b_l\otimes c_l,\qquad R=N+s .
$$
若项数不足，可拆分比例项补齐。各项非零，各端 $N\times R$ 列矩阵 $A,B,C$ 均满行秩，因为零点的每个展平都满行秩。以下取赋值归一化为整数，记 $D=[L:K(t)]$。任意非零向量 $y$ 的高度为
$$
h(y)=-D^{-1}\sum_v \min_j\operatorname{ord}_v y_j.
$$
对线性空间取一组基的最高外积的高度，零空间高度为零。非零函数的总阶为零，所以高度不依赖缩放或基选择且非负。又 $\sum_{v\mid0} e_v=D$，其中 $e_v=\operatorname{ord}_v t$。无穷远也有相同总重数。上述公式不要求可分性。可先在可分部分使用函数域的范数和离散赋值环局部整基的次数公式。余下纯不可分扩张中每点仅有一个延拓，剩余域不变，分歧指数等于纯不可分次数。也可在正特征将 $t=z^{p^a}$ 后取有限合成域，使所有列在 $K(z)$ 的可分扩张中，原来的 $t$ 零点重数、无穷远极阶及扩张度均按同一比例计入。为看清后一处理，取各生成元的某个公共 $p^a$ 次幂，使它们皆可分于 $K(t)$，再对各可分最小多项式的系数在 $K(z)$ 中开 $p^a$ 次根。

若 $U\subset L^N$，则在每处 $v$ 的商空间 $L^N/U$ 取格 $\mathcal O_v^N/(U\cap\mathcal O_v^N)$。外幂与张量积均用相应的格。把上述高度公式中的最小坐标阶改为相对于这些格的最小坐标阶，称为相对高度，记为 $h_{\rm rel}$。它可以为负。若 $U'\supseteq U$，则商中 $U'/U$ 的最高外积具有相对高度
$$
h_{\rm rel}(\det(U'/U))=h(U')-h(U).
$$
在每处把 $U$ 的饱和格整基扩充为环境整基，即可比较两个最高外积的最小阶。纯张量的相对高度为各因子相对高度之和。商映射对每处格都是整的，并且 $h(U+\langle x\rangle)\le h(U)+h(x)$。最后一式也可直接展开外积。

## 三、需消去的公共标签集

给定整数 $k>2$。本节构造同一个例外集 $E$，余下标签记 $G$。对每一端 $X\in\{A,B,C\}$，令 $D_X$ 是以 $\ker X$ 的一组基为行的 $s\times R$ 矩阵。$G$ 中各列模去 $\langle X_E\rangle$ 后，其依赖空间正是 $(\ker X)|_G$。这是因为在商中消失的线性组合恰可在 $E$ 中补齐成为全体列的依赖。这里和下文的 $X_P$ 可按语境指列组或其张成。

### 3.1　不交基打包

起始 $G=[R]$。若存在 $J\subseteq G$ 使
$$
|J|< k\sum_{X=A,B,C}
(\operatorname{rank}(D_X)_G-\operatorname{rank}(D_X)_{G\setminus J}),
$$
则将整个 $J$ 移进 $E$。三秩之和至多下降 $3s$，因此最终
$$
|E|\le3ks.
$$
停止时可在 $G$ 中为每个 $(D_X)_G$ 选取 $k$ 组列基，且总共 $3k$ 组两两不交。

这里给出基打包的初等证明。取三个列空间各 $k$ 份之直和 $V$，记维数为 $d_0$。每个 $l\in G$ 对应一个子空间 $L_l\subseteq V$，由在一个直和分量放入其相应列、其余分量为零的所有选择张成。停止条件等价于
$$
\dim\sum_{l\in I}L_l+|G\setminus I|\ge d_0
\quad(I\subseteq G).
$$
在环境中再加一个维数 $|G|-d_0$ 的共同直和分量 $W$，把每个 $L_l$ 改为 $L_l\oplus W$。每个子族的总和维数至少等于子族大小。这样的子空间族必能各取一个向量使全部独立。按族大小归纳，若存在非空真子族维数恰好等于大小，先在其中选取，再在模去该子族总和的商中对其余成员归纳。若没有这样的真子族，则从任一成员取非零向量，模去这一直线后其余子族的维数条件仍保持。单个成员的情形直接成立。故所取向量是扩充环境的基，投影到 $V$ 后可从相异标签中取 $d_0$ 个向量构成基。按行列式的多线性展开，每个向量都可只用该标签在单个分量的原列，仍保持非零行列式。各分量得到所需的互不相交列基。

将 $k$ 份依次编号。对一对有序端 $(X,Y)$，均匀选一个编号，把该编号的 $D_Y$ 基放在 $G$ 排列的最前，把该编号的 $D_X$ 基放在最后。中间随意。沿正向用 $X$、沿反向用 $Y$，每端均先模去该端的 $E$ 列再贪心取独立列。各端失败标签恰为相应编号的基。事实上，一组列在商中成为基，当且仅当其补集是相应依赖空间的坐标基。因而该端先扫描到的整段基补集一律成功，之后一律失败。特别地，两端失败集无交，且对固定标签，在全部三端和全部编号中，至多出现为一次失败标签。

### 3.2　另一种初等证明

也可不使用不交基。给定 $0<\delta<1$，令 $p=1-\delta/2$，取独立概率 $p$ 的标签子集 $R_p$，以
$$
\Phi(E)=\sum_{X=A,B,C}\mathbb E\big[|E\cup R_p|-\operatorname{rank}X_{E\cup R_p}\big]
$$
为势。若某个 $j\notin E$ 在任一端模去 $E$ 后的均匀随机排列贪心失败概率至少为 $\delta$，就将 $j$ 纳入 $E$。确实，给标签赋独立均匀 $[0,1]$ 的优先数，条件于 $j$ 的优先数为 $u$ 时，其余标签以独立概率 $u$ 成为前驱。失败概率是 $u$ 的单调不减函数在 $[0,1]$ 的积分，故在 $p$ 处此函数值至少 $\delta/2$。于是 $\Phi$ 至少增 $(1-p)\delta/2=\delta^2/4$。因 $\Phi\le3s$，最多删 $12s/\delta^2$ 个标签。停止时各端各标签失败概率小于 $\delta$，用同一排列的正向与反向仍各自满足该界。该替代版在第四节采用略不同的常数。

## 四、通过商空间中的外幂控制全部余列的高度

对每一端 $X$ 和每一 $P\subseteq G$，定义
$$
f_X(P)=\min_{U\subseteq X_E}
\left[h(X_P+U)-\frac d2\dim(X_P+U)\right].
$$
在固定函数域 $L$ 上取线性子空间 $U$。高度属于 $D^{-1}\mathbb Z_{\ge0}$，维数有限且有上界，故最小值存在。不要求各步的极小子空间相互嵌套。总有
$$
f_X(\varnothing)\le0,\quad f_X(G)\ge-dN/2,\quad
f_X(P\cup\{j\})-f_X(P)\le h(x_j).
$$
最后一式沿用 $P$ 的极小子空间即可。若 $x_j\in X_P$ 则该差为零，但仅有 $x_j\in X_P+X_E$ 时不主张为零。

先对 $(A,B)$ 排列 $G$。给定一个标签 $j$，记其前驱为 $P$，后继为 $Q$。若 $j$ 两端均成功，则
$$
a_j\notin A_P+A_E,\qquad b_j\notin B_Q+B_E.
$$
设 $U\subseteq A_E,V\subseteq B_E$ 分别给出 $f_A(P),f_B(Q)$ 的最小值，记 $A_0=A_P+U,\ B_0=B_Q+V$。在 $L^N/A_0$ 与 $L^N/B_0$ 的商中投影原张量，第三端取不定向量 $z$ 得
$$
M(z)=M_E(z)+c_j(z)\bar a_j\bar b_j^\top.
$$
前驱和后继各由一侧消去。因两端独立性，$M_E(z)$ 若一般秩为 $r$，则 $M(z)$ 一般秩为 $r+1$。其 $r+1$ 阶子式组成的外幂张量必有
$$
\bigwedge^{r+1} M(z)=c_j(z)\,F(z).
$$
这由逐列展开得到，纯 $M_E$ 项为零，含两个或更多秩一列的项也为零。$F$ 不是零多项式。

在每处取商格。两端投影都保持整性，故左边系数的最小阶在有限点非负，在无穷远至少为 $-(r+1)d$ 乘当地分歧指数。乘一个标量多项式时，系数最小阶可加，这是提除最低阶后两个非零剩余多项式的乘积非零。再取一般常数向量 $z_0$，使 $c_j(z_0)\ne0$ 且 $M_E(z_0)$ 秩恰为 $r$，得到
$$
h(c_j)+h_{\rm rel}(F(z_0))\le (r+1)d .
$$
这里只需常数代入不降低各处的最小阶，不需同时在所有赋值处达到最低阶。

$F(z_0)$ 是两个最高外积的纯张量乘一个标量。第一端对应 $\bar a_j$ 与 $M_E(z_0)$ 的列空间，第二端对应 $\bar b_j$ 与其行空间。将这两个空间各自拉回原空间得到 $A_1,B_1$，它们分别比 $A_0,B_0$ 增维 $r+1$，且 $A_1=A_{P\cup\{j\}}+U'$，$B_1=B_{Q\cup\{j\}}+V'$，其中 $U'\subseteq A_E,V'\subseteq B_E$。因此
$$
\begin{aligned}
h_{\rm rel}(F(z_0))
&=h(A_1)-h(A_0)+h(B_1)-h(B_0)\\
&\ge f_A(P\cup\{j\})-f_A(P)
 + f_B(Q\cup\{j\})-f_B(Q)+(r+1)d.
\end{aligned}
$$
相消后得到
$$
\boxed{\quad h(c_j)\le f_A(P)-f_A(P\cup\{j\})
+f_B(Q)-f_B(Q\cup\{j\}).\quad}
$$

把两端均成功的标签相加。若某端失败，则不使用外幂结论，只按第三个初等不等式给两端的缺失增量补账。令 $F_{AB}$ 是任一端失败的标签集合，$H_j=h(a_j)+h(b_j)+h(c_j)$。两端分别望远镜相消后，
$$
\sum_{j\in G}h(c_j)\le Nd+\sum_{j\in F_{AB}} H_j .
$$
这里将失败项的三个高度全部收费，故不需要判断贪心失败时极小子空间是否已包含该列。

再对 $(B,C),(C,A)$ 各做一次。不交基版中，给定标签以至多 $1/k$ 的概率在某一端失败，一旦失败只影响三对中的两对。因此
$$
\boxed{\displaystyle (1-2/k)\sum_{j\in G}H_j\le 3Nd,\qquad |G|\ge R-3ks.}
$$
若改用第 3.2 节的势，则各对联合失败概率至多 $2\delta$，三对合计至多 $6\delta$，得到 $(1-6\delta)\sum_{j\in G}H_j\le3Nd$，且 $|G|\ge R-12s/\delta^2$。两种形式都能在 $s=o(N)$ 时使保留标签数为 $N-o(N)$、高度系数为 $1-o(1)$。

## 五、一个坐标上的局部增阶

下面在任一端选择 $m=N-o(N)$ 个独立列。第四节取 $k\to\infty$ 且 $ks=o(N)$，总有一端在 $G$ 内的高度和至多 $(1+o(1))Nd$。$G$ 上的列依赖维数至多为 $s$，故该端能选出这许多独立列。重排三端后将其记为 $C$，所选矩阵记为 $C_0$。完整 $C$ 仍保留全部 $R$ 列。

固定 $v\mid0$，记赋值环为 $\mathcal O$，$\mathfrak m_h=\{x\in\mathcal O:\operatorname{ord}_v x\ge e_v h\}$。在该处把全部 $C$ 列缩放成最小坐标阶为零的原始列，反向调整另一端的列。把第三端当作切片矩阵的输出端，第一端当作切片变量，记矩阵为 $M_z$。选一个常数单位 $w\in\mathcal A$ 使所有 $a_l(w)$ 非零。做非零常数线性条件的有限次避开即可。定义
$$
U_i=M_{wx_i}M_w^{-1},\qquad
D_i=\operatorname{diag}\left(\frac{a_l(wx_i)}{a_l(w)}\right)_l .
$$
乘 $w$ 在特殊纤维上可逆，故 $U_i$ 的坐标在 $K[t]_{(t)}$ 正则。模 $t$ 后为原代数乘 $x_i$ 的对偶。因 $x_i^2=0$，有 $U_i^2\in t\operatorname{Mat}_N(\mathcal O)$。写 $M_w=C B'^\top$，$M_{wx_i}=C D_i B'^\top$。则
$$
U_i C-C D_i=C D_i P,\qquad P=B'^\top M_w^{-1} C-I_R .
$$
括号内减单位阵前是秩 $N$ 的幂等矩阵，故 $\operatorname{rank}P=s$。所有 $i$ 共享同一个右因子。以下单坐标证明只需各自的秩界。记 $F_i=U_i C-C D_i$。

给定 $0<\eta<1/2$，取 $\rho=1/2-\eta$，以及正整数 $q$ 和 $b$ 使 $2\eta b\ge q\rho$。定义 $V_h$ 为特殊纤维上存在整提升 $f$ 且 $C_0^\top f\in\mathfrak m_h^m$ 的向量空间。对每个 $i$ 和 $0\le h\le(q-1)\rho$，有
$$
\boxed{\quad \exists W_{i,h}\subseteq V_h,\quad
\operatorname{codim}_{V_h}W_{i,h}\le(2b+1)s,\quad
x_i W_{i,h}\subseteq V_{h+\rho} .\quad}
$$

证明如下。令 $E_i=U_i^2 C-C D_i^2=U_i F_i+F_iD_i$，秩至多 $2s$。从等式逐次展开，
$$
U_i^{2b} C-C D_i^{2b}
=\sum_{\ell=0}^{b-1}U_i^{2\ell} E_i D_i^{2(b-1-\ell)} .
$$
右边的列空间包含在 $S_i=\sum_{\ell=0}^{b-1}\operatorname{im}(U_i^{2\ell}E_i)$，故 $\dim S_i\le2bs$。若某一对角元 $\lambda=(D_i)_{ll}$ 的阶严格小于 $e_v\rho$，它非零，便可除以 $\lambda^{2b}$。由 $U_i^{2b}\in t^b\operatorname{Mat}_N(\mathcal O)$ 和 $c_l$ 原始可得
$$
c_l\in S_i+\mathfrak m_{q\rho}\mathcal O^N.
$$
这一结论对允许有极点的 $\lambda$ 也成立。其余对角元包括零都满足 $\operatorname{ord}_v\lambda\ge e_v\rho$。

给 $V_h$ 选一组基和满足条件的整提升。保留所有同时消掉 $\operatorname{im}F_i+U_i S_i$ 的整组合的约化，所得 $W_{i,h}$ 余维至多 $(2b+1)s$。为核查维数，把线性约束作用在提升的系数空间上，解空间在 $L$ 上的余维至多为约束数。其与整格的交是饱和格，故存在约化后仍独立的同数整向量。对这样选出的 $f$ 用 $U_i^\top f$ 作为乘 $x_i$ 的提升。如果 $\operatorname{ord}_v\lambda\ge e_v\rho$，则
$$
\langle c_l,U_i^\top f\rangle=\lambda\langle c_l,f\rangle\in\mathfrak m_{h+\rho}.
$$
否则取上式中 $c_l$ 的 $S_i$ 分解，利用 $f$ 消掉 $U_i S_i$ 以及 $U_i$ 正则，得左侧属于 $\mathfrak m_{q\rho}\subseteq\mathfrak m_{h+\rho}$。方框包含得证。

## 六、首项传播和局部到整体

固定分次字典序。任一子空间的不同首项数等于其维数，嵌套子空间有嵌套的首项集合。若某个向量的首项不含 $i$，乘 $x_i$ 后首项恰为原首项添上 $i$。因为原首项不被平方零关系消去，剩余项中未消失者仍严格更小。由第五节的方框，每一步指定 $i,h$ 时，从 $V_h$ 到 $W_{i,h}$ 总共至多丢失 $(2b+1)s$ 个首项。

### 6.1　所有 $s=o(N)$

令 $q=\lfloor L_0-6\log_2 L_0\rfloor$，$\eta=L_0^{-1/2}$，$b=\lceil q/(2\eta)\rceil$。只取足够大的 $L_0$，故 $q\to\infty$，$b=O(L_0^{3/2})$。均匀取目标子集 $T\subseteq[n]$。先用 $T\setminus[q]$ 作为 $V_0$ 的首项。依次处理前 $q$ 个位置，若 $i\in T$ 则使用一次乘 $x_i$ 并加深 $\rho$，否则原地不动。条件于 $T\cap[q]$，全部操作和深度已固定，每一步拟用的首项仍在其余 $n-q$ 个位置上均匀。故不附加先前成功的条件，所有失效事件的联合概率至多
$$
q(2b+1)s\,2^{q-n}=O(L_0^{-7/2})=o(1).
$$
而 $\Pr(|T\cap[q]|< q/2-q^{2/3})=o(1)$。因此对于
$$
H=\rho(q/2-q^{2/3})=(1/4-o(1))L_0
$$
有 $\dim V_H\ge(1-o(1))N$。

### 6.2　指数增长率固定时的熵界

设 $s=2^{cn+o(n)}$，$0\le c<1$。取任意固定 $\gamma$ 满足 $\alpha<\gamma<1/2$。在第五节用 $q=n,\ \eta=n^{-1/2},\ b=\lceil n/(2\eta)\rceil$。均匀取一个大小 $u$ 落在 $[n/2-n^{2/3},n/2+n^{2/3}]$ 的目标集合，并把其元素均匀随机排序。以前 $\lceil\gamma n\rceil$ 个位置作为初始首项，之后依次乘入一个新位置。每一步在给定新位置 $i$ 的条件下，当前大小 $j$ 的前缀均匀分布于避开 $i$ 的 $\binom{n-1}j$ 个集合。该层出错概率至多
$$
\frac{(2b+1)s}{\binom{n-1}j}.
$$
在所有用到的层上一致有 $\binom{n-1}j\ge 2^{nH_2(\gamma)-o(n)}$，可用相邻层比值和标准二项式熵估计得到。因 $H_2(\gamma)>c$，对至多 $n$ 层求和仍为 $o(1)$。中间所取的各层已占全部子集的 $1-o(1)$。因此对
$$
H=\rho\big(n/2-n^{2/3}-\lceil\gamma n\rceil\big)
$$
有 $\dim V_H\ge(1-o(1))N$。这里先固定 $\gamma$，最后再让它从右侧趋向 $\alpha$。

### 6.3　高度比较

任一 $v\mid0$ 处将 $C_0$ 原始列化后，其 $m$ 个 Smith 对角元中，阶至少 $e_vH$ 的个数恰为 $\dim V_H-(N-m)$。上述证明给出至少 $N-o(N)$ 个，且误差与 $v$ 无关。设 $z_v$ 为原始列化后所有满列子式阶的最小值，则 $z_v\ge e_v H(N-o(N))$。

在每一赋值处先把各列原始列化，再取最高外积。根据各列的缩放因子相乘，
$$
\sum_{l\in C_0} h(c_l)-h(\langle C_0\rangle)=D^{-1}\sum_v z_v.
$$
各处 $z_v\ge0$。只计入零点上方，得到
$$
(1+o(1))Nd\ \ge\ \sum_{l\in C_0} h(c_l)\ \ge\ H(N-o(N)).
$$
代入第 6.1 节及第 6.2 节的 $H$ 即证第一节的两个结论。

## 七、特征二的近似交换与系数修正

在特征二中，若 $s=2^{o(n)}$，可将第一节的常数提高一倍，
$$
\boxed{\displaystyle d\ge(1/2-o(1))n.}
$$
以下给出证明。第 7.1 节单独不要求特征二。

### 7.1　局部代数上近似交换的线性映射

令 $L_z$ 表示原代数的乘 $z$。设 $T$ 是 $\mathcal A$ 上线性映射，且 $\operatorname{rank}[T,L_z]\le r$ 对全部 $z\in\mathcal A$ 成立，其中 $1\le r<N$。取 $a=\lceil\log_2(2r)\rceil$ 并假设 $2a+1\le n$。则存在 $u\in\mathcal A$ 使
$$
\operatorname{rank}(T-L_u)\le r+2\sum_{j=0}^{a}\binom nj.
$$
若使用对偶表示 $L_z^\top$，同样成立，因为 $\tau(fg)$ 为非退化配对，使原表示与对偶表示通过一个固定可逆矩阵相似。

取交换子空间中秩最大的成员 $P$，令 $X=\ker P$，$Y=(\operatorname{im}P)^\perp$，正交补相对于 $\tau(fg)$。任一成员 $Q$ 都有 $QX\subseteq\operatorname{im}P$。事实上，将 $P$ 左右换基写成左上单位块，对 $P+tQ$ 中含整块的增一阶子式取一次项即可。这里 $K$ 已代数闭且无限。令 $T^*$ 为对上述配对的伴随。于是对任意 $x\in X,y\in Y,z\in\mathcal A$，
$$
0=\tau\big([T,L_z](x)y\big)=\tau\big(z(x T^*(y)-T(x)y)\big),
\qquad T(x)y=xT^*(y).
$$
记 $I=(X),J=(Y)$ 为生成理想，余维均不超过 $r$。从而存在 $\mathcal A$ 模映射
$$
F:I\longrightarrow\mathcal A/\operatorname{Ann}J,\qquad
F\left(\sum_\ell b_\ell x_\ell\right)=\sum_\ell b_\ell T(x_\ell)\pmod{\operatorname{Ann}J}.
$$
若输入为零，右端乘任一 $y\in Y$ 后也为零，因而定义良好。

记 $\mathfrak m=(x_1,\ldots,x_n)$。有 $\mathfrak m^a\subseteq I,J$。否则存在大小 $a$ 的集合 $S$ 使 $x^S$ 在相应商中非零，该商中 $x^D$（$D\subseteq S$）线性无关。若有非零关系，取支撑按包含极小的非零项 $D$，乘 $x^{S\setminus D}$ 后其余项消失，仅留非零倍的 $x^S$，矛盾。于是商维数至少 $2^a>r$，也矛盾。因此 $\operatorname{Ann}J\subseteq\operatorname{Ann}(\mathfrak m^a)=\mathfrak m^{n-a+1}$。

对每个 $|S|=a$ 选 $F(x^S)$ 的代表。任一 $i\in S$ 乘上该代表都落入 $\mathfrak m^{n-a+1}$，故其次数小于 $n-a$ 的各非零单项式必须同时包含 $S$ 全部位置。因此可写
$$
F(x^S)=x^S u_S\pmod{\mathfrak m^{n-a}}.
$$
若 $|S|=|S'|=a$ 且 $|S\cup S'|=a+1$，分别再乘缺少的一个位置，得到
$$
x^{S\cup S'}(u_S-u_{S'})\in\mathfrak m^{n-a+1}.
$$
故对于任何 $K_0$ 满足 $|K_0|\le n-2a-1$，$u_S$ 中 $x^{K_0}$ 的系数在所有与 $K_0$ 不交的 $a$ 元集合 $S$ 上一致。确实，这些 $S$ 由一次交换一个位置的路径连通，且 $|K_0|+a+1\le n-a$。把公共系数合成一个 $u$，其余系数取零，则
$$
F(x^S)-u x^S\in\mathfrak m^{n-a}\pmod{\operatorname{Ann}J}
$$
对全部 $a$ 元集合成立，故对整个 $\mathfrak m^a$ 成立。于是 $(T-L_u)(X\cap\mathfrak m^a)\subseteq\mathfrak m^{n-a}$。对输入所丢的余维和输出空间维数求和即得秩界。特别地，若 $r=2^{o(n)}$，右边也是 $2^{o(n)}$。

### 7.2　从矩阵平方恢复新的切片

回到第五节的局部设定，对任意 $x\in\mathcal A$ 用 $U_x=M_{wx}M_w^{-1}$ 与 $D_x$ 表示相应矩阵。它们对 $x$ 线性，$U_1=I,D_1=I$，且 $\operatorname{rank}(U_x C-C D_x)\le s$。以下按 $\operatorname{ord}_v/e_v$ 计阶。

假设特征二。任一 $x\in\mathfrak m$ 都满足 $x^2=0$，故 $Z_x=U_x^2/t$ 在 $K[t]_{(t)}$ 正则。由第五节的平方展开，
$$
\operatorname{rank}(Z_x C-C D_x^2/t)\le 2s .
$$
因 $D_x^2$ 与每个 $D_z$ 交换，先将 $[Z_x,U_z]$ 右乘 $C$，两项中分别代入上述等式及 $U_z C=C D_z+$ 秩至多 $s$ 的矩阵，得
$$
\operatorname{rank}[Z_x,U_z]\le 6s .
$$
这里使用了 $C$ 在函数域上满行秩。约化不增加秩，所以 $T=Z_x(0)$ 对全部 $L_z^\top$ 的交换子秩至多 $6s$。当 $s=2^{o(n)}$ 时，第 7.1 节适用。存在常数 $u(x)\in\mathcal A$ 及秩 $2^{o(n)}$ 的常矩阵 $R_x$，使
$$
Z_x(0)=L_{u(x)}^\top+R_x .
$$
写 $u(x)=a(x)\,1+x'$，$x'\in\mathfrak m$。取正则矩阵 $W_x$ 满足
$$
t W_x=Z_x-U_{u(x)}-R_x .
$$
于是
$$
\operatorname{rank}\left((tW_x)C-C\left(D_x^2/t-D_{u(x)}\right)\right)\le 2^{o(n)}.
$$
这里每个秩界均只依赖 $n,s$，不依赖所选 $x$ 或赋值处。

### 7.3　有限条递推同时消去分数低次

从每个 $x_i$ 独立出发，令 $x^{(0)}=x_i$，反复用第 7.2 节的 $x'$ 作为 $x^{(j+1)}$，共 $\ell=\lceil\log_2 n\rceil$ 次。对每条链的每一步记 $\lambda_j$ 为某一列上的 $(D_{x^{(j)}})_{ll}$，$a_j=a(x^{(j)})$。相应误差对角元为
$$
\theta_j=\lambda_j^2/t-a_j-\lambda_{j+1}.
$$

若该列有某一步 $\operatorname{ord}(\theta_j)<1-1/n$，由上一节的 $(tW_x)C$ 关系迭代 $b=n^2$ 次。恰如第五节的列分解，$c_l$ 属于一个维数至多 $b\,2^{o(n)}$ 的共同空间加上各项阶至少 $n$ 的向量。事实上右乘相应对角元的 $-b$ 次幂后，$(tW_x)^b c_l$ 的每项原阶至少为 $b$，故新阶至少 $b/n$。同理对链末的 $U_{x^{(\ell)}}^2 C$ 关系，若 $\operatorname{ord}(\lambda_\ell)<1/2-1/n$，也得到同一结论。对 $n$ 条链和全部步骤的这些共同空间求和，仍得到一个维数 $2^{o(n)}$ 的公共空间 $S$。称触发任一条件的列为坏列。每个坏列属于 $S$ 加上阶至少 $n$ 的整向量。

其余列上所有 $\theta_j$ 的阶都至少为 $1-1/n$，链末 $\lambda_\ell$ 的阶至少为 $1/2-1/n$。在一个公共的有限纯不可分扩张中令
$$
\mu_\ell=0,\qquad \mu_j=\sqrt{t(a_j+\mu_{j+1})}.
$$
每条链的 $\mu_j$ 只依赖链，不依赖列，且各项阶严格为正或为无穷大。由特征二，
$$
(\lambda_j-\mu_j)^2=t(\lambda_{j+1}-\mu_{j+1}+\theta_j).
$$
从链末向前递推得到 $\operatorname{ord}(\lambda_0-\mu_0)\ge1-2/n$。因此对每个 $i$，将 $U_i$ 换为 $U_i-\mu_0 I$、将 $D_i$ 换为 $D_i-\mu_0 I$，两者的列关系误差秩不变。新 $U_i$ 约化到剩余域仍为 $L_i^\top$，好列上新 $D_i$ 各项阶至少为 $\rho=1-2/n$。

按第六节只对好列定义过滤。每一步只需消去误差秩 $s$，无需再取第五节中的 $2b$ 倍附加损失。取任意固定 $\gamma>0$、$\gamma<1/2$，从 $\lceil\gamma n\rceil$ 层起做第 6.2 节的前缀传播，得深度 $H=(1/2-\gamma-o(1))n$ 的好列过滤维数至少 $N-o(N)$。最后取该过滤一组提升基，同时消去 $S$。由整核饱和只损失 $2^{o(n)}$ 个方向，剩余提升在坏列上也至少有阶 $n\ge H$。故全部所选独立列的同深度过滤仍有维数 $N-o(N)$。纯不可分扩张没有改变归一化后的 Smith 阶，故结果仍适用于原处。按第 6.3 节汇总，再令 $\gamma\downarrow0$，证得本节结论。

同样的证明在 $s=2^{cn+o(n)}$ 且 $0<c<1/2$ 时仍给出
$$
\liminf d/n\ge 1/2-H_2^{-1}(c),
$$
其中逆取 $[0,1/2]$ 分支。此时第 7.1 节取 $a=cn+o(n)$，秩上界改为 $2^{nH_2(c)+o(n)}=o(N)$，对多项式多个测试求和仍为 $o(N)$。这笔损失只在最后一次性收取。逐步传播仍只损失 $s$，所以取 $\gamma>H_2^{-1}(c)$ 即可。
