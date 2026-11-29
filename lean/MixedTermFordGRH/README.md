# MixedTermFordGRH

本包用 Lean 4.36.0 和随工具链提供的 `Std`、`Init` 证明 Track F 的两个有限恒等式，以及 Erdős–Ford–Tenenbaum 指数的数值界和最优参数。所有结果均无条件成立。Wave 5 的解析估计和 GRH 下的均方界见[研究报告](../../tracks/wave5_z1_ford_grh_push/THEOREMS.md)。

## 定理

| 定理 | 内核检查的命题 |
| --- | --- |
| `unique_smooth_rough_factorization` | 对每个正整数及每个自然数截点，光滑部分与粗糙部分存在、唯一且互素。截点可以为 0 或 1。 |
| `divisor_reallocation`、`F7` | 保持乘积的除数重排，以及全体正整数对 $bk\le X$ 的重排。权 $\Phi(b,k)$ 任取有理数，$f$ 只需在互素因子上满足乘法公式。 |
| `divisorWeight_mul`、`F7_mobius` | 具体权 $f_\ell(b)=\mu(b)b\mathbf1_{(b,\ell)=1}/\varphi(b)$ 满足该条件。允许 $s$ 与 $h/s$ 共享素因子。 |
| `ramanujan_gcd_expansion`、`local_euler_identity` | Ramanujan 和的公因数展开，以及每个正模数上的有理数局部主项恒等式。证明覆盖含平方因子的模数。 |
| `dvd_shift_iff`、`centered_ramanujan`、`F5` | 整数差的绝对值给出准确的同余条件。先减去主项，再由 $q=b\ell$ 重排。左侧符号为 $[P,P]-[P,D]$。行权和积分质量可随 $q$ 改变。 |
| `Ford.real_delta0_numeric` | 在具体构造的实数上证明 $860713/10^7<1-(1+\ln\ln2)/\ln2<860714/10^7$。 |
| `Ford.real_saddle`、`Ford.real_attainment` | 对任意实数 $\alpha$ 和满足 $0<r\le1,\ u,v>0,\ uv\ge1$ 的倾斜参数，两支上界的最大值至少是 $2-\delta_0$。等号成立当且仅当 $(\alpha,r,u,v)=(A,A/2,A,A/2)$，其中 $A=1/\ln2$。该点可行。 |

算术定理位于命名空间 `MixedTermFordGRH`。正整数的素因子表、乘积和置换、有限除数和支撑了两次重排。[光滑与粗糙分解](MixedTermFordGRH/SmoothRoughFactor.lean) · [有限双曲线求和](MixedTermFordGRH/Hyperbola.lean) · [Möbius 函数与 Euler 函数](MixedTermFordGRH/MixedArithmetic.lean) · [Ramanujan 消去](MixedTermFordGRH/RamanujanCancellation.lean)

实数模型取有理数 Cauchy 列的商，证明有序域公理和最小上界性质。自然对数由乘法分割的 Darboux 下和定义，随后证明乘积公式、严格切线不等式和一次 Taylor 余项界。数值证书用 32 次带有理数上下取整的平方作区间缩放，再用余项界控制对数。所有数值比较由内核复核。[实数构造](MixedTermFordGRH/CauchyReal.lean) · [自然对数](MixedTermFordGRH/NaturalLog.lean) · [数值与最优性证书](MixedTermFordGRH/FordExponentCert.lean)

## 复核

在本包目录执行以下命令。Lake 清单的外部包列表为空。

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean MixedTermFordGRH/VerifyAxioms.lean
lake env leanchecker --fresh MixedTermFordGRH
```

本次从干净目录构建，三条命令均返回 0。审计覆盖 77 项声明。传递公理并集为 `[propext, Classical.choice, Quot.sound]`。另将 9 个子模块分别交给检查器回放，均返回 0。工具链的附加整包命令 `leanchecker --verbose MixedTermFordGRH` 在查找已编译模块时收到 `SIGSEGV`。上列 `--fresh` 命令在空环境中回放全部导入和本包声明。[公理审计入口](MixedTermFordGRH/VerifyAxioms.lean)

有限恒等式使用有理数值输入。素数投影、积分及高次素数幂误差的解析论证见 Track F。[原始投影公式](../../tracks/wave2_spectral_large_sieve/THEOREMS.md)
