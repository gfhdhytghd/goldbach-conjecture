# TransferenceThreshold1Plus1

Lean 4.36.0 形式化了二元卷积的反射配对障碍、带权混合卷积下界和两个真素数的条件桥接。包仅导入 Lean 自带的 `Std` 及其依赖。分析推导及实验见 [Z2 定理](../../tracks/wave6_1plus1_transference_obstruction/THEOREMS.md)。

## 定理入口

| 文件 | 定理与适用范围 |
|---|---|
| [Basic.lean](TransferenceThreshold1Plus1/Basic.lean) | `conv` 在正整数区间取有序和。`sumTo_pairs` 将偶数目标分成反射对与一个中点。 |
| [Antipodal.lean](TransferenceThreshold1Plus1/Antipodal.lean) | 对 \(N=2k+2\)，`antipodal_barrier` 给任意布尔选择器质量 \(k\)、二元卷积 0。`boolean_complementary_convolution` 也适用于从区间给出的权。`off_midpoint_sum_zero` 明确剔除中点。`exact_half_midpoint` 和 `half_mass_minimum` 共同证明全区间精确半密度时的最小值为 \(1/4\)。 |
| [RudinShapiro.lean](TransferenceThreshold1Plus1/RudinShapiro.lean) | `centered_is_dft` 连接符号多项式与同一权的普通傅里叶内积。`cyclic_antipodal_barrier` 对每个 \(k=2^d\)、每个单位相位同时证明质量 \(k\)、零二元卷积、\(\lvert 2\widehat{g-u}\rvert^2\le8k\)。\(u\) 为去中点区间的半常数模型。`cyclic_ternary_witness` 在 \(N=18\) 证明同一选择器在目标 27 的三元卷积为正。 |
| [Walsh.lean](TransferenceThreshold1Plus1/Walsh.lean) | `bent_spectrum`、`untwisted_spectrum` 给整个 \((\mathbb F_2^2)^d\times\mathbb F_2\) 的精确谱。`binary_zero` 给同一集合的零二元卷积。`ternary_witness` 在群阶 8 的同一目标给三元计数 6。 |
| [Majorant.lean](TransferenceThreshold1Plus1/Majorant.lean) | `majorant_identity` 把误差写成差权的自卷积。`super_half_transference_1plus1` 从两条目标相关估计和严格正余量推出二元下界。`relative_mass_counterexample` 给出质量占比 \(3/5\) 的反例。`dense_pigeonhole` 专用于常主函数。 |
| [Goldbach.lean](TransferenceThreshold1Plus1/Goldbach.lean) | `TruePrime` 要求整数至少为 2，且小于它的自然数因子只有 1。`strip_prime_powers` 对每个含高次素数幂的有序对只扣一次。`prime_midpoint` 保留合法的 \(p+p\)。`prime_supported_transference` 可直接使用真素数支撑权。 |
| [VerifyAxioms.lean](TransferenceThreshold1Plus1/VerifyAxioms.lean) | 列出主要定理的传递公理依赖。包的[根模块](TransferenceThreshold1Plus1.lean)导入所有模块。 |

## 哥德巴赫结论的假设

`transference_above_half_implies_strong_goldbach_1plus1` 的输入是对每个偶数 \(N\ge4\) 存在一个 `Certificate N`。每份证书给出素数或素数幂支撑的非负权 \(w\)、逐点上界 \(\nu\)、正尺度 \(M_0\) 及参数 \(\eta,\varepsilon\)。证书要求

\[
 2\eta>\varepsilon,\quad (w*\nu)(N)\ge(1/2+\eta)M_0,\quad
 (\nu*\nu)(N)\le(1+\varepsilon)M_0,\quad
 D_{\rm pp}(N)<(2\eta-\varepsilon)M_0.
\]

其中 \(D_{\rm pp}\) 是未删幂权在有高次素数幂的对上的实际贡献。结论是两个真素数 \(p,q\) 满足 \(N=p+q\)，允许 \(p=q\)。对真素数证明逐偶数的混合估计仍是算术问题。包没有假定存在这样的证书来声明无条件结论。

## 复核

在包目录运行

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1
lake build
lake env leanchecker --fresh TransferenceThreshold1Plus1
lake env lean TransferenceThreshold1Plus1/VerifyAxioms.lean
```

`lake build` 同时构建审计模块。`leanchecker --fresh` 重放根模块及传递依赖。审计中出现的 `propext`、`Quot.sound` 和 `Classical.choice` 属于 Lean 标准基础。有限见证使用内核归约。正文中的概率存在性、复数 DFT 的解析矩估计及所有步长的数列偏差在 [Z2 定理第 2 至 6 节](../../tracks/wave6_1plus1_transference_obstruction/THEOREMS.md) 给出纸面证明。包中确定性相位定理使用任意线性有序交换环上的两坐标算术，无须引入实数或复数分析库。

本次核验从清理本包构建产物后开始。Lean 4.36.0 完成 18 项构建，零错误、零警告。单线程独立内核重放退出码为 0。对 31 项声明单独审计，公理集合仅含上述三项。构建与重放中测得的最大子进程常驻内存为 956052 KiB。
