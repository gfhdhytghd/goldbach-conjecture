# BilinearParityBreak1Plus1

本包给出一个直接针对两个真素数的条件归约。对指定整数 `N`，若一组合法 Type I / Type II 行在实际序列 `n ↦ 𝟙Prime (N-n)` 上满足误差界，行和逐点小于等于素数指示函数，且参照预算严格为正，则存在素数 `p₁,p₂` 满足 `N = p₁+p₂`。`Example32.goldbach` 给出一份完整的整数实例。全体偶数的结论以每个偶数都有算术证书为前提。

对十格分拆模型，本包证明了所有有理窗口的正性分类。在 `T = 5`、窗口只含格点 `3` 时，一维精确最小值为 `0`，双向条件二维精确最小值为 `54439/102400`。窗口只含格点 `1` 时两者的正性也不同。`threshold_equivalence_iff` 给出正性等价的全部情形。连续模型、有限网格与整数归约的假设见 [研究定理与证书](../../tracks/wave5_1plus1_bilinear_phase_diagram/THEOREMS.md)。

## 模块

所有名称均在 `BilinearParityBreak1Plus1` 命名空间下。根模块导入下表全部模块。

| 模块 | 主要定义与定理 |
|---|---|
| [Basic](BilinearParityBreak1Plus1/Basic.lean) | 有理有限和 `sumOn`，逐项比较 `sum_mono`，换序 `sum_swap`。 |
| [Geometry](BilinearParityBreak1Plus1/Geometry.lean) | `crossing`、`anchored_half_gap`、`arity_bound`。`anchored_width_vanishes` 给出宽度 $(1-\gamma)/2$ 的有理 $\varepsilon$ 界。 |
| [Simplex](BilinearParityBreak1Plus1/Simplex.lean) | `cycle_cancels` 和 `marked_cycle_cancels` 给出循环消去。`triple_dual` 给出面积假设下的 $19/24$ 界，`corrected_prime_zero` 给出缩放恒等式。 |
| [WindowPhase](BilinearParityBreak1Plus1/WindowPhase.lean) | `Full` 为系数一的有理命中判据。`lattice_hit` 控制无限尾部，七个 `optimal_*` 定理给出锚定和浮动窗口的最优性。 |
| [FactorLP](BilinearParityBreak1Plus1/FactorLP.lean) | `grid`、`shapeLP` 构造分拆线性规划。`FiniteLP.weakDuality`、`minimum_of_slackness` 验证原始与对偶证书，`grid_positive_mono` 证明单调性。 |
| [CycleBounds](BilinearParityBreak1Plus1/CycleBounds.lean) | `all_levels` 验证七组循环证书的容量、截断和严格余量。三坐标的独立复核见 `Triple.uniform_margin`。到连续比较系数的推论还使用实积分与 Ford–Maynard 比较定理。 |
| [Joint](BilinearParityBreak1Plus1/Joint.lean) | `FiniteLP.JointFeasible` 要求两个方向的条件矩。`joint_lower_of_one_dimensional` 归一化每一行，`joint_lower` 和 `joint_witness` 分别给出余量下界和张量原始解（均属 `FiniteLP`）。 |
| [Certificates](BilinearParityBreak1Plus1/Certificates.lean) | 四份有理一维最优证书、四个指数窗口实例，以及 `Certificates.joint_minimum` 的匹配二维最优解。 |
| [GridPhase](BilinearParityBreak1Plus1/GridPhase.lean) | `positive_iff`、`joint_positive_iff`、`shape_phase` 给出十格模型在全部允许参数上的一维与二维正性判定。 |
| [Arithmetic](BilinearParityBreak1Plus1/Arithmetic.lean) | `prime_iff_divisors` 确认通常的素性。`arithmetic_lower_bound` 将预算转移到素数对计数。`typeI_plus_narrow_typeII_implies_1plus1_goldbach` 提取两个素数。 |
| [Master](BilinearParityBreak1Plus1/Master.lean) | `threshold_equivalence_iff`、`joint_separation` 和全称条件归约 `strong_goldbach_of_certificates`。 |
| [VerifyAxioms](BilinearParityBreak1Plus1/VerifyAxioms.lean) | 对上述模块的每条公开定理执行 `#print axioms`，包括算术实例。 |

## 构建与内核复核

在本包目录执行以下命令。工具链为 Lean 4.36.0，本包之外的唯一导入是 Lean 自带的 `Init`。有限证书使用内核归约。

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env leanchecker --fresh BilinearParityBreak1Plus1
```

公理审计由默认构建入口导入。也可以运行 `lake env lean BilinearParityBreak1Plus1/VerifyAxioms.lean` 单独查看每条定理的依赖。审计列出的公理均属于 `propext`、`Classical.choice`、`Quot.sound`。
