本目录从本机 PDEAtlas 源码引入构造角频率酉 Fourier 变换所需的最小依赖闭包。上游 https://github.com/lean-dojo/PDEAtlas 的本地 main 在取材时为 69b65dd04186182aa355898ce14a82f2ba3a8834。保留文件头和原始 PDEAtlas.LICENSE、PDEAtlas.NOTICE，六个文件均不在该 NOTICE 列明的例外中。没有导入 PDE 根模块。

| 模块（省略 PDE.） | 本地文件 SHA-256 |
|---|---|
| Analysis.Fourier.L1Reconstruction | aa1c55a39b719640a68db10314473f93068288d0eb2e75faf8eefac5dec58793 |
| DistributionTheory.TemperedDistribution.Representative.Uniqueness | 057145fe0a161bcb5f6db414a33cbdb7b81fffe4225b01448f932a901ad73281 |
| Analysis.Fourier.L2Compatibility | c76e96b505c5b371c7b1932959aa41fa8c2140cca97adf865508da3725cbf101 |
| Analysis.MeasureTheory.Lp.Composition.MeasureBound | cbe53a74acdb49698151dfbc7dac5b19b43faf9ec014bbca60e6f2a99018246a |
| Analysis.MeasureTheory.Lp.Composition.Dilation | e0133c1517b177dc9f7e44068fa3ecd488a0e06afc4a110d0104df349a277a6b |
| Analysis.Fourier.UnitaryNormalization | 3253767fd88e8955a29a852b179979454d4c77a422be8da2dff13a8a036a4828 |

## PDEAtlas 时间弱导数及闭区间微积分基本定理

| 模块 | SHA-256 |
|---|---|
| PDE.Analysis.Evolution.Time.WeakDerivative.Basic | 06b9d654250e7c43ae6c69ae893cf2bacfeea5e3eec4d3ee4eb733bdc3e6fc05 |
| PDE.Analysis.Evolution.Time.WeakDerivative.Bochner | 2b7130415fb06405b3a8be2e4659a4f3983ea31283c013d6f0eddcb89058dbcd |
| PDE.Analysis.Evolution.Time.WeakDerivative.LocalConstant | b8cf0fbd6df7436d79e8222b9be8bc3f3a75298aecd1c9c227753e96894b724e |
| PDE.Analysis.Evolution.Time.WeakDerivative.AbsolutelyContinuous | 275a9d24f2eb4fc38d0073df7c59ea2cbc6fc616fc5d161cabc49083df32c64a |
| PDE.Analysis.Evolution.Time.FundamentalTheorem | fb38b7593c38fe8681e085a42e2867a1644f6f2ddb3fe3ce2255ad0896fd0a93 |
| PDE.Analysis.Evolution.Time.WeakDerivative.Primitive | f390604861224c057a3190c8c1a420c6a837c521ec91469e3104b2ea7f756d6a |
| PDE.Analysis.Evolution.Time.WeakDerivative.Representative | 5e3958573fba69a548c2fb6301c82b19db132b97c9a595a46da34029b79d2d2a |
| PDE.Analysis.Evolution.Time.WeakDerivative.IntegralIdentity | 25440cdf81604aeb707519b5b3113f4d69093903da4e922425c4df8633f4d77d |

## SymLean 的欧氏空间记号

版本 27d1ee4cf3ecfca6255ab19679a7850be10caa10，来自 PDEAtlas 的本地锁定依赖 SymLean。仅引入 CAS.Notation，声明 ℝ^n 即 EuclideanSpace ℝ (Fin n)，无新公理或定理。保留原头和许可。文件 SHA-256 为 50415dce27fd605cd51afe753909990d843700364a75ddbc4db1ef60c0858024。

## PDEAtlas 角频率与任意阶弱导数乘子

| 模块 | SHA-256 |
|---|---|
| PDE.Common.Euclidean | 3f4c7fad2d451271ee2a9e9cdc436c30cb35317714f2cd9743de270cbb3c99a5 |
| PDE.Notation.PartialDerivative | 518d66e8b4eaed8eaff227c22fbd5e219315cd5dc189e91add08804368ae6bf3 |
| PDE.FDeriv.PartialDeriv | 77019d51cba1467fcc28564d159205fc784ca2d2be4961df8e7a29bc7dc821a0 |
| PDE.FDeriv.PartialDeriv.Support.Iterated | a38af8a70a81bc62292ca4c71f17d23174ce4971ca7f2dc9e8122d98d6644ddb |
| PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Definitions | 75a935fa46bdb061ee0dfcfc166c5bbfe4e3b247caaff0974b4e46320afcee8f |
| PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Complex | ffed8a2bbc8021af8c50b8af2e4083eeb3dcbf6c7b6981a14eb7c81099bfbdad |
| PDE.DistributionTheory.Schwartz.Commutation | 27452aa86778e78f5d683e9c5aed514861f7f6900afa03b09bacc8528377019b |
| PDE.DistributionTheory.TemperedDistribution.IteratedDerivative | 078a3e7f86d8b6fb39960bfa2de7b6e81716caf5f7284f11727b738a5235757c |
| PDE.DistributionTheory.Schwartz.PartialDerivative | 05623e0f1a0d17915aaf8a6eb9f0c727733f59cb7d8a7ecacce84fd981fe7eb9 |
| PDE.Analysis.Distribution.Schwartz.Density | 206126940536938bae9b4b331f3690976ae8511ea99a1468ed958623819f8813 |
| PDE.Notation.Divergence | eaab222f729b52bedf65e71e4a1d3506dd3d436a2a901c8830980f94e9aac920 |
| PDE.FDeriv.Operators | 9551ea4025d1f92b52dd822119af4b96c7df58c510254f98e5b871acd1ee65a0 |
| PDE.FDeriv.Calculus | 268f6a8bd28617e7fcc14f1dd01eb2712f995169f4586923983fb0ba837efedc |
| PDE.FDeriv.PartialDeriv.Transforms | a29fbb6f7901cec8f391d4e731083693d842e9501d6c5a343333bb32c5f37eac |
| PDE.DistributionTheory.TemperedDistribution.Sobolev.WeakDerivatives | fb50142ac9b1fe5198302255d944cf32efe0e1da04f28f60afb4e81c5d6f9df0 |
| PDE.DistributionTheory.TemperedDistribution.Lp | d35505bf31e4681f6957c592a1e0d29ba6c818271990c295317ceb3d1b1841fb |
| PDE.DistributionTheory.TemperateGrowth.Products | 31d83fe2567b4cee29b96464382183183f5e32a434c07cfbfc3b38be18aa496f |
| PDE.DistributionTheory.TemperedDistribution.Fourier.Derivatives | 68c254a40fdd6f37545f62eca880c5160148530f888262fa1a46fb2a3dfbcc27 |
| PDE.DistributionTheory.TemperedDistribution.Sobolev.Fourier | 61db1fe5ed3db962ba8797dc9cf8bf9fd1ecdde2571171bc73a5175eb717fd0f |
| PDE.Analysis.Fourier.WeakDerivatives | 19027a188ec1c0efc09ea67726ec2a2c5ea484b6afb8f42c27234a498025e34d |

## PDEAtlas 可测代表和局部时空可积性 69b65dd04186182aa355898ce14a82f2ba3a8834

| 模块 | SHA-256 |
|---|---|
| PDE.Analysis.MeasureTheory.LpNorm | 54b9232b90724830e709e554aa85bc0341173b5f07356fae2c078bdf6d5313cc |
| PDE.Analysis.MeasureTheory.Lp.Fubini | 8fd2edb78c3bcab6475c9ca61d8212840074832c1453f21af63f3bcbfb13e97e |
| PDE.Analysis.MeasureTheory.Lp.JointRepresentative.Basic | f89aad0637b4c485c6a1a7e9190fbc369b241c1392591a6ae22a61c75c2877b2 |
| PDE.Analysis.MeasureTheory.Lp.JointRepresentative | dd9b152dfe09fd5a8814b13b6d1ef34bf49460080d70678fcbc80b353c41b094 |
| PDE.Analysis.MeasureTheory.Lp.JointRepresentative.Mixed | 310ba04e2e0276fb8ffc518c29fb696a397ecc17abe3ffbfe9a6fbf3fcb1ca0a |
| PDE.Analysis.MeasureTheory.Lp.JointRepresentative.LocalIntegrability | 4c1425402658565d6f45ca200fc295e5c7397ba90ff5ebf2f66e2c68f2cda661 |
| PDE.Analysis.MeasureTheory.Lp.JointRepresentative.Trajectory | db5350cc744a164d09796d597aa6fde384f8d04bc0aed79f7e10201f79f85fa4 |

## PDEAtlas 的平移等距及连续性

| 模块 | SHA-256 |
|---|---|
| PDE.Analysis.Lp.Translation | 17eb9539acdba51e8fef2703724a815df353e2caf023349dec9f77eccb6d590e |

## PDEAtlas 实直线区间极大函数及层析公式

| 模块 | SHA-256 |
|---|---|
| PDE.Analysis.MeasureTheory.Maximal.Interval.Weak | 1b95b5e2ac32c7971c89ed72415bf580a6b88db3dea7c7d65a738f9109057672 |
| PDE.Analysis.MeasureTheory.Integral.Layercake | 14ace0c12f60accd05679c04af2d835202a5c1f466cb7a25af31b9d7356a88f7 |
| PDE.Analysis.MeasureTheory.Maximal.Interval.Strong | 2d2088e528b71352db0ebcea6176006d7a4417f6d4dbe913845deadd7b6aa888 |

FLRW/Line/Cover.lean 与 FLRW/Line/Layer.lean 由上述 PDEAtlas 的 Interval.Weak 与 Interval.Strong 部分定理改写。保留版权、Apache-2.0 许可证及 NOTICE。上游原文件未修改。新版本对中心点使用 Vitali 的一般相交选择，半径比至多为 2，只扩大三倍，强型常数随之改为 3·2^q·q/(q−1)。其余辅助结果从这两个上游模块及 Integral.Layercake 导入。
