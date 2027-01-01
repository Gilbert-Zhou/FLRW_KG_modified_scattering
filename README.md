# Critical modified scattering for the real Klein–Gordon equation on FLRW spacetimes with power-law expansion

**Zheke Zhou**<sup>1</sup>

| Affiliation | Email |
| --- | --- |
| <sup>1</sup> School of Mathematical Sciences, Nanjing Normal University, Nanjing 210023, China | [zhouzk426@163.com](mailto:zhouzk426@163.com) |

> [Manuscript (PDF)](paper/FLRW_KG_modified_scattering.pdf) · [Lean 4 project](lean%20code/) · [Verification guide](lean%20code/Verification/Guide.md)

## Abstract

We study scattering for the real nonlinear Klein–Gordon equation on spatially flat FLRW spacetimes with scale factor $`(1+t)^\alpha`$, $`\alpha>1/2`$. The spatial dimension is $`d\ge2`$, the mass is $`m>0`$, and the nonlinearity is $`\lambda|u|^{p-1}u`$ with $`p>1`$ and $`\lambda\in\mathbb{R}\setminus\{0\}`$. Let $`p_c=1+2/(d\alpha)`$ and $`d/2<s<\min\{5/2,p+1/2\}`$. For small initial data in $`H^{s+1/2}(\mathbb{R}^d)\times H^{s-1/2}(\mathbb{R}^d)`$ without spatial weights, we prove ordinary scattering for $`p>p_c`$ and modified scattering for $`p=p_c`$. We also construct the corresponding wave operators. At the critical power, a logarithmic phase correction precludes ordinary scattering for every nontrivial small solution. By compensating for the nonlinear phase on each frequency band, we characterize the critical final-state space corresponding to the initial amplitude space $`H^{s,r}_{\log}`$ for every $`r\in\mathbb{R}`$. The modified wave operator is a homeomorphism between neighborhoods of the origin in these two spaces. A function $`W\in H^{s,r}_{\log}`$ belongs to the final-state space if and only if $`|W|^p\in H^{s,r+1}_{\log}`$. For $`r=0`$ and $`0<\mu\le s`$, the $`H^\mu(\mathbb{R}^d)`$ norm of the rescaled field $`(1+t)^{d\alpha/2}u`$ grows like $`[\log(1+t)]^\mu`$ for nontrivial small solutions at the critical power. We determine the leading coefficient in terms of the final state and the spatial gradient of the nonlinear phase. As a consequence of the critical scattering estimates, we obtain pointwise asymptotics for small solutions in the three-dimensional Einstein–de Sitter model with nonlinearity $`\lambda|u| u`$ for either sign of $`\lambda`$.

## Main theorems

We consider the Cauchy problem

```math
\begin{cases}
u_{tt}+\dfrac{d\alpha}{1+t}u_t-(1+t)^{-2\alpha}\Delta u+m^2u=\lambda |u|^{p-1}u,\\
(u,u_t)|_{t=0}=(u_0,u_1).
\end{cases}
```

Here $`x\in\mathbb{R}^d`$, $`d\ge 2`$, $`t\ge 0`$, $`\alpha>1/2`$, $`m>0`$, $`p>1`$, and $`\lambda`$ is real and nonzero. Write $`T=1+t`$, $`\ell=\log T`$, $`h=d\alpha/2`$, $`v=T^hu`$ and $`\mathcal H^s=H^{s+1/2}\times H^{s-1/2}`$. The critical power and phase rotation are

```math
p_c=1+\frac{2}{d\alpha},\qquad
\mathcal R_y z=z e^{-i\kappa y|z|^{p-1}},\qquad
\kappa=\frac{2\lambda}{\pi m}\int_0^{\pi/2}\cos^{p+1}\theta\,d\theta.
```

**Theorem 1.1 (Scattering and wave operators).** Assume $`p\ge p_c`$ and $`d/2<s<\min(5/2,p+1/2)`$. For sufficiently small real initial data in $`\mathcal H^s`$, there exists a unique global solution. If $`p>p_c`$, the solution scatters to a unique linear solution and the scattering map is a local homeomorphism at the origin in $`\mathcal H^s`$.

At $`p=p_c`$, fix $`d/2<b<s`$. For sufficiently small data there is a unique final state $`W\in H^b(\mathbb{R}^d;\mathbb{C})`$ such that

```math
\lim_{t\to\infty}\left\|e^{-imt}(v-i v_t/m)-\mathcal R_\ell W\right\|_{L^2}=0.
```

Every nontrivial small solution fails to scatter in the ordinary sense. Conversely, every sufficiently small $`W\in H^s`$ arises from data in $`\mathcal H^b`$. Part (iii) gives backward uniqueness for finite-energy solutions under a uniform bound on $`v`$ and a quantitative rate of convergence of the amplitude. This uniqueness statement does not require small data.

**Corollary 1.2 (Three-dimensional Einstein–de Sitter model).** Let $`d=3`$, $`\alpha=2/3`$ and $`p=2`$. For sufficiently small $`\delta=\|(u_0,u_1)\|_{\mathcal H^{9/4}}`$, write $`W=R e^{i\theta_\infty}`$. Uniformly in $`x`$,

```math
u(t,x)=\frac{R(x)}{T}\cos\left(mt-\frac{4\lambda}{3\pi m}R(x)\log T+\theta_\infty(x)\right)+O\left(\delta T^{-1-1/16}\right).
```

**Theorem 1.3 (Critical final-state space).** Let $`p=p_c`$, $`d/2<s<\min(5/2,p+1/2)`$ and $`r\in\mathbb R`$. Write $`H^{s,r}_{\log}`$ for the Sobolev space with Fourier weight $`\langle\xi\rangle^s(1+\log\langle\xi\rangle)^r`$. The critical final-state space $`\mathfrak T_\kappa^{s,r}`$ is defined using the frequency components

```math
B_j(W)=P_j(\mathcal R_{\ell_j}W),\qquad \ell_j=\frac{2j\log 2}{2\alpha-1},\qquad j\ge 1.
```

The modified wave operator is a homeomorphism from a neighborhood of zero in this complete metric space onto a neighborhood of zero in the initial amplitude space $`H^{s,r}_{\log}`$. For every $`W\in H^{s,r}_{\log}`$,

```math
W\in\mathfrak T_\kappa^{s,r}\quad\Longleftrightarrow\quad |W|^p\in H^{s,r+1}_{\log}.
```

**Theorem 1.4 (Strong convergence and norm growth).** Under the hypotheses of Theorem 1.3, the amplitude for small data converges strongly after phase compensation on each frequency band. In particular, for $`r=0`$ and nonzero small initial amplitude, let $`\Gamma(W)=\nabla(\kappa |W|^{p-1})`$ where $`W\ne 0`$ and set $`\Gamma(W)=0`$ elsewhere. Then

```math
\lim_{t\to\infty}\frac{\|v(t)\|_{H^\mu}}{(\log T)^\mu}
=\frac{1}{\sqrt{2}}\left\|\,|W|\,|\Gamma(W)|^\mu\right\|_{L^2}>0,\qquad 0<\mu\le s.
```

For $`v_t`$ the limit is multiplied by $`m`$ and the range is $`0<\mu\le s-1/2`$.

**Proposition 3.3 (Obstruction to scattering).** Let $`1<p\le p_c`$ and let $`v`$ be a global finite-energy solution of the conjugated equation. If $`v`$ satisfies the energy identity of Section 3.4 with locally absolutely continuous energy and approaches a linear solution $`w`$ in $`H^1\times L^2`$, then $`v\equiv 0`$. If $`p\le 2`$, convergence of the pair in $`L^2\times L^2`$ alone implies $`w\equiv 0`$.

## Lean formalization

The five statements are defined in [`FLRW/Statements.lean`](lean%20code/FLRW/Statements.lean). The theorem [`FLRW.main`](lean%20code/FLRW/Main.lean) proves their conjunction, `FLRW.MainStatement`, in the following order.

| Result in the manuscript | Lean declaration |
| --- | --- |
| Corollary 1.2 · Einstein–de Sitter model | [`FLRW.edsScattering`](lean%20code/FLRW/EdSScattering.lean) |
| Theorem 1.1 · Scattering and wave operators | [`FLRW.scattering`](lean%20code/FLRW/Scattering.lean) |
| Proposition 3.3 · Obstruction to scattering | [`FLRW.longObstruction`](lean%20code/FLRW/LongObstruction.lean) |
| Theorem 1.3 · Critical final-state space | [`FLRW.terminalHomeomorph`](lean%20code/FLRW/TerminalHomeomorph.lean) |
| Theorem 1.4 · Strong convergence and norm growth | [`FLRW.growthLimits`](lean%20code/FLRW/GrowthLimits.lean) |

With Git, [Elan](https://github.com/leanprover/elan) and Python 3.9 or later installed, run the following commands to check the sources, build the project and audit the proofs.

```sh
git clone https://github.com/Gilbert-Zhou/FLRW_KG_modified_scattering.git
cd "FLRW_KG_modified_scattering/lean code"
python3 Verification/verify.py
```

The project pins Lean 4.36.0 and the Mathlib revision. See the [project README](lean%20code/README.md) for the Lake commands, [verification guide](lean%20code/Verification/Guide.md) for the scope of the checks and [vendor notes](lean%20code/Vendor/README.md) for third-party sources.

## Declaration on the use of AI

The author used OpenAI's ChatGPT and Codex to assist with the research, review the literature, and prepare and revise the manuscript. Codex was used throughout the Lean 4 formalization of all five results. The author takes full responsibility for the article and the accompanying formal proofs.
