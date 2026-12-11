# Certified Multi-Radius Lower Bound for Bloch's Constant ($\mathcal{B} \ge 0.44841271$)

Standalone Lean 4.35.0 formalization over Mathlib proving an unconditional, pure-kernel lower bound on **Bloch's constant** $\mathcal{B}$:

$$\mathcal{B} \ge \frac{44841271}{100000000} = 0.44841271 > \frac{\sqrt{3}}{4} + \frac{77}{5000} = \frac{\sqrt{3}}{4} + 0.0154 > \frac{\sqrt{3}}{4} + \frac{153}{10000}.$$

> **Scope note:** This package establishes lower bounds on **Bloch's constant** $\mathcal{B}$ only. It does **not** claim any bound on Landau's constant $\mathcal{L}$, the univalent Bloch constant $\mathcal{B}_u$, the locally univalent Bloch constant $\mathcal{B}_\infty$, or upper bounds on $\mathcal{B}$.

## Headline Formally Verified Results

The public definition of `blochConstant` in [`Challenge.lean`](Challenge.lean) and [`BlochConstantLowerBound/ChallengeDefs.lean`](BlochConstantLowerBound/ChallengeDefs.lean) matches `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/Bloch.lean`) character-for-character:

```lean
noncomputable def blochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S}
```

All four headline theorems in [`Challenge.lean`](Challenge.lean) are proved unconditionally in [`Solution.lean`](Solution.lean) (via [`BlochConstantLowerBound/MainTheorem.lean`](BlochConstantLowerBound/MainTheorem.lean)) with `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` `_private` constants in `Challenge`, and only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

| Theorem (`BlochConstantLowerBound.*`) | Statement | Significance |
| --- | --- | --- |
| `blochConstant_ge_rational` | `(44841271 : ℝ) / 100000000 ≤ blochConstant` | Certified rational lower bound $\mathcal{B} \ge 0.44841271$ proved in this work (exceeding Wikström's cited bound $\frac{\sqrt{3}}{4} + 0.0153 \approx 0.44831270189$ by $\approx 1.00008 \times 10^{-4}$; broader mathematical priority is unknown) |
| `blochConstant_lower_bound_improved` | `Real.sqrt 3 / 4 + (77 : ℝ) / 5000 ≤ blochConstant` | Radical-form corollary $\mathcal{B} \ge \frac{\sqrt{3}}{4} + 0.0154$ (exceeding Wikström's cited bound by exactly $10^{-4}$) |
| `blochConstant_gt_wikstrom_2026` | `Real.sqrt 3 / 4 + (153 : ℝ) / 10000 < blochConstant` | Strict numerical comparison against Wikström's cited August 2026 bound (`arXiv:2608.17660`, Theorem 1.1) |
| `blochConstant_lower_bound` | `Real.sqrt 3 / 4 + 2 * (10 : ℝ) ^ (-4 : ℤ) ≤ blochConstant` | Independently proves the Chen–Gauthier (1996) bound as a corollary, settling the target in `FormalConjectures/Wikipedia/Bloch.lean` |

## Literature Context

For holomorphic maps $f : \mathbb{C} \to \mathbb{C}$ on the open unit disk $\mathbb{D} = \mathrm{ball}(0, 1)$ normalized by $f'(0) = 1$, Bloch (1925) proved that $f(\mathbb{D})$ always contains an univalent schlicht disk of universal positive radius, and Landau (1929) introduced Bloch's constant $\mathcal{B}$ alongside Landau's constant $\mathcal{L}$.

Selected lower bounds on $\mathcal{B}$:

* **Ahlfors (1938)**: $\mathcal{B} \ge \frac{\sqrt{3}}{4} \approx 0.43301270189$ (also proved internally in [`BlochConstantLowerBound/HyperbolicReduction.lean`](BlochConstantLowerBound/HyperbolicReduction.lean) as `ahlfors_bloch_lower_bound`).
* **Bonk (1990)**: sharp real-part distortion inequality $\operatorname{Re} f'(z) \ge \frac{1 - \sqrt{3}\|z\|}{(1 - \|z\|/\sqrt{3})^3}$ for Bloch-normalized derivatives on $\|z\| < 1/\sqrt{3}$ (proved from first principles in [`BlochConstantLowerBound/BonkDistortion.lean`](BlochConstantLowerBound/BonkDistortion.lean)), giving $\mathcal{B} > \frac{\sqrt{3}}{4} + 10^{-14}$.
* **Chen and Gauthier (1996)**: $\mathcal{B} \ge \frac{\sqrt{3}}{4} + 2 \times 10^{-4}$.
* **Wikström (August 2026, `arXiv:2608.17660`, Theorem 1.1)**: $\mathcal{B} \ge \frac{\sqrt{3}}{4} + 0.0153 \approx 0.44831270189$ via an unformalized Python/Arb two-radius dual-LP and branch-and-bound computation certifying $11{,}443{,}518$ terminal boxes across 24 sectors in the away branch.
* **This work**: $\mathcal{B} \ge \frac{44841271}{100000000} = 0.44841271 > \frac{\sqrt{3}}{4} + \frac{77}{5000} = \frac{\sqrt{3}}{4} + 0.0154$, proved in this work and verified purely inside Lean 4's kernel using four integration radii and $2{,}018$ three-dimensional parameter boxes. Numerically, $0.44841271$ exceeds Wikström's cited bound $\frac{\sqrt{3}}{4} + 0.0153$ by approximately $1.00008 \times 10^{-4}$ (and $\frac{\sqrt{3}}{4} + 0.0154$ exceeds it by exactly $10^{-4}$). No exhaustive literature search beyond the cited benchmarks has been performed, so broader mathematical priority in the literature beyond these cited bounds is unknown.

For upper-bound context (out of scope here), Ahlfors and Grunsky (1937) proved $\mathcal{B} \le \frac{\Gamma(1/3)\Gamma(11/12)}{\sqrt{1+\sqrt{3}}\,\Gamma(1/4)} \approx 0.47186165345$ and conjectured equality; Teng Zhang (October 2026, `arXiv:2610.16808`) disproved equality by constructing a map with $\mathcal{B} < A_{\mathrm{AG}} - 1.3 \times 10^{-9}$.

## Proof Overview

1. **Normal-family-free hyperbolic reduction and Klein-four symmetry** (`HyperbolicReduction.lean`, `TaylorBounds.lean`): Using radial rescaling $s \in (0, 1)$, interior maximization of $(1 - \|z\|^2)\|F_s'(z)\|$ on `closedBall 0 1` (avoiding Montel's theorem), disk automorphisms $\phi_b(w) = (w + b) / (1 + \bar{b} w)$, and rotation plus complex conjugation, proving $B \le \mathcal{B}$ reduces (`le_blochConstant_of_symm_normalized`) to finding a schlicht disk of radius $B$ in $G(\mathbb{D})$ for every holomorphic $G$ with $G(0) = 0$, $G'(0) = 1$, $(1 - \|z\|^2)\|G'(z)\| \le 1$, second Taylor coefficient $a_2(G') = -r_2$ with $r_2 \in [0, 1]$ (`norm_taylorCoeff_two_le_one`), and third Taylor coefficient $a_3(G') = u_3 + i v_3$ with $u_3, v_3 \ge 0$.
2. **Noshiro–Warschawski schlicht-disk criterion and Bonk's distortion theorem** (`HyperbolicReduction.lean`, `BonkDistortion.lean`): If $\operatorname{Re} G'(z) > 0$ on $\mathrm{ball}(0, r)$, then $G$ is injective on $\mathrm{ball}(0, r)$ and any center $c \in \mathbb{C}$ satisfying $\operatorname{Re}((G(r u) - c)\bar{u}) \ge \rho$ for all unit vectors $u$ yields a schlicht disk $\mathrm{ball}(c, \rho) \subseteq G(\mathrm{ball}(0, r))$ (`schlicht_disk_of_pos_re_deriv`). Bonk's distortion inequality (`bonk_re_lower_bound`, `bonk_re_pos`) directly gives $\operatorname{Re} G'(z) > 0$ on $\mathrm{ball}(0, 1/\sqrt{3})$.
3. **Pure-kernel $2^{160}$-scaled dual-LP certificates with degree-220 Cauchy tails** (`CertCore.lean`, `DualCertificate.lean`, `SharedCertData.lean`): Stereographic test-point linear combinations of the Bloch normalization condition, truncated at degree $K = 220$ with analytic rational-radius Cauchy tail bounds (`norm_taylorCoeff_le`, `certBTable_eq`), are evaluated in biased-`Nat` arithmetic at scale $2^{160}$ (`evalRowsBiasedCached_sound`). This certifies:
   * the universal third-coefficient bound $\|a_3(G')\| \le \frac{33}{10}$ (`thirdCoeffUpper_cert`),
   * radial positivity slice chains proving $\operatorname{Re} G'(z) > 0$ past $1/\sqrt{3}$ (`checkSliceChainCached_sound`), and
   * affine radial-integral minorants $\int_0^r \operatorname{Re} G'(t u)\,dt \ge e + p\,b_2(G', u) + q\,b_3(G', u)$ (`radial_integral_ge_affine_of_cert`).
4. **Four-strip multi-radius partition over $\|a_3(G')\| \in [0, 33/10]$** (`PrimalTree.lean`, `*StripCert.lean`, `MainTheorem.lean`):
   * **Inner strip** (`InnerStripCert.lean`, $\|a_3\| \in [0, 11/50]$, $r = \frac{1467}{2500} = 0.5868$): closed-form analytic center shift (`schlicht_disk_of_analytic_strip_cert`, `0` primal boxes) + 3 radial positivity shards (`InnerPos*Cert.lean`).
   * **Low-mid strip** (`LowMidStripCert.lean`, $\|a_3\| \in (11/50, 9/20]$, $r = \frac{5841}{10000} = 0.5841$): closed-form analytic center shift (`0` primal boxes) + 3 radial positivity shards (`LowMidPos*Cert.lean`).
   * **High-mid strip** (`HighMidStripCert.lean`, $\|a_3\| \in (9/20, 39/50]$, $r = \frac{2904}{5000} = 0.5808$): 2 radial positivity shards (`HighMidPos*Cert.lean`), 4 integral-minorant shards (`HighMidMin*Cert.lean`), and a $2^{40}$-scaled 3D `PPrimalTree` over $(r_2, u_3, v_3)$ with 1,434 splits and 1,435 leaves (56 lower-band pruned, 22 upper-band pruned, 536 linear-cut pruned, 821 certified with 66,839 1D Chebyshev octant-arc leaves).
   * **Outer strip** (`OuterStripCert.lean`, $\|a_3\| \in (39/50, 33/10]$, $r = \frac{28867513}{50000000} < \frac{1}{\sqrt{3}}$): positivity $\operatorname{Re} G'(z) > 0$ directly from Bonk's theorem (`bonk_re_pos`), 12 integral-minorant shards (`OuterMin*Cert.lean`), and a $2^{40}$-scaled 3D `PPrimalTree` with 582 splits and 583 leaves (32 lower-band pruned, 11 upper-band pruned, 191 linear-cut pruned, 349 certified with 30,015 1D Chebyshev octant-arc leaves).

## Repository Layout

| Path | Role |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | Public statement file (`blochConstant` + 4 target theorems; Mathlib-only imports; `0` `_private` constants) |
| [`Solution.lean`](Solution.lean) | Public solution entry point re-exporting `BlochConstantLowerBound` |
| [`BlochConstantLowerBound/ChallengeDefs.lean`](BlochConstantLowerBound/ChallengeDefs.lean) | Byte-identical `blochConstant` definition shared with `Challenge.lean` |
| [`BlochConstantLowerBound/Definitions.lean`](BlochConstantLowerBound/Definitions.lean) | `IsNormalizedBlochDeriv`, disk-inclusion geometry, and $0 \le \mathcal{B} \le 1$ |
| [`BlochConstantLowerBound/BonkDistortion.lean`](BlochConstantLowerBound/BonkDistortion.lean) | First-principles proof of Bonk's 1990 sharp real-part distortion theorem |
| [`BlochConstantLowerBound/HyperbolicReduction.lean`](BlochConstantLowerBound/HyperbolicReduction.lean) | Normal-family-free hyperbolic reduction, Noshiro–Warschawski criterion, and Ahlfors's $\frac{\sqrt{3}}{4}$ bound |
| [`BlochConstantLowerBound/TaylorBounds.lean`](BlochConstantLowerBound/TaylorBounds.lean) | Cauchy coefficient estimates, $\|a_2\| \le 1$, and Klein-four symmetry reduction |
| [`BlochConstantLowerBound/CertCore.lean`](BlochConstantLowerBound/CertCore.lean) | Zero-Mathlib kernel-reducible $2^{160}$ dual-LP and $2^{40}$ `PVal` / `PPrimalTree` evaluators |
| [`BlochConstantLowerBound/DualCertificate.lean`](BlochConstantLowerBound/DualCertificate.lean) | Soundness of dual-LP evaluation, $\|a_3\| \le 33/10$, positivity slice chains, and analytic-strip reduction |
| [`BlochConstantLowerBound/PrimalTree.lean`](BlochConstantLowerBound/PrimalTree.lean) | Soundness of `PVal` interval arithmetic, 8-octant arc covers, and 3D primal branch-and-bound |
| [`BlochConstantLowerBound/SharedCertData.lean`](BlochConstantLowerBound/SharedCertData.lean) | Degree-220 Cauchy table (`certSden_eq`, `certBTable_eq`) and universal $\|a_3\| \le 33/10$ certificate |
| `BlochConstantLowerBound/*{Pos,Min,Strip}Cert.lean` (28 modules) | Zero-Mathlib kernel-checked positivity shards, minorant shards, and four-strip certificates |
| [`BlochConstantLowerBound/MainTheorem.lean`](BlochConstantLowerBound/MainTheorem.lean) | Assembly of all four strips into the 4 headline theorems |
| [`comparator.json`](comparator.json) | Palomar Comparator configuration for the 4 headline theorems |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, bibliography, scope, and alignment manifest (`v0.4`) |

## Build and Verification

Requirements: Lean `v4.35.0` (via `elan`, pinned in [`lean-toolchain`](lean-toolchain)) and `lake`.

```bash
lake exe cache get
lake build Challenge Solution
```

With Lean 4.35.0's built-in Palomar Comparator (`bwrap` required):

```bash
lake comparator --config comparator.json
```

## Provenance, Authorship, Automation, and License

* **Provenance**: Because the selected Comparator configuration (`comparator.json`) includes `BlochConstantLowerBound.blochConstant_lower_bound` (the Chen–Gauthier 1996 bound $\mathcal{B} \ge \frac{\sqrt{3}}{4} + 2 \times 10^{-4}$), `formalization.yaml` records `source-based` provenance with Chen and Gauthier (1996) marked `independently-proves` (derived as an algebraic corollary of the stronger bound proved here rather than by formalizing Chen and Gauthier's proof). Separately, the stronger certified rational bound `blochConstant_ge_rational` ($\mathcal{B} \ge \frac{44841271}{100000000} = 0.44841271$), together with its radical corollary `blochConstant_lower_bound_improved` ($\mathcal{B} \ge \frac{\sqrt{3}}{4} + \frac{77}{5000}$) and the strict numerical comparison `blochConstant_gt_wikstrom_2026` ($\mathcal{B} > \frac{\sqrt{3}}{4} + \frac{153}{10000}$), is proved in this work; numerically it exceeds the cited bounds of Ahlfors (1938), Bonk (1990), Chen and Gauthier (1996), and Wikström (2026), while broader mathematical priority in the literature is unknown.
* **Relation to prior formalizations**: This repository matches the `blochConstant` definition and the `blochConstant_lower_bound` statement in `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/Bloch.lean`, where both the Chen–Gauthier and Wikström bounds appear as unproved `sorry` targets), without importing `formal-conjectures`. A live Palomar Registry check on 2026-12-10 found no prior registered formalization of Bloch's constant or lower bounds on Bloch's constant.
* **Authorship, responsible maintainership, AI automation, and review**: Toru Tanaka is the responsible human author and maintainer who supervised this project (`project.authors` and `project.responsible_maintainers` in `formalization.yaml` list only the responsible human author/maintainer, following Palomar policy and the Leiden Declaration). Agentic LLM workflows under Toru Tanaka's human supervision materially contributed to all stages: mathematical design of the four-strip multi-radius reduction, dual-LP minorant formulation, and 3D primal branch-and-bound certificate architecture; external synthesis of the dual-LP row weights and primal/arc certificate trees; Lean 4.35.0 formalization of all analytic and certificate-checking modules; verification of mathematical soundness, definition fidelity, and trust boundary; and standalone Palomar packaging, bibliographic verification, and mechanical preflight checks (see `automation` and `review` in [`formalization.yaml`](formalization.yaml)). Every formal Lean proof and finite certificate is checked unconditionally by Lean 4.35.0's kernel and Palomar Comparator using only `[propext, Classical.choice, Quot.sound]`; no independent human mathematical peer review has been performed yet.
* **License**: Released under the MIT License ([`LICENSE`](LICENSE)), matching `project.license: MIT` in [`formalization.yaml`](formalization.yaml).

## References

1. A. Bloch, *Les théorèmes de M. Valiron sur les fonctions entières et la théorie de l'uniformisation*, Ann. Fac. Sci. Toulouse Math. 17 (1925), 1–22. DOI: `10.5802/afst.335`.
2. E. Landau, *Über die Blochsche Konstante und zwei verwandte Weltkonstanten*, Math. Z. 30 (1929), 608–634. DOI: `10.1007/bf01187791`.
3. L. V. Ahlfors and H. Grunsky, *Über die Blochsche Konstante*, Math. Z. 42 (1937), 671–673. DOI: `10.1007/bf01160101`.
4. L. V. Ahlfors, *An Extension of Schwarz's Lemma*, Trans. Amer. Math. Soc. 43 (1938), 359–364. DOI: `10.2307/1990065`.
5. M. Bonk, *On Bloch's Constant*, Proc. Amer. Math. Soc. 110 (1990), 889–894. DOI: `10.2307/2047734`.
6. H. Chen and P. M. Gauthier, *On Bloch's constant*, J. Anal. Math. 69 (1996), 275–291. DOI: `10.1007/bf02787110`.
7. F. Wikström, *An improved lower bound for Bloch's constant*, `arXiv:2608.17660` (August 2026).
8. T. Zhang, *The Bloch constant is strictly smaller than the Ahlfors–Grunsky value*, `arXiv:2610.16808` (October 2026).
