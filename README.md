# Perfect powers among products of two Lucas numbers

**Vincent M. Stark · Preprint, version 1 · 20 December 2026**

[Read the paper](LucasProducts.pdf) · [Download the timestamped release](https://github.com/vincentmstark-spec/lucas-product-powers/releases/tag/v1.0.0) · [Source](LucasProducts.tex)

For the Lucas sequence beginning with 2, 1, the paper proves that the only perfect powers of the form $L_mL_n$ with $0\le m<n$ are

| $m$ | $n$ | Product |
|---:|---:|---:|
| 0 | 3 | $2\cdot 4=2^3$ |
| 1 | 3 | $1\cdot 4=2^2$ |
| 0 | 6 | $2\cdot18=6^2$ |

[Zhi-Wei Sun's question](https://mathoverflow.net/questions/485037) also asks about two Fibonacci numbers. [Bugeaud, Luca, Mignotte and Siksek, Theorem 3](https://samirsiksek.github.io/siksek.github.io/papers/lucasprod16.pdf#page=3) already give that classification. [Luca and Patel, p. 3](https://arxiv.org/pdf/1706.10294#page=3) collect the classical results used for Lucas squares.

The contribution of this paper concerns arbitrary pairs of Lucas indices at **odd prime exponents**. A valuation argument for shared primes forces most of the logarithm of the larger term to come from prime factors of multiplicity at least three. The spectral inequality gives a smaller upper bound.

## Exact index pairs and the Left to Solve statement

The [Lean 4.33.1 supplement](lts/README.md) proves the exact [Left to Solve target](https://lefttosolve.com/p/mo-485037) on its pinned Lean and Mathlib revisions. It also verifies that the displayed index pairs are the only pairs, and that $(3,6)$ is the only Fibonacci pair for $2<m<n$. The [combined proof](lts/Combined.lean) includes the proof of the prime-divisor estimate, the finite calculation and the reduction. [Verification log](lts/verification.txt) · [Instructions](lts/README.md#reproduction)

The complete argument uses OpenAI's spectral library. The local Left to Solve checker accepts the [Mathlib-only reduction](lts/Reduction.lean). The full proof requires an extra import outside that checker's current rules. The release documents the mathematics and Lean verification. Official status is tracked by the registry.

## Complete Lean verification

[Proof.lean](formal/Proof.lean) proves **both** classifications from the original question. It includes the square cases, both finite computations, all large indices, and witnesses for all four values. [Verification instructions and proof guide](formal/README.md) · [Build and replay log](formal/verification.txt) · [Fresh replay of the proof and all imports](formal/fresh.txt)

The December 20 v1.0.0 preprint is preserved as originally released. This subsequent formal supplement fills in the results the paper cites and verifies the finite cases within Lean. Its final theorem is `OMA.S_mo_485037.main`. Its only axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The [Left to Solve statement](https://lefttosolve.com/p/mo-485037) is a pair of equalities of sets of product values.

## Original preprint verification

The three original root-level Lean files prove the following result in the namespace `LucasSpectral`.

```lean
theorem no_large_odd_power (m n a q : ℕ) (hmn : m < n) (hn : 1100 ≤ n)
    (hq : q.Prime) (hq3 : 3 ≤ q) :
    lucas m * lucas n ≠ a^q
```

[LucasSpectral.lean](LucasSpectral.lean) applies the hexagonal comparison. [LucasArithmetic.lean](LucasArithmetic.lean) establishes the valuation estimates. [LucasProduct.lean](LucasProduct.lean) completes the comparison. The [build and replay record](verification.txt) lists the Lean version, file hashes and axiom dependencies. Both Lean replay programs checked the three new modules against imported environments. The external library has its own authors and dependencies.

The original three files cover the large-index Lucas argument. The [complete proof](formal/Proof.lean) now also establishes the finite cases, squares and the Fibonacci result. This work has not been peer reviewed.

### Reproducing the original large-index argument

On Linux with Git, Elan, Python 3 and the usual Lean build prerequisites, run these commands from the repository root. The pinned dependency checkout and Mathlib cache require network access and several GB of disk.

```sh
git clone https://github.com/Siddhartha-Mahajan/suranyi-lean.git suranyi-lean
git -C suranyi-lean checkout --detach 4bed305bd6c6483ccb9302893305b21e50e759c0
(cd suranyi-lean && lake exe cache get)
bash verify-lucas.sh ./suranyi-lean
```

The script builds the required OAI targets, compiles all three new modules and runs `leanchecker`. The preprint was checked with Lean 4.35.0-rc2 and Mathlib revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`. When those targets are already compiled, the script accepts `--prebuilt` after the directory argument. To rerun the additional replay, use `"$(lean --print-prefix)/bin/leanchecker-paranoid"` in place of `leanchecker` in its last loop.

### Reproducing the finite calculation

Run Python 3.10 or later with assertions enabled. The first two checks use only the standard library.

```sh
python3 lucas_by_index.py
python3 lucas_pilot.py
python3 -m venv .check-venv
.check-venv/bin/python -m pip install python-flint==0.9.0
.check-venv/bin/python lucas_crosscheck.py
```

* [Check by larger index](lucas_by_index.py) strips whole prime-power factors supported on earlier terms. It excludes 1,097 indices simultaneously for all their smaller partners. Only ten pairs require individual checks. [Output](lucas-by-index.json)
* [Pairwise integer-root check](lucas_pilot.py) examines 605,550 pairs through 1100, discarding pairs whose coprime component fails a necessary test. [Output](lucas-pilot.json)
* [FLINT check](lucas_crosscheck.py) reconstructs Lucas numbers using Fibonacci numbers and tests each whole product with FLINT. It also checks the numerical inequalities using rational arithmetic. [Output](lucas-crosscheck.json)

The hit lists are ordered differently. All give the same three pairs. The overlap at 1100 is deliberate. From an unmodified checkout, `sha256sum -c SHA256SUMS` verifies the listed files.

## Sources and AI disclosure

This work uses the [OpenAI spectral height library](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal) as distributed with [Siddhartha Mahajan's Surányi development](https://github.com/Siddhartha-Mahajan/suranyi-lean/tree/4bed305bd6c6483ccb9302893305b21e50e759c0). The two-sign construction is indebted to [Santiago Pineda Montoya, §3.12](https://hexagonmath.org/pdf/2612.03045v2#page=40) and [his Lean development](https://zenodo.org/records/25386476). See the manuscript for exact statements, references and related work.

Vincent M. Stark directed the research. OpenAI Codex selected the problem during a survey, developed the argument, wrote and ran the proof code and computations, and drafted the manuscript. The paper is released under Vincent M. Stark's name with this disclosure.
