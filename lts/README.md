# Exact statement and index pairs on Lean 4.33.1

**Vincent M. Stark · 20 December 2026**

[Combined.lean](Combined.lean) proves [Zhi-Wei Sun's two classifications](https://mathoverflow.net/questions/485037), including the uniqueness of the index pairs. It imports the original [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/01f87703a86c09ba691790ae5fb07112aa67be3f/statements/mo-485037.lean) and an [import list](LucasSpectralLibrary.lean) of seven modules from the spectral library. The numerical calculations run inside Lean. No oracle, table of unproved cases or imported solution of the problem is used.

| Declaration | Meaning |
| --- | --- |
| `Stark.prime_divisor` | A prime of multiplicity one or two in a single large term can be chosen to avoid any specified positive integer at most the square of its index. |
| `Stark.bounded_cases` | All products with larger index at most 1,100 are classified for prime exponents. |
| `OMA.R_mo_485037_R2.main` | The two results imply the exact target. The proof includes the full square cases. |
| `OMA.solution` | The exact target `type_of% @OMA.S_mo_485037.main`, without hypotheses. |
| `SunPairs.fib_indices` | For $2<m<n$, a perfect power occurs exactly at $(3,6)$. |
| `SunPairs.lucas_indices` | For $0≤m<n$, the only pairs are $(0,3)$, $(0,6)$ and $(1,3)$. |

The unmodified imported statement has the repository's usual placeholder. The proof uses the definitions and the **type** of the question. The [verification record](verification.txt) lists the actual axiom dependencies of the resulting theorems. For an independent proof file without the upstream placeholder, see [the 4.35.0-rc2 version](../formal/Proof.lean) and its [full fresh replay](../formal/fresh.txt).

## Why the reduction works

Let $X_n$ be $F_n$ or $L_n$. The spectral estimate bounds the total log contribution from primes at least seven with multiplicity at least three. At the small primes, the contribution is bounded by a constant plus $\log n$. If all remaining primes divided an integer $t$ with $1\le t\le n^2$, their log contribution would be at most $2\log t\le4\log n$. These bounds contradict the estimate for $n\ge1100$. This is a single-term result with no perfect-power assumption.

Apply it with $t=\max(m,1)n$. For an odd prime exponent $q$, a prime with valuation one or two in $X_n$ must divide the other term as well. It divides neither positive index. The Fibonacci addition law implies that its valuation is unchanged on multiplying a divisible term's index by an integer coprime to the prime. Comparing at a common multiple gives equal valuations. For Lucas terms use $F_{2j}=F_jL_j$ and $\gcd(F_j,L_j)\mid2$. The prime cannot divide $L_0=2$. Thus $q$ would divide two or four, which is impossible.

The case $q=2$ uses a separate descent and congruence argument. The bounded calculation is certified by `decide +kernel` and the soundness lemmas for the sieve. See [the proof guide](../formal/README.md) and [original paper](../LucasProducts.pdf).

## Reproduction

The script needs Python 3.10 or later, Git, elan and the pinned Mathlib cache. Use an LF checkout. A complete dependency rebuild has 803 modules. The default runs one compiler at a time. Increase `--jobs` only with enough memory. Start in this directory with a working internet connection for the following downloads.

```sh
git clone https://github.com/Siddhartha-Mahajan/suranyi-lean.git suranyi
git -C suranyi checkout --detach 4bed305bd6c6483ccb9302893305b21e50e759c0
git clone https://github.com/google-deepmind/formal-conjectures.git fc
git -C fc checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd fc && lake exe cache get)
curl -fLsS https://raw.githubusercontent.com/lefttosolve2/open-math-agents/01f87703a86c09ba691790ae5fb07112aa67be3f/statements/mo-485037.lean -o mo-485037.lean
python3 -B verify433.py suranyi fc mo-485037.lean --components
```

The script checks the upstream statement hash, Lean version, Formal Conjectures and Mathlib revisions, [source manifest](dependencies.tsv), [compatibility diff](mathlib-433.patch), agreement between the three components and the combined proof, and the axiom output. It runs `leanchecker` on each designated proof module. Add `--fresh` to request an additional replay of all imported declarations, which requires more memory. Use `--work` with a new directory to keep the generated files.

## Left to Solve submission files

* [Reduction.lean](Reduction.lean) imports only the upstream statement. The [local checker result](reduction-verdict.json) applies to this file.
* [H1.lean](H1.lean) proves the single-term prime assertion with the [ported spectral library](CHANGES.md).
* [H2.lean](H2.lean) proves the finite assertion with Mathlib and the reduction.
* [Combined.lean](Combined.lean) incorporates all three parts in a single file. Its extra library import requires a maintainer decision under the site's [current import rule](direct-lint.json). A locally valid Lean proof and an accepted registry submission are different milestones.

Separate step proofs use the name `OMA.solution` in separate compilations. The combined proof renames them to avoid collisions. Only the full verified result is claimed here. Registry credit and independent review are determined by the maintainers.

## Credits

The Fibonacci classification is due to Bugeaud, Luca, Mignotte and Siksek. See the [paper](../LucasProducts.pdf) for the square theorems of McDaniel and Ribenboim, further related work, and the two-sign construction of Santiago Pineda Montoya. The analytic input comes from OpenAI's spectral height library as distributed by Siddhartha Mahajan. The original statement was formalized by @llostinthesauce. [Upstream notices](../formal/NOTICE.upstream) and [Apache License 2.0](LICENSE) apply to the relevant sources. Under Vincent M. Stark's direction, OpenAI Codex developed the argument and proof code, ran the checks, and drafted the text.
