# Positive Lower Density of Untouchable Numbers (`Erdos418.erdos_418.variants.sigma`), in Lean 4

This repository contains a machine-checked Lean 4 proof of `Erdos418.erdos_418.variants.sigma` from [`FormalConjectures/ErdosProblems/418.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/418.lean) in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

- **`Erdos418.erdos_418.variants.sigma`**: `0 < {n : ℕ | n.IsUntouchable}.lowerDensity`, proving Paul Erdős's (1973) theorem that the set of untouchable (nonaliquot) numbers has strictly positive lower asymptotic density.

The target theorem statement and helper definitions (`Set.partialDensity`, `Set.lowerDensity`, `Nat.IsUntouchable`) in `Challenge.lean` match `google-deepmind/formal-conjectures` commit `80b5e122847483703fb0590189ef3d101a9f1f76` verbatim.

## Proof overview

The formalization proves the explicit bound `(1 : ℝ) / 2000 ≤ {n : ℕ | n.IsUntouchable}.lowerDensity` (`one_div_two_thousand_le_lowerDensity`) by counting untouchable numbers in the arithmetic progression `m ≡ 216 (mod 240)`:

1. **Odd preimage elimination (`isSquare_of_odd_of_odd_sigma`, `composite_sq_cube_le`)**: If `n` is odd and `s(n) = m` is even, then `σ(n) = s(n) + n` is odd, forcing `n = k^2` to be an odd square. Prime squares contribute `m = p + 1` (density `0`, excluded since `m ≡ 0 (mod 3)` and `p + 1 ≡ 216 (mod 240)` leaves only bounded primes / sparse shifted primes), while composite odd squares satisfy `k^3 ≤ s(k^2)^2`, contributing `O(X^(2/3))` values below `X`.
2. **Even preimage parity and mod-240 obstruction (`fifteen_dvd_sigma_of_mod_sixteen_eq_eight`, `thirty_six_mul_le_s_twenty_four_mul`, `even_div16_preimage_bound`)**: For even `n` with `s(n) = m ≡ 216 (mod 240)` (`m ≡ 8 (mod 16)`, `3 ∣ m`, `m ≡ 1 (mod 5)`), every `n ≥ 4` satisfies `n < 2X`. Any even `n` with `16 ∣ σ(n)` must satisfy `n ≡ 8 (mod 16)` (which forces `15 ∣ σ(n)` and `s(n) = σ(n) - n ≡ 0 - n (mod 15)`), or `16 ∣ n` with `24 ∣ n` (giving `36j ≤ s(24j)`, bounding preimages by `X / 3000` inside `m ≡ 216 (mod 240)`).
3. **Four disjoint odd-prime blocks (`exists_disjoint_odd_prime_block`, `sixteen_dvd_sigma_of_four_hits`, `card_noHit_two_mul_le`)**: Using an elementary self-contained proof of the divergence of `∑ 1/p` (`iterStepK_sum_ge`), four disjoint finite blocks `F₁, F₂, F₃, F₄` of odd primes are constructed such that any `n` exactly divisible by at least one prime from each block satisfies `16 ∣ σ(n)`. The CRT residue exclusion (`crt_card_filter_mul_le`, `card_noHit_prod_le`) shows the remaining exceptional even preimages have upper density at most `1/2880 + 1/360 + 1/3000`.
4. **Positive net density (`one_div_two_thousand_le_lowerDensity`)**: Subtracting all excluded classes from the progression density `1/240` leaves `1/240 - 1/2880 - 1/360 - 1/3000 = 17/24000 > 1/2000` (with `1/4800` headroom for `o(X)` terms), yielding `0 < {n : ℕ | n.IsUntouchable}.lowerDensity`.

## Layout

- `Challenge.lean`: verbatim target theorem statement with `sorry` and verbatim `Set.partialDensity`, `Set.lowerDensity`, `Nat.IsUntouchable` definitions.
- `Solution.lean`: root solution module exporting the proved declaration.
- `Erdos418Sigma/UntouchableDensity.lean`: full unconditional Lean 4 + Mathlib proof (`1,155` lines; 0 `sorry`, 0 `native_decide`, 1 standard kernel `decide` call for `Nat.Coprime 16 15`).
- `comparator.json`, `formalization.yaml`: [Palomar](https://palomar-registry.org/) configuration and v0.4 metadata.

## Checking

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Built with Lean `v4.37.0-rc1` and Mathlib pinned in `lake-manifest.json`. The theorem depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance and disclosure

All Lean source code was written by AI coding agents and mechanically checked by Lean, NanoDa, and `con-ron` via `lake comparator`; no human edited the Lean source or reviewed the proof line by line. Full provenance metadata is recorded in `formalization.yaml`.

Palomar submissions go through <https://submit.palomar-registry.org/>.

## References

- P. Erdős, *Über die Zahlen der Form `σ(n) - n` und `n - φ(n)`*, Elemente der Mathematik 28 (1973), 83–86, <https://eudml.org/doc/141108>.
- Y.-G. Chen and Q.-Q. Zhao, *Nonaliquot numbers*, Publicationes Mathematicae Debrecen 78 (2011), no. 2, 439–442, <https://doi.org/10.5486/pmd.2011.4820>.
- P. Pollack and C. Pomerance, *Some problems of Erdős on the sum-of-divisors function*, Transactions of the American Mathematical Society, Series B 3 (2016), 1–26, <https://doi.org/10.1090/btran/10>.
