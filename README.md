# ZFC Resolution of Problem 13.6 in Tsaban's Selection Principles Milestone (`arXiv:math/0312182v5`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4723](https://img.shields.io/badge/unsolved--science-PR%20%234723-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4723)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990810.svg)](https://doi.org/10.5281/zenodo.24990810)
[![Verify Lean 4](https://github.com/sntntHb/strong-selection-games-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/strong-selection-games-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization resolving **Problem 13.6** (`source/main.tex`, Section 13.1, lines 1694–1698) of Boaz Tsaban, *Selection principles in mathematics: A milestone of open problems* (`arXiv:math/0312182v5`).

> **Problem 13.6.** Assume that $\mathfrak{V} \in \{\Omega, \Omega^{\mathrm{gp}}\}$. Is it true that ONE does not have a winning strategy in the game
>
> $$
> \mathsf{G}_{\mathrm{fin}}(\{\mathcal{O}_n\}_{n \in \mathbb{N}}, \mathfrak{V})
> $$
>
> if and only if $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathfrak{V})$ holds?

**Answer: Yes (in ZFC)** for both $\mathfrak{V} = \Omega$ and $\mathfrak{V} = \Omega^{\mathrm{gp}}$, for every nonempty topological space $X$ whose finite powers $X^r$ ($r \ge 1$) are all Lindelöf (in particular, every nonempty second-countable space and every nonempty set of reals $X \subseteq \mathbb{R}$).

## Formalized Proof Architecture

1. **Forward Direction (`oneNoWinning_implies_sfin`):** Constant strategies in $\Omega \subseteq O_{n+1}$ directly yield $S_{\mathrm{fin}}(\Omega, \mathfrak{V})$ whenever ONE has no winning strategy.
2. **Finite-Power Menger & Hurewicz Characterizations (`sfin_omega_implies_pow_menger`, `sfin_omegaGp_implies_pow_hurewicz`):** Direct ZFC proofs that $S_{\mathrm{fin}}(\Omega, \Omega)$ implies all $X^r$ are Menger and $S_{\mathrm{fin}}(\Omega, \Omega^{\mathrm{gp}})$ implies all $X^r$ are Hurewicz.
3. **Main Game Diagonalization (`pow_menger_implies_two_wins_countable_omega`):** Given any legal strategy $\sigma$ for ONE, builds a countable strategy tree via Lindelöfness of $X^{n+1}$, applies Menger on $X^r$ along a Cantor-paired partition of $\mathbb{N}$, and diagonalizes across all prefixes $t \in \mathbb{N}^{<\omega}$ to produce a legal play of TWO whose union is a **countable** open $\omega$ cover of $X$ (`problem_13_6_omega`, `problem_13_6_secondCountable_omega`).
4. **Automatic $\omega$ Groupability (`countable_omega_is_omegaGp`):** Proves that when every finite power $X^r$ ($r \ge 1$) is Hurewicz, every countable open $\omega$ cover of $X$ automatically belongs to $\Omega^{\mathrm{gp}}$, immediately resolving $\mathfrak{V} = \Omega^{\mathrm{gp}}$ (`problem_13_6_omegaGp`, `problem_13_6_secondCountable_omegaGp`).

## Repository Contents

- [`StrongSelectionGames.lean`](StrongSelectionGames.lean) — Standalone pure Lean `4.36.0` formalization (13 exported theorems, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`REPORT.md`](REPORT.md) — Complete mathematical proof overview, prior-art audit, and axiom table.
- [`verify_all.py`](verify_all.py) — Portable stdlib-only verification script (hygiene, Lean 4 compilation and `#print axioms` audit, and independent computational checks).

## Quick Verification

```bash
python verify_all.py
```

Expected result: exit code `0`, zero warnings, all 13 exported theorems verified with standard axioms only.
