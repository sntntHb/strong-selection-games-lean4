# Resolution of Problem 13.6 (`ARXM-30073`: Selection Principles Milestone)

## 1. Target Problem

From Boaz Tsaban, *Selection principles in mathematics: A milestone of open problems* (`arXiv:math/0312182v5`, Section 13.1, *Strong selection principles and games*, lines 1694–1698):

> **Problem 13.6.** Assume that $\mathfrak{V} \in \{\Omega, \Omega^{\mathrm{gp}}\}$. Is it true that ONE does not have a winning strategy in the game
>
> $$
> \mathsf{G}_{\mathrm{fin}}(\{\mathcal{O}_n\}_{n \in \mathbb{N}}, \mathfrak{V})
> $$
>
> if and only if $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathfrak{V})$ holds?

Here:
- $\mathcal{O}_n$ denotes the family of nontrivial open $n$ covers of $X$ (open covers $\mathcal{U}$ with $X \notin \mathcal{U}$ such that every subset of $X$ of size at most $n$ is contained in some $U \in \mathcal{U}$).
- $\Omega$ denotes the family of nontrivial open $\omega$ covers of $X$ (open covers $\mathcal{U}$ with $X \notin \mathcal{U}$ such that every finite subset of $X$ is contained in some $U \in \mathcal{U}$).
- $\Omega^{\mathrm{gp}}$ denotes the family of $\omega$ groupable open $\omega$ covers of $X$ (Kočinac–Scheepers, *Combinatorics of open covers VII*, 2003): covers $\mathcal{U} \in \Omega$ partitionable into pairwise disjoint finite sets $\mathcal{U} = \bigcup_{j \in \mathbb{N}} \mathcal{G}_j$ such that for every finite $F \subseteq X$, for all but finitely many $j \in \mathbb{N}$, there exists $U \in \mathcal{G}_j$ with $F \subseteq U$.
- In the infinite two-player game $G_{\mathrm{fin}}(\{O_{n+1}\}, \mathfrak{V})$, in each round $n \in \mathbb{N}$ player ONE chooses $U \in O_{n+1}$ and player TWO responds with a finite subset $F \subseteq U$; TWO wins if the union of TWO's choices belongs to $\mathfrak{V}$, otherwise ONE wins.

## 2. Verdict & Set-Theoretic Hypotheses

- **Verdict:** **Affirmative (YES)** for **both** $\mathfrak{V} = \Omega$ and $\mathfrak{V} = \Omega^{\mathrm{gp}}$, provable completely in **ZFC** (no extra set-theoretic axioms required).
- **Topological generality:** Holds for every nonempty topological space $X$ whose finite powers $X^r$ ($r \ge 1$) are all Lindelöf — in particular, for every nonempty second-countable space and every nonempty set of reals $X \subseteq \mathbb{R}$ (the standing setting of Section 2.3 of `arXiv:math/0312182v5`).

## 3. Prior-Art Audit (2003–December 2026)

A systematic literature review was conducted across Tsaban's milestone surveys (`arXiv:math/0312182v5` and *Open Problems in Topology II* / `arXiv:math/0609601`) and subsequent work by Tsaban, Scheepers, Kočinac, Babinkostova, Miller, Bartoszyński, Zdomskyy, Mildenberger, Shelah, Sakai, Aurichi, Clontz, Szewczak, Bardyla, Šupina, and Peng through December 2026:

- Several other milestone problems from `arXiv:math/0312182v5` were resolved after 2003 (e.g., Problem 5.1 and Problem 8.6 by Zdomskyy; Problems 10.6, 15.3, 15.4, 16.2 by Sakai; Problem 12.1 on $\delta$ sets vs. $\gamma$ sets by Bardyla–Šupina–Zdomskyy 2023; Conjecture 15.2 / Scheepers' Conjecture by Peng 2023; 4 of 6 critical cardinalities in Project 9.3 by Mildenberger–Shelah–Tsaban).
- Tsaban (*Strong gamma sets and other singular spaces*, Topology Appl. 153 (2005), 620–639) settled the analogous game characterization for the finite-selection game with target $\mathfrak{V} \in \{\Lambda, \mathcal{O}^{\omega\text{-gp}}, \mathcal{O}^{\gamma\text{-gp}}\}$ and for the single-selection game with target $\mathfrak{V} \in \{\Lambda, \mathcal{O}^{\omega\text{-gp}}, \mathcal{O}^{\gamma\text{-gp}}, \Omega, \Omega^{\mathrm{gp}}\}$, explicitly leaving the finite-selection game for $\mathfrak{V} \in \{\Omega, \Omega^{\mathrm{gp}}\}$ open as Problem 13.6.
- No prior published resolution of Problem 13.6 was found through December 2026.

## 4. Proof Overview

The proof consists of four modular ZFC results, all completely formalized in `StrongSelectionGames.lean`:

1. **Forward direction (`oneNoWinning_implies_sfin`):**
   Since $\Omega \subseteq O_{n+1}$ for every $n \in \mathbb{N}$, any sequence in $\Omega$ defines a legal (history-independent) strategy $\sigma$ for ONE in the finite-selection game. If ONE has no winning strategy, some legal play of TWO defeats $\sigma$ and directly witnesses the selection principle $S_{\mathrm{fin}}(\Omega, \mathfrak{V})$.

2. **Finite-power characterizations (`sfin_omega_implies_pow_menger`, `sfin_omegaGp_implies_pow_hurewicz`):**
   - If $X$ satisfies $\mathsf{S}_{\mathrm{fin}}(\Omega, \Omega)$, then every finite power $X^r$ ($r \ge 1$) has the Menger property.
   - If $X$ satisfies $\mathsf{S}_{\mathrm{fin}}(\Omega, \Omega^{\mathrm{gp}})$, then every finite power $X^r$ ($r \ge 1$) has the Hurewicz property (hence also the Menger property).
   Both are proved directly from first principles using box neighborhoods on finite tuples and common finite refinements.

3. **Main Game Theorem (`pow_menger_implies_two_wins_countable_omega`):**
   Assume every finite power $X^r$ ($r \ge 1$) is Lindelöf and Menger, and let $\sigma$ be any legal strategy for ONE in $\mathsf{G}_{\mathrm{fin}}(\{\mathcal{O}_{n+1}\}, \cdot)$.
   - Using Lindelöfness of $X^{n+1}$, build a countable strategy tree indexed by finite sequences $s \in \mathbb{N}^{<\omega}$ where at each node $s$, $\{U_{s, i} : i \in \mathbb{N}\} \subseteq \sigma(H(s))$ is a countable $(|s| + 1)$ subcover of ONE's move.
   - For each prefix $t \in \mathbb{N}^{<\omega}$ (setting $r = |t| + 1$), define the increasing open covers $V^{(r)}_{s, k} = \bigcup_{i \le k} (U_{s, i})^r$ of $X^r$ for all $s$ extending $t$, and for each $d \in \mathbb{N}$ and $(k_0, \dots, k_d) \in \mathbb{N}^{d+1}$ define the open set
     $$W^{(t)}(k_0, \dots, k_d) = \bigcap_{m=0}^{d} \bigcap_{u \in \prod_{i < m} \{0, \dots, k_i - 1\}} V^{(r)}_{t \frown u, k_m} \subseteq X^r.$$
   - Partitioning $\mathbb{N}$ via the Cantor pairing function and applying Menger on $X^r$ yields a function $h_t : \mathbb{N} \to \mathbb{N}$ such that for every $\vec{x} \in X^r$ and every $d_0 \in \mathbb{N}$, there exist $d \ge d_0$ and $(k_0, \dots, k_d)$ with $\vec{x} \in W^{(t)}(k_0, \dots, k_d)$ and $k_d \le h_t(d)$.
   - Diagonalizing $\{h_t : t \in \mathbb{N}^{<\omega}\}$ via an injective encoding $\mathrm{encodeList} : \mathbb{N}^{<\omega} \to \mathbb{N}$ gives a single function $g : \mathbb{N} \to \mathbb{N}$ satisfying $h_t(d) \le g(|t| + d)$ whenever $\mathrm{encodeList}(t) \le d$.
   - For any $r \ge 1$ and $\vec{x} \in X^r$, setting $t = (g(0), \dots, g(r - 2))$ and taking the least $m \le d$ with $k_m \le g(r - 1 + m)$ forces $(g(r - 1), \dots, g(r - 1 + m - 1)) \in \prod_{i < m} \{0, \dots, k_i - 1\}$, so $\vec{x}$ is covered by TWO's move at round $r - 1 + m$.
   - Thus TWO's play $\mathcal{F}_n = \{U_{(g(0), \dots, g(n-1)), i} : i \le g(n)\}$ is legal against $\sigma$, and $\mathcal{V} = \bigcup_{n \in \mathbb{N}} \mathcal{F}_n$ is a **countable** open $\omega$ cover of $X$. This resolves $\mathfrak{V} = \Omega$ (`problem_13_6_omega`).

4. **Automatic $\omega$ groupability for all-powers-Hurewicz spaces (`countable_omega_is_omegaGp`):**
   If every finite power $X^r$ ($r \ge 1$) is Hurewicz, then **every** countable open $\omega$ cover $\mathcal{V}$ of $X$ already belongs to $\Omega^{\mathrm{gp}}$:
   - Deduplicate the countable enumeration of $\mathcal{V}$ (every $\omega$ cover is infinite) to obtain a bijection $e : \mathbb{N} \to \mathcal{V}$.
   - For each $r \ge 1$ and $k \in \mathbb{N}$, the sets $\bigcup_{n=k}^{m} (e(n))^r$ ($m \ge k$) form an open cover of $X^r$. Applying Hurewicz on $X^r$ yields $m_r : \mathbb{N} \to \mathbb{N}$ such that every $\vec{x} \in X^r$ lies in $\bigcup_{n=k}^{m_r(k)} (e(n))^r$ for all sufficiently large $k$.
   - Diagonalizing $M(k) = \max(\{k\} \cup \{m_r(k) : 1 \le r \le k + 1\})$ and setting $b_0 = 0$, $b_{j+1} = M(b_j) + 1$ produces pairwise disjoint finite blocks $\mathcal{G}_j = \{e(n) : b_j \le n < b_{j+1}\}$ witnessing $\mathcal{V} \in \Omega^{\mathrm{gp}}$.
   - Combining Step 3 and Step 4 immediately resolves $\mathfrak{V} = \Omega^{\mathrm{gp}}$ (`problem_13_6_omegaGp`).

## 5. Formal Verification Summary

- **Formalization file:** `StrongSelectionGames.lean` (standalone pure Lean 4 `v4.36.0`, `Init` only, zero external imports, zero custom axioms, zero warnings).
- **Verification script:** `verify_all.py` (stdlib-only Python; runs hygiene checks, direct Lean 4 compilation, `#print axioms` audit on all 13 exported theorems, and independent computational checks).

### Exported Theorems & Axiom Audit

| Theorem | Axioms |
| :--- | :--- |
| `StrongSelectionGames.problem_13_6_omega` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.problem_13_6_omegaGp` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.problem_13_6_secondCountable_omega` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.problem_13_6_secondCountable_omegaGp` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.pow_menger_implies_two_wins_countable_omega` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.countable_omega_is_omegaGp` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.sfin_omega_implies_pow_menger` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.sfin_omegaGp_implies_pow_hurewicz` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.oneNoWinning_implies_sfin` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.secondCountable_pow_lindelof` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.pair_inj` | `[Quot.sound, propext]` |
| `StrongSelectionGames.encodeList_inj` | `[Classical.choice, Quot.sound, propext]` |
| `StrongSelectionGames.decodeList_encodeList` | `[Classical.choice, Quot.sound, propext]` |
