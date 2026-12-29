# Edge Conductance Estimation Using MCMC

MATLAB simulation code and zero-dependency Lean 4 formalization for:

> **Edge Conductance Estimation Using MCMC**  
> Ashish Bora, Vivek S. Borkar, Dinesh Garg, Rajesh Sundaresan  
> *54th Annual Allerton Conference on Communication, Control, and Computing (Allerton), 2016*  
> [[Paper]](https://ashishbora.github.io/assets/edge_conductance/paper.pdf) [[Slides]](https://ashishbora.github.io/assets/edge_conductance/presentation.pdf) [[Poster]](https://ashishbora.github.io/assets/edge_conductance/poster.pdf)

## Repository Structure

- `ErdosRenyi/` — Random-walk MCMC conductance estimation on Erdős–Rényi random graphs (`Main_ErdosRenyi.m`, `VisitProbMCMC.m`, `EstimateG_true_sp.m`, `RandomWalk_sp.m`, `random_graph.m`, `isconnected.m`, `RandomSample.m`, `intersectNew.m`).
- `SNAP/` — Random-walk MCMC conductance estimation on the preprocessed SNAP `ca-GrQc` collaboration network (`Main_SNAP.m`, `VisitProbMCMC.m`, `RandomWalk_sp.m`, `RandomSample.m`, `intersectNew.m`, `ca-GrQc_Preprocessed.mat`, `G_true__ca-GrQc.mat`).
- `plotting/` — Scripts to generate the convergence and top-$`k`$ edge-ranking plots from the paper (`ER_Plotting.m`, `SNAP_Plotting.m`).
- `lean/` — Zero-dependency Lean 4 (`v4.23.0`) formalization of the paper's theoretical results ([`lean/README.md`](lean/README.md), [`lean/Statements.lean`](lean/Statements.lean)).

## Lean 4 Formalization

The [`lean/`](lean/) directory contains a self-contained, zero-dependency Lean 4 (`leanprover/lean4:v4.23.0`) formalization of the paper's theoretical results and cross-area extensions (9 library modules, 60 headline theorems, 0 `sorry`s, standard Lean axioms only):

- **Graph & Random Walk Foundations:** Handshaking lemma, stationary distribution $`\pi_i = d_i / (2m)`$, detailed balance, stationarity, average degree $`d_{\text{avg}}`$, total variation distance, and conductance identities (Eq. 1).
- **Algorithm `VisitBeforeReturn`:** Executable specification, exact running-average invariant (Eq. 4), and average/worst-case work and space complexity bounds ($`O(d_{\text{avg}} T)`$, $`O(d_{\max} T)`$, $`O(m \log T)`$).
- **Concentration & Main Guarantees:** Unconditional proof of Hoeffding's inequality from scratch, Lemma 3 (visit-count concentration from Paulin's Markov-chain McDiarmid bridge, Lemma 2), Lemma 4 ($`\widehat{p}_{ij}`$ concentration), **Theorem 1** (sample complexity & probabilistic guarantee), and **Corollaries 1–3** (effective-resistance relative error and union bound over all edges), plus a concrete $`K_3`$ non-vacuity witness.
- **Cross-Area Curvature–Conductance–Topology–MCMC Bridge (`CurvatureBridge.lean`):** Unconditional Ollivier–Ricci to Dirichlet effective conductance sandwich $`1 + \frac{D_{ij}}{2}\kappa_+(i,j) \le 1 + \frac{t_{ij}}{2} \le G_{ij} \le 1 + \frac{(d_i-1)(d_j-1)}{d_i+d_j-2}`$ (sharp on every $`K_n`$), Foster–Ollivier Betti-number curvature ceiling $`\min_e (D_e \kappa_+(e)) \le \frac{2\beta_1(G)}{n-1}`$, uniform spanning tree suppression, and quadratic $`L_{ij}^2 = (1 + \frac{D_{ij}}{2}\kappa_+(i,j))^2`$ sample-complexity reduction for curvature-clipped `VisitBeforeReturn`, with concrete $`K_4`$ non-vacuity witnesses.

To verify locally:

```bash
cd lean
lake build
lake env lean Statements.lean
```

See [`lean/README.md`](lean/README.md) for the full 1-to-1 paper-to-Lean mapping and [`lean/Statements.lean`](lean/Statements.lean) for all headline theorem signatures.

### Short Note on Lemma 4 (pp. 6–7)

Formalizing Appendix A surfaced three minor subtleties in the proof of Lemma 4:

1. **Integer counting step (p. 7):** The proof bounds the number of integers in $`[\lceil T(\pi_i - \epsilon)\rceil, \lfloor T(\pi_i + \epsilon)\rfloor]`$ by $`2\lceil \epsilon T \rceil`$, which can be off by 1 when both endpoints are integers (e.g., $`T\pi_i = 10, \epsilon T = 2`$ gives 5 integers vs. $`2\lceil 2\rceil = 4`$). Using the exact bound $`\lfloor T(\pi_i+\epsilon)\rfloor - \lceil T(\pi_i-\epsilon)\rceil + 1 \le 2\epsilon T + 1 \le 3\epsilon T < 4\epsilon T`$ for $`\epsilon T \ge 1`$ directly recovers the final factor $`8\epsilon T`$ (and relaxes $`T > 1/\epsilon`$ to $`T \ge 1/\epsilon`$).
2. **Typo in lower bound (p. 6):** "$`T(\pi_i - \epsilon) \ge \pi_i/2`$" omits the factor $`T`$; it should read $`T(\pi_i - \epsilon) \ge T\pi_i/2`$ (which is what p. 7 actually uses).
3. **First excursion from stationarity (pp. 2, 6):** Because `VisitBeforeReturn` starts at $`X_1 \sim \pi`$ with $`\widetilde{p}_{ij}`$ initialized to $`0`$, the very first recorded indicator $`\widetilde{p}_{ij}^1`$ before the first visit to $`i`$ is not identically distributed to $`\mathrm{Bernoulli}(p_{ij})`$, whereas subsequent excursions $`k \ge 2`$ are i.i.d. $`\mathrm{Bernoulli}(p_{ij})`$ by the strong Markov property.

**Impact:** None of these affect the stated results — the final Lemma 4 bound, Theorem 1, and Corollaries 1–3 hold verbatim as stated (and even for $`T \ge 1/\epsilon`$), as machine-checked in `lean/`.

## Running the Experiments

Open MATLAB, navigate into either `ErdosRenyi/` or `SNAP/`, and run the corresponding main script:

```matlab
% Erdős–Rényi experiment
cd ErdosRenyi
Main_ErdosRenyi

% SNAP ca-GrQc experiment
cd ../SNAP
Main_SNAP
```

Each script runs a $`10^6`$-step random walk via `VisitProbMCMC`, tracks $`L_1`$, $`L_2`$, $`L_\infty`$ conductance estimation errors and top-$`k`$ recovery fractions, and saves the workspace to a `.mat` file for plotting with the scripts in `plotting/`.

## Citation

```bibtex
@inproceedings{bora2016edge,
  title={Edge conductance estimation using {MCMC}},
  author={Bora, Ashish and Borkar, Vivek S and Garg, Dinesh and Sundaresan, Rajesh},
  booktitle={2016 54th Annual Allerton Conference on Communication, Control, and Computing (Allerton)},
  pages={202--209},
  year={2016},
  organization={IEEE}
}
```
