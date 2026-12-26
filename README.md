# Edge Conductance Estimation Using MCMC

MATLAB code to reproduce the simulation experiments from:

> **Edge Conductance Estimation Using MCMC**  
> Ashish Bora, Vivek S. Borkar, Dinesh Garg, Rajesh Sundaresan  
> *54th Annual Allerton Conference on Communication, Control, and Computing (Allerton), 2016*  
> [[Paper]](https://ashishbora.github.io/assets/edge_conductance/paper.pdf) [[Slides]](https://ashishbora.github.io/assets/edge_conductance/presentation.pdf) [[Poster]](https://ashishbora.github.io/assets/edge_conductance/poster.pdf)

## Repository Structure

- `ErdosRenyi/` — Random-walk MCMC conductance estimation on Erdős–Rényi random graphs (`Main_ErdosRenyi.m`, `VisitProbMCMC.m`, `EstimateG_true_sp.m`, `RandomWalk_sp.m`, `random_graph.m`, `isconnected.m`, `RandomSample.m`, `intersectNew.m`).
- `SNAP/` — Random-walk MCMC conductance estimation on the preprocessed SNAP `ca-GrQc` collaboration network (`Main_SNAP.m`, `VisitProbMCMC.m`, `RandomWalk_sp.m`, `RandomSample.m`, `intersectNew.m`, `ca-GrQc_Preprocessed.mat`, `G_true__ca-GrQc.mat`).
- `plotting/` — Scripts to generate the convergence and top-$k$ edge-ranking plots from the paper (`ER_Plotting.m`, `SNAP_Plotting.m`).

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

Each script runs a $10^6$-step random walk via `VisitProbMCMC`, tracks $L_1$, $L_2$, $L_\infty$ conductance estimation errors and top-$k$ recovery fractions, and saves the workspace to a `.mat` file for plotting with the scripts in `plotting/`.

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
