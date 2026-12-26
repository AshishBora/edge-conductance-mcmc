%% Load the SNAP graph
load('ca-GrQc_Preprocessed.mat');

%%
Degree = full(sum(A));
m = sum(Degree)/2;

%% Load the true Conductances
load('G_true__ca-GrQc.mat');

%%
NumSteps = 1e6;
% profile clear;
% profile on
X = RandomWalk_sp(A, Degree, NumSteps+1);
% profile off
% profile viewer

%% Run the algorithm

K = 500:500:6500;
[InfErrs, L2Errs, L1Errs, Common] = VisitProbMCMC(NumSteps, A, Degree, m, X, G_true, K);

%% Save Data
save('SNAPSimOut.mat');