%% Create an Erdos Renyi graph with N nodes and p = 0.5

fprintf('Generating the graph ...');
while(1)
	n = 4000;
	p = 50/4000;
	A = random_graph(n,p);
	if (isconnected(A))
		break;
	end
end
fprintf('done!\n');

%% Preprocessing :
fprintf('Preprocesing ...');
% Convert to symmetric boolean
A = sparse(A);
A(A~=0) = 1;
A = A + A';
A = (A ~= 0);

% Remove nodes with no connections
Degree = full(sum(A));
GoodNodes = (Degree ~= 0);
A = A(GoodNodes,GoodNodes);

% Get degree vector
Degree = full(sum(A));

% Get number of edges
m = sum(Degree)/2;
fprintf('done!\n');

%% Estimate True Conductances
fprintf('Getting true conductances ...');
G_true = EstimateG_true_sp(A, Degree,m);
fprintf('done!\n');

%%

fprintf('Walking randomly ...');
NumSteps = 1e6;
X = RandomWalk_sp(A, Degree, NumSteps+1);
fprintf('done!\n');

%%
fprintf('Running algorithm ...');
K = 5000:5000:50000;
[InfErrs, L2Errs, L1Errs, Common] = VisitProbMCMC(NumSteps, A, Degree, m, X, G_true, K);
fprintf('done!\n');

%% Save Data
fprintf('Saving data ...');
save('ErdosRenyiExpanderSimOut.mat');
fprintf('done!\n');