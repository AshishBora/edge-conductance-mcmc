function X = RandomWalk_sp(A, Degree, NumSteps)

    % Build the adjacency list
    n = size(A,1);
    Adj = cell(1,n);
    for i = 1 : n
        Adj{i} = find(A(i,:));
    end

    % Initialize X vector which stores nodes in random walk
	X = zeros(1,NumSteps+1);

	% Sample the initial node at random from stationary distribution
	X(1) = RandomSample(Degree);
    
    for i = 1:NumSteps
		AdjNodes = Adj{X(i)};
		X(i+1) = AdjNodes(randi(Degree(X(i)),1));
    end

end