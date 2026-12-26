function [InfErrs, L2Errs, L1Errs, Common] = VisitProbMCMC(NumSteps, A, Degree, m, X, G_true, K)

	% Bookkeeping for Plots
    % 	GHist = cell(1,NumSteps);

	[InfErrs, L2Errs, L1Errs]  = deal(zeros(1,NumSteps));
% 	Common1 = zeros(length(K), NumSteps);
	Common = zeros(length(K), NumSteps);

	n = size(A,1);
	Ni = zeros(n,1);
	[HatP, TildeP] = deal(spalloc(n,n,2*m));
	TrueList = G_true(A);
	[~, TrueRanking] = sort(TrueList, 'descend');
	
    for t = 1 : NumSteps
        if( mod(t,100) == 0)
            fprintf('VisitProbMCMC Iteration %d / %d \n', t, NumSteps);
        end
		i = X(t);
		AdjNodes = find(A(i,:));	
		for j = AdjNodes
			HatP(i,j) = (HatP(i,j)*Ni(i) + TildeP(i,j)) / (Ni(i) + 1);
			TildeP(i,j) = 0;
			TildeP(j,i) = 1;
		end
		Ni(i) = Ni(i) + 1;
		
		G = spdiags(Degree', 0, n, n) * HatP ;
		G = (G + G')/2 ;

        Err = abs(G - G_true);
		InfErrs(t) = max(Err(:));
		L2Errs(t) = sqrt(sum(sum( Err .^ 2 ) ) ) / sqrt(m);
		L1Errs(t) = sum(sum(Err)) / m;
		
		GList = G(A);
		[~, GRanking] = sort(GList,'descend');
        
%         k = K(1);
%         Common1(1,t) = length(intersect(TrueRanking(1:2*k), GRanking(1:2*k)));
% 
%         for kindex = 2 : length(K)
%             k = K(kindex);
%             kprev = K(kindex-1);
%             
%             temp1 = TrueRanking(1:2*kprev);
%             temp2 = TrueRanking(2*kprev+1:2*k);
%             temp3 = GRanking(1:2*kprev);
%             temp4 = GRanking(2*kprev+1:2*k);
%             
%             Common1(kindex,t) = Common1(kindex-1,t) + ...
%                                length(intersect(temp1, temp4)) + ...
%                                length(intersect(temp2, temp3)) + ...
%                                length(intersect(temp2, temp4));            
%         end
        
        kindex = 1;
        for k = K
			Common(kindex,t) = length(intersectNew(TrueRanking(1:2*k), GRanking(1:2*k)));
			kindex = kindex + 1;
        end
        
%         Tau(t) = corr(TrueList, GList,'type','Kendall');
		
    end
    
    Common = bsxfun(@rdivide, Common, 2*K');
	
% 	G = diag(Degree) * HatP ;
% 	G = (G + G')/2 ;
	
end