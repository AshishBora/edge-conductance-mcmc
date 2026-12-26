function G_true = EstimateG_true_sp(A, Degree,m)

	N = size(A,1);
	L = spdiags(Degree(:),0,N,N) - A;
	L_inv = pinv(full(L));
	
	[row, col] = find(A);
	G_true = zeros(2*m,1);
	for i = 1 : 2*m
		n1 = row(i);
		n2 = col(i);
		G_true(i) = 1 / (L_inv(n1,n1) - L_inv(n1,n2) - L_inv(n2,n1) + L_inv(n2,n2));
	end
	
	G_true = sparse(row,col,G_true,N,N);
	
end