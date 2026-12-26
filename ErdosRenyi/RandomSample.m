function num = RandomSample(P)

	if (any(P<0))
		fprintf('Warning: Input distribution has negative values\n');
	end
	
	P = abs(P);
	P = P / sum(P);
	
	CDF = cumsum(P);
	r = rand;
	num = find(r <= CDF,1,'first');

end