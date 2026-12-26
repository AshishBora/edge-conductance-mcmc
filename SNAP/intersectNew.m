function c = intersectNew(a,b)

    % Determine if A and B are both row vectors.
    rowvec = isrow(a) && isrow(b);

    % Convert to columns
    a = a(:);
    b = b(:);

    % Find matching entries
    [sortuAuB,~] = sort([a;b]);
    indInterAB = sortuAuB(1:end-1)==sortuAuB(2:end);

    % Force the correct shape when indIcInterAB is 0.
    if isequal(indInterAB, 0)
        indInterAB = zeros(0,1);
    end

    % Find C.
    c = sortuAuB(indInterAB);

    % Find indices if needed.
    %         if nargout > 1
    %             indInterAB = find(indInterAB);
    %             ndx = indSortuAuB([indInterAB;indInterAB+1]);
    %             lenA = length(uA);
    %             logIndab = ndx > lenA;          % Find indices by index values in ndx.
    %             ia = ia(ndx(~logIndab));
    %             ib = ib(ndx(logIndab)-lenA);
    %         end

    % If A and B are both row vectors, return c as row vector.
    if rowvec
        c = c.';
    end
end