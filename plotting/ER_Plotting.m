%% Plotting
ErrType = {'L1-norm of error per edge', 'L2-norm of error per edge', 'Inf-norm of error'};

%% Error Plot

figure, set(gca,'fontsize',16);
hold on
plot(L1Errs,'k');
% plot(L2Errs, 'r');
% plot(InfErrs, 'g');
grid on;
ylim([0,5])

% title(strcat('Convergence Plots'));
xlabel('\textbf{Number of Steps $t$}','Interpreter','latex','FontSize',16);
ylabel('$\epsilon(t)$','Interpreter','latex','FontSize',16);
% legend(ErrType);
set(gcf,'units','normalized','outerposition',[0 0 1 1]);
print -deps Fig1a.eps

%% Error*sqrt(N) Plot

figure, set(gca,'fontsize',16);
hold on
% plot(InfErrs(1,:) .* sqrt(1:NumSteps));
% plot(L2Errs .* sqrt(1:NumSteps), 'r');
plot(L1Errs .* sqrt(1:NumSteps), 'k');
grid on;

% title(strcat('Convergence Plots'));
xlabel('\textbf{Number of Steps $t$}','Interpreter','latex','FontSize',16);
ylabel('$\epsilon(t) \sqrt t$','Interpreter','latex','FontSize',16);
% legend(ErrType);
set(gcf,'units','normalized','outerposition',[0 0 1 1]);
print -deps Fig2.eps

%% Error*sqrt(N) Plot

figure, set(gca,'fontsize',16);
hold on
load('ErdosRenyi_1.mat');
Exmp1_Err = L1Errs .* sqrt(1:NumSteps);
davg1 = davg;
dmax1 = dmax;
m1 = m;

load('SNAP_1.mat')
Exmp2_Err = L1Errs .* sqrt(1:NumSteps);
davg2 = davg;
dmax2 = dmax;
m2 = m;

load('ErdosRenyi_Expander.mat');
Exmp3_Err = L1Errs .* sqrt(1:NumSteps);
davg3 = davg;
dmax3 = dmax;
m3 = m;

skip = 30000;
sel = 1:skip:length(Exmp1_Err);

plot(sel, Exmp1_Err(sel)/(sqrt(m1*davg1)), '-ko','MarkerFaceColor','k');
plot(sel, Exmp2_Err(sel)/(sqrt(m2*davg2)), '-kp','MarkerFaceColor','k');
plot(sel, Exmp3_Err(sel)/(sqrt(m3*davg3)), '-k^','MarkerFaceColor','k');
grid on;

% title(strcat('Convergence Plots'));
xlabel('\textbf{Number of Steps $t$}','Interpreter','latex','FontSize',16);
ylabel('$\epsilon(t) \sqrt{t / md_{avg}}$','Interpreter','latex','FontSize',16);
legend('Example 1', 'Example 2', 'Example 3', 'Location', 'East');
set(gcf,'units','normalized','outerposition',[0 0 1 1]);
print -deps Fig2_scaled.eps
%% Tau Plot
% 
% figure, set(gca,'fontsize',16);
% hold on
% plot(Taus(1,:));
% ylim([0 1]);
% 
% title(strcat('KTC Plot'));
% xlabel('No. of Steps');
% ylabel('Kendall Tau Corr of Edge Ranks');
% %legend(AlgName);
% set(gcf,'units','normalized','outerposition',[0 0 1 1]);

%% Common Top K Plot

for AlgNum = 1
    figure, set(gca,'fontsize',16);
    hold on;
    kindex = 1;
	
	PlotKindex = [1,4,7,10];
	Legends = cell(1,length(PlotKindex));
    CM = jet(length(K));
    for i = 1 : length(PlotKindex)		
		kindex = PlotKindex(i);
		k = K(kindex);
        plot(Common(kindex,:,AlgNum),'color',CM(kindex,:));
        Legends{i} = strcat('k=',num2str(k));
    end
    ylim([0 1]);
	grid on;

% 	title(strcat('Top-K, m = ', num2str(m)));
	xlabel('\textbf{Number of Steps $t$}','Interpreter','latex','FontSize',16);
    ylabel('$f_k(t)$','Interpreter','latex','FontSize',16);
	legend(Legends, 'location', 'southeast')
    set(gcf,'units','normalized','outerposition',[0 0 1 1]);

end

% annotation('textarrow',[0.4,0.35],[0.7,0.9],'String','\textbf{increasing $k$}','Interpreter','latex','FontSize',16)
annotation('textarrow',[0.47,0.35],[0.47,0.8],'String','\textbf{increasing $k$}','Interpreter','latex','FontSize',16)

print -deps Fig3.eps