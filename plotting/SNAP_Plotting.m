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

figure, set(gca,'fontsize',16);
hold on;
kindex = 1;

PlotKindex = [1,4,7,10];
Legends = cell(1,length(PlotKindex));
CM = jet(length(K));
for i = 1 : length(PlotKindex)		
	kindex = PlotKindex(i);
	k = K(kindex);
	plot(Common(kindex,:),'color',CM(kindex,:));
	Legends{i} = strcat('k = ',num2str(k));
end
ylim([0 1]);
grid on;

% 	title(strcat('Top-K, m = ', num2str(m)));
xlabel('\textbf{Number of Steps $t$}','Interpreter','latex','FontSize',16);
ylabel('$f_k(t)$','Interpreter','latex','FontSize',16);
legend(Legends, 'location', 'southeast')
set(gcf,'units','normalized','outerposition',[0 0 1 1]);


annotation('textarrow',[0.2,0.14],[0.7,0.908],'String','\textbf{increasing $k$}','Interpreter','latex','FontSize',16)

print -deps Fig3b.eps