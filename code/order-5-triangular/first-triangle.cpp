#include "first-gen.h"
int main(int c,char**v){int from=c>1?atoi(v[1]):0,to=c>2?atoi(v[2]):1<<30;const int q=5;G g;vector<int> s(133);for(int o=0;o<26;o++)for(int x=0;x<5;x++)s[o*5+x]=o*5+(x+1)%5;s[130]=130;s[131]=131;s[132]=132;g.init(133,q,12,s);
 FILE*f=fopen("first-frames.txt","r");double t0=clock();long long tot=0;for(int id=0;;id++){int F[20],w;for(int i=0;i<20;i++)if(fscanf(f,"%d",F+i)!=1){printf("DONE TOTAL sols %lld\n",tot);return 0;}if(fscanf(f,"%d",&w)!=1)return 1;if(id<from||id>=to)continue;
  g.reset();vector<vector<int>> base;auto fl=[&](vector<int> l){g.add(l,true);sort(l.begin(),l.end());base.push_back(l);};auto ol=[&](vector<int> l){if(!g.add(l)){puts("bad");exit(1);}for(int t=0;t<q;t++){auto z=l;sort(z.begin(),z.end());base.push_back(z);for(int&x:l)x=s[x];}};
  for(int k=0;k<3;k++){vector<int> l;for(int i=0;i<10;i++)l.push_back(100+10*k+i);for(int j=0;j<3;j++)if(j!=k)l.push_back(130+j);fl(l);}
  for(int h=0;h<2;h++){vector<int> A{130,100+h*5},B1{131,110+h*5},C{132,120+h*5};for(int o=0;o<20;o++){int a=o/10,b=o/5%2,d=o%5,e=F[o]/5,ww=F[o]%5;if(a==h)A.push_back(o*5);if(b==h)B1.push_back(o*5+(5-d)%5);if(e==h)C.push_back(o*5+(5-ww)%5);}ol(A);ol(B1);ol(C);}
  vector<vector<int>> C;long long nd=0;for(int a=0;a<2;a++){g.cands({100+a*5});nd+=g.nodes;C.insert(C.end(),g.out.begin(),g.out.end());}
  double t1=clock();g.complete(C);tot+=g.sols;int fail=0;for(auto&W:g.firstsol)fail+=desfail(g.lines(base,C,W),133,2000)>0;
  printf("%d size %d cand %zu nodes %lld (%.1fs) comp %lld depth %d sols %lld nonDes %d %.1fs\n",id,w,C.size(),nd,(t1-t0)/CLOCKS_PER_SEC,g.cn,g.maxd,g.sols,fail,(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);}
}
