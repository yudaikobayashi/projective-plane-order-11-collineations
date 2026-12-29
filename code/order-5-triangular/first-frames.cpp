// q=5 triangular: 3-net of order 10 (lines through A,B,C) with sigma acting fixed-point-freely on rows, columns, symbols.
// cells: a,b in {0,1}, d=c-r in Z5 -> (e,w=s-r). row a: (b,d)->(e,w) bijective; column b: (a,-d... c-coord) (a,d)->(e,w-d) bijective.
#include <bits/stdc++.h>
using namespace std;typedef array<unsigned char,20> L; // index a*10+b*5+d , value e*5+w
int main(){vector<array<unsigned char,10>> P;array<unsigned char,10> p;iota(p.begin(),p.end(),0);
 // split: row a perm p of 10; column key for (b,d): e*5+(w-d)
 // for a row, column-signature: mask of keys in col b=0 and col b=1 (each 5 distinct keys); second row must have complementary masks
 map<pair<int,int>,vector<int>> by;do{int m[2]={0,0};bool ok=true;for(int i=0;i<10&&ok;i++){int b=i/5,d=i%5,e=p[i]/5,w=p[i]%5;int k=e*5+(w-d+5)%5;if(m[b]>>k&1)ok=false;m[b]|=1<<k;}if(ok){by[{m[0],m[1]}].push_back(P.size());P.push_back(p);}}while(next_permutation(p.begin(),p.end()));
 long long tot=0;for(auto&[k,v]:by){auto it=by.find({1023^k.first,1023^k.second});if(it!=by.end())tot+=(long long)v.size()*it->second.size();}
 printf("rows %zu frames %lld\n",P.size(),tot);fflush(stdout);
 vector<L> F;for(auto&[k,v]:by){auto it=by.find({1023^k.first,1023^k.second});if(it!=by.end())for(int x:v)for(int y:it->second){L l;for(int i=0;i<10;i++){l[i]=P[x][i];l[10+i]=P[y][i];}F.push_back(l);}}
 sort(F.begin(),F.end());vector<int> par(F.size());iota(par.begin(),par.end(),0);function<int(int)> fd=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};
 // triple representation: (a,r),(b,c),(e,s) set of 100 triples; generators act on triples
 typedef array<int,2> T;auto apply=[&](const L&l,auto g){L o;for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int d=0;d<5;d++){int v=l[a*10+b*5+d];array<T,3> t{T{a,0},T{b,d},T{v/5,v%5}};g(t);int r=t[0][1];int dd=(t[1][1]-r+5)%5,w=(t[2][1]-r+5)%5;o[t[0][0]*10+t[1][0]*5+dd]=t[2][0]*5+w;}return o;};
 vector<function<void(array<T,3>&)>> gs;
 for(int c=0;c<3;c++)for(int h=0;h<2;h++)gs.push_back([c,h](array<T,3>&t){if(t[c][0]==h)t[c][1]=(t[c][1]+1)%5;});
 for(int c=0;c<3;c++)gs.push_back([c](array<T,3>&t){t[c][0]^=1;});
 gs.push_back([](array<T,3>&t){for(auto&x:t)x[1]=x[1]*2%5;});gs.push_back([](array<T,3>&t){swap(t[0],t[1]);});gs.push_back([](array<T,3>&t){swap(t[1],t[2]);});
 for(size_t i=0;i<F.size();i++)for(auto&g:gs){L o=apply(F[i],g);auto it=lower_bound(F.begin(),F.end(),o);if(it==F.end()||*it!=o){puts("ERR");return 1;}int x=fd(i),y=fd(it-F.begin());if(x!=y)par[max(x,y)]=min(x,y);}
 map<int,int> sz;for(size_t i=0;i<F.size();i++)sz[fd(i)]++;printf("classes %zu\n",sz.size());FILE*f=fopen("first-frames.txt","w");for(auto&[r,c]:sz){for(int x:F[r])fprintf(f,"%d ",x);fprintf(f,"%d\n",c);}fclose(f);}
