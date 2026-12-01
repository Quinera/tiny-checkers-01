# Checkers engine for make.fun tiny-checkers (MIT). Bitboards (35-bit
# ghost layout), negamax alpha-beta + TT, capture quiescence, a fixed node
# budget for the whole trial; never reads a clock.
import json,os,sys,urllib.request as U
E=os.environ['MAKEFUN_ENV_URL']
def post(p,b):return json.load(U.urlopen(U.Request(E+p,json.dumps(b).encode(),{'content-type':'application/json'})))
P=[9*(i//8)+5*(i//4%2)+i%4 for i in range(32)]
NM={p:'abcdefgh'[i%4*2+i//4%2]+str(i//4+1) for i,p in enumerate(P)}
V=sum(1<<p for p in P)
RK=[sum(1<<P[i] for i in range(4*r,4*r+4)) for r in range(8)]
CR=[RK[7],RK[0]]
JT={p:[(d,1<<p+d,p+2*d) for d in(4,5,-4,-5) if p+2*d>=0 and V>>p+2*d&1 and V>>p+d&1] for p in P}
def tab(w):
 # dense PST: digit per square, black's view; white mirrors (i -> 31-i)
 o=[]
 for s in(0,1):
  g={}
  for i,c in enumerate(w):g[c]=g.get(c,0)|1<<P[31-i if s else i]
  o.append([(m,int(c)*3)for c,m in g.items()if c>'0'])
 return o
MP=tab('34432222233334444554566678880000')
KP=tab('01111222123333443444233312221111')
KV=140
def J(p,kg,s,t,e,pa,cp,o):
 f=1
 for d,qb,r in JT[p]:
  if(kg or(d>0)==(s<1))and t&qb and e>>r&1:
   f=0
   if not kg and CR[s]>>r&1:o.append((pa[0],r,cp|qb,pa+(r,)))
   else:J(r,kg,s,t^qb,e,pa+(r,),cp|qb,o)
 if f and cp:o.append((pa[0],p,cp,pa))
def gen(u,t,k,s,lf=0):
 e=V&~(u|t);m=u&~k;q=u&k;o=[]
 if s:f=q;g=q|m
 else:f=q|m;g=q
 c=f&(t>>4&e>>8|t>>5&e>>10)|g&(t<<4&e<<8|t<<5&e<<10)
 if c:
  while c:
   b=c&-c;c^=b;p=b.bit_length()-1;J(p,k>>p&1,s,t,e|b,(p,),0,o)
  return o,1
 if lf:return 0,0
 for d,x in((4,f<<4&e),(5,f<<5&e),(-4,g>>4&e),(-5,g>>5&e)):
  while x:b=x&-x;x^=b;r=b.bit_length()-1;o.append((r-d,r,0,(r-d,r)))
 return o,0
def mk(u,t,k,s,mv):
 f,r,cp,_=mv;fb=1<<f;rb=1<<r
 k=(k^fb|rb if k&fb else k|rb&CR[s])&~cp
 return t&~cp,u^fb|rb,k,1-s
def ev(u,t,k,s):
 v=0
 for a,b,z in((u,t,s),(t,u,1-s)):
  m=a&~k;q=a&k;w=100*m.bit_count()+KV*q.bit_count()
  for x,y in MP[z]:w+=y*(m&x).bit_count()
  for x,y in KP[z]:w+=y*(q&x).bit_count()
  e=V&~(u|t);w+=2*((m>>4|m>>5 if z else m<<4|m<<5)&e).bit_count()
  v=w-v
 v=-v;n=(u|t).bit_count()
 return v+v*(24-n)//32
TT={};H=[0]*2600;C=0;LIM=0
class A(Exception):pass
def ab(u,t,k,s,n,d,a,b,pl):
 global C
 C+=1
 if C>LIM:raise A
 if n>=40:return 0
 ms,cp=gen(u,t,k,s,d<1)
 if ms==0:return ev(u,t,k,s)
 if not ms:return pl-30000
 key=(u,t,k,s,n);e=TT.get(key);hi=-1
 if e:
  ed,ef,ev_,hi=e
  if ed>=d and(ef==0 or ef==1 and ev_>=b or ef==2 and ev_<=a):return ev_
 o=range(len(ms))
 if d>1:o=sorted(o,key=lambda i:-H[s*1296+ms[i][0]*36+ms[i][1]])
 if hi+1:o=[hi]+[i for i in o if i!=hi]
 bs=-99999;bi=0;a0=a
 for i in o:
  mv=ms[i];v=-ab(*mk(u,t,k,s,mv),0 if cp else n+1,d-1,-b,-a,pl+1)
  if v>bs:
   bs=v;bi=i
   if v>a:
    a=v
    if a>=b:H[s*1296+mv[0]*36+mv[1]]+=d*d;break
 if len(TT)>700000:TT.clear()
 TT[key]=(d,1 if bs>=b else 2 if bs<=a0 else 0,bs,bi);return bs
BUD=12000000;used=0
def think(u,t,k,s,n,gl):
 global C,LIM,used
 ms,_=gen(u,t,k,s)
 if len(ms)<2:return ms[0]
 L=min(150000,max(3000,(BUD-used)//(gl*30)));C=0;bm=ms[0];r=(u,t,k,s,n)
 LIM=L if used<BUD else 1<<60
 try:
  for d in range(1,60 if used<BUD else 3):
   ab(*r,d,-99999,99999,0);bm=ms[TT[r][3]]
   if C>L//3:break
 except A:pass
 used+=C;return bm
while 1:
 g=post('/game',{})
 if g['status']=='done':break
 TT.clear()
 while g['status']=='your_move':
  ps,sd,nc=g['position'].split();s='bw'.index(sd);B=W=K=0
  for i,ch in enumerate(ps):
   if ch!='.':
    b=1<<P[i]
    if ch in'bB':B|=b
    else:W|=b
    if ch<'a':K|=b
  u,t=(B,W)if s<1 else(W,B)
  mv=think(u,t,K,s,int(nc),g['games']-g['game']+1)
  m=''.join(NM[p]for p in mv[3])
  if m not in g['legal_moves']:m=g['legal_moves'][0]
  g=post('/move',{'game':g['game'],'move':m})
 print(g['game'],g['outcome'],g['reason'],g['plies'],used,g['clock_left_ms'],file=sys.stderr)
