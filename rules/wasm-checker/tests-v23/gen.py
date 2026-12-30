import random, sys, json
random.seed(23023)
def uleb(n):
    out=[]
    while True:
        b=n&127; n>>=7
        if n: out.append(b|128)
        else: out.append(b); return out
def sleb(n):
    out=[]
    while True:
        b=n&127; n>>=7
        if (n==0 and not b&64) or (n==-1 and b&64): out.append(b); return out
        out.append(b|128)
def sect(i,p): return [i]+uleb(len(p))+p
OPS={'add':0x6a,'sub':0x6b,'mul':0x6c,'and':0x71,'or':0x72}
# expr: ('c',n) ('v',i) ('bin',op,l,r) ('call',k,arg)
def ev(e,args,funcs,fuel=100000):
    if fuel<=0: raise RuntimeError('fuel')
    fuel-=1
    t=e[0]
    if t=='c': return e[1]
    if t=='v': return args[e[1]]
    if t=='bin':
        a=ev(e[2],args,funcs,fuel); b=ev(e[3],args,funcs,fuel)
        if e[1]=='add': return (a+b)&0xffffffff
        if e[1]=='sub': return (a-b)&0xffffffff
        if e[1]=='mul': return (a*b)&0xffffffff
        if e[1]=='and': return a&b
        if e[1]=='or': return a|b
    if t=='call':
        a=ev(e[2],args,funcs,fuel)
        return ev(funcs[e[1]][1],[a],funcs,fuel)
def comp(e):
    t=e[0]
    if t=='c':
        v=e[1]
        out=[0x41]
        for k in range(4):
            out.append(((v>>(7*k))&127)|128)
        out.append((v>>28)&15)
        return out
    if t=='v': return [0x20]+uleb(e[1]+1)
    if t=='bin':
        t1=e[3+0] if False else None
        raise Exception('use comp2')
    if t=='call': return [0x20,0x00]+comp(e[2])+[0x10]+uleb(e[1])

def scratch_need(e, base):
    # returns max local index used + 1 (0 if none) for checked add allocation
    t=e[0]
    if t in ('c','v'): return 0
    if t=='call': return scratch_need(e[2], base)
    if t=='bin':
        t1=base; t2=t1+1; t3=t2+1
        return max(t3+1, scratch_need(e[2], base), scratch_need(e[3], t1+1))

def comp2(e, base):
    t=e[0]
    if t=='c':
        v=e[1]; out=[0x41]
        for k in range(4): out.append(((v>>(7*k))&127)|128)
        out.append((v>>28)&15); return out
    if t=='v': return [0x20]+uleb(e[1]+1)
    if t=='call': return [0x20,0x00]+comp2(e[2], base)+[0x10]+uleb(e[1])
    if t=='bin':
        t1=base; t2=t1+1; t3=t2+1
        L=lambda i: [0x20]+uleb(i)
        S=lambda i: [0x21]+uleb(i)
        return comp2(e[2], base)+S(t1)+comp2(e[3], t1+1)+S(t2)+L(t1)+L(t2)+[0x6a]+S(t3)+L(t3)+L(t1)+[0x49]+[0x04,0x40,0x00,0x0b]+L(t3)

def annotate(e, base):
    t=e[0]
    if t in ('c','v'): return e
    if t=='call': return ('call',e[1],annotate(e[2],base))
    if t=='bin':
        t1=base; t2=t1+1; t3=t2+1
        return ('bin','add',annotate(e[2],base),annotate(e[3],t1+1),t1,t2,t3)
def expr_str(e):
    t=e[0]
    if t=='c': return 'U %d'%e[1]
    if t=='v': return 'V %d'%e[1]
    if t=='bin': return 'O %s %s %s'%({'add':'checkedAdd','sub':'checkedSub','mul':'checkedMul','and':'andBool','or':'orBool'}[e[1]],expr_str(e[2]),expr_str(e[3]))
    if t=='call': return 'CALL %d %s'%(e[1],expr_str(e[2]))
def cert_str(e):
    t=e[0]
    if t=='c': return 'CU'
    if t=='v': return 'CV'
    if t=='bin': return 'CA %d %d %d %s %s'%(e[4],e[5],e[6],cert_str(e[2]),cert_str(e[3]))
    if t=='call': return 'CC %d %s'%(e[1],cert_str(e[2]))
def gen_expr(np, maxk, depth):
    r=random.random()
    if depth<=0 or r<0.3:
        if np>0 and random.random()<0.5: return ('v',random.randrange(np))
        return ('c',random.randrange(0,50))
    if maxk>0 and r<0.55:
        return ('call',random.randrange(maxk),gen_expr(np,maxk,depth-1))
    return ('bin','add',gen_expr(np,maxk,depth-1),gen_expr(np,maxk,depth-1))
def module(funcs):
    # funcs: list of (np, body) helpers then entry
    n=len(funcs)
    types=[]
    for np,_ in funcs:
        wp=np+1
        types+= [0x60]+uleb(wp)+[0x7f]*wp+[0x01,0x7f]
    t=sect(1,uleb(n)+types)
    f=sect(3,uleb(n)+[i for i in range(n)])
    m=sect(5,[1,0,1])
    ex_payload=uleb(2)+uleb(1)+[0x66,0,n-1]+uleb(3)+[0x6d,0x65,0x6d,2,0]
    ex=sect(7,list(ex_payload))
    bodies=[]
    for np,body in funcs:
        base=1+np
        need=scratch_need(body, base)
        extra=max(0, need-(1+np))
        body=annotate(body, base)
        if extra==0: code=[0]+comp2(body, base)+[0x0b]
        else: code=[1]+uleb(extra)+[0x7f]+comp2(body, base)+[0x0b]
        bodies+=uleb(len(code))+code
    c=sect(10,uleb(n)+bodies)
    return bytes([0,0x61,0x73,0x6d,1,0,0,0]+t+f+m+ex+c).hex()
def case(nhelpers, depth, chain=False, recurse=None, evaluate=True):
    funcs=[]
    for k in range(nhelpers):
        maxk = k
        if chain: e = ('call',k-1,('v',0)) if k>0 else ('bin','add',('v',0),('c',1))
        else: e=gen_expr(1,maxk,depth)
        funcs.append((1,e))
    enp=random.randrange(0,3)
    if chain and nhelpers>0: eb=('call',nhelpers-1,('c',3) if enp==0 else ('v',0))
    else: eb=gen_expr(enp,nhelpers,depth)
    if recurse is not None:
        # recursion attempt: helper 0 calls index recurse
        funcs[0]=(1,('call',recurse,('v',0)))
    entry=(enp,eb)
    allf=funcs+[entry]
    args=[random.randrange(0,1000) for _ in range(enp)]
    res=ev(eb,args,allf) if evaluate else None
    return allf,args,res
def emit(f, allf, args, res, mutate=None):
    helpers=allf[:-1]; entry=allf[-1]
    hx=module(allf)
    if mutate: hx=mutate(hx)
    hs=' | '.join('%d u u %s'%(np,expr_str(b)) for np,b in helpers)
    hc=' | '.join(cert_str(annotate(b,1+np)) for np,b in helpers)
    es='%d %s u %s'%(entry[0],' '.join(['u']*entry[0]),expr_str(entry[1]))
    f.write('\t'.join([hs,hc,es,cert_str(annotate(entry[1],1+entry[0])),hx,','.join(map(str,args)),'V:%d'%res])+'\n')
def rej(f, allf, args):
    helpers=allf[:-1]; entry=allf[-1]
    hs=' | '.join('%d u u %s'%(np,expr_str(b)) for np,b in helpers)
    hc=' | '.join(cert_str(annotate(b,1+np)) for np,b in helpers)
    es='%d %s u %s'%(entry[0],' '.join(['u']*entry[0]),expr_str(entry[1]))
    f.write('\t'.join([hs,hc,es,cert_str(annotate(entry[1],1+entry[0])),module(allf),','.join(map(str,args)),'REJECT'])+'\n')

mode=sys.argv[1]
if mode=='random':
    with open('v23_random_10k.txt','w') as f:
        for i in range(10000):
            nh=random.randrange(1,5)
            emit(f,*case(nh,3))
elif mode=='edge':
    with open('v23_edge_1k.txt','w') as f:
        for i in range(500):
            nh=random.randrange(1,60)
            emit(f,*case(nh,2,chain=True))
            f.flush()
        for i in range(250):
            nh=random.randrange(1,4)
            allf,args,_=case(nh,2,recurse=0,evaluate=False)
            rej(f,allf,args); f.flush()
        for i in range(250):
            # mutual recursion: helper 0 calls helper 1, helper 1 calls helper 0
            nh=random.randrange(2,5)
            allf,args,_=case(nh,2,evaluate=False)
            allf[0]=(1,('call',1,('v',0)))
            allf[1]=(1,('call',0,('v',0)))
            rej(f,allf,args); f.flush()
