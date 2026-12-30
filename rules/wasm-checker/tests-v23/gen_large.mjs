import fs from 'fs';
let seed=23030; function rng(){ seed=(seed*1103515245+12345)>>>0; return seed/4294967296; }
const ri=(a,b)=>a+Math.floor(rng()*(b-a+1));
function uleb(n){const o=[];for(;;){const b=n&127;n>>>=7;if(n)o.push(b|128);else{o.push(b);return o;}}}
const sect=(i,p)=>[i,...uleb(p.length),...p];
function i32c(v){const o=[0x41];for(let k=0;k<4;k++)o.push(((v>>>(7*k))&127)|128);o.push((v>>>28)&15);return o;}
// typed generator
function gen(ty,np,envLen,maxk,depth){
  const leaf=()=>{ if(ty==='u32'){ const r=rng(); if(envLen>0&&r<0.4) return {t:'var',i:ri(0,envLen-1)}; if(r<0.55) return {t:'ml'}; return {t:'c',n:ri(0,40)}; } return rng()<0.5?{t:'b',v:rng()<0.5}:{t:'cmp',op:['lt','le','eq','ne'][ri(0,3)],l:gen('u32',np,envLen,maxk,0),r:gen('u32',np,envLen,maxk,0)}; };
  if(depth<=0||rng()<0.3) return leaf();
  const r=rng();
  if(ty==='bool'){ if(r<0.5) return {t:'cmp',op:['lt','le','eq','ne'][ri(0,3)],l:gen('u32',np,envLen,maxk,depth-1),r:gen('u32',np,envLen,maxk,depth-1)}; if(r<0.7) return {t:'not',e:gen('bool',np,envLen,maxk,depth-1)}; return leaf(); }
  if(maxk>0&&r<0.25) return {t:'call',k:ri(0,maxk-1),a:gen('u32',np,envLen,maxk,depth-1)};
  if(r<0.4) return {t:'add',l:gen('u32',np,envLen,maxk,depth-1),r:gen('u32',np,envLen,maxk,depth-1)};
  if(r<0.55) return {t:'lb',e:gen('u32',np,envLen,maxk,depth-1)};
  if(r<0.75) return {t:'loop',init:gen('u32',np,envLen,maxk,depth-1),fuel:{t:'c',n:ri(0,3)},cond:gen('bool',np,envLen+1,maxk,depth-1),step:gen('u32',np,envLen+1,maxk,depth-1)};
  if(r<0.85) return {t:'if',c:gen('bool',np,envLen,maxk,depth-1),a:gen('u32',np,envLen,maxk,depth-1),b:gen('u32',np,envLen,maxk,depth-1)};
  return {t:'let',r:gen('u32',np,envLen,maxk,depth-1),b:gen('u32',np,envLen+1,maxk,depth-1)};
}
function mld(e){ switch(e.t){ case 'let': return Math.max(mld(e.r),1+mld(e.b)); case 'if': return Math.max(mld(e.c),mld(e.a),mld(e.b)); case 'not': case 'lb': return mld(e.e); case 'add': case 'cmp': return Math.max(mld(e.l),mld(e.r)); case 'loop': return Math.max(mld(e.init),mld(e.fuel),1+mld(e.cond),1+mld(e.step)); case 'call': return mld(e.a); default: return 0; } }
function comp(e,envLen,sBase,st){
  const touch=i=>{ if(i+1>st.max) st.max=i+1; };
  const lg=i=>[0x20,...uleb(i)], ls=i=>[0x21,...uleb(i)];
  switch(e.t){
    case 'c': return {w:i32c(e.n),c:'CU'};
    case 'b': return {w:i32c(e.v?1:0),c:'CB'};
    case 'var': return {w:lg(e.i+1),c:'CV'};
    case 'ml': return {w:lg(0),c:'CML'};
    case 'lb': { const t1=sBase; touch(t1); const s=comp(e.e,envLen,sBase,st); return {w:[...s.w,...ls(t1),...lg(t1),...lg(0),0x4f,0x04,0x40,0x00,0x0b,...lg(t1),0x2d,0x00,0x00],c:`CLB ${t1} ${s.c}`}; }
    case 'loop': { const tF=sBase; touch(tF); const wi=comp(e.init,envLen,sBase,st), wf=comp(e.fuel,envLen,sBase,st), wc=comp(e.cond,envLen+1,tF+1,st), ws=comp(e.step,envLen+1,tF+1,st);
      const body=[...lg(tF),0x45,0x0d,0x01,...wc.w,0x45,0x0d,0x01,...ws.w,...ls(envLen+1),...lg(tF),...i32c(1),0x6b,...ls(tF),0x0c,0x00];
      return {w:[...wi.w,...wf.w,...ls(tF),...ls(envLen+1),0x02,0x40,0x03,0x40,...body,0x0b,0x0b,...lg(envLen+1)],c:`CFL ${tF} ${wi.c} ${wf.c} ${wc.c} ${ws.c}`}; }
    case 'let': { const r=comp(e.r,envLen,sBase,st), b=comp(e.b,envLen+1,sBase,st); return {w:[...r.w,...ls(envLen+1),...b.w],c:`CL ${r.c} ${b.c}`}; }
    case 'if': { const c=comp(e.c,envLen,sBase,st), a=comp(e.a,envLen,sBase,st), b=comp(e.b,envLen,sBase,st); return {w:[...c.w,0x04,0x7f,...a.w,0x05,...b.w,0x0b],c:`CI ${c.c} ${a.c} ${b.c}`}; }
    case 'not': { const s=comp(e.e,envLen,sBase,st); return {w:[...s.w,0x45],c:`CN ${s.c}`}; }
    case 'add': { const t1=sBase,t2=t1+1,t3=t2+1; touch(t3); const l=comp(e.l,envLen,sBase,st), r=comp(e.r,envLen,t1+1,st);
      return {w:[...l.w,...ls(t1),...r.w,...ls(t2),...lg(t1),...lg(t2),0x6a,...ls(t3),...lg(t3),...lg(t1),0x49,0x04,0x40,0x00,0x0b,...lg(t3)],c:`CA ${t1} ${t2} ${t3} ${l.c} ${r.c}`}; }
    case 'cmp': { const l=comp(e.l,envLen,sBase,st), r=comp(e.r,envLen,sBase,st); const op={lt:0x49,le:0x4d,eq:0x46,ne:0x47}[e.op]; return {w:[...l.w,...r.w,op],c:`CS ${l.c} ${r.c}`}; }
    case 'call': { const a=comp(e.a,envLen,sBase,st); return {w:[...lg(0),...a.w,0x10,...uleb(e.k)],c:`CC ${e.k} ${a.c}`}; }
  }
}
function ser(e){ switch(e.t){ case 'c': return 'U '+e.n; case 'b': return 'B '+(e.v?1:0); case 'var': return 'V '+e.i; case 'ml': return 'ML'; case 'lb': return 'LB '+ser(e.e); case 'loop': return 'FL '+ser(e.init)+' '+ser(e.fuel)+' '+ser(e.cond)+' '+ser(e.step); case 'let': return 'L '+ser(e.r)+' '+ser(e.b); case 'if': return 'I '+ser(e.c)+' '+ser(e.a)+' '+ser(e.b); case 'not': return 'N '+ser(e.e); case 'add': return 'O checkedAdd '+ser(e.l)+' '+ser(e.r); case 'cmp': return 'O '+{lt:'ltU32',le:'leU32',eq:'eqU32',ne:'neU32'}[e.op]+' '+ser(e.l)+' '+ser(e.r); case 'call': return 'CALL '+e.k+' '+ser(e.a); } }
function build(funcs){
  const n=funcs.length; let types=[];
  for(const f of funcs){const wp=f.np+1; types.push(0x60,...uleb(wp),...Array(wp).fill(0x7f),1,0x7f);}
  const t=sect(1,[...uleb(n),...types]);
  const fn=sect(3,[...uleb(n),...funcs.map((_,i)=>i)]);
  const m=sect(5,[1,0,1]);
  const ex=sect(7,[...uleb(2),1,0x66,0,n-1,...uleb(3),0x6d,0x65,0x6d,2,0]);
  let bodies=[];
  const certs=[];
  for(const f of funcs){
    const letLimit=1+f.np+mld(f.body);
    const st={max:letLimit};
    const r=comp(f.body,f.np,letLimit,st);
    const total=Math.max(st.max,letLimit);
    const extra=total-(1+f.np);
    const locals=extra===0?[0]:[1,...uleb(extra),0x7f];
    const code=[...locals,...r.w,0x0b];
    bodies.push(...uleb(code.length),...code);
    certs.push(r.c);
  }
  const c=sect(10,[...uleb(n),...bodies]);
  return {hex:Buffer.from([0,0x61,0x73,0x6d,1,0,0,0,...t,...fn,...m,...ex,...c]).toString('hex'),certs};
}

// ---- large memory cases ----
const C=n=>({t:'c',n});
const cases=[];
function add(name,funcs,args){ cases.push({name,funcs,args}); }
const lens=[65535,65536];
for(const len of lens){
  const pts=[['zero',0],['last',len-1],['past',len],['far',len+1000],['far2',2000000000]];
  for(const [pn,a] of pts){
    add(len+'_entry_'+pn,[{np:0,body:{t:'lb',e:C(a)}}],[]);
    add(len+'_helper_'+pn,[{np:1,body:{t:'lb',e:{t:'var',i:0}}},{np:0,body:{t:'call',k:0,a:C(a)}}],[]);
    add(len+'_helper_arg_'+pn,[{np:1,body:{t:'lb',e:{t:'var',i:0}}},{np:1,body:{t:'call',k:0,a:{t:'var',i:0}}}],[a]);
  }
  // loops over a few hundred bytes
  const loopSum=(start,cnt)=>({t:'loop',init:C(0),fuel:C(cnt),
    cond:{t:'b',v:true},
    step:{t:'add',l:{t:'var',i:0},r:{t:'lb',e:{t:'add',l:C(start),r:{t:'var',i:0}}}}});
  add(len+'_loop_entry_start',[{np:0,body:loopSum(0,300)}],[]);
  add(len+'_loop_entry_end',[{np:0,body:loopSum(len-300,300)}],[]);
  add(len+'_loop_entry_cross',[{np:0,body:loopSum(len-150,300)}],[]);
  add(len+'_loop_helper_end',[{np:1,body:loopSum(0,0) && {t:'loop',init:C(0),fuel:C(300),cond:{t:'b',v:true},step:{t:'add',l:{t:'var',i:1},r:{t:'lb',e:{t:'add',l:{t:'var',i:0},r:{t:'var',i:1}}}}}},{np:0,body:{t:'call',k:0,a:C(len-300)}}],[]);
  add(len+'_loop_helper_cross',[{np:1,body:{t:'loop',init:C(0),fuel:C(300),cond:{t:'b',v:true},step:{t:'add',l:{t:'var',i:1},r:{t:'lb',e:{t:'add',l:{t:'var',i:0},r:{t:'var',i:1}}}}}},{np:0,body:{t:'call',k:0,a:C(len-150)}}],[]);
  add(len+'_loop_calls_helper',[{np:1,body:{t:'lb',e:{t:'var',i:0}}},{np:0,body:{t:'loop',init:C(0),fuel:C(400),cond:{t:'b',v:true},step:{t:'add',l:{t:'var',i:0},r:{t:'call',k:0,a:{t:'add',l:C(len-400),r:{t:'var',i:0}}}}}}],[]);
  add(len+'_memlen',[{np:0,body:{t:'ml'}}],[]);
  // random mix with large addresses
  for(let j=0;j<80;j++){
    const a=ri(0,3)===0?ri(0,len+2000):ri(Math.max(0,len-50),len+50);
    const kind=j%4;
    if(kind===0) add(len+'_rand_entry_'+j,[{np:0,body:{t:'add',l:{t:'lb',e:C(a)},r:gen('u32',0,0,0,2)}}],[]);
    else if(kind===1) add(len+'_rand_helper_'+j,[{np:1,body:{t:'add',l:{t:'lb',e:{t:'var',i:0}},r:{t:'lb',e:C(ri(0,len-1))}}},{np:0,body:{t:'call',k:0,a:C(a)}}],[]);
    else if(kind===2) add(len+'_rand_loop_'+j,[{np:0,body:{t:'loop',init:C(0),fuel:C(ri(100,500)),cond:{t:'cmp',op:'lt',l:{t:'var',i:0},r:C(100000)},step:{t:'add',l:{t:'var',i:0},r:{t:'lb',e:{t:'add',l:C(Math.max(0,a-250)),r:{t:'var',i:0}}}}}}],[]);
    else add(len+'_rand_if_'+j,[{np:1,body:{t:'lb',e:{t:'var',i:0}}},{np:0,body:{t:'if',c:{t:'cmp',op:'lt',l:C(a),r:{t:'ml'}},a:{t:'call',k:0,a:C(a)},b:{t:'lb',e:C(len-1)}}}],[]);
  }
}
function memFromSeed(len,seed){ let s=seed>>>0; const out=Buffer.alloc(len); for(let i=0;i<len;i++){ s^=s<<13; s>>>=0; s^=s>>>17; s^=s<<5; s>>>=0; out[i]=s&255; } return out; }
async function run(hex,mem,args){
  try{ const inst=await WebAssembly.instantiate(await WebAssembly.compile(Buffer.from(hex,'hex')));
    try{ new Uint8Array(inst.exports.mem.buffer).set(mem,0); }catch(e){ return 'SETFAIL:'+e.constructor.name; }
    try{ return 'V:'+(inst.exports.f(mem.length,...args)>>>0); }catch(e){ if(e instanceof WebAssembly.RuntimeError) return 'T'; throw e; }
  }catch(e){ return 'INVALID:'+e.message; }
}
const compact=fs.createWriteStream('v23_largemem_compact.txt');
const expanded=fs.createWriteStream('v23_largemem_expanded.txt');
const over=fs.createWriteStream('v23_largemem_65537_expanded.txt');
const overC=fs.createWriteStream('v23_largemem_65537_compact.txt');
const stats={};
let idx=0;
for(const c of cases){
  const {hex,certs}=build(c.funcs);
  const nh=c.funcs.length-1;
  const hs=c.funcs.slice(0,nh).map(f=>`1 u u ${ser(f.body)}`).join(' | ');
  const hc=certs.slice(0,nh).join(' | ');
  const enp=c.funcs[nh].np;
  const es=`${enp} ${Array(enp).fill('u').join(' ')} u ${ser(c.funcs[nh].body)}`.replace(/\s+/g,' ');
  const len=Number(c.name.split('_')[0]);
  const seed=(0x9e3779b9 ^ (idx*2654435761))>>>0;
  const mem=memFromSeed(len,seed);
  const res=await run(hex,mem,c.args);
  stats[res.startsWith('V:')?'value':res]=(stats[res.startsWith('V:')?'value':res]||0)+1;
  const base=[hs,hc,es,certs[nh],hex,c.args.join(','),res];
  compact.write([...base,`S:${len}:${seed}`,c.name].join('\t')+'\n');
  expanded.write([...base,mem.toString('hex')].join('\t')+'\n');
  if(idx<12 || c.name.includes('loop')){
    const mem2=memFromSeed(65537,(seed^0x5555)>>>0);
    const r2=await run(hex,mem2,c.args);
    stats['65537:'+(r2.startsWith('V:')?'value':r2)]=(stats['65537:'+(r2.startsWith('V:')?'value':r2)]||0)+1;
    over.write([...base.slice(0,6),r2,mem2.toString('hex')].join('\t')+'\n');
    overC.write([...base.slice(0,6),r2,`S:65537:${(seed^0x5555)>>>0}`,c.name].join('\t')+'\n');
  }
  idx++;
}
compact.end(); expanded.end(); over.end(); overC.end();
console.log(JSON.stringify({cases:cases.length,stats}));
