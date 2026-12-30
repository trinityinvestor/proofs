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
async function run(hex,mem,args){
  try{ const inst=await WebAssembly.instantiate(await WebAssembly.compile(Buffer.from(hex,'hex')));
    new Uint8Array(inst.exports.mem.buffer).set(mem,0);
    return 'V:'+(inst.exports.f(mem.length,...args)>>>0);
  }catch(e){ if(e instanceof WebAssembly.RuntimeError) return 'T'; return 'INVALID:'+e.message; }
}
const N=10000, out=fs.createWriteStream('v23_mixed_10k.txt');
const stats={call:0,loop:0,lb:0,loopcall:0,calleelb:0,invalid:0};
function has(e,p){ if(p(e)) return true; for(const k of ['l','r','e','a','b','c','init','fuel','cond','step']) if(e[k]&&typeof e[k]==='object'&&has(e[k],p)) return true; return false; }
const rows=[];
for(let i=0;i<N;i++){
  const nh=ri(1,3), funcs=[];
  for(let k=0;k<nh;k++){
    let body;
    if(k===0) body={t:'lb',e:{t:'var',i:0}}; // callee that loads bytes
    else body=gen('u32',1,1,k,3);
    funcs.push({np:1,body});
  }
  const enp=ri(0,2);
  let eb;
  if(i%2===0){ // loop that calls
    eb={t:'loop',init:gen('u32',enp,enp,nh,1),fuel:{t:'c',n:ri(0,3)},cond:gen('bool',enp,enp+1,nh,1),step:{t:'call',k:ri(0,nh-1),a:{t:'var',i:enp}}};
  } else eb=gen('u32',enp,enp,nh,3);
  funcs.push({np:enp,body:eb});
  const {hex,certs}=build(funcs);
  const mem=Array.from({length:ri(0,24)},()=>ri(0,255));
  const args=Array.from({length:enp},()=>ri(0,30));
  const res=await run(hex,mem,args);
  if(res.startsWith('INVALID')) stats.invalid++;
  const all=funcs.map(f=>f.body);
  if(all.some(b=>has(b,e=>e.t==='call'))) stats.call++;
  if(all.some(b=>has(b,e=>e.t==='loop'))) stats.loop++;
  if(all.some(b=>has(b,e=>e.t==='lb'||e.t==='ml'))) stats.lb++;
  if(all.some(b=>has(b,e=>e.t==='loop'&&(has(e.cond,x=>x.t==='call')||has(e.step,x=>x.t==='call'))))) stats.loopcall++;
  if(funcs.slice(0,nh).some(f=>has(f.body,e=>e.t==='lb'))) stats.calleelb++;
  const hs=funcs.slice(0,nh).map(f=>`1 u u ${ser(f.body)}`).join(' | ');
  const hc=certs.slice(0,nh).join(' | ');
  const es=`${enp} ${Array(enp).fill('u').join(' ')} u ${ser(eb)}`.replace(/\s+/g,' ');
  const line=[hs,hc,es,certs[nh],hex,args.join(','),res,Buffer.from(mem).toString('hex')].join('\t');
  rows.push(line);
  out.write(line+'\n');
}
out.end();
// altered versions
const alt=fs.createWriteStream('v23_mixed_altered_5k.txt');
let same=0; const kinds={};
for(let j=0;j<5000;j++){
  const p=rows[j*2].split('\t'); const orig=p[4];
  const b=Buffer.from(orig,'hex'); const k=j%5; let nb;
  if(k===0){ nb=Buffer.from(b); const x=ri(8,nb.length-1); nb[x]^=1<<ri(0,7); kinds.byte_flip=(kinds.byte_flip||0)+1; }
  else if(k===1){ nb=b.subarray(0,b.length-1); kinds.truncated=(kinds.truncated||0)+1; }
  else if(k===2){ nb=Buffer.concat([b,Buffer.from([0])]); kinds.appended=(kinds.appended||0)+1; }
  else if(k===3){ nb=Buffer.from(b); const pos=[]; for(let q=8;q<nb.length;q++) if(nb[q]===0x10) pos.push(q); if(pos.length){ nb[pos[ri(0,pos.length-1)]+1]=0x7f; } else nb[nb.length-1]^=0xff; kinds.call_retarget=(kinds.call_retarget||0)+1; }
  else { nb=Buffer.from(b); const x=ri(8,nb.length-1); nb[x]^=0xff; kinds.byte_xor_ff=(kinds.byte_xor_ff||0)+1; }
  const hx=nb.toString('hex');
  if(hx===orig) same++;
  p[4]=hx; p[6]='REJECT';
  alt.write(p.join('\t')+'\n');
}
alt.end();
console.log(JSON.stringify({stats,alteredSameAsOriginal:same,kinds}));
