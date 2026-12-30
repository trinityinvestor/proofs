import fs from 'fs';
const file=process.argv[2];
const lines=fs.readFileSync(file,'utf8').split('\n').filter(Boolean);
let ok=0,bad=0,invalid=0,rejInvalid=0,rejValid=0,shown=0;
for (const line of lines){
  const p=line.split('\t');
  const bytes=Buffer.from(p[4],'hex');
  const mem=p[7]?Buffer.from(p[7],'hex'):Buffer.alloc(0);
  let r;
  try{
    const inst=await WebAssembly.instantiate(await WebAssembly.compile(bytes));
    const args=p[5]?p[5].split(',').map(Number):[];
    try{ new Uint8Array(inst.exports.mem.buffer).set(mem,0); r='V:'+(inst.exports.f(mem.length,...args)>>>0); }
    catch(e){ if(e instanceof WebAssembly.RuntimeError) r='T'; else throw e; }
  }catch(e){ r='INVALID'; }
  if(p[6]==='REJECT'){ if(r==='INVALID') rejInvalid++; else rejValid++; continue; }
  if(r==='INVALID'){ invalid++; if(shown++<3) console.log('invalid',line.slice(0,200)); continue; }
  if(r===p[6]) ok++; else { bad++; if(shown++<4) console.log('mismatch node',r,'expected',p[6],line.slice(0,200)); }
}
console.log(JSON.stringify({file,total:lines.length,ok,bad,invalid,rejectLinesInvalidWasm:rejInvalid,rejectLinesValidWasm:rejValid}));
