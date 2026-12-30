// Expands compact large memory cases (column 8 = S:length:seed) into runner format (column 8 = memory hex).
import fs from 'fs';
const [,,inp,outp]=process.argv;
function memFromSeed(len,seed){ let s=seed>>>0; const out=Buffer.alloc(len); for(let i=0;i<len;i++){ s^=s<<13; s>>>=0; s^=s>>>17; s^=s<<5; s>>>=0; out[i]=s&255; } return out; }
const lines=fs.readFileSync(inp,'utf8').split('\n').filter(Boolean);
const out=lines.map(l=>{const p=l.split('\t'); const m=/^S:(\d+):(\d+)$/.exec(p[7]); if(!m) throw new Error('bad seed column'); p[7]=memFromSeed(Number(m[1]),Number(m[2])).toString('hex'); return p.slice(0,8).join('\t');});
fs.writeFileSync(outp,out.join('\n')+'\n');
