// Thin shell for Proofs. The LexLean model decides every verdict and conversion;
// this file only formats the user input into model requests and renders the model answers.
const { invoke } = globalThis.prism;
const { h } = globalThis.ui;

const form = document.getElementById('composer');
const input = document.getElementById('request');
const send = document.getElementById('send');
const thread = document.getElementById('thread');
const intro = document.getElementById('intro');
const back = document.getElementById('back');
const hint = document.getElementById('input-hint');
const checks = document.getElementById('checks');
let detailCount = 0;


function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return out;
}
function kappaOf(bytes) {
  return 'blake3:' + globalThis.blake3HexPage(bytes);
}
function u32be(n) {
  return new Uint8Array([(n >>> 24) & 255, (n >>> 16) & 255, (n >>> 8) & 255, n & 255]);
}
function concatBytes(parts) {
  let n = 0;
  for (const p of parts) n += p.length;
  const out = new Uint8Array(n);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}
function encodeRecord(rule, inputs, output) {
  const enc = new TextEncoder();
  const ruleBytes = enc.encode(rule);
  const out = typeof output === 'string' ? enc.encode(output) : output;
  const parts = [new Uint8Array([0x55, 0x4f, 0x52, 0x01]), u32be(ruleBytes.length), ruleBytes, u32be(inputs.length)];
  for (const k of inputs) parts.push(hexToBytes(k.slice(7)));
  parts.push(u32be(out.length), out);
  return concatBytes(parts);
}
function withKappas(detOut, checkerK) {
  const supplied = globalThis.suppliedChecker;
  if (!supplied || !globalThis.blake3HexPage) return detOut;
  const rulesK = kappaOf(hexToBytes(supplied.rulesClassicalHex));
  const verdict = (detOut.split('\n')[0] || '').trim();
  const m = /\nClaim object: ([0-9a-f]*)\nProof input: (truth table|derivation ([0-9a-f]*))\n/.exec(detOut);
  let claimK = null;
  let proofK = null;
  const lines = ['Checker kappa: ' + checkerK, 'Rules kappa: ' + rulesK];
  if (m) {
    claimK = kappaOf(hexToBytes(m[1]));
    lines.push('Claim kappa: ' + claimK);
    if (m[2] === 'truth table') {
      proofK = kappaOf(encodeRecord('uor/obj/proof/1', [claimK, rulesK], 'uor/proof/exhaustive-truth-table/1\nverdict: ' + verdict + '\n'));
    } else {
      const derivK = kappaOf(hexToBytes(m[3] || ''));
      proofK = kappaOf(encodeRecord('uor/obj/proof/1', [claimK, derivK, rulesK], 'uor/proof/hilbert-derivation/1\nverdict: ' + verdict + '\n'));
    }
    lines.push('Proof kappa: ' + proofK);
  }
  const vInputs = [checkerK, rulesK];
  if (claimK) vInputs.push(claimK);
  if (proofK) vInputs.push(proofK);
  const verdictK = kappaOf(encodeRecord('uor/obj/verdict/1', vInputs, 'uor/verdict/1\nverdict: ' + verdict + '\n'));
  lines.push('Verdict kappa: ' + verdictK);
  let shown = detOut;
  if (m) shown = shown.replace(/\nClaim object: [0-9a-f]*\nProof input: (truth table|derivation [0-9a-f]*)\n/, '\n' + lines.join('\n') + '\n');
  else if (shown.includes('\n\nDetails\n')) shown = shown.replace(/\nCheck mode: /, '\n' + lines.join('\n') + '\nCheck mode: ');
  if (claimK) {
    for (const label of ['Lean', 'Metamath', 'LexLean']) {
      shown = shown.replace(new RegExp('\\n' + label + ': (.*)'), (all, txt) => '\n' + label + ' projection of claim ' + claimK + ': ' + txt);
    }
  }
  return shown;
}

// The page hashes the holo that the server provides, including its decision sources and guest.
// A supplied record may have been written before this holo was built, so it is not used to identify the checker.
let pageCheckerPromise = null;
function checkerFromHolo(input) {
  const fail = (m) => { throw new Error('HOLO_INVALID: ' + m); };
  const parse = (b) => JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(b));
  const container = (b) => {
    if (b.length < 40 || ![0x55,0x4f,0x52,0x43,2,2,0,0].every((v,i) => b[i] === v)) fail('not a holo v6 container');
    let at = 8;
    const uleb = () => {
      let v = 0, scale = 1;
      for (let i = 0; i < 8; i++) {
        if (at >= b.length) fail('truncated header');
        const c = b[at++];
        v += (c & 127) * scale;
        if (!Number.isSafeInteger(v)) fail('length too large');
        if (c < 128) return v;
        scale *= 128;
      }
      return fail('bad length');
    };
    const count = uleb();
    if (count < 1 || count > 4097) fail('bad object count');
    const lengths = [];
    for (let i = 0; i < count; i++) lengths.push(uleb());
    const bodyLength = uleb();
    const end = b.length - 32;
    if (at + bodyLength !== end || lengths.reduce((a,x) => a+x,0) !== bodyLength) fail('bad body length');
    const seal = Array.from(b.subarray(end), v => v.toString(16).padStart(2,'0')).join('');
    if (kappaOf(b.subarray(0,end)) !== 'blake3:' + seal) fail('container seal does not match its bytes');
    const objects = [];
    for (const n of lengths) { objects.push(b.subarray(at,at+n)); at += n; }
    return objects;
  };
  const objects = container(input);
  const head = parse(objects[0]);
  if (head.schema !== 'prism/holo/6' || !Array.isArray(head.objects)) fail('bad header');
  const parts = new Map();
  let cursor = 1;
  for (const o of head.objects) {
    while (cursor < objects.length && !(objects[cursor].length === o.length && kappaOf(objects[cursor]) === o.kappa)) cursor++;
    if (cursor >= objects.length) fail(o.role + ' does not match its kappa');
    if (parts.has(o.role)) fail('duplicate ' + o.role);
    parts.set(o.role, objects[cursor++]);
  }
  if (!parts.has('guest') || !parts.has('sources')) fail('guest or sources missing');
  const src = container(parts.get('sources'));
  const index = parse(src[0]);
  if (index.schema !== 'prism/model-sources/1' || !Array.isArray(index.files) || index.files.length !== src.length - 1) fail('bad source index');
  const sources = new Map();
  index.files.forEach((f,i) => {
    const b = src[i+1];
    if (sources.has('app/' + f.path) || b.length !== f.length || kappaOf(b) !== f.kappa) fail('source does not match its kappa');
    sources.set('app/' + f.path,b);
  });
  const guest = parts.get('guest');
  if (head.layers?.[0]?.kappa !== kappaOf(guest)) fail('entry layer is not the guest');
  const paths = ['App','Codec','Descriptor','Kappa','PropLogic','StepVerify','Verdict','Foundation/Bytes','Foundation/View/Text/V1/Model'].map(n => 'app/src/' + n + '.lex.tex').sort();
  const lines = [
    'uor/checker/proof-tool-prism/1',
    'covers: the LexLean sources that decide every verdict, and the compiled guest made from them. The page is not covered, because it carries this record',
    'note: this manifest is computed outside the checker; the checker kappa is never written into the sources or the built holo',
    'sources: blake3 of the exact file bytes, byte length, path',
  ];
  const inputs = [];
  for (const rel of paths) {
    if (!sources.has(rel)) fail('missing source ' + rel);
    const b = sources.get(rel), k = kappaOf(b);
    lines.push(k + ' ' + b.length + ' ' + rel);
    inputs.push(k);
  }
  const guestK = kappaOf(guest);
  lines.push('artifacts: blake3, byte length, artifact');
  lines.push(guestK + ' ' + guest.length + ' guest (BLAKE3 of the guest bytes in the holo, equal to the kappa recorded in the header)');
  inputs.push(guestK);
  return kappaOf(encodeRecord('uor/obj/checker/1',inputs,lines.join('\n') + '\n'));
}
function pageChecker() {
  if (!pageCheckerPromise) {
    pageCheckerPromise = (async () => {
      const response = await fetch('/_hologram/app.holo', { cache: 'no-store' });
      if (!response.ok) throw new Error('the page could not read the running checker (' + response.status + ')');
      return checkerFromHolo(new Uint8Array(await response.arrayBuffer()));
    })();
    pageCheckerPromise.catch(() => { pageCheckerPromise = null; });
  }
  return pageCheckerPromise;
}

function buildAskCommand(raw, withDetails) {
  const t = raw.trim();
  if (t.startsWith('ask ') || t.startsWith('convert ')) return t;
  const det = withDetails ? '--details ' : '';
  if (t.startsWith('{"kind":"uor/node/1/verifiable"')) {
    return 'ask ' + det + '--verifiable ' + t;
  }
  if (t.includes(' --claim ') && t.startsWith('(')) {
    return 'ask ' + det + '--proof ' + t;
  }
  return 'ask ' + det + t;
}

function isProofInput(raw) {
  const t = raw.trim();
  return t.startsWith('(ax1 ') || t.startsWith('(ax2 ') || t.startsWith('(ax3 ') ||
    t.startsWith('(mp ') || t.startsWith('(dfBi ') || t.startsWith('(dfOr ') ||
    t.startsWith('(dfAn ') || t.startsWith('(hyp ');
}

function badgeVariant(verdict) {
  if (verdict === 'PROVEN') return 'success';
  if (verdict === 'REFUTED') return 'destructive';
  return 'secondary';
}

// The model decides the wrapper verdict. The page only hashes the canonical bytes the model prints.
function pageDetailCommand(cmd) {
  const t = cmd.trim();
  if (t.startsWith('ask --details ')) return t;
  if (t.startsWith('ask ')) return 'ask --details ' + t.slice(4);
  return 'ask --details ' + t;
}

async function finishPageRequest(cmd) {
  if (typeof cmd !== 'string') return invoke(cmd);
  // Oversized requests are refused by the model itself.
  if (new TextEncoder().encode(cmd).length > 16384) return invoke(cmd);
  if (cmd.startsWith('convert ')) return invoke(cmd);
  const detected = await invoke('is-wrapper ' + cmd);
  if (detected !== 'WRAPPER') {
    const plain = await invoke(cmd);
    if (plain.startsWith('PROOF_CHECKED\n')) return 'UNDECIDED' + plain.slice('PROOF_CHECKED'.length);
    if (cmd.includes('--verifiable')) throw new Error('UNDECIDED\nThe verifiable wrapper could not be read. This answer does not say whether your claim is true or false.');
    if (/ --(?:claim|proof)-kappa(?: |$)/.test(cmd)) throw new Error('UNDECIDED\nRefused: supplied --claim-kappa or --proof-kappa requires a verifiable wrapper. Use the form that starts with the saved wrapper.');
    return plain;
  }
  if (!globalThis.suppliedChecker || !globalThis.blake3HexPage) {
    return 'UNDECIDED\nRefused: this page cannot recompute the checker and content kappas.';
  }
  try { await pageChecker(); }
  catch (error) { return 'UNDECIDED' + String.fromCharCode(10) + 'Refused: this page cannot recompute the running checker kappa: ' + error.message; }
  const detailed = await invoke(pageDetailCommand(cmd));
  const m = /\nClaim object: ([0-9a-f]*)\nProof input: derivation ([0-9a-f]*)\n/.exec(detailed);
  const missing = '_'.repeat(71);
  const fields = [
    m ? kappaOf(hexToBytes(m[1])) : missing,
    m ? kappaOf(hexToBytes(m[2])) : missing,
    await pageChecker(),
    kappaOf(hexToBytes(globalThis.suppliedChecker.rulesClassicalHex)),
  ];
  const final = await invoke('finish-wrapper ' + fields.join(' ') + ' ' + cmd);
  if (final.startsWith('PROOF_CHECKED\n')) return 'UNDECIDED' + final.slice('PROOF_CHECKED'.length);
  return final;
}

async function runQuery(raw) {
  const text = raw.trim();
  if (send.disabled) return;
  if (!text) {
    hint.textContent = 'Enter a logic formula, such as p → p, or choose a sample.';
    input.setAttribute('aria-invalid', 'true');
    input.focus();
    return;
  }
  hint.textContent = '';
  input.removeAttribute('aria-invalid');
  intro.hidden = true;
  thread.hidden = false;
  back.hidden = false;
  back.disabled = true;
  input.value = '';
  send.disabled = true;
  send.setAttribute('aria-busy', 'true');

  thread.append(h('li', { slot: 'bubble', from: 'me', class: 'min-w-0 break-words whitespace-pre-wrap' }, text));
  const card = h('li', { slot: 'card', class: 'p-4 flex flex-col gap-3 w-full min-w-0 max-w-full break-words', 'data-pending': true }, 'Checking…');
  thread.append(card);

  try {
    const cmd = buildAskCommand(text, false);
    let out = await finishPageRequest(cmd);
    const lines = out.split('\n');
    const verdict = lines[0] || 'UNDECIDED';
    const paragraph = lines.slice(1).join(' ').trim() || out;

    detailCount += 1;
    const detailsId = 'details-' + detailCount;
    const header = h('div', { class: 'flex flex-wrap items-center justify-between gap-2' },
      h('span', { slot: 'badge', variant: badgeVariant(verdict) }, verdict),
      h('button', { slot: 'button', variant: 'ghost', size: 'sm', type: 'button', 'aria-expanded': 'false', 'aria-controls': detailsId }, 'Details')
    );
    const body = h('p', { class: 'text-sm text-pretty break-words min-w-0 max-w-full' }, paragraph);
    const detailsBox = h('pre', { id: detailsId, class: 'text-xs text-muted-foreground whitespace-pre-wrap break-words min-w-0 max-w-full', hidden: true }, '');
    const convertOut = h('pre', { class: 'text-xs whitespace-pre-wrap break-words min-w-0 max-w-full', hidden: true }, '');

    const detailsBtn = header.querySelector('button');
    let detailsLoaded = false;
    detailsBtn.addEventListener('click', async () => {
      try {
        if (!detailsLoaded) {
          const detailInput = buildAskCommand(text, true);
          const detOut = await finishPageRequest(detailInput.startsWith('convert ') ? detailInput : pageDetailCommand(detailInput));
          const idx = detOut.indexOf('\n\nDetails\n');
          let shown = detOut;
          try { shown = withKappas(detOut, await pageChecker()); } catch { /* Keep canonical details without claiming a checker kappa. */ }
          const at = shown.indexOf('\n\nDetails\n');
          detailsBox.textContent = at >= 0 ? shown.slice(at + 2) : shown;
          detailsLoaded = true;
        }
        detailsBox.hidden = !detailsBox.hidden;
        detailsBtn.setAttribute('aria-expanded', String(!detailsBox.hidden));
      } catch (error) {
        detailsBox.textContent = error.message;
        detailsBox.hidden = false;
        detailsBtn.setAttribute('aria-expanded', 'true');
      }
    });

    const proofMode = isProofInput(text);
    const formats = proofMode
      ? [['Lean proof', 'lean-proof'], ['Metamath proof', 'mm-proof'], ['LexLean proof', 'lex-proof']]
      : [['Lean', 'lean'], ['Metamath', 'mm'], ['LexLean', 'lex']];

    let conversionInput = text;
    if (proofMode && text.includes(' --claim ')) {
      conversionInput = text.slice(0, text.indexOf(' --claim '));
    } else if (text.startsWith('ask ')) {
      conversionInput = text.slice(4).replace(/^(?:--(?:details|verify)\s+)+/, '').trim();
    }

    const convertButtons = [];
    if (!text.startsWith('convert ') && (verdict === 'PROVEN' || verdict === 'REFUTED' || verdict === 'UNDECIDED')) {
      for (const [label, fmt] of formats) {
        let conv;
        try {
          conv = await invoke('convert ' + fmt + ' ' + conversionInput);
        } catch {
          continue;
        }
        if (!conv || conv.startsWith('Cannot convert this item') || conv.startsWith('use ask <claim> or convert ')) continue;
        const btn = h('button', { slot: 'button', variant: 'outline', size: 'sm', type: 'button' }, label);
        btn.addEventListener('click', () => {
          convertOut.textContent = label + ': ' + conv;
          convertOut.hidden = false;
        });
        convertButtons.push(btn);
      }
    }

    card.textContent = '';
    card.append(header, body);
    if (convertButtons.length > 0) {
      card.append(h('div', { class: 'flex flex-wrap items-center gap-2 pt-1' },
        h('span', { class: 'text-xs text-muted-foreground' }, 'Convert:'),
        ...convertButtons
      ));
    }
    card.append(convertOut, detailsBox);
  } catch (error) {
    card.textContent = error.message;
    card.toggleAttribute('data-failed', true);
  } finally {
    card.removeAttribute('data-pending');
    send.disabled = false;
    back.disabled = false;
    send.removeAttribute('aria-busy');
    input.focus();
  }
}

back.addEventListener('click', () => {
  if (send.disabled) return;
  intro.hidden = false;
  thread.hidden = true;
  thread.replaceChildren();
  back.hidden = true;
  hint.textContent = '';
  input.removeAttribute('aria-invalid');
  checks.scrollTop = 0;
  document.getElementById('intro-heading').focus({ preventScroll: true });
  intro.scrollIntoView({ block: 'start' });
});

input.addEventListener('input', () => {
  if (input.value.trim()) {
    hint.textContent = '';
    input.removeAttribute('aria-invalid');
  }
});

form.addEventListener('submit', (event) => {
  event.preventDefault();
  runQuery(input.value);
});

for (const btn of document.querySelectorAll('[data-sample]')) {
  btn.addEventListener('click', () => runQuery(btn.getAttribute('data-sample') || ''));
}
