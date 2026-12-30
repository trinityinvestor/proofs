// Local demo: serves kappa addressed library pieces over HTTP on 127.0.0.1 only, and a client
// that streams them into the library stream session and prints verdicts as they arrive.
// usage: node demo/serve-demo.mjs <file.mm> [port]
import fs from "node:fs";
import http from "node:http";
import { buildLibraryObjects, generateLibraryStream } from "../lib/stream-format.mjs";
import { splitStatements, theoremLabels } from "../lib/mm-library.mjs";
import { LibraryStreamSession } from "../lib/library-stream.mjs";

const file = process.argv[2];
const port = Number(process.argv[3] || 0);
const src = new Uint8Array(fs.readFileSync(file));
const labels = theoremLabels(splitStatements(src).stmts);
const lib = buildLibraryObjects(src, labels);
const frames = [...generateLibraryStream(lib)];

const server = http.createServer((req, res) => {
  if (req.url === "/root") {
    res.writeHead(200, { "content-type": "text/plain" });
    res.end(lib.rootKappa + "\n");
    return;
  }
  if (req.url === "/stream") {
    res.writeHead(200, { "content-type": "application/octet-stream" });
    let i = 0;
    const send = () => {
      if (i >= frames.length) return void res.end();
      res.write(frames[i++]);
      setTimeout(send, 2); // pace pieces so verdicts can be seen arriving
    };
    send();
    return;
  }
  res.writeHead(404);
  res.end();
});

server.listen(port, "127.0.0.1", async () => {
  const addr = server.address();
  const base = "http://127.0.0.1:" + addr.port;
  console.log("serving " + file + " at " + base + " (" + frames.length + " frames), root " + lib.rootKappa);
  const t0 = Date.now();
  const rootKappa = (await (await fetch(base + "/root")).text()).trim();
  let shown = 0;
  const session = new LibraryStreamSession({
    rootKappa,
    onVerdict: (v) => {
      shown++;
      if (shown <= 5 || shown % 50 === 0) console.log(((Date.now() - t0) / 1000).toFixed(3) + " s  early: theorem " + v.index + " " + v.label + " " + v.verdict);
    },
  });
  const resp = await fetch(base + "/stream");
  let received = 0;
  for await (const chunk of resp.body) {
    received += chunk.length;
    session.feedBytes(new Uint8Array(chunk));
  }
  const res = await session.finish();
  console.log("received " + received + " bytes; library " + res.verdict + " (" + res.reason + "); final PROVEN " + res.proven + "; UNDECIDED " + res.undecided + "; REFUSED " + res.refused + "; source matches file kappa " + res.sourceMatchesFileKappa + "; first early verdict " + (res.firstVerdictMs ?? -1).toFixed(1) + " ms; total " + ((Date.now() - t0) / 1000).toFixed(3) + " s");
  server.close();
});
