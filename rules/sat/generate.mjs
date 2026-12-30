// Generate every shipped SAT example. No external solver or external data is used.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const EXAMPLES = path.join(HERE, "examples");

export function dimacs(vars, clauses) {
  return "p cnf " + vars + " " + clauses.length + "\n" + clauses.map(c => [...c, 0].join(" ") + "\n").join("");
}

export function pigeonhole(holes) {
  const pigeons = holes + 1;
  const v = (p, h) => p * holes + h + 1;
  const clauses = [];
  for (let p = 0; p < pigeons; p++) clauses.push(Array.from({ length: holes }, (_, h) => v(p, h)));
  for (let h = 0; h < holes; h++) {
    for (let p = 0; p < pigeons; p++) {
      for (let q = p + 1; q < pigeons; q++) clauses.push([-v(p, h), -v(q, h)]);
    }
  }
  return { vars: pigeons * holes, clauses };
}

// Enumerate assignments and record each closed branch as a clause.
// Only for tiny formulas generated here; the result is checked by the runner.
export function enumerateProof(vars, clauses) {
  const steps = [];
  let nextId = clauses.length + 1;
  function add(clause, hints) {
    const id = nextId++;
    steps.push({ id, clause: [...clause], hints: [...hints] });
    return id;
  }
  function walk(assignment) {
    const blocking = assignment.map((value, i) => value ? -(i + 1) : i + 1);
    for (let c = 0; c < clauses.length; c++) {
      const clause = clauses[c];
      const falsified = clause.every(l => {
        const i = Math.abs(l) - 1;
        return i < assignment.length && assignment[i] !== (l > 0);
      });
      if (falsified) {
        // Remove literals that are not needed to describe this falsified clause.
        const keep = blocking.filter(l => clause.includes(l));
        return { id: add(keep, [c + 1]), clause: keep };
      }
    }
    if (assignment.length === vars) throw new Error("The formula is satisfiable.");
    const variable = assignment.length + 1;
    const yes = walk([...assignment, true]);
    const no = walk([...assignment, false]);

    // Combine the two children. Keep all literals needed by either child,
    // excluding the branching variable.
    const union = [];
    for (const l of [...yes.clause, ...no.clause]) {
      if (Math.abs(l) !== variable && !union.includes(l)) union.push(l);
    }
    if (!yes.clause.includes(-variable)) return yes;
    if (!no.clause.includes(variable)) return no;
    return { id: add(union, [yes.id, no.id]), clause: union };
  }
  const result = walk([]);
  if (result.clause.length !== 0) throw new Error("Generator did not derive the empty clause.");
  return steps;
}

export function textProof(steps) {
  return Buffer.from(steps.map(s => [s.id, ...s.clause, 0, ...s.hints, 0].join(" ") + "\n").join(""));
}

export function binaryProof(steps) {
  const out = [];
  function put(n) {
    do {
      const b = n & 127;
      n = Math.floor(n / 128);
      out.push(n > 0 ? b | 128 : b);
    } while (n > 0);
  }
  for (const s of steps) {
    out.push(97);
    put(2 * s.id);
    for (const l of s.clause) put(2 * Math.abs(l) + (l < 0 ? 1 : 0));
    out.push(0);
    for (const h of s.hints) put(2 * h);
    out.push(0);
  }
  return Buffer.from(out);
}

export function generateExamples() {
  const files = new Map();
  const tiny = [[1], [-1]];
  files.set("tiny.cnf", Buffer.from(dimacs(1, tiny)));
  files.set("tiny.lrat", textProof([{ id: 3, clause: [], hints: [1, 2] }]));
  files.set("tiny.blrat", binaryProof([{ id: 3, clause: [], hints: [1, 2] }]));

  const p = pigeonhole(2);
  const proof = enumerateProof(p.vars, p.clauses);
  files.set("pigeonhole.cnf", Buffer.from(dimacs(p.vars, p.clauses)));
  files.set("pigeonhole.lrat", textProof(proof));
  files.set("pigeonhole.blrat", binaryProof(proof));

  const p1 = pigeonhole(1);
  files.set("pigeonhole1.cnf", Buffer.from(dimacs(p1.vars, p1.clauses)));
  files.set("pigeonhole1.lrat", textProof(enumerateProof(p1.vars, p1.clauses)));

  files.set("satisfiable.cnf", Buffer.from(dimacs(2, [[1, 2], [-1, 2]])));
  files.set("satisfiable.model", Buffer.from("s SATISFIABLE\nv 1 2 0\n"));
  files.set("wrong.lrat", textProof([{ id: 3, clause: [], hints: [] }]));
  files.set("wrong.model", Buffer.from("v -1 -2 0\n"));
  return files;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  const check = args.includes("--check");
  const files = generateExamples();
  let failures = 0;
  if (!check) fs.mkdirSync(EXAMPLES, { recursive: true });
  for (const [name, bytes] of files) {
    const f = path.join(EXAMPLES, name);
    if (check) {
      if (!fs.existsSync(f) || !fs.readFileSync(f).equals(bytes)) {
        console.error("Generated example differs: " + name);
        failures++;
      }
    } else fs.writeFileSync(f, bytes);
  }
  if (failures) process.exit(1);
  console.log((check ? "Verified" : "Wrote") + " " + files.size + " generated examples.");
}
