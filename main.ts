// Two-phase + pre-move Rubik's Cube solver. Zero dependencies, Node 22 erasable TypeScript, fully deterministic.
// Usage: main.ts [--verify-transitions | --tables-only]; reads $MAKEFUN_INPUT_DIR/<id>/cube.txt, writes $MAKEFUN_OUTPUT_DIR/<id>/solution.txt.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
type V3 = number[];
// ---- A. sticker geometry and cube encoding: Uint8Array(40) = cp[0..7] co[8..15] ep[16..27] eo[28..39]
const FACES = 'URFDLB';
const NORMALS: V3[] = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const RIGHTS: V3[] = [[1, 0, 0], [0, 0, -1], [1, 0, 0], [1, 0, 0], [0, 0, 1], [-1, 0, 0]];
const DOWNS: V3[] = [[0, 0, 1], [0, -1, 0], [0, -1, 0], [0, 0, -1], [0, -1, 0], [0, -1, 0]];
const dot = (a: V3, b: V3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a: V3, b: V3): V3 => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const keyOf = (p: V3, n: V3) => `${p}|${n}`;
const stP: V3[] = [], stN: V3[] = [], skey = new Map<string, number>();
for (let f = 0; f < 6; f++) for (let r = -1; r <= 1; r++) for (let c = -1; c <= 1; c++) {
  const n = NORMALS[f], p = [0, 1, 2].map((a) => n[a] + c * RIGHTS[f][a] + r * DOWNS[f][a]);
  skey.set(keyOf(p, n), stP.length); stP.push(p); stN.push(n);
}
const pieces = (k: number) => {
  const g = new Map<string, number[]>();
  stP.forEach((p, i) => { if (p.filter((x) => x !== 0).length === k) g.set(p.join(), [...(g.get(p.join()) ?? []), i]); });
  const list = [...g.values()].map((s) => ({ s, p: stP[s[0]] }));
  list.sort((a, b) => Math.abs(b.p[1]) - Math.abs(a.p[1]) || b.p[1] - a.p[1] || a.s[0] - b.s[0]);
  for (const { s } of list) {
    s.sort((a, b) => Math.abs(stN[b][1]) - Math.abs(stN[a][1]) || Math.abs(stN[b][2]) - Math.abs(stN[a][2]));
    if (k === 3 && dot(stN[s[0]], cross(stN[s[1]], stN[s[2]])) < 0) [s[1], s[2]] = [s[2], s[1]];
  }
  return list;
};
const CORN = pieces(3), EDGE = pieces(2);
const fOf = (i: number) => (i / 9) | 0;
const bits = (cols: number[]) => cols.reduce((a, x) => a | (1 << x), 0);
const cKey = new Map(CORN.map((c, j) => [bits(c.s.map(fOf)), j])), eKey = new Map(EDGE.map((e, j) => [bits(e.s.map(fOf)), j]));
function decode(text: string): Uint8Array {
  const col = [...text].map((ch) => FACES.indexOf(ch)), cb = new Uint8Array(40);
  CORN.forEach(({ s }, i) => { const c = s.map((x) => col[x]), j = cKey.get(bits(c))!; cb[i] = j; cb[8 + i] = c.indexOf(fOf(CORN[j].s[0])); });
  EDGE.forEach(({ s }, i) => { const c = s.map((x) => col[x]), j = eKey.get(bits(c))!; cb[16 + i] = j; cb[28 + i] = c.indexOf(fOf(EDGE[j].s[0])); });
  return cb;
}
function encode(cb: Uint8Array): string {
  const o: number[] = new Array(54);
  for (let f = 0; f < 6; f++) o[f * 9 + 4] = f;
  CORN.forEach(({ s }, i) => { for (let k = 0; k < 3; k++) o[s[k]] = fOf(CORN[cb[i]].s[(k - cb[8 + i] + 3) % 3]); });
  EDGE.forEach(({ s }, i) => { for (let k = 0; k < 2; k++) o[s[k]] = fOf(EDGE[cb[16 + i]].s[k ^ cb[28 + i]]); });
  return o.map((x) => FACES[x]).join('');
}
function multiplyInto(d: Uint8Array, a: Uint8Array, b: Uint8Array) {
  for (let i = 0; i < 8; i++) { const j = b[i]; d[i] = a[j]; d[8 + i] = (a[8 + j] + b[8 + i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = b[16 + i]; d[16 + i] = a[16 + j]; d[28 + i] = (a[28 + j] + b[28 + i]) & 1; }
}
const multiply = (a: Uint8Array, b: Uint8Array) => { const d = new Uint8Array(40); multiplyInto(d, a, b); return d; };
function inverse(a: Uint8Array) {
  const d = new Uint8Array(40);
  for (let i = 0; i < 8; i++) { d[a[i]] = i; d[8 + a[i]] = (3 - a[8 + i]) % 3; }
  for (let i = 0; i < 12; i++) { d[16 + a[16 + i]] = i; d[28 + a[16 + i]] = a[28 + i]; }
  return d;
}
const idc = () => { const c = new Uint8Array(40); for (let i = 0; i < 8; i++) c[i] = i; for (let i = 0; i < 12; i++) c[16 + i] = i; return c; };
const SOLVED = idc();
const moves: Uint8Array[] = []; // 18 face turns: face*3 + (0 cw, 1 half, 2 ccw)
for (let f = 0; f < 6; f++) {
  const n = NORMALS[f], t = Array.from({ length: 54 }, (_, i) => fOf(i));
  const rot = (v: V3): V3 => { const k = dot(n, v), c = cross(n, v); return [n[0] * k - c[0], n[1] * k - c[1], n[2] * k - c[2]]; };
  stP.forEach((p, i) => { if (dot(p, n) === 1) t[skey.get(keyOf(rot(p), rot(stN[i])))!] = fOf(i); });
  const m = decode(t.map((x) => FACES[x]).join('')), m2 = multiply(m, m);
  moves.push(m, m2, multiply(m2, m));
}
const edgeMove = new Uint8Array(18 * 12);
moves.forEach((m, i) => { for (let j = 0; j < 12; j++) edgeMove[i * 12 + j] = m[16 + j]; });
// ---- B. move subsets and commutation tables
const R18 = [...Array(18).keys()], LASTS = [0, 1, 2, 3, 4, 5, 6];
const isG1 = (m: number) => m % 3 === 1 || ((m / 3) | 0) % 3 === 0;
const p2moves = R18.filter(isG1);
const allowed = LASTS.map((l) => R18.filter((m) => l === 6 || ((m / 3 | 0) !== l && (m / 3 | 0) + 3 !== l)));
const allowedLast = allowed.map((a) => a.filter((m) => !isG1(m)));
const allowed2 = allowed.map((a) => a.filter(isG1).map((m) => p2moves.indexOf(m)));
const allowedPrev = LASTS.map((nf) => R18.filter((m) => (m / 3 | 0) !== nf && (m / 3 | 0) !== nf + 3));
const allowedPrevNonG1 = allowedPrev.map((a) => a.filter((m) => !isG1(m)));
// ---- C. coordinate move tables and phase-2 distance tables
const twOf = (c: Uint8Array) => { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + c[8 + i]; return t; };
const flOf = (c: Uint8Array) => { let f = 0; for (let i = 0; i < 11; i++) f |= c[28 + i] << i; return f; };
const mkOf = (c: Uint8Array) => { let m = 0; for (let i = 0; i < 12; i++) if (c[16 + i] >= 8) m |= 1 << i; return m; };
const pop = (x: number) => { let n = 0; for (; x; x &= x - 1) n++; return n; };
const masks: number[] = [], maskRank = new Int16Array(4096).fill(-1);
for (let m = 4095; m >= 0; m--) if (pop(m) === 4) { maskRank[m] = masks.length; masks.push(m); }
const GEN = [0, 3, 6, 9, 12, 15];
function coordTable(n: number, make: (x: number) => Uint8Array, read: (c: Uint8Array) => number) {
  const T = new Uint16Array(n * 18), t = new Uint8Array(40);
  for (let x = 0; x < n; x++) { const c = make(x); for (const g of GEN) { multiplyInto(t, c, moves[g]); T[x * 18 + g] = read(t); } }
  for (let x = 0; x < n; x++) for (let f = 0; f < 6; f++) {
    const b = T[T[x * 18 + f * 3] * 18 + f * 3]; T[x * 18 + f * 3 + 1] = b; T[x * 18 + f * 3 + 2] = T[b * 18 + f * 3];
  }
  return T;
}
const twistMove = coordTable(2187, (x) => {
  const c = idc(); let s = 0; for (let i = 0; i < 7; i++) { c[8 + i] = x % 3; s += x % 3; x = (x / 3) | 0; } c[15] = (3 - (s % 3)) % 3; return c;
}, twOf);
const flipMove = coordTable(2048, (x) => {
  const c = idc(); for (let i = 0; i < 11; i++) c[28 + i] = (x >> i) & 1; c[39] = pop(x) & 1; return c;
}, flOf);
const sliceMove = coordTable(495, (x) => {
  const c = idc(); let a = 0, b = 8; for (let i = 0; i < 12; i++) c[16 + i] = (masks[x] >> i) & 1 ? b++ : a++; return c;
}, (c) => maskRank[mkOf(c)]);
const twistMoveM = new Uint16Array(18 * 2187);
for (let t = 0; t < 2187; t++) for (let m = 0; m < 18; m++) twistMoveM[m * 2187 + t] = twistMove[t * 18 + m];
const rankOf = (a: ArrayLike<number>, off: number, n: number) => {
  let r = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (a[off + j] < a[off + i]) c++; r = r * (n - i) + c; }
  return r;
};
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320], dg = new Uint8Array(8);
function unrank(r: number, n: number, p: Uint8Array) {
  for (let i = n - 1; i >= 0; i--) { dg[i] = r % (n - i); r = (r / (n - i)) | 0; }
  let used = 0;
  for (let i = 0; i < n; i++) { let v = 0; for (let k = dg[i]; ; v++) if (!((used >> v) & 1) && k-- === 0) break; p[i] = v; used |= 1 << v; }
}
function permutationMoves(n: number, off: number, ms: number[], genIdx: number[]) {
  const N = FACT[n], K = ms.length, T = new Uint16Array(N * K), p = new Uint8Array(8), q = new Uint8Array(8), sub = off === 24 ? 8 : 0;
  for (let r = 0; r < N; r++) {
    unrank(r, n, p);
    for (const g of genIdx) { const mv = moves[ms[g]]; for (let i = 0; i < n; i++) q[i] = p[mv[off + i] - sub]; T[r * K + g] = rankOf(q, 0, n); }
  }
  for (let j = 0; j < K; j++) {
    if (genIdx.includes(j)) continue;
    const g = ms.indexOf(ms[j] - (ms[j] % 3)), pw = (ms[j] % 3) + 1;
    for (let r = 0; r < N; r++) { let x = r; for (let k = 0; k < pw; k++) x = T[x * K + g]; T[r * K + j] = x; }
  }
  return T;
}
const cpMove = permutationMoves(8, 0, R18, GEN);
const epMove = permutationMoves(8, 16, p2moves, [0, 3, 4, 5, 8, 9]);
const spMove = permutationMoves(4, 24, p2moves, [0, 3, 4, 5, 8, 9]);
function bfs(a: Uint16Array, aStride: number) { // exact phase-2 distances over (corner or UD-edge perm) x slice perm
  const D = new Uint8Array(40320 * 24).fill(255), q = new Int32Array(40320 * 24);
  let h = 0, t = 1; D[0] = 0;
  while (h < t) {
    const x = q[h++], c = (x / 24) | 0, s = x % 24;
    for (let j = 0; j < 10; j++) { const y = a[c * aStride + (aStride === 18 ? p2moves[j] : j)] * 24 + spMove[s * 10 + j]; if (D[y] === 255) { D[y] = D[x] + 1; q[t++] = y; } }
  }
  return D;
}
const cs = bfs(cpMove, 18), es = bfs(epMove, 10), cpMinDist = new Uint8Array(40320);
for (let c = 0; c < 40320; c++) { let m = 255; for (let s = 0; s < 24; s++) m = Math.min(m, cs[c * 24 + s]); cpMinDist[c] = m; }
// ---- D. 16-symmetry (D4h) 2-bit mod-3 flip-slice-twist pruning table
const MAX_D = 8, WORDS = 137;
const SYMS = Array.from({ length: 16 }, (_, k) => {
  const sw = k >> 3, x = k & 4 ? -1 : 1, y = k & 2 ? -1 : 1, z = k & 1 ? -1 : 1;
  const fn = (v: V3): V3 => [x * v[sw ? 2 : 0], y * v[1], z * v[sw ? 0 : 2]];
  const slot = (l: { p: V3 }[]) => l.map(({ p }) => l.findIndex((e) => e.p.join() === fn(p).join()));
  return { sw, fn, sign: x * y * z * (sw ? -1 : 1), cp: slot(CORN), ep: slot(EDGE) };
});
const compose = new Uint8Array(256), invSym = new Uint8Array(16);
for (let a = 0; a < 16; a++) for (let b = 0; b < 16; b++) {
  const q = SYMS[a].fn(SYMS[b].fn([1, 2, 3])).join(), k = SYMS.findIndex((s) => s.fn([1, 2, 3]).join() === q);
  compose[a * 16 + b] = k; if (k === 0) invSym[a] = b;
}
const sf = new Uint16Array(16 * 2048), ss = new Uint16Array(16 * 495), sc = new Uint16Array(16 * 495), st = new Uint16Array(16 * 2187);
SYMS.forEach((S, k) => {
  for (let f = 0; f < 2048; f++) { const full = f | ((pop(f) & 1) << 11); let o = 0; for (let i = 0; i < 12; i++) if ((full >> i) & 1) o |= 1 << S.ep[i]; sf[k * 2048 + f] = o & 2047; }
  for (let s = 0; s < 495; s++) {
    let nm = 0, cr = 0;
    for (let i = 0; i < 12; i++) {
      const b = (masks[s] >> i) & 1; if (b) nm |= 1 << S.ep[i];
      if (S.sw && ((i >= 8 ? 1 : 0) ^ b)) cr |= 1 << S.ep[i];
    }
    ss[k * 495 + s] = maskRank[nm]; sc[k * 495 + s] = cr & 2047;
  }
  for (let t = 0; t < 2187; t++) {
    const a: number[] = []; let x = t, sum = 0; for (let i = 0; i < 7; i++) { a.push(x % 3); sum += x % 3; x = (x / 3) | 0; } a.push((3 - (sum % 3)) % 3);
    const b: number[] = []; for (let i = 0; i < 8; i++) b[S.cp[i]] = (a[i] * S.sign + 3) % 3;
    let r = 0; for (let i = 6; i >= 0; i--) r = r * 3 + b[i]; st[k * 2187 + t] = r;
  }
});
const NR = 495 * 2048, classes = new Uint16Array(NR).fill(65535), symToCanon = new Uint8Array(NR), reps: number[] = [], stab: number[] = [];
for (let raw = 0; raw < NR; raw++) {
  if (classes[raw] !== 65535) continue;
  const c = reps.length, s = raw >> 11, f = raw & 2047; let sm = 0; reps.push(raw);
  for (let k = 0; k < 16; k++) {
    const r2 = (ss[k * 495 + s] << 11) | (sf[k * 2048 + f] ^ sc[k * 495 + s]);
    if (r2 === raw) sm |= 1 << k;
    if (classes[r2] === 65535) { classes[r2] = c; symToCanon[r2] = invSym[k]; }
  }
  stab.push(sm);
}
const nReps = reps.length, stabMask = Uint16Array.from(stab);
const pMove = new Uint32Array(nReps * 18);
for (let c = 0; c < nReps; c++) for (let m = 0; m < 18; m++) {
  const nr = (sliceMove[(reps[c] >> 11) * 18 + m] << 11) | flipMove[(reps[c] & 2047) * 18 + m];
  pMove[c * 18 + m] = (classes[nr] << 4) | symToCanon[nr];
}
const conj = new Uint8Array(16 * 18);
for (let k = 0; k < 16; k++) for (let m = 0; m < 18; m++) {
  const nn = SYMS[k].fn(NORMALS[(m / 3) | 0]).join(), f2 = NORMALS.findIndex((v) => v.join() === nn);
  const pw = m % 3; conj[k * 18 + m] = f2 * 3 + (SYMS[k].sign < 0 && pw !== 1 ? 2 - pw : pw);
}
const tab32 = new Uint32Array(nReps * WORDS).fill(0xffffffff), minClassDist = new Uint8Array(nReps).fill(MAX_D + 1);
const val = (c: number, t: number) => (tab32[c * WORDS + (t >> 4)] >>> ((t & 15) << 1)) & 3;
const setV = (c: number, t: number, v: number) => { const i = c * WORDS + (t >> 4), sh = (t & 15) << 1; tab32[i] = (tab32[i] & ~(3 << sh)) | (v << sh); };
function fill(c: number, t: number, v: number, d: number) {
  if (val(c, t) !== 3) return false;
  if (d < minClassDist[c]) minClassDist[c] = d;
  for (let s = stabMask[c]; s; s &= s - 1) setV(c, st[(31 - Math.clz32(s & -s)) * 2187 + t], v);
  return true;
}
fill(0, 0, 0, 0);
const qC = new Uint16Array(20000), qT = new Uint16Array(20000);
let qh = 0, qt = 1;
for (let d = 0; d < 5; d++) for (const end = qt; qh < end; qh++) {
  const c = qC[qh], t = qT[qh];
  for (let m = 0; m < 18; m++) {
    const pk = pMove[c * 18 + m], c2 = pk >>> 4, t2 = st[(pk & 15) * 2187 + twistMove[t * 18 + m]];
    if (fill(c2, t2, (d + 1) % 3, d + 1)) { if (qt >= 20000) throw new Error('queue'); qC[qt] = c2; qT[qt++] = t2; }
  }
}
const found1 = new Uint16Array(2187), PATTERNS = [0x00000000, 0x55555555, 0xaaaaaaaa];
for (let d = 5; d < MAX_D; d++) {
  for (let c = 0; c < nReps; c++) {
    if (minClassDist[c] > d) continue;
    let cnt = 0;
    for (let w = 0; w < WORDS; w++) {
      const x = tab32[c * WORDS + w] ^ PATTERNS[d % 3];
      let mm = ~(x | (x >>> 1)) & (w === WORDS - 1 ? 0x00155555 : 0x55555555);
      for (; mm; mm &= mm - 1) found1[cnt++] = w * 16 + ((31 - Math.clz32(mm & -mm)) >> 1);
    }
    for (let m = 0; m < 18; m++) {
      const pk = pMove[c * 18 + m], c2 = pk >>> 4, so = (pk & 15) * 2187, mo = m * 2187;
      for (let q = 0; q < cnt; q++) fill(c2, st[so + twistMoveM[mo + found1[q]]], (d + 1) % 3, d + 1);
    }
  }
}
const nextH = new Uint8Array((MAX_D + 2) * 4);
for (let h = 0; h <= MAX_D + 1; h++) for (let v = 0; v < 4; v++) {
  const r = (v - (h % 3) + 3) % 3;
  nextH[h * 4 + v] = v === 3 ? MAX_D + 1 : h === MAX_D + 1 ? MAX_D : r === 0 ? h : r === 1 ? Math.min(h + 1, MAX_D + 1) : h - 1;
}
function rootH(c: number, t: number) { // exact distance if <= MAX_D (downhill walk), else MAX_D + 1
  let v = val(c, t), n = 0;
  if (v === 3) return MAX_D + 1;
  while (c !== 0 || t !== 0) {
    const w = (v + 2) % 3; let moved = false;
    for (let m = 0; m < 18 && !moved; m++) {
      const pk = pMove[c * 18 + m], c2 = pk >>> 4, t2 = st[(pk & 15) * 2187 + twistMove[t * 18 + m]];
      if (val(c2, t2) === w) { c = c2; t = t2; v = w; n++; moved = true; }
    }
    if (!moved) throw new Error('rootH');
  }
  return n;
}
const D1_CLASS = classes[(sliceMove[3] << 11) | flipMove[3]], isD1Twist = new Uint8Array(2187);
for (const m of R18.filter((m) => !isG1(m))) {
  const pk = pMove[m], t2 = st[(pk & 15) * 2187 + twistMove[m]];
  if (pk >>> 4 === D1_CLASS) for (let s = stabMask[D1_CLASS]; s; s &= s - 1) isD1Twist[st[(31 - Math.clz32(s & -s)) * 2187 + t2]] = 1;
}
if (process.argv.includes('--verify-transitions')) {
  let cl = 0, tw = 0, sy = 0, h = 0, x = 1;
  for (let i = 0; i < 100000; i++) {
    x = (Math.imul(x, 1664525) + 1013904223) >>> 0;
    const cm = conj[sy * 18 + ((x >>> 8) % 18)], pk = pMove[cl * 18 + cm];
    tw = st[(pk & 15) * 2187 + twistMove[tw * 18 + cm]]; sy = compose[(pk & 15) * 16 + sy]; cl = pk >>> 4;
    h = nextH[h * 4 + val(cl, tw)];
    if (h !== rootH(cl, tw) || minClassDist[cl] > h || (h === 1 && !(cl === D1_CLASS && isD1Twist[tw]))) throw new Error(`transition mismatch at ${i}`);
  }
  console.log(`100000 canonical transitions verified (${nReps} classes, depth-1 class ${D1_CLASS})`);
}
if (process.argv.includes('--verify-transitions') || process.argv.includes('--tables-only')) {
  if (process.argv.includes('--tables-only')) console.log(`tables ready: ${nReps} classes`);
  process.exit(0);
}
// ---- E. six base views, pre-move walk, phase-1/phase-2 search, global scheduler
const rotate = (v: V3): V3 => [v[2], v[0], v[1]];
const faceRot = NORMALS.map((n) => NORMALS.findIndex((v) => v.join() === rotate(n).join()));
const backFace = [0, 1, 2].map((axis) => { const b: number[] = []; for (let f = 0; f < 6; f++) { let g = f; for (let a = 0; a < axis; a++) g = faceRot[g]; b[g] = f; } return b; });
function view(text: string, axis: number) {
  let t = [...text].map((ch) => FACES.indexOf(ch));
  for (let a = 0; a < axis; a++) { const o: number[] = []; stP.forEach((p, i) => { o[skey.get(keyOf(rotate(p), rotate(stN[i])))!] = faceRot[t[i]]; }); t = o; }
  return decode(t.map((x) => FACES[x]).join(''));
}
const MIN_BOUND_PRE = [0, 1, 2, 7, 10, 12], JOBS: number[][] = [];
let PASS1_END = 0;
for (let bound = 0; bound <= 14; bound++) {
  if (bound === 13) PASS1_END = JOBS.length;
  const pls = bound <= 12 ? Array.from({ length: Math.min(5, bound) + 1 }, (_, i) => Math.min(5, bound) - i) : bound === 13 ? [0, 4, 3, 2, 1, 5] : [0, 4, 3, 2, 1];
  for (const pl of pls) {
    if (bound <= 12 && (bound < MIN_BOUND_PRE[pl] || (pl > 0 && bound - pl > 11))) continue;
    const d = bound - pl, dMin = bound <= 12 && bound === MIN_BOUND_PRE[pl] ? 0 : d;
    for (let vi = 0; vi < 6; vi++) JOBS.push([bound, pl, vi, dMin, d]);
  }
}
const GLOBAL_BUDGET = 20_000_000, STOP_BEST = 16, SLICE_CAP = 500_000, PASS1_CAP = 1_200_000;
let nodes = 0, limit = 0, stopped = false, best = 99, preLen = 0, maxCancel = 0, leafLimit = 0, vi = 0, cur: any = null;
let rootCube = SOLVED, curView = SOLVED;
const path = new Uint8Array(40), tail = new Uint8Array(40), preMoves = new Uint8Array(8);
const SB = Array.from({ length: 8 }, () => new Uint8Array(40)), eA = new Uint8Array(12), eB = new Uint8Array(12);
const axisOf = (m: number) => ((m / 3) | 0) % 3;
function found(level: number, d2: number) {
  const out: number[] = [];
  for (const m of [...path.subarray(0, level), ...tail.subarray(0, d2), ...preMoves.subarray(0, preLen)]) {
    const f = (m / 3) | 0; let pw = (m % 3) + 1;
    for (let j = out.length - 1; j >= 0 && axisOf(out[j]) === axisOf(m); j--) if (((out[j] / 3) | 0) === f) { pw += (out[j] % 3) + 1; out.splice(j, 1); break; }
    if (pw % 4) out.push(f * 3 + (pw % 4) - 1);
  }
  if (out.length >= best) return;
  let seq = out.map((m) => (vi >= 3 ? m - (m % 3) + 2 - (m % 3) : m));
  if (vi >= 3) seq.reverse();
  seq = seq.map((m) => backFace[vi % 3][(m / 3) | 0] * 3 + (m % 3));
  let a = cur.orig.slice(), b = new Uint8Array(40);
  for (const m of seq) { multiplyInto(b, a, moves[m]); [a, b] = [b, a]; }
  if (a.some((x: number, i: number) => x !== SOLVED[i])) return;
  best = out.length; cur.best = best; cur.answer = seq.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
}
function search2(depth: number, left: number, c: number, e: number, s: number, last: number, level: number): boolean {
  if (++nodes > limit || nodes > leafLimit) return false;
  if (left === 0) { if (c === 0 && e === 0 && s === 0) { found(level, depth); return true; } return false; }
  for (const j of allowed2[last]) {
    const mv = p2moves[j], nc = cpMove[c * 18 + mv], ns = spMove[s * 10 + j];
    if (cs[nc * 24 + ns] >= left) continue;
    const ne = epMove[e * 10 + j];
    if (es[ne * 24 + ns] >= left) continue;
    tail[depth] = mv;
    if (left === 1) { nodes++; found(level, depth + 1); return true; }
    if (search2(depth + 1, left - 1, nc, ne, ns, (mv / 3) | 0, level)) return true;
  }
  return false;
}
function finish(level: number, c: number, last: number, mx: number) {
  let a = eA, b = eB;
  for (let i = 0; i < 12; i++) a[i] = rootCube[16 + i];
  for (let l = 0; l < level; l++) { const o = path[l] * 12; for (let i = 0; i < 12; i++) b[i] = a[edgeMove[o + i]]; [a, b] = [b, a]; }
  const s = rankOf(a, 8, 4);
  if (cs[c * 24 + s] > mx) return;
  const e = rankOf(a, 0, 8), h = Math.max(cs[c * 24 + s], es[e * 24 + s]);
  if (h > mx) return;
  leafLimit = nodes + 3000;
  for (let d = h; d <= mx && nodes < leafLimit; d++) if (search2(0, d, c, e, s, last, level)) break;
  if (nodes > limit) stopped = true;
}
function search1(level: number, left: number, cl: number, t: number, sy: number, c: number, h: number, last: number) {
  if (++nodes > limit) { stopped = true; return; }
  if (best <= STOP_BEST || level + left + preLen - maxCancel >= best) return;
  if (left === 0) {
    const mx = Math.min(best - 1 - level - preLen + maxCancel, 12);
    if (t === 0 && cl === 0 && mx >= 0 && cpMinDist[c] <= mx) finish(level, c, last, mx);
    return;
  }
  const l1 = left - 1;
  for (const m of left === 1 ? allowedLast[last] : allowed[last]) {
    const cm = conj[sy * 18 + m], pk = pMove[cl * 18 + cm], ncl = pk >>> 4;
    if (l1 === 0 ? ncl !== 0 : l1 === 1 ? ncl !== D1_CLASS : minClassDist[ncl] > l1) continue;
    const nt = st[(pk & 15) * 2187 + twistMove[t * 18 + cm]];
    let nh = 0;
    if (l1 === 0) { if (nt !== 0) continue; }
    else if (l1 === 1) { if (!isD1Twist[nt]) continue; }
    else { nh = nextH[h * 4 + val(ncl, nt)]; if (nh > l1) continue; }
    const nc = cpMove[c * 18 + m];
    path[level] = m;
    if (l1 === 0) {
      const mx1 = Math.min(best - 1 - (level + 1) - preLen + maxCancel, 12);
      if (mx1 >= 0 && cpMinDist[nc] <= mx1) finish(level + 1, nc, (m / 3) | 0, mx1);
    } else search1(level + 1, l1, ncl, nt, compose[(pk & 15) * 16 + sy], nc, nh, (m / 3) | 0);
    if (stopped) return;
  }
}
function runRoot(cube: Uint8Array, cl: number, tw: number, sy: number, h0: number, d0: number, d1: number) {
  if (best <= STOP_BEST) return;
  rootCube = cube; const c = rankOf(cube, 0, 8);
  for (let d = d0; d <= d1 && !stopped; d++) { if (d + preLen - maxCancel >= best) break; search1(0, d, cl, tw, sy, c, h0, 6); }
}
function walk(idx: number, nextFace: number, dMin: number, dMax: number) {
  const src = idx + 1 === preLen ? curView : SB[idx + 1];
  for (const m of idx === 0 ? allowedPrevNonG1[nextFace] : allowedPrev[nextFace]) {
    if (stopped || best <= STOP_BEST) return;
    const mv = moves[m]; preMoves[idx] = m;
    if (idx > 0) { multiplyInto(SB[idx], mv, src); walk(idx - 1, (m / 3) | 0, dMin, dMax); continue; }
    let mask = 0, flip = 0, t = 0;
    for (let i = 0; i < 12; i++) { const q = src[16 + i]; if (mv[16 + q] >= 8) mask |= 1 << i; if (i < 11) flip |= ((mv[28 + q] + src[28 + i]) & 1) << i; }
    const raw = (maskRank[mask] << 11) | flip, cl = classes[raw];
    if (minClassDist[cl] > dMax) continue;
    for (let i = 6; i >= 0; i--) t = t * 3 + ((mv[8 + src[i]] + src[8 + i]) % 3);
    const sy = symToCanon[raw], tw = st[sy * 2187 + t], v = val(cl, tw);
    if (dMax <= MAX_D && v === 3) continue;
    const h0 = rootH(cl, tw);
    if (h0 > dMax) continue;
    maxCancel = preLen >= 2 && axisOf(m) === axisOf(preMoves[1]) ? 2 : 1;
    multiplyInto(SB[0], mv, src); runRoot(SB[0], cl, tw, sy, h0, Math.max(h0, dMin), dMax);
  }
}
function runJob(s: any, job: number[], cap: number) {
  if (job[0] - 2 >= s.best || s.best <= STOP_BEST) return;
  cur = s; best = s.best; preLen = job[1]; vi = job[2]; curView = s.views[vi]; stopped = false;
  const n0 = nodes; limit = nodes + cap;
  if (preLen === 0) {
    const cb = curView, raw = (maskRank[mkOf(cb)] << 11) | flOf(cb), cl = classes[raw], sy = symToCanon[raw], tw = st[sy * 2187 + twOf(cb)];
    maxCancel = 0; const h0 = rootH(cl, tw);
    if (h0 <= job[4]) runRoot(cb, cl, tw, sy, h0, Math.max(h0, job[3]), job[4]);
  } else walk(preLen - 1, 6, job[3], job[4]);
  s.nodes += nodes - n0;
}
const weightOf = (b: number) => (b >= 20 ? 8 : b === 19 ? 4 : b === 18 ? 2 : b === 17 ? 1 : 0);
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const sts = readdirSync(I, { withFileTypes: true }).filter((d) => d.isDirectory()).map((d) => d.name).sort().map((id) => {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim(), orig = decode(text), inv = encode(inverse(orig));
  return { id, orig, best: 99, answer: '', nodes: 0, ji: 0, views: [0, 1, 2].map((a) => view(text, a)).concat([0, 1, 2].map((a) => view(inv, a))) };
});
for (const s of sts) {
  while (s.ji < PASS1_END && s.best > STOP_BEST && s.nodes < PASS1_CAP && nodes < GLOBAL_BUDGET) runJob(s, JOBS[s.ji++], Math.min(PASS1_CAP - s.nodes, GLOBAL_BUDGET - nodes));
}
while (nodes < GLOBAL_BUDGET) {
  let pick: any = null, score = Infinity;
  for (const s of sts) if (s.ji < JOBS.length && weightOf(s.best) > 0 && s.nodes / weightOf(s.best) < score) { pick = s; score = s.nodes / weightOf(s.best); }
  if (!pick) break;
  runJob(pick, JOBS[pick.ji++], Math.min(SLICE_CAP, GLOBAL_BUDGET - nodes));
}
for (const s of sts) {
  mkdirSync(join(O, s.id), { recursive: true, mode: 0o755 });
  writeFileSync(join(O, s.id, 'solution.txt'), s.answer + '\n', { mode: 0o644 });
}
