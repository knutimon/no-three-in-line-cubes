// A second check that shares no code with verify.py and works in another way.
//
// From each point it takes the direction to every other point, divided by the greatest common divisor and with a
// fixed sign. Two points in the same direction from a third one lie on a line with it.
//
// Use:  node verify.js sets/*.txt     (same file format as verify.py, takes less than a second)
const fs = require('fs');

const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));

function direction(from, to) {
  const d = to.map((c, k) => c - from[k]);
  const g = gcd(gcd(d[0], d[1]), d[2]);
  const sign = d.find((c) => c !== 0) < 0 ? -1 : 1;
  return d.map((c) => (sign * c) / g + 0).join(' ');
}

function check(n, points) {
  if (points.some((p) => p.length !== 3 || p.some((c) => !Number.isInteger(c) || c < 0 || c >= n))) return 'a point is outside the grid';
  if (new Set(points.map(String)).size !== points.length) return 'a point is listed twice';
  for (const p of points) {
    const seen = new Map();
    for (const q of points) {
      if (q === p) continue;
      const d = direction(p, q);
      if (seen.has(d)) return `three on a line: (${p}), (${seen.get(d)}), (${q})`;
      seen.set(d, q);
    }
  }
  return '';
}

// The check itself is tested: a slanted line with uneven spacing, and the eight corners of a cube.
if (!check(7, [[0, 0, 0], [1, 2, 1], [3, 6, 3]])) throw new Error('self-test 1 failed');
if (check(2, [0, 1, 2, 3, 4, 5, 6, 7].map((i) => [i & 1, (i >> 1) & 1, i >> 2]))) throw new Error('self-test 2 failed');

const files = process.argv.slice(2);
if (!files.length) {
  console.error('use: node verify.js sets/*.txt');
  process.exit(2);
}
for (const file of files) {
  const lines = fs.readFileSync(file, 'utf8').split('\n').map((l) => l.trim()).filter(Boolean);
  const n = Number(lines.find((l) => /^# n = \d+$/.test(l)).slice(6));
  const points = lines.filter((l) => !l.startsWith('#')).map((l) => l.split(/\s+/).map(Number));
  const error = check(n, points);
  if (error) process.exitCode = 1;
  console.log(`n = ${n}: ${points.length} points, ${error ? 'NOT VALID: ' + error : 'no three on a line'}`);
}
