import assert from 'node:assert/strict';

export function assertCpuBelow(start, limit) {
  const { user, system } = process.cpuUsage(start);
  assert.ok(user + system < limit, `took ${(user + system) / 1000} ms of CPU time`);
}

export function leastCpuMs(fn, rounds) {
  let least = Infinity;
  for (let i = 0; i < rounds; ++i) {
    const start = process.cpuUsage();
    fn();
    const { user, system } = process.cpuUsage(start);
    least = Math.min(least, (user + system) / 1000);
  }
  return least;
}
