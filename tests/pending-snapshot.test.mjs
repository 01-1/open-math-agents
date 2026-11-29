import test from "node:test";
import assert from "node:assert/strict";
import { readSnapshot, writeSnapshot } from "../lib/pending-snapshot.ts";

function memoryKv() {
  const values = new Map();
  return {
    values,
    async put(key, value, { expirationTtl }) {
      assert.ok(Buffer.byteLength(value) < 25 * 1024 * 1024);
      values.set(key, { value, expirationTtl });
    },
    async get(key) {
      const entry = values.get(key);
      return entry ? JSON.parse(entry.value) : null;
    },
  };
}

const at = new Date().toISOString();

test("existing snapshots retain their original JSON and can be read directly", async () => {
  const kv = memoryKv();
  const prs = [{ pr: 1, id: "a" }];
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  assert.deepEqual([...kv.values.keys()], ["status"]);
  assert.deepEqual(await kv.get("status"), { at, prs });
  assert.deepEqual(await readSnapshot(kv, "status", "prs"), { at, prs });
});

test("a 100,000-row snapshot preserves every row and its order", async () => {
  const kv = memoryKv();
  const prs = Array.from({ length: 100_000 }, (_, i) => ({ pr: i + 1 }));
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  const prefix = await kv.get("status");
  assert.deepEqual(prefix.prs, prs.slice(0, 20_000));
  assert.deepEqual((await readSnapshot(kv, "status", "prs")).prs, prs);
  for (const [key, row] of kv.values) {
    if (key !== "status") assert.ok(row.expirationTtl > kv.values.get("status").expirationTtl);
  }
  // A new reader can still open the same generation in another isolate.
  assert.deepEqual((await readSnapshot(kv, "status", "prs")).prs, prs);
});

test("a failed overflow upload keeps the old root; retry creates a fresh generation", async () => {
  const kv = memoryKv();
  await writeSnapshot(kv, "desk", "items", { at }, [100]);
  const items = Array.from({length: 28_001}, (_, i) => i);
  const failing = { ...kv, put: (key, ...rest) => {
    if (key.endsWith(":1")) throw new Error("injected failure");
    return kv.put(key, ...rest);
  }};
  await assert.rejects(writeSnapshot(failing, "desk", "items", { at }, items), /injected/);
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, [100]);
  await writeSnapshot(kv, "desk", "items", { at }, items);
  const root = await kv.get("desk");
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, items);
  kv.values.delete(`desk:${root.overflow.generation}:1`);
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, [100]);
  kv.values.delete(`desk:${root.overflow.generation}:previous`);
  await assert.rejects(readSnapshot(kv, "desk", "items"), /Missing pending page/);
});

test("a long escaped reason stays inside the KV value limit even at the original row count", async () => {
  const kv = memoryKv();
  const prs = Array.from({ length: 19_800 }, (_, i) => ({ pr: i+1, reason: "\u0001".repeat(300) }));
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  const result = await readSnapshot(kv, "status", "prs");
  assert.equal(result.prs.length, prs.length);
  assert.deepEqual(result.prs.at(-1), prs.at(-1));
});
