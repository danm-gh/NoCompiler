// Global-project CLI integration check.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  mkdtempSync,
  writeFileSync,
  readFileSync,
  renameSync,
  rmSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
const root = mkdtempSync(join(tmpdir(), "nocompiler-projects-"));
const executable = resolve(process.env.NOCOMPILER_BINARY || "target/release/nocompiler");
const env = { ...process.env, NOCOMPILER_PROJECT_HOME: join(root, "registry") };
const binary = join(root, "sample"),
  local = join(root, "local.nocompilerproj");
const cli = (...args) =>
  execFileSync(executable, args, { env, cwd: tmpdir(), encoding: "utf8" });
try {
  writeFileSync(join(root, "sample.c"), "int main(void) { return 3; }\n");
  execFileSync("cc", ["-g", "-O0", join(root, "sample.c"), "-o", binary]);
  cli("project", "new", binary, "--name", "alpha");
  cli("project", "new", binary, "--out", local);
  cli(
      "project",
      "task",
      local,
      "add",
      "Inspect entry point",
      "--owner",
      "agent-a",
      "--next",
      "Read main",
  );
  for (const kind of ["finding", "note", "report"]) {
    cli("project", "record", local, kind, "add", `${kind} title`, "--description", "Body retained on import");
  }
  cli("project", "import", local, "--name", "beta");
  for (const kind of ["finding", "note", "report"]) {
    assert.deepEqual(JSON.parse(cli("project", "record", "beta", kind, "list", "--json")), JSON.parse(cli("project", "record", local, kind, "list", "--json")));
  }
  assert.deepEqual(
    JSON.parse(cli("project", "task", "beta", "list", "--json")),
    JSON.parse(cli("project", "task", local, "list", "--json")),
  );
  assert.equal(JSON.parse(cli("project", "list", "--json")).projects.length, 2);
  assert.match(
    readFileSync(
      join(env.NOCOMPILER_PROJECT_HOME, "alpha", "project.nocompilerproj"),
      "utf8",
    ),
    new RegExp(binary),
  );
  cli("project", "new", binary);
  const collision = JSON.parse(
    execFileSync(executable, ["project", "task", "sample", "list", "--json"], {
      env,
      cwd: root,
      encoding: "utf8",
    }),
  );
  assert.equal(
    collision.tasks.length,
    0,
    "registered name must beat a same-named binary",
  );
  const moved = join(root, "moved");
  renameSync(binary, moved);
  cli("project", "relocate", "alpha", moved);
  const manifest = JSON.parse(readFileSync(
    join(env.NOCOMPILER_PROJECT_HOME, "alpha", "project.nocompilerproj"), "utf8",
  ));
  assert.match(JSON.stringify(manifest), new RegExp(moved));
  console.log("Global project CLI checks passed.");
} finally {
  rmSync(root, { recursive: true, force: true });
}
