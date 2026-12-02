# Project workspaces

## Projects

Storage root, first match wins (h5i's convention):

1. `NOCOMPILER_PROJECT_HOME`
2. `$XDG_DATA_HOME/nocompiler/projects` (absolute XDG paths only)
3. `~/.local/share/nocompiler/projects`

Each name owns `<root>/<name>/project.nocompilerproj` and
`project.nocompilerproj.work/`. Binaries and existing annotation logs stay at
their recorded absolute paths.

- Creation refuses existing names. Omitting `--name` uses the binary filename;
  `--out FILE` keeps the explicit local-file workflow.
- Named commands work from any directory. A registered name beats a same-named
  local file; use `./FILE` to select a local manifest.

```sh
nocompiler project list --json
nocompiler project task parser list --json
nocompiler project task parser add 'Trace input validation' --owner agent-a
nocompiler project import ./old.nocompilerproj --name older-investigation
nocompiler project relocate parser /new/path/to/a.out
```

- **Import** copies the manifest and task history; originals are kept. Legacy
  relative references resolve against the original manifest's directory, or
  `--base-dir ORIGINAL_CWD`. New manifests always use absolute references.
- **Relocate** checks content before changing a path. The collection checks
  only existence and size; the content digest is verified before loading.

## The agent interface

Use the CLI to read and update the task store.

```sh
nocompiler project task investigation.nocompilerproj add 'Trace input validation' \
  --owner agent-a --next 'Inspect parse_header and its callers' \
  --priority high --evidence function:0x401000 --author agent-a
nocompiler project task investigation.nocompilerproj list --json
nocompiler project task investigation.nocompilerproj update T-0001 \
  --revision 1 --input task.json --author agent-a
```

`add` and `update` return the saved task as JSON. `list --json` returns
`nocompiler.work.v1`, with each saved task, `ready`, `waiting_on` and
`attention`. `update` takes the last observed revision and a complete content
document:

```json
{
  "title": "Trace input validation",
  "description": "Determine whether the parser validates length before copying.",
  "state": "active",
  "priority": "high",
  "owner": "agent-a",
  "next": "Inspect the copy call and its guard",
  "blocker": "",
  "evidence": ["function:0x401000", "notes/input-validation.md"],
  "depends_on": []
}
```

Rules:

- `state`: `planned`, `active`, `blocked`, `review`, `done`. `priority`:
  `high`, `normal`, `low`.
- `active` requires an `owner`; `blocked` requires a `blocker` reason. Clear
  `blocker` when leaving `blocked`.
- `depends_on` entries must exist, be unique and not form a cycle. `active`,
  `review` and `done` require completed prerequisites. Reopening a prerequisite
  is refused while a dependent is active, in review or done.
- `next` and `evidence` are free text; their correctness is the writer's
  responsibility. Link a task to a function with the exact
  `function:0xADDRESS` string, using the address reported by `nocompiler funcs`.
- Task content is limited to 64 KiB. Writer names are 1–200 bytes.
- `--input` can also create a task from a full content document. Content flags
  apply when supplying a title and cannot be combined with `--input`.
- `--author` defaults to `NOCOMPILER_AUTHOR`, then the OS user.

## Durability and conflicts

Tasks live in `<project>.work/T-0001.json`, one file per task, separate from the
project and annotation log. Each keeps previous contents, writer names and
timestamps. Commit the directory with the project. Different task files merge
normally; concurrent edits to one task, or two branches allocating the same new
id, need a manual git conflict review. This store does not have the annotation
log's order-independent merge semantics.

Local writes take a directory lock, check revision and prerequisites, write a
synced temporary file, and rename it over the task. A stale update is refused;
agents must reread and reconcile. Lock and scratch files are git-ignored. If a
process dies mid-write, check the PID in `<project>.work/.lock` and remove the
lock only once that writer is gone. Corrupt JSON is an error, never a silently
missing task.

## Findings, notes and reports

Read and update investigation records with `nocompiler project record`.
Each kind has its own revisioned store under
`<project>.work/{finding,note,report}/`, with the same content and history
format as tasks. IDs and prerequisites are per kind. Records do not affect task
readiness or counts. Import preserves all three stores.

```sh
nocompiler project record parser finding add 'Length check before copy' \
  --description 'The recovered guard rejects lengths above 32 before the copy.' \
  --evidence function:0x401000 --author agent-a
nocompiler project record parser note add 'Open questions' --description 'Check indirect callers.'
nocompiler project record parser report add 'Parser investigation' --description 'Investigation text'
nocompiler project record parser finding list --json
nocompiler project record parser finding update T-0001 --revision 1 --input finding.json
```

Attach a note to a function with its exact address as evidence:

```sh
nocompiler project record parser note add 'Input length checks' \
  --description 'The parser rejects lengths above 32 before the copy.' \
  --evidence function:0x401000 --author agent-a
```

Use `list --json` to read record text, evidence, writer and revision. Use
`--input FILE` for a full record document. Analysis annotations such as
`notes comment` are separate from these records.
