# A workspace for people and agents

```sh
nocompiler project new ./a.out --name parser
nocompiler ui
```

Use `./target/release/nocompiler` in this checkout if nocompiler is not
installed. Open the printed `http://127.0.0.1:7879`. The collection lists every
project's live tasks, blockers, review requests and binary availability; select
a project for its task dashboard and decompiler, **All projects** to return.
The UI is read-only: agents register projects and edit tasks through the CLI.
An unavailable binary does not block reading that project's tasks.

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
nocompiler project dashboard parser           # optional single-project mode
```

- **Import** copies the manifest and task history; originals are kept. Legacy
  relative references resolve against the original manifest's directory, or
  `--base-dir ORIGINAL_CWD`. New manifests always use absolute references.
- **Relocate** checks content before changing a path. The collection checks
  only existence and size; the content digest is verified before loading.
- Both UI modes take `--port 0` for a free port; single-project mode also takes
  `--binary PATH` as a temporary override. Ctrl-C stops the server.
- Assets are embedded in the Rust executable: no frontend build, CDN, font
  download or Node runtime.

## Overview

Shows what needs attention first: blocked tasks (always with a reason), review
requests (with their handoff), and ready tasks (no unfinished prerequisites).
High priority sorts first within each group. Counts are literal; there is no
inferred health score. Search and state filters keep completed work reachable.
Tasks refresh every five seconds, including agent changes, and open task
details follow updates. **Full view** expands the popup; **Back to popup**
restores it. Evidence has its own full-width section.

**Binary information** shows format, architecture, bitness, endianness, entry
point, image base, counts, container metadata and loader warnings.

## Decompiler

Layout: project strip on top, searchable function browser left, code center,
**Evidence & tasks** right on wide screens. Layout buttons hide either side. On
narrow screens functions and evidence open as dismissible overlays (selecting a
function closes the browser); evidence is reachable at every width.

- `/` focuses function search; **Back** / **Forward** or `Alt+Left` /
  `Alt+Right` retrace navigation. Following a known name or address keeps it
  selected in the browser, clearing a filter that hides it.
- All views (pseudocode, disassembly, references, call graph, control flow,
  records, annotations) share the selected function. Arrow keys move between
  focused view tabs.
- **A− / A+** set code text from 12 to 22 px (default 14); this and **Wrap**
  persist in the browser. Copy code or its CLI command.
- Large function lists load in display batches; search covers the full list.
  Variables are shown for pseudocode only.

Views:

- **Call graph**: unique callers left, selected function center, unique callees
  right; click to navigate. Unresolved indirect targets are omitted.
- **Disassembly**: address, raw encoding, length, control-flow kind and known
  target name per instruction. Saved comments appear at their instruction
  address with author and anchor match.
- **Annotations**: saved names, types and comments; low-confidence anchor
  matches are marked. Comments also appear in the context panel beside
  pseudocode, by instruction address (no invented source-line positions).
- **References**: defaults to incoming references to the entry address. The
  selector also offers **All outgoing references** (every recovered block) and
  **Strings & data** (data/read/write references with section, symbol,
  extracted string and encoding, or up to 32 mapped bytes). References into a
  string keep its start address and byte offset. Click an address to open
  disassembly, or a function target to navigate. A split function's unanalysed
  gaps contribute no references.
- **Control flow**: basic blocks and recovered successor edges, with
  instruction counts, block endings and unresolved states. **View
  instructions** opens the block's disassembly. A table keeps every block,
  successor and out-of-function target; above 160 blocks only the table is
  shown, loading 200 blocks per batch.

Visual conventions: blue marks selection and navigation; keyboard focus is a
bright neutral outline; clickable code names are underlined; addresses and
encodings are quieter neutral text; comments share one color across views; CFG
edges are neutral; amber marks attention and incomplete analysis. Status and
provenance are always words, never color alone. Design references: h5i's local
console, [IDA's subviews](https://docs.hex-rays.com/ida-9.2/user-guide/user-interface/subviews),
[Ghidra's CodeBrowser](https://ghidra.re/ghidra_docs/GhidraClass/Beginner/Introduction_to_Ghidra_Student_Guide.html);
nocompiler applies their navigation at function granularity and provides no
instruction-to-pseudocode correspondence.

Analysis facts and task readiness rules come from the library. The pane shows
boundary strength, source evidence, incomplete control flow, unmodelled
operations and signature conflicts; it does not present pseudocode as verified
source.

Caveats:

- Binary analysis and annotations are snapshotted when the decompiler first
  loads; restart the server after changing binary bytes or annotations.
  Manifest changes and relocated paths invalidate the cache. Task data is live.
- Signature-library and patch-set references stay in the project file and are
  not applied to the loaded binary.
- Unknown analysis settings and custom readers are refused. Supported settings:
  `scan_gaps`, `follow_calls`, `strings`, `xrefs`, `noreturn`, `data`
  (boolean) and `threads` (integer).

## The agent interface

The CLI writes the task store that the browser reads:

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
  `function:0xADDRESS` string shown in the function pane.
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

## Local HTTP surface

Binds IPv4 loopback only. Host and Origin checks reject cross-site and
rebound-host requests. All non-GET requests return 405. Analysis endpoints
accept only a recovered function's address.

| Route | Meaning |
| --- | --- |
| `GET /api/projects` | all registered projects and live task signals |
| `GET /api/project` | project identity and container information |
| `GET /api/tasks` | shared task snapshot |
| `GET /api/functions` | recovered functions, using the existing `nocompiler/1` JSON |
| `GET /api/decompile/0xADDRESS` | one function's pseudocode |
| `GET /api/disas/0xADDRESS` | one function's instructions |
| `GET /api/xrefs/0xADDRESS` | incoming references |
| `GET /api/callgraph/0xADDRESS` | incoming and outgoing direct-call edges |
| `GET /api/context/0xADDRESS` | function-local annotations, outgoing references with target context, and CFG blocks (`nocompiler.context.v1`) |
| `GET /api/records` | findings, notes and reports |

In collection mode, workspace routes are prefixed with `/p/NAME` (e.g.
`/p/parser/api/tasks`); `/api/projects` stays global.

Responses are JSON: 409 for task conflicts, 404 for missing routes/functions,
400 for invalid content. Analysis runs on a separate worker with a bounded
queue, so monitoring stays responsive. One analyzed program is resident at a
time; switching projects evicts it. The budget is checked between functions, so
it is not a hard timeout for one very large function. The CLI works
independently during analysis.

Disassembly JSON (`nocompiler/1`) adds `bytes` (mapped encoding in hex, or
null) and `target_name` (known name of a direct flow target, or null) per
instruction, regardless of the CLI's text-only `--bytes` switch. Other fields
are unchanged.

## Findings, notes and reports

Agents write records; humans read them in the overview and function workspace.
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

- The decompiler's **Function records** section shows records linked to the
  selected function; click one or open the **Records** tab (also on narrow
  screens) for full text, writer and revision. Updates refresh every five
  seconds without restarting analysis.
- Unlinked records and records for other functions stay in the overview.
- The CLI command panel offers a note creation command for the selected
  function.
- Full text lives in `description`; use `--input FILE` for large content. The
  UI renders text literally (Markdown included) and never executes HTML.
- `notes comment` entries are analysis annotations, separate from these
  records; they appear in disassembly and Annotations.

## Checking changes

Rust: `cargo test --release --workspace`. Browser: install Playwright and
Chromium outside the checkout, then:

```sh
cargo build --release -p nocompiler-cli
NOCOMPILER_PLAYWRIGHT_MODULE=/path/to/playwright/index.mjs node scripts/toolkit/test-dashboard.mjs
NOCOMPILER_PLAYWRIGHT_MODULE=/path/to/playwright/index.mjs node scripts/toolkit/test-projects.mjs
```

- `test-dashboard.mjs` compiles a small C binary with `cc`, starts an isolated
  workspace on a free port, and checks decompiler output against the CLI, live
  agent updates, read-only routes, records, call graphs, task full view,
  navigation, comments, encodings, outgoing/data references, CFG edges, linked
  evidence, cross-origin rejection and mobile layout. It cleans up after itself;
  screenshots go under `/tmp`.
- `test-projects.mjs` checks global registration/import, working-directory
  independence, project isolation, CLI creation, the read-only collection,
  decompiler access and relocation, using a temporary `NOCOMPILER_PROJECT_HOME`.
