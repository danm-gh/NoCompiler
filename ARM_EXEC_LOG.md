# ARM_EXEC_LOG: 実行による健全性の保険 (D-21, 補足 2) と適合性 (B-13)

ブリーフ: `.kiro/exec-brief.md`。ブランチ: `a64-exec` (作業ツリー `/home/ec2-user/work/exec-wt`、`support-arm` の b577077 から分岐)。
背景: `.kiro/arm-support-brief.md`、`ARM_LOG.md`、`.kiro/arm-audit-vs-riscv.md`、`.kiro/arm-audit-addendum.md`。
このファイルと `.kiro/` だけで再開できるように書く。`ARM_LOG.md` は触らない (arm の担当)。

## 次の作業 (常に最新)

(担当の 4 項目は全部済。新しい指示が無ければ、support-arm の取り込みと既存テストの再実行だけ。)

## 再開の手順

- 作業ツリー `/home/ec2-user/work/exec-wt` (ブランチ `a64-exec`)。`git merge support-arm` で相手の変更を取り込む。
- ドライバ: `(cd lean && lake build a64exec)` (`lean/.lake/build/bin/a64exec`。プロトコルは `lean/A64Exec.lean` の冒頭)。
- テスト (lean/lake は `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` で包む):
  - `cargo test --release -p nocompiler-typed --test a64_exec` (D-21、並列 4 で約 110 s。`NC_A64_EXEC_RUNS=N` で回数、
    `NC_A64_EXEC_ONLY=stem` で 1 ファイル、`NC_A64_EXEC_TIMES=1` で時間、`NC_A64_EXEC_TRACE=file` でドライバへの命令を記録、
    `-- --ignored` で拒否関数の調査 `a64_rejected_functions_survey`)
  - `cargo test --release -p nocompiler-typed --test a64_decode` (補足 2 (d)、約 5 s。`NC_A64_DECODE_ALL=1` で全部表示)
  - `(cd lean && lake build TypedTests.A64Adequacy)` (B-13)、`scripts/arm64/upstream-step/check.sh [上流のチェックアウト]`
- 全体の確認 (2026-12-02): `cargo test --release -p nocompiler-typed` 全 green (MemoryMax=12G、a64_lean 214 s を含む)、
  `lake build` (既定ターゲット) 成功。

## 補足 5 (a) Core への載せ替えの棚卸し (2026-12-02、a64-exec @ 7b38e0a、読み取りのみ)

規模: Core 367 行 / 定理 21。A64 は信頼基盤 (Machine, Spec, Sem) 297 行、Check 1126 行、Sound 6263 行 / 定理 315
(+ 今回の Adequacy 約 330 行)。RISC-V は Step + Spec 473 行、Adequacy 178 行、Typed (Sound 以外) 4353 行、
Typed/Sound 10487 行 / 定理 392。A64 の Sound と RISC-V の Typed/Sound で同名の定理は 29
(addFacts, callInst_spec, calleeOk_spec, callee_pre, check_sound, check_soundP, congr, edgeOk_sound, ent,
entryVal_param, entryVal_reg, fresh, giveFrom_spec, hasInt_toInt, hyps, le_maxVar_*, lookup_some_of_mem,
lowFacts_holds, pcOf_aligned, pcOf_mem, pcOf_succ, pos_lt, read64_congr, regVar_nodup, structOk_spec, write)。

すでに共有しているもの (A64 が RISC-V の定義・定理をそのまま使う): `Typed.Lang` (IExpr/Constr/Cap/Sig)、`Lin`、
`Presburger`、`Search` (証明書)、`CheckBase` の `STy.ent`/`entEqMod` と健全性 (A64 は `f.sty S` で STy に写して使う)、
`Typed.Sem` の能力・分離・pool・トークンの意味、`Bytes`、`Sound/Word` の `HasInt` 補題、`Fn.lends`/`lendsApart`、
`regCallCases`、`Step.lean` の ISA 非依存部分 (Region, Perm, Code, Dom)。A64 から Typed を import するのは
Sem, Check, Sound/{Basic, Values, Ret, Call}。

同じ形で 2 か所にあるもの:

| 概念 | RISC-V (場所, 行) | A64 / Core (場所, 行) | 違い | 共通化の見込み |
| --- | --- | --- | --- | --- |
| Reach / Exec | `Step.lean` の `Reach`, `Final`, `Exec` と `mono`/`bind`/`trans`/`inv`/`loop`/`exec_step` (約 110) | `Core/Reach.lean` (`Reach`/`Exec`/`ReachP`/`ExecP`、`mono`/`trans`/`one`/`wf`/`lift`/`cycle`, 172)。A64 は `A64.Reach := Core.Reach (Step c P) (InD D)` | RISC-V の `Final` は「D の外」か「プロセス終了 (`exit ≠ none`)」。Core は `inD` だけ | 高い: RISC-V を `inD s := D.mem s.pc ∧ s.exit = none` で Core のインスタンスにできる (Step が exit = none を要求するので Reach の場合分けは同じ)。RISC-V の `inv`/`loop` は Core に無いので Core に足す |
| 停止性の順位 | `Typed/Sound/Rank.lean` (`LexN` on `Nat × Nat` のリスト、`rank_fwd`/`rank_back`、`Nested`, 160) | `Core/Rank.lean` (`Span`、`Before`、`rank : List Nat`、`rankLt_wf`、`rank_lt`, 195) | Core は入れ子・τ 区間を `Span.Before` で一般に扱う。RISC-V は (前/中/後, 測度) の対 | 中: RISC-V の `Loop` を `Span` に写せば Core の `rank_lt` で済むが、`edgeOk_sound` の測度の条件を合わせ直す必要がある |
| 関数仕様 | `Spec.lean` の `Spec`/`Done`/`Entry`/`VerifiedImg`/`Preserved`/`stackRegion`/`perm` (約 100) | `A64/Spec.lean` (同名, 約 100) | 戻り先レジスタ (ra / x30)、保存レジスタ一覧、`exit` / `status`、`onExit` (RISC-V のみ)、`Mapped`・`Protected`・`Frame` (A64 のみ) | 中: 状態型・レジスタの読み・戻り先・保存集合・「生きている」述語を引数にした `Core.Spec` は書けるが、信頼基盤の定義なので変えるなら両方の監査が要る |
| 署名の意味 | `Typed/Sem.lean` の `Sig.Pre`/`Post` (RISC-V の `State.reg`/`mem`) | `A64/Sem.lean` (`A64.reg`/`A64.mem` で同じ式, 79) | レジスタと記憶の読み方だけ | 高い: `Pre`/`Post` を「レジスタの読み」「バイトの読み」「sp」の関数で引数化すれば 1 つになる (A64 の方はもう式が同じ) |
| 型が状態を記述する | `Typed/Sound/Inv.lean` の `Inv` (STy、トークン、フレーム, 748 の一部) | `A64/Sound/Basic.lean` の `Holds`, `MemOk`, `Env`, `RuleCtx` (488 の一部) | A64 はフラグ・スロット (8/4 バイト)・`MemOk` (ストア後のメモリ)。RISC-V はトークン・フレーム・ケイパビリティの並び | 低〜中: 共通部分 (事実が成り立つ `hyps`、能力が有効 `caps`、レジスタの値 `HasInt`) は `Core.Holds` に出せるが、本体は ISA の状態に依存 |
| 辺の検査 | `CheckBase.Fn.edgeOk` + `Typed/Sound/Edge.lean` (`StructSpec`, `edgeOk_sound`, 137) | `A64/Check.lean` の `edgeOk0`/`edgeOk` + `Basic.edgeOk_sound` | θ による具体化と目標の含意は同じ。A64 はスロット・フラグも具体化 | 中: θ と ent の部分は共通の補題にできる |
| 入口 | `Typed/Sound/Main.lean` の `entryVal`/`entryVal_reg`/`entryVal_param`/`regVar_nodup`/`entry_inv` (約 200) | `A64/Sound/Entry.lean` (同名ほぼ同文, 146) | レジスタの読み方 | 高い: `entryVal` 系はレジスタの読み関数で引数化すればそのまま共通 |
| 戻り | `Typed/Sound/Ret.lean` の `giveFrom_spec`/`retOk_sound`/`kept_reg_sound`/`Cap.congr_vars` (362) | `A64/Sound/Ret.lean` の `giveFrom_spec`/`gives_sound`/`retOut_post`/`separated_*`/`cap_congr` (401) | `separated_append`/`left`/`right`/`cross`、`giveFrom_spec`、`cap_congr` は Typed のケイパビリティだけの補題 | 高い: 機械に触れない補題 (約 150 行) は Typed に移せる |
| 主定理の骨組み | `Typed/Sound/{Runner, Main}.lean` (`Runner` で全域と partial を燃料つきで一本化、`Fn.run`/`runP`/`check_sound`/`check_soundP`, 約 750) | `A64/Sound/Main.lean` (`point_sound`/`pointP_sound` を全域と partial で別に、`Core.Reach.wf` と `ReachP.cycle`、`check_sound*`, 351) | RISC-V は Runner (燃料) で 1 つ、A64 は 2 本 | 中: 「各点で 1 歩進み次の点か戻りへ」の形は同じ。`point_sound` の引数を「1 点の規則の健全性」にした Core の定理にすれば A64 の 2 本も 1 本にできる |
| プログラム全体 | `Typed/Sound/Prog.lean` (`apart_sound`, `Prog.check_sound`, 73) | `A64/Sound/Prog.lean` (`apartFrom_sound`, `Lib.Ok`, `Prog.check_sound`, 90) | A64 は外部の `Lib` | 高い |
| 呼び出し | `Typed/Sound/Call*.lean` 10 ファイル (1641) | `A64/Sound/Call.lean` (839) | A64 は `MeetsF` を仮定 (frame を検査器が示す)、RISC-V は `Reach.frame` (全命令の frame)。トークン・単位・新しい能力は RISC-V のみ | 低: 仮定の形が違う。今回の `A64.Adequacy.step_frame` (A64 の全命令の frame が 3 s で通った) を使えば A64 も RISC-V と同じ「Step の frame」方式に寄せられる |
| 適合性 | `Adequacy.lean` (`HwRun`, `Exec.hw_run`/`hw_safe`/`hw_final`/`hw_terminates`, 178) | `A64/Adequacy.lean` (同名・同じ証明の形, 今回) | 機械の歩 (`exec` が Option か status か)、Loaded の形 | 高い: `toStep`/`toHw`/`loaded` の 3 つを仮定にした Core の定理にすれば、4 つの定理の証明 (約 80 行) は 1 つになる |

ISA 固有で共通化しないもの: 機械 (`Isa`/`Machine` と上流 ISA 層)、命令ごとの exec の等式と値の規則
(RISC-V `Arith*` 2102 行、A64 `Values/Val/Rules/Step/Cond/Sel/Succs` 2293 行)、アドレス計算とロード/ストア
(RISC-V `Mem*`/`Addr` 709、A64 `Load`/`Store` 902)、フレーム (RISC-V `Frame*` 547、A64 `Stack`/`Pair`/`PairMem`/`Mem` 753)、
ecall (RISC-V のみ)、フラグ (A64 のみ)。

見込み (行数の目安): 上の表で「高い」の行は RISC-V 側で約 700 行、A64 側で約 700 行が重複しており、共通化すれば
片方 (約 700 行) が消える。「中」の行まで入れると約 1500 行。順序の案 (実際の載せ替えは別ブランチで arm/equiv と
相談して): (1) 機械に触れない補題 (Ret の separated/giveFrom/cap_congr) を Typed へ、(2) Adequacy を Core に
(A64 を先に)、(3) RISC-V の Reach/Exec を Core のインスタンスに、(4) Sig の Pre/Post の引数化、(5) entryVal 系、
(6) Rank と主定理の骨組み。各段で `lake build` と `cargo test -p nocompiler-typed` を確認する。

## 決めたこと

- 実行器 (補足 2a): ARM_LOG 3.5 の決定どおり上流の評価器。`lean_exe a64exec` (`lean/A64Exec.lean`) が
  `NoCompiler.A64.Step c P` の各条件 (status Running、`A64.instrAt`、`A64.InstrOk` を定義のまま `decide`、`A64.exec`、
  実行後の status Running) をその順に調べて 1 歩ずつ進める。Rust のテストは標準入出力の行プロトコルで状態を渡し、
  停止点 (戻り先、外部関数の入口) で受け取る。`lake env lean --run` ではなく `lean_exe` にした理由: 1 ファイルあたり
  数千回の実行を 1 プロセスで回したい (起動は 1 回)、ネイティブコードで速い。`defaultTargets` には入れていないので
  `lake build` は変わらない。
- 表現の詰め直し: 上流のレジスタファイルとメモリは関数で、書くたびに前の関数を包むので、長い実行では読み出しが遅くなる。
  ドライバは各歩の後に 31 個のレジスタを表に読み直し、`A64.access` が書くと言うバイトだけをハッシュ表に写して新しい
  `Memory` を作る。後者は「ストアはアクセスのバイトしか書かない」に依存する (Lean で `memMono_writeSized` などとして
  証明済みの性質)。試験器は証明ではないので、この依存は記録だけにする。

- 外部呼び出し先: 主テストでは、本体の無い `extern`/`unsafe` の呼び出し先は使われていない番地に置き (`--defsym`)、
  そこに着いたら Rust が署名どおりの呼び出し先を演じる (RISC-V `exec.rs` の `contract` と同じ: 引数の事前条件、
  貸す範囲が呼び出し元に許されていること、呼び出し先のスタックが呼び出し元の書ける範囲にあること、rw で貸した範囲と
  呼び出し先のスタックを乱数で書く、x0〜x18・x30・フラグを壊す、post を満たす out を選ぶ、take は許可から外し give で戻す)。
  理由: 呼び出し元の定理が仮定するのは「呼び出し先は宣言どおり」(`Lib.Ok`) だけなので、その仮定のどの実装でも
  壊れないことを試すのが定理の試験になる。同じファイルにある本体 (unsafe fn の本体を含む) は実際に実行する。
  別のコーパスファイルにある本体をリンクして走らせるのは別のテスト (`a64_extern_bodies_meet_their_declarations`)
  にした: そこで出る失敗は検査器ではなく宣言 (仮定) の誤りだから。
- 許可の外のメモリ: 画像のデータ節はローダと同じくハードウェアの権限 (読み出し専用 / 書き込み可) で全部写すが、
  許可 `P` に入るのは署名が貸す範囲 (読み出し専用の記号は暗黙の ro 能力として署名に入っている) とスタックだけ。
  能力の範囲は `A64.Mapped` どおりハードウェアでも読める/書ける。
- コード領域 `D`: 関数とその呼び出し先 (推移的) の命令列 (自分のファイルの関数は命令数 × 4、リンクした本体は記号サイズ)。
  停止点以外で `D` の外の pc から 1 歩進もうとしたら失敗 (`A64.Exec` は最初に `D` を出たところで止まるので、
  戻り先以外で `D` を出ることは定理が許さない)。
- 実行の上限: 10 万歩 (partial は 1 万歩で「終わらなくてよい」)。乱数の長さは 1 MiB まで (RISC-V と同じ)。

## 進捗

- 2026-12-02: **D-21 初版** (`lean/A64Exec.lean`、`crates/nocompiler-typed/tests/a64_exec.rs`)。
  - 対象: `tests/typed/corpus/a64`、`tests/typed/corpus/musl-a64`、`examples/typed/a64` の全 .s。ファイルごとに
    clang + `ld.lld --no-relax` でリンクし、画像の記号表から静的データの番地を取り (`check_program_at`、`safe prove` と同じ)、
    受理された safe 関数を実行する。入力の作り方は RISC-V `exec.rs` の `sample` と同じ (パラメータの値は 0, 1, 小さい数,
    負, 2^63 付近、2^31 付近を追加。能力は離して置き、たまに整列をずらす。能力を指すポインタ)。`ℓ = 番地` の形の事前条件の
    変数は固定する。
  - 確かめること: 各歩が `A64.Step c P` の歩であること (ドライバ)、`D` を出ないこと、10 万歩で終わること、戻ったとき
    x19〜x29・sp・v8〜v15 の下位 64 ビットが入口と同じ、out と post を満たす選び方があること、借用の出口フィールド。
  - テスト:
    - `a64_accepted_functions_do_not_get_stuck`: 受理 77 関数、各 100 回 (`NC_A64_EXEC_RUNS` で変更)。全部通過。
    - `a64_tester_finds_the_known_holes`: 拒否される関数のうちコードが署名を本当に破る 22 件 (範囲外の読み書き、ro への
      ストア、スタック、静的データ、32 ビット索引、ペア、callee-saved と sp、out の誤り、終わらないループ、SIMD、
      C の実バグ gk、musl strlen、_Exit の svc) で、試験器が失敗を見つける。一覧は `a64_rejected_functions_survey`
      (`--ignored`、拒否関数全部を 300 回ずつ、47 件で失敗を検出) の出力から選んだ。
    - `a64_tester_catches_broken_rules`: 「規則を 1 つ甘くした検査器なら受理したもの」を受理関数の署名の変異で作る。
      short (能力を 1 バイト短く = 範囲の規則が 1 広い): 62 中 54 で検出、ro (rw を ro に = ストア規則がモードを見ない):
      14 中 12、stack (スタック 16 少なく = フレーム規則が 1 スロットずれ): 11 中 11、out (out の式か出口条件を 1 ずらす =
      値の規則が 1 ずれ): 7 中 7。各変異で半分以上の検出を要求する。検出できない short の 8 件は、最後のバイトを読まない
      関数 (添字で 1 要素だけ読む等) で、入力によっては短い能力でも安全。
    - `a64_extern_bodies_meet_their_declarations`: 別ファイルの本体をリンクして呼び出し元を実行する (bcmp+memcmp、
      bzero+memset、strncpy+__stpncpy、strnlen+memchr)。strncpy で失敗 (下の「見つけた問題」1)。既知の一覧と一致を要求。
  - 調べた範囲外: neg_computed_jump は `br` が `A64.Step` の歩 (`access` が pure) なので、画像のジャンプ表があれば
    実行は正常に終わる (検査器が追えないので拒否しているだけ)。
  - 試験器自体のバグで直したもの: (1) `new` がコード領域を消さず、領域の一覧が実行のたびに伸びて遅くなっていた
    (o1_mix_frame の 1 回が 7 秒)。(2) `.size` の無い関数の領域を記号サイズ (0) で作っていた。命令数で作るようにした。
    (3) 静的データの中身を `.s` のデータ記述 (再配置の式は不明 = 乱数) から作っていて、ジャンプ表が乱数になった。ELF の
    データ節をそのまま写すようにした。

- 2026-12-02: support-arm 50a2852 を取り込み (A64.exec の SVC ハンドラが `noSyscalls` に、`Protected` が仮定に)。
  ドライバを再ビルド (40.6 s, 0.8 GB)。受理 79 関数 (__stpncpy と o2_bs が増えた) で全テスト通過 (並列 4 で 91 s)。
  変異の検出: short 64 中 56、ro 15 中 13、stack 12 中 12、out 7 中 7。

- 2026-12-02: **補足 2 (d) 命令ごとの差分検査** (`crates/nocompiler-typed/tests/a64_decode.rs`、
  `lean/A64Exec/Print.lean`、ドライバの `decode`/`print`)。
  - 方式 (決定と理由): 3 つの読みを「もう一度 llvm-mc で符号化して元の語に戻るか」で比べる。語は全コーパスファイル
    (a64、musl-a64、examples/typed/a64) を clang (llvm-mc と同じ MC 層) で組み立ててリンクした `.text` の異なる語。
    上流の `decode` の結果 `Instr` は LLVM の基本形 (別名なし: `orr x0, xzr, x1`、`ubfm`、`subs xzr, …`) で印字し
    (`Print.lean`)、nocompiler-arch は自分の objdump 互換の文字列 (分岐先は相対オフセットに直す)。どちらも llvm-mc に
    戻して語を比べる。理由: llvm-objdump の別名の選び方 (`-M no-aliases` でも lsr/mov 等は別名のまま) と GNU objdump
    (このホストに AArch64 版が無い) の綴りの差を正規化しなくて済む。基本形なら llvm-mc がそのまま受ける。印字器の誤りも
    語の不一致として出る (cs/cc の綴りを入れ替えると 44 語が不一致になることで確かめた)。
    語が違ったときは上流に新しい語も decode させ、同じ `Instr` なら「同じ命令の別の符号化」、違えば不一致とする。
  - `a64_decoders_agree_on_the_corpus`: 1171 語中 1170 語で 3 つの読みが一致 (上流の印字のクラス 70 種: add 181、orr 87、
    subs 97、cbz 132、ldr 67、ldrb 44、stp 37、ldp 25、ubfm 16、extr 12、madd 9 …)。残る 1 語は neg_sum_simd の
    `movi` (SIMD、印字器の範囲外。nocompiler-arch と llvm は一致)。不一致は 0。
  - `a64_decoders_agree_on_field_variants`: 各コーパス語の下位 24 ビットを 1〜4 ビット反転した 8918 語。LLVM の逆アセンブラ
    (`llvm-mc --disassemble`、上流が扱う拡張 +v8.4a,+crc,+lse,+rcpc,+neon,+aes,+sha2 を有効) を有効/無効の判定に使う。
    上流と LLVM が両方読める語で意味が食い違うものは 0 (8069 語が一致、テストはこれを要求)。
    上流: LLVM は読むが上流は読まない 111 語、上流だけ読む 2 語 (下の「見つけた問題」2、3)。
    nocompiler-arch: 8161 語一致、食い違いは「見つけた問題」4。
  - 所要 5 秒。

- 2026-12-02: **B-13 適合性** (`lean/NoCompiler/A64/Adequacy.lean`、`lean/TypedTests/A64Adequacy.lean`、
  `scripts/arm64/upstream-step/`)。
  - 案の比較:
    | 案 | 長所 | 短所 |
    | --- | --- | --- |
    | (a) 上流の `Semantics.lean` をベンダリングして `Arm64.Step` を直接使う | 機械の定義が上流そのもの | `Semantics.lean` は `Arm64.Trusted.Syscalls` (Linux のシステム呼び出しモデル一式) を import する。ARM_LOG 1.2 で信頼基盤に入れないと決めたもの。ファームウェアには不適 |
    | (b) 機械を NoCompiler 側で上流の `Step` と同じ形に書き直し、適合性をそれについて証明し、上流の `Step` との一致は固定の上流チェックアウトに対して別に機械検査する | 信頼基盤は ISA 層 6 ファイルのまま。一致は証明で確かめる (目で比べるのではない) | 一致の検査はビルドの外 (上流のチェックアウトが要る)。上流が `Step` を変えたら検査をやり直す |
    | (c) 何も述べない (今まで) | 作業なし | 定理が「画像から取り出す `A64.Step`」についてだけで、メモリから取り出す実機の実行について何も言わない |
    決定: (b)。理由: 信頼基盤を増やさずに、上流の機械 (メモリから取り出し、実行権限と整列を見て、`execInstWithSvc` で
    実行し、取り出せなければ Halted) について RISC-V と同じ 3 つの定理が言える。上流との一致は
    `scripts/arm64/upstream-step/check.sh` が `Adequacy.lean` の BEGIN/END の間の定義をそのまま上流の
    パッケージに貼って `Arm64.Step prog s s' ↔ A64.HwStep (evalSvc prog.svc) s s'` (フックの無いプログラム) を
    証明する (`Check.step_iff`、標準公理のみ。初回 21 s / 0.5 GB、上流のビルド込み)。上流を更新するときに
    `check-vendor.sh` と一緒に走らせる。
  - 定義: `A64.fetchMem` (整列、`canExec pc 4`、`decode (read32 pc)`。上流の `Program.fetchMem` のフック無し)、
    `A64.HwStep svc` (`exec`: Running で取り出せたら `execInstWithSvc svc i s`、`halt`: 取り出せなければ Halted)、
    `Code.LoadedA` (画像の語がメモリにあり実行可能、基底が 4 の倍数)、`A64.HwRun`。
  - 定理 (どの SVC ハンドラ `svc` でも): `Exec.hw_run`、`Exec.hw_safe` (D の中では機械は必ず 1 歩進め、その歩は
    すべて `A64.Step c P` の歩 = プロファイルの命令、アクセスは P の中、失敗も停止もしない)、`Exec.hw_final`
    (D を出たら事後条件)、`Exec.hw_terminates` (D に永遠に留まる実行は無い)、`VerifiedImg.hw` (関数仕様への適用)。
    `TypedTests/A64Adequacy.lean` で kernel 検査済みの sum (`A64Sum.sum_meets`) に適用 (`sum_hw`、標準公理のみ)。
  - 補題: `step_frame` (1 歩は P が書かせないバイトを変えず、どのバイトの権限も変えない)。ARM_LOG A-8 の
    「Step 全体の frame 補題は heartbeats を超えた」の件は、`access` の値で場合を分けてから `cases i` し、合わない
    構成子を `cases h` (構成子の不一致) で落とす形にすると 3 s / 0.65 GB で通った。`simp [access] at h` で落とすと
    whnf が上限を超える (同じ現象を確認)。原因は `access` の既定の腕の等式を simp が使うときの whnf と見ている。
    この補題は検査器の側の `MeetsF` (呼び出し先の frame) を Step から直接出すのにも使える (arm の判断)。
  - `exec_svc`: SVC 以外 (`access` が none でない命令) は SVC ハンドラに依らない。したがって定理は上流の
    `Syscall.standard` でも `noSyscalls` でも成り立つ。
  - 範囲外 (決めたこと): 上流の `Step` のフック (`externs`/`overrides`) は扱わない (フックはモデル化された関数で、
    NoCompiler の外部関数は `Lib.Ok` の仮定で扱う)。`Process/Semantics.lean` (ELF のロード、プロセスの初期状態) との
    関係も述べない: `Code.LoadedA` と `Entry`/`Mapped`/`Protected` がローダの約束として仮定に残る。
  - `NoCompiler.lean` には import を足していない (既存ファイルは変えない方針)。既定ターゲットの `TypedTests` が
    `TypedTests.A64Adequacy` 経由でビルドする。ライブラリの根に入れるかは arm の判断。
  - `lake build` (既定ターゲット) 成功、`sorry`/`axiom`/`native_decide` なし。

## 計測

| 対象 | 時間 | ピーク |
| --- | --- | --- |
| `lake build a64exec` (ライブラリはビルド済み、ドライバと C のリンク) | 約 1 分 | 0.5 GB 未満 |
| ドライバの速さ (ALU のループ 20 万歩) | 1.3 s (約 6.5 µs/歩) | |
| `a64_accepted_functions_do_not_get_stuck` (77 関数 × 100 回) | 約 55 s | 0.15 GB (テストとドライバ) |
| a64_exec の 4 テストを並列 3 で | 94 s | 0.15 GB |
| `a64_rejected_functions_survey` (拒否関数 × 300 回) | 約 8 分 | 0.14 GB |

## 見つけた問題

直すのは arm の担当。ここには再現手順だけ書く。

1. **musl-a64 strncpy の `extern fn __stpncpy` の宣言が本体と合わない** (2026-12-02、b577077 の corpus)。
   `tests/typed/corpus/musl-a64/strncpy.s` は `__stpncpy` を `stack 0` と宣言し、strncpy 自身は `stack 16` (自分の
   `stp x30, x19, [sp, #-16]!` の分だけ)。ところが `stpncpy.s` の `__stpncpy` の本体は入口で `stp x30, x19, [sp, #-16]!`
   (16 バイト) を使い、自分の署名も `stack 16`。strncpy の証明は `Lib.Ok` (宣言どおりの呼び出し先) を仮定するので
   定理としては正しいが、その仮定はこの本体では成り立たない: 実際にリンクすると __stpncpy が strncpy の許可の外
   (sp₀ − 32) に書く。
   再現: `cargo test --release -p nocompiler-typed --test a64_exec a64_extern_bodies -- --nocapture`
   (出力 `strncpy:strncpy: ... after 3 steps: write of 16 bytes at 6fffffe0 outside the permission (pc 210138)`。
   pc 210138 は __stpncpy の先頭の stp)。直し方の候補: 宣言を `stack 16`、strncpy を `stack 32` にする。複数ファイルの
   宣言と定義の照合 (`safe link` の AArch64 版、D-20 の残り) があれば機械的に見つかる。
   support-arm 50a2852 を取り込んだ後も同じ (__stpncpy は受理されるようになったが、署名は `stack 16` のまま)。

2. **上流の `decode` は、アーキテクチャ上は有効な一部の符号化を読まない** (健全性には影響なし: 読めない語には
   `A64.Step` が無いので、その語を含むコードの定理が出ないだけ)。`a64_decoders_agree_on_field_variants` の
   「LLVM decodes, upstream does not」111 語の内訳:
   - 論理即値の非正規形 (例 `12209e28` = `and w8, w17, #0xff00ff` で immr の上位ビットが立つ): ARM ARM の
     DecodeBitMasks は `R = UInt(immr AND levels)` で上位ビットを無視するが、上流の `decodeBitMasksValid` は
     `(immr &&& ~~~levels) == 0` を要求する (コメントに「`encode_of_decode` のための正規形」とあり、意図的)。
   - CONSTRAINED UNPREDICTABLE の書き戻しの重なり (`ldr x8, [x8], #8`、`stp x29, x30, [x29, #-24]!`) と
     `ldp` の同じ書き込み先 (`ldp x8, x8, [x10]`): 上流のコメントどおり意図的に拒否。llvm-mc も組み立てを拒否する。
   - バイトのレジスタ索引で S=1 (`ldrb w11, [x8, w0, uxtw #0]`、`strb w12, [x2, x3, lsl #0]`): 意図的 (コメントあり)。
   - `smulh`/`umulh` の Ra ≠ 31 (`9b492948`): 「should be one」ビット。
   - 上流が扱わない拡張 (PAC の `ldraa`/`ldrab`/`pacda`、非特権の `ldtr*`/`sttr*`)。
   clang/LLVM はどれも出さないので、コーパスでは起きない。手書きや別のアセンブラの出力では起きうる。
   再現: `NC_A64_DECODE_ALL=1 cargo test --release -p nocompiler-typed --test a64_decode variants -- --nocapture`。

3. **上流の `decode` が未割り当ての AdvSIMD 符号化を読む** (2 語、健全性には影響なし: SIMD は `A64.access` が
   none で `A64.Step` が無い)。`6f00fc90` (modified immediate で op=1、cmode=1111、o2=1) を
   `simdImmShift true true 0x0 0x0 0x1f …`、`6f10ed00` (shift by immediate の opcode 11101) を
   `simdImmShift true true 0x2 0x0 0x1d …` と読む。LLVM は (+fullfp16 でも) 無効な符号化とする。A-11 (SIMD の既定規則)
   で SIMD に歩を与えるときは、上流の評価器がこれらをどう実行するかを確かめる必要がある。
   再現: `printf 'decode 6f00fc90\nquit\n' | lean/.lake/build/bin/a64exec`、
   `printf '0x90 0xfc 0x00 0x6f\n' | llvm-mc --disassemble -triple=aarch64 -mattr=+v8.4a,+neon,+fullfp16`。

4. **nocompiler-arch の aarch64 デコーダ** (信頼基盤ではない。`nocompiler-ir` の lifter や逆アセンブル表示が使う):
   - 未割り当て/UNDEFINED の符号化を読む: `extr w…` で imms ≥ 32 (例 `1389e5ac` を `extr w12, w13, w9, #57`)、
     ロード/ストアで bit 21 = 1 の後置/前置インデックス (例 `38601408` を `ldrb w8, [x0], #1`)、`csel`/`csinc` で
     bit 11 = 1 (例 `1a81080a`)、sf=1 の `crc32w` (`9ad34b34`)。どれも LLVM は無効、上流も読まない。
   - 綴り: オフセット 0 の前置インデックスを `[x10]!` と書く (`a9800148` = `stp x8, x0, [x10, #0]!`)。llvm-mc はこの
     綴りを受けない。バイトのレジスタ索引の S=1 を `uxtw` と書き `#0` を落とす (`3860590b`)。
   - 読めない有効な語: `pacda`、`ldrab`、`ucvtf` (固定小数点のベクタ) の 4 語。
   (`addg`/`subg`/`smax` 即値などは LLVM 15 で該当拡張を有効にしていないための差で、不一致ではない。)
   再現は 2 と同じコマンド (`arch:` の行)。
