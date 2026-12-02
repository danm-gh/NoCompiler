# ARM_EXEC_LOG: 実行による健全性の保険 (D-21, 補足 2) と適合性 (B-13)

ブリーフ: `.kiro/exec-brief.md`。ブランチ: `a64-exec` (作業ツリー `/home/ec2-user/work/exec-wt`、`support-arm` の b577077 から分岐)。
背景: `.kiro/arm-support-brief.md`、`ARM_LOG.md`、`.kiro/arm-audit-vs-riscv.md`、`.kiro/arm-audit-addendum.md`。
このファイルと `.kiro/` だけで再開できるように書く。`ARM_LOG.md` は触らない (arm の担当)。

## 次の作業 (常に最新)

1. 補足 2 (d) 命令ごとの差分検査 (llvm-mc の符号化 / 上流 `Arm64.decode` / `nocompiler-arch` の aarch64 デコーダ)。
2. B-13 適合性 (`lean/NoCompiler/A64/Adequacy.lean`)。
3. 補足 5 (a) Core 載せ替えの棚卸し (読み取りのみ、表)。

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
