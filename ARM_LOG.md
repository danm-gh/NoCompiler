# ARM_LOG: AArch64 サポートの作業記録

ブリーフ: `.kiro/arm-support-brief.md`。ブランチ: `support-arm`。このファイルだけで作業を再開できるように書く。
新しい記録は各節の末尾に追記する。

## 0. ゴール (2026-12-01 更新版ブリーフ)

- 最終目標: production grade の複雑なファームウェア (physical AI など) の AArch64 バイナリについて、
  メモリ安全性と functional equivalence を証明できるようにする。設計判断はこの目標にスケールするかで評価する。
- 第一マイルストーン (M1): AArch64 版 `sum.s` を型検査でき、その規則が AArch64 の形式意味論 (Lean 4) に対して健全。
- M2: 整数演算・メモリアクセス命令へ規則を広げ、健全性証明・算術ソルバ・証明書検査・ケイパビリティ・
  関数契約・ループ不変条件をどこまで ISA 非依存にできるか調べて実装する。ABI は AAPCS64。

## 1. 調査結果 (2026-12-01)

### 1.1 外部の AArch64 意味論

| 候補 | Lean | 依存 | 規模・内容 | 評価 |
| --- | --- | --- | --- | --- |
| DeepMind `code-verification/arm64-semantics` (commit `8c8d371f1962ac73435c8eb148678991f5c3470d`, 2026-11-19) | v4.35.0 (一致) | `Arm64` パッケージは依存ゼロ | Trusted 17k 行。ISA 層 (Syntax 631, Decode 1299, Memory 397, State 738, Float 793, Eval 3072 行) は Linux syscall モデルを import しない。SIMD/FP, ldp/stp, 全アドレッシング, 原子命令, AES, CRC を含む。LLVM/Unicorn/Sail 差分テスト、`encode_of_decode` の証明あり (Testing 側) | 採用 |
| leanprover/LNSym | v4.35.0 (一致) | ELFSage, doc-gen4 | シンボリック実行器。命令カバレッジは暗号カーネル中心 | 第二候補。依存が重い |
| opencompl/sail-arm-lean | - | - | Sail Lean バックエンドは開発途中 | 将来の参照オラクル候補 |
| 独自最小意味論 | - | - | sum の数命令なら数百行 | ファームウェア規模 (SIMD, 原子命令, システム命令) に伸びない。不採用 |

計測 (このマシン, 16 コア):
- `lake -d Arm64 build` (Trusted 全体 177 モジュール) は 34 秒。ISA 層 6 モジュールは合計約 10 秒。
- カーネル評価: `Arm64.decode` を sum の 8 語に `decide +kernel` で適用して 0.25 秒以下 (ファイル全体)。
  誤った主張 (`decode w = none`) は `decide` が拒否することも確認。公理は `propext`, `Quot.sound` のみ。
- 記号実行: `simp [execInstWithSvc, ...]` で `ldr x3, [x0], #8` と `subs` の効果が素直な項に落ちる
  (`readReg64` の `idx == 31` 分岐と `AddWithCarry64` の 65 ビット加算が残る。補題で処理する)。

### 1.2 取り込み方の比較と決定

| 方式 | 長所 | 短所 |
| --- | --- | --- |
| lake `require` (git, subDir) | 上流追従が容易 | NoCompiler は「依存なし」が方針 (lakefile のコメント, trust.md)。install.sh の Lean 同梱とオフラインビルドが複雑化。リポジトリ全体 565MB を clone |
| ISA 層だけをベンダリング | 信頼基盤をリポジトリ内で監査できる。Linux syscall モデル (ファームウェアには不適) を信頼基盤に入れずに済む。ビルド 10 秒 | 上流の修正を手で取り込む |
| 独自実装 | 最小 | スケールしない、適合性テストなし |

決定: ISA 層 6 ファイル (`Arm64/Trusted/ISA/{Syntax,Decode,Memory,State,Float,Eval}.lean`) を
上流 commit を固定して **無改変で** `lean/Arm64/Trusted/ISA/` にベンダリングする。モジュール名は上流と同じ
`Arm64.Trusted.ISA.*` にしておき、将来 `require` へ切り替えても import が変わらないようにする。
無改変であることはスクリプトで検査する (`scripts/arm64/check-vendor.sh`)。
上流の `Semantics.lean` (Program/Step, Linux syscall を import) は取り込まず、ステップ関係は NoCompiler 側で定義する
(RISC-V と同じく「コード像から取り出してデコード、実行」)。SVC は M1 では許可しない。

### 1.3 NoCompiler の RISC-V 依存箇所

Lean (詳細は調査メモ。行番号は 2026-12-01 時点):
- 完全に RISC-V 固有 (信頼基盤): `Isa.lean` (Instr, decode), `Machine.lean` (State, exec), `Env.lean` (Linux syscall),
  `Step.lean` の `InstrOk`/`SysOk`/`Code.instr`/`HwStep`/`Step`, `Spec.lean` の `preservedRegs`/`Entry`/`Done` (ra, sp)。
- 型付き層で RISC-V 依存: `Typed/Check.lean` (`instrAt` が RISC-V 構成子で分岐), `CheckBase.lean` の `STy.reg` (r = 0 を
  ゼロレジスタ扱い), `initTy` (sp = 2), `writesReg`, `keptRegs`; `Sound/*` のうち Arith*, MemLoad, MemStore, Branch,
  Ret, Call*, Frame*, Ecall, TrackStep, Runner, Main (約 4.5k〜5.5k 行, 150〜200 定理) が `exec` を構成子ごとに展開。
- ISA 非依存 (そのまま使える): `Typed/Lang.lean` の IExpr/Constr/Cap/Sig (ただし `Reg := Fin 32`, `Word` を Isa から借用),
  `Lin`, `Presburger`, `Search` (証明書 `Cert.check_sound`, `Query.check_sound`), `STy.ent` とその健全性 `STy.ent_sound`
  (仮定は `S.hyps` だけ、機械状態に触れない), `Bytes`, `Region`/`Perm` (Step.lean)。
- `Sem.lean` (署名の意味) は形は ISA 非依存だが `State.reg`, `State.mem : Word → Byte`, `Reg.sp` を直接使う。
- `Rel/` (等価性) も `Instr`/`exec` を直接使う。

Rust:
- RISC-V 固有: `nocompiler-typed/src/{isa.rs, asm.rs (テキスト/疑似命令/%pcrel), check.rs (step 2221-2642, RA/SP/A7/x0),
  cfg.rs, indirect.rs, object.rs, export.rs}`, `nocompiler-rel/src/{prove.rs:301 CFLAGS, kernel.rs (nocompiler_rv::elf)}`。
- ISA 非依存: `syntax.rs` (`Reg::parse` だけ依存), `sig.rs` (`syscall_sig` 以外), `lin.rs`, `formula.rs`, `presburger.rs`,
  `ledger.rs`, `link.rs`。
- 既存の AArch64 資産: `nocompiler-arch/src/aarch64` (objdump 互換デコーダ), `nocompiler-asm` (1 行単位の A64 パーサ/エンコーダ,
  ラベルなし), `nocompiler-ir/src/lift/aarch64.rs` (NZCV を持つ lifter)。型検査器の入力にはラベル・注釈・ディレクティブが要るので
  パーサはそのままは使えない。エンコーダは「テキストとオブジェクトの一致」検査のオラクルに使える。

### 1.4 ビルド状況 (作業開始時)

- `lake build` (lean/): 既にビルド済み (`.lake/build`)。
- `cargo test --release -p nocompiler-typed`: 全 green, 約 40 秒。
- ホストは x86_64。clang 15 / llvm-mc は aarch64 ターゲットあり。qemu-aarch64 なし。

## 2. 設計方針

評価軸は「ファームウェア規模の AArch64 バイナリに伸びるか」。

1. **意味論は差し替え可能な大規模意味論**: DeepMind の ISA 層を信頼基盤として使う。NoCompiler 側の信頼基盤に足すのは、
   コード像からの取り出し、ステップ関係 (`A64.Step`), AAPCS64 の `Entry`/`Done`/`VerifiedImg`, 署名の意味 (`A64.Meets`) だけ。
2. **ISA 非依存の中核を先に作る**: プログラム論理 (`Reach`, `Exec`, 逐次合成, ループ規則, 整礎な順位による停止性) を
   ステップ関係で抽象化したモジュール (`NoCompiler/Core/`) を新設し、AArch64 はそのインスタンスにする。RISC-V も M2 で
   同じ中核に載せ替える (既存証明を壊さないため M1 では触らない)。
3. **型付き層の再利用**: Lang (IExpr/Constr/Cap/Sig), 含意判定 `STy.ent` と証明書検査、ケイパビリティの定義はそのまま使う。
   AArch64 のレジスタは Lang の `Reg = Fin 32` に `x0..x30 ↦ 0..30`, `sp ↦ 31` で写す (xzr は場所ではないので番号を持たない)。
   `STy.reg` の「0 はゼロレジスタ」規則は使わず、A64 側で自前の参照関数を使う。
4. **フラグ (NZCV)**: 型状態に「フラグは `a − b` (または `a + b`) の比較結果」という関係を持たせる。`subs`/`adds`/`cmp`/`cmn` が
   設定し、`b.cond`/`csel` 等が使う。sum の `subs` + `b.ne` の特例にはしない。
5. **終了性**: ループ区間と測度 (`decreases`) から辞書式順位を作る ISA 非依存の補題で示す。
6. **メモリ**: 上流のメモリはバイトごとのハードウェア権限を持ち、権限のないアクセスは例外 (status) になる。署名の意味に
   「ケイパビリティとスタックの領域は実メモリ上で読める/書ける」ことを前提として加える (環境の前提。RISC-V にはない)。
   証明上の権限 `Perm` (読む/書くバイトの集合) は RISC-V と共通。
7. **ABI (AAPCS64)**: 引数 x0-x7, 戻り値 x0-x1, callee-saved は x19-x28, x29 (fp), sp。x30 は戻り先。x18 はプラットフォーム予約
   (呼び出し側は保存を期待しない扱い、関数は書かない方針を M2 で決める)。x16/x17 は veneer が壊しうる。v8-v15 の下位 64 ビットは
   callee-saved (SIMD の型付けは M2 以降。M1 は SIMD 命令を拒否するので v レジスタは変わらず、保存は自明)。
8. **Rust 側**: 注釈文法 (`syntax.rs`) とソルバは共有し、レジスタ名の解釈を ISA で切り替える。AArch64 テキストの前段と型推論は
   新モジュール。Lean 記録の書き出しは RISC-V と同じ形式 (点ごとの型 + コード像)。
9. **functional equivalence (2026-12-01 ユーザ回答)**: 比較対象は RISC-V の `Rel/` と同じく、
   original binary と optimized binary (どちらも AArch64) の間の等価性。`Rel/Spec.lean` の `Run`/`Obs.Eq`/`PartialEquiv` は
   `Code`/`Step c Perm.top`/`State.reg`/`exit`/`trace` で書かれているので、機械を抽象化すれば形はそのまま使える。
   方針: (a) `Run` を `Core` のステップ関係で書き直した ISA 非依存版 (`Core.Run`, `Core.PartialEquiv`) を作り、観測は
   「pc、終了状態、出力レジスタ (AAPCS64 では x0, x1)、スタック領域以外のメモリ、AAPCS64 の callee-saved」に揃える。
   (b) AArch64 の等価性の主張は `A64.Step c Perm.top` (権限すべて) 上の `PartialEquiv` とし、`A64.Meets` 2 つと合わせて
   全等価 (`equiv_of_meets` 相当) を得る。(c) 証明書検査 (`Rel/Check`, `Dag*`, `Norm*`) は記号値 (`Tm`) の上で動き、
   ISA 依存は「1 命令の記号実行」(`Rel/Exec.lean`, `SoundStep.lean`) に集中している。ここを ISA ごとの記号実行関数 +
   その健全性補題に分け、比較・正規化・SMT 部分は共有する。フラグ (NZCV) は記号値として状態に加える。
   型検査器側でも、等価性で使う「不変条件 + ケイパビリティ」を `Ty` が表せるよう、`Ty`/`Holds` を RISC-V と共通の形に保つ。
10. **開発体験の統一 (2026-12-01 ユーザ要望)**: RISC-V と AArch64 で CLI のコマンド・フラグ、注釈構文、エラーメッセージ、
    cargo nocompiler / skills / examples / docs、Lean 記録の書き出しと検査の流れを揃え、ISA の違いはターゲット指定
    (`--target riscv64|aarch64`) か ELF ヘッダ (`e_machine` = EM_RISCV 243 / EM_AARCH64 183) とソースの自動判別だけで吸収する。
    具体的には:
    - `nocompiler safe check|prove|link`, `nocompiler equiv`, `verify` は同じサブコマンド・同じフラグ。`.s` は
      先頭の `.arch`/レジスタ名から判別し、曖昧なら `--target` を要求する。
    - 注釈 (`#: fn ... in ... borrow ... where ... out ... stack`, `inv`, `join`, `with`) の文法は共通。違いはレジスタ名
      (`a0` か `x0`) だけ。`syntax.rs` の `Reg::parse` を ISA 引数つきにする。
    - エラーは同じ `Rule` 名 (`mem-bounds`, `loop-decreases`, `ret-preserved` ...) と同じ文面の型。コーパス
      (`tests/typed/corpus/`) に ISA 別ディレクトリを足し、同じ `#! expect` 形式で検査する。
    - Lean 記録は同じ形 (`def sig_*`, `def fn_*`, `def code : Code`) を書き、`theorem chk_f : fn_f.check code = true :=
      by decide +kernel` で検査し、`Meets` を得る流れも同じ。違いは import (`NoCompiler.A64.*`) と名前空間だけ。
    - 内部でも Lean 側は `Fn`/`Ty`/`check`/`check_sound`/`Meets` を同名で ISA の名前空間に置き、将来 ISA 引数つきの
      一つの定義へ寄せる。
11. **example に overfit しない (2026-12-01 ユーザ要望)**: 型検査規則・補題・ソルバ・推論は命令クラスやパターン一般に
    対して定義する。example 固有の特例・ハードコード・形の決め打ちは入れない。検証は複数の異なる example
    (既存 RISC-V examples の AArch64 版、clang -O0/-O2 出力) で行う。
    規則の作り方: 命令クラスごとに「正確に追える場合 (線形な値・フラグ関係)」と「健全な既定 (結果は任意の 64 ビット語、
    フラグは不明)」の二段にし、追えない形は拒否ではなく既定に落とす。拒否するのは安全性が言えない場合だけ
    (範囲外アクセス、sp の不正な更新、プロファイル外命令)。
12. **未対応 (明示的に範囲外)**: SVC/例外/割り込み/MMIO/システムレジスタ/バリア/多コア/弱メモリ。ファームウェアには必要なので、
   環境モデルを差し込めるよう `Step` に SVC やフック用の口を残しておく。

## 3. 進捗

- 2026-12-01: 調査、ARM_LOG.md 作成。
- 2026-12-01: 上流 ISA 層 6 ファイルを `lean/Arm64/` にベンダリング (`scripts/arm64/check-vendor.sh` で同一性検査、NOTICE 追記)。
  `lean/Arm64.lean` は NoCompiler 独自の root (precompileModules の plugin 初期化子に root モジュールが要る)。
- 2026-12-01: `NoCompiler/Core/Reach.lean` (ISA 非依存の Reach/Exec, 順位規則 `Reach.wf`)、`NoCompiler/A64/{Machine,Spec,Sem,Check}.lean`。
  `lean/TypedTests/A64Sum.lean`: AArch64 の sum を手書き記録で `decide` で受理、否定例 6 つ (短いバッファ, 測度, 不変条件,
  pre-index, b.eq, ret x1) を拒否。
- 2026-12-01: **M1 の Lean 側完了**。`A64.Fn.check_sound : f.check c = true → A64.Meets c [(entry, 4·size)] entry T σ`
  (`lean/NoCompiler/A64/Sound/Main.lean`)。`TypedTests.A64Sum.sum_meets` は標準公理 (propext, Classical.choice, Quot.sound)
  のみに依存。`sorry`/新規 `axiom`/`native_decide` なし。`lake build` (既定ターゲット 394 ジョブ) 成功。
  構成: `Core/Reach` (ISA 非依存の Reach/Exec/`Reach.wf`)、`Core/Rank` (互いに素なループ区間と測度からの辞書式順位,
  ISA 非依存)、`A64/Sound/{Basic,Values,Rules,Step,Load,Succs,Entry,Ret,Main}`。
  再利用した既存資産: `Typed.Lang` (IExpr/Constr/Cap/Sig)、`Typed.Sem` のケイパビリティ・分離・pool の定義、
  `STy.ent`/`entEqMod` とその健全性 (証明書検査込み)、`HasInt` の補題群 (`Sound/Word`)、置換の補題。
  RISC-V 側のファイルは変更していない。

- 2026-12-01: 規則の一般化 (追えないオペランド・フラグは拒否せず健全な既定へ。`addSubImm` の未知オペランド、`cbz` の未追跡
  レジスタ、`b.cond` の未知フラグ/未対応条件)。証明も更新済み。
- 2026-12-01: **M1 の Rust 側と CLI 統合完了**。
  - `crates/nocompiler-typed/src/target.rs`: `Target { Riscv64, Aarch64 }`。レジスタ名、呼出規約で固定のレジスタ、ELF `e_machine`、
    テキストからの自動判別。`syntax::parse_annot_for` / `sig::resolve_for` がターゲットを取る (RISC-V の既定動作は不変)。
  - `src/a64/{parse,check,export,cli}.rs`: テキスト前段 (`//` と行頭 `#` はコメント、`#:` は注釈)、Lean の `succs`/`retOk` と
    一対一の推論 (`freshAt` の番号付けも同じ)、Lean 記録の書き出し、`check` の CLI (RISC-V と同じ出力形式とフラグ。未対応フラグは名前を出して拒否)。
  - `nocompiler safe check FILE.s` は `--target` / `--image` の ELF ヘッダ / テキストから判別して振り分け。
  - `nocompiler safe prove FILE.s` は AArch64 なら `--target=aarch64-unknown-elf` で組み立て・リンクし、同じく関数ごとに
    `decide +kernel` で証明。`examples/typed/a64/sum.s` は `proved` (1.3 秒, 標準公理のみ)。RISC-V の sum も従来どおり `proved`。
  - `cargo test --release -p nocompiler-typed` 全 green、clippy 警告なし。

- 2026-12-01: **M2 の一般化 (第 1 段)**。Lean 規則と証明、Rust 推論の両方:
  - 純粋なデータ処理命令の一般規則 `dpDest` (論理演算・シフト・ビットフィールド・extr・add/sub 全形・adc/sbc・csel 系・
    dataProc1/2/3 (clz, rev, udiv/sdiv, lslv, madd/msub/mul ...)・adr/adrp、32 ビット形を含む)。結果は未知語、フラグを書くものは
    フラグ不明。`dp_exec` は 14 構成子すべてで「1 レジスタ書き込み (+フラグ) + pc+4」を上流の評価器から示す。
  - `ccmp`/`ccmn`: フラグ不明。`orr xd, xzr, xm, lsl #k` は正確 (xm·2^k)。
  - `subs`/`cmp` 後の全条件 (CS/CC/HI/LS/GE/LT/GT/LE)。オペランドの符号なし/符号付き代表元を新変数 x, x+1 で導入
    (`urepT`/`srepT`)。C = (b ≤ a 符号なし)、N≠V = (a < b 符号付き)、Z = (a = b) を AddWithCarry64 から証明 (`Sound/Cond.lean`)。
  - Rust の結合 (join): 全経路にあるが値の異なるレジスタは新変数 (「任意語」より強く、辺で具体化される)。
- 2026-12-01: **複数 example での確認 (overfit 対策)**。`tests/typed/corpus/a64/`: clang 15 -O1 (-O2 も同一出力) の
  sum, maxv (csel), count_lt (cinc, 符号なし n), dot (2 つの借用, madd), last (`add x8, x0, x1, lsl #3` と `ldur [x8, #-8]`)
  の 5 関数を注釈付きで受理、`nocompiler safe prove` で 5 つとも kernel 証明 (各 3 秒前後)。否定例 8 つ
  (mem-bounds ×2, loop-inv ×2, loop-decreases, ret-preserved, profile, stack-shape) は期待どおり拒否。
  `tests/corpus.rs` はターゲットを判別して振り分け。`tests/a64_lean.rs`: Rust が受理したコーパス関数を組み立て・リンクし、
  Lean が受理することを確認 (わざと壊すと赤になることを確認済み)。

- 2026-12-01: ロードの一般化 (Lean 規則・証明・Rust)。全幅・符号 (ldr x/w, ldrb, ldrh, ldrs{b,h,w}, ldur 系)、
  ゼロ拡張の結果は `0 ≤ x < 2^(8·bytes)`、符号拡張は任意語 (未追跡)。アドレス `[xn, xm, lsl #k]` (64 ビット索引) は正確、
  `uxtw`/`sxtw` の 32 ビット拡張は未追跡 (mem-bounds で拒否)。コーパスに bsum (ldrb), hsum (ldrsh), idx
  (`[x0, x2, lsl #3]`, 符号なし比較 `b.hs`, `u64(i)` 型) を追加し 3 つとも kernel 証明。否定例 3 つ追加 (計 11)。
  コーパス合計: 受理 8 関数 (全て kernel 証明)、拒否 11。

- 2026-12-01: **`--certs` の AArch64 版** (コミット 9bed983)。`A64.Fn.check_of_parts_n` を追加し、`certgen::generate_a64` が
  RISC-V と同じ log モード (CERT/ENT/SPLIT) で証明書を集め、点ごとの `chk_<f>_<k>` (`decide +kernel`, 表の証明書を照合するだけ)
  と `meets_<f>` (`A64.Fn.check_sound`) を書く。`nocompiler safe check X.s --image E --export-lean O --prove --certs`。
  テスト `tests/a64_lean.rs::a64_corpus_certs` (o1_dot, o1_idx, o1_maxv)。
  レコード定義 (`def fn_<f>`) だけに `set_option maxHeartbeats 0 in` と `maxRecDepth 100000 in` を付けた: 96 ロードの関数
  (195 点) のリテラルのエラボレーションが既定の 200000 heartbeats と再帰深さ 512 に当たった (どちらも実測)。証明探索ではなく
  データの展開で、kernel 検査の定理 (`chk_*`, `meets_*`) は別宣言なので影響しない。
  計測 (直線コード: `ldr x10, [x0, #8i]; add x9, x9, x10` を N 回、`/usr/bin/time -v`, scope MemoryMax=16G スワップなし,
  ピークは最大の子プロセス = lean):

  | N (点数) | モード | 時間 | ピーク RSS | 結果 |
  | --- | --- | --- | --- | --- |
  | 32 (65) | search (`decide +kernel` 1 本) | 31.5 s | 6.09 GB | proved (再起動前の計測、上限なし) |
  | 32 (65) | `--certs` (収集 + kernel) | 44.5 s | 1.33 GB | proved |
  | 96 (195) | `--certs` (収集 + kernel) | 11 m 53 s | 4.85 GB | proved |
  | 96 (195) | `--certs` の kernel 検査だけ | 11 m 00 s | 4.82 GB | proved |
  | 96 (195) | search | 走らせていない (32 で 6 GB のため) | | |

  読み: `--certs` はピークメモリを 32 点で 4.6 分の 1 にするが、時間は短くならない。96 では時間の 9 割以上が kernel 検査で、
  1 点あたり 0.7 s (N=32) → 3.4 s (N=96) と点数に対して超線形。この例では直線コードでロードごとに事実が 2 つ増え、各点の
  型が前の点の事実を全部持つ (点の型の大きさが O(N)、全体で O(N²))。改善候補: 使わない事実を辿り着いた点で落とす
  (レコード側の最小化。Lean の検査は変えずにレコードを小さくできる)。

- 2026-12-01: **32 ビット形 (監査 A-1) と拡張索引ロード (監査 A-2)** (コミット cf2d8bd)。
  - 32 ビット形: `w` レジスタの add/sub/adds/subs/cmp/cmn/neg (即値と lsl シフト)、mov、cbz/cbnz。結果は新変数 x で
    `0 ≤ x < 2^32 ∧ 2^32 ∣ e − x` (`write32`、e は 64 ビットの和・差)。フラグは `Flags.w32` を持ち、`Flags.modulus` は
    2^32 か 2^64、`flagsOf` が AddWithCarry32/64 を選ぶ。条件の証明 (`Sound/Cond.lean`) は幅に依らない `flag_core` に
    書き直した。`urepT`/`srepT` は幅を引数に取り、事実の有無に関係なく常に x, x+1 を導入する (Rust と番号を合わせるため)。
  - 拡張索引 `[xn, wm, uxtw #k]` / `[xn, wm, sxtw #k]`: `ldrAddr S y` が索引の下位語を表す新変数 y = `freshAt S` を導入し、
    事実 `0 ≤ y < 2^32` (sxtw は `−2^31 ≤ y < 2^31`) と `2^32 ∣ i − y` を返す。`succs` はその事実を足した S1 で
    ケイパビリティを確かめ、ロード値は `freshAt S1`。健全性 (`Sound/Load.lean`): 索引の値で `ι` を 1 回、ロード値で
    もう 1 回更新する。書き戻しの型は基底レジスタの型だけで決まる (`ldrAddr_wb`) ので、y とロード値の変数が
    同じかどうかの場合分けは要らない。`[xn, xm, sxtx/uxtx #k]` は 64 ビット索引 (lsl と同じ) として扱う。
  - Rust: `Addr::RegW(base, ix, ext, k)`、`fresh_at` の呼び順と事実の順を Lean と同じにした。
  - コーパス (clang 15 -O1; -O2 も同じ出力): o1_usum, o1_count_nz, o1_bump (32 ビット)、o1_clamp_idx (`cmp w2, w1; b.hs`
    と `uxtw #2`)、o1_get_sxtw (`sxtw #3`、事前条件 `n ≤ 2^31`)。否定例: neg_usum_short, neg_usum_highword,
    neg_bump_wrong, neg_bump_wrap, neg_clamp_idx_hi (b.hi), neg_clamp_idx_x64 (64 ビット比較で 32 ビット索引),
    neg_get_sxtw_big (`n ≤ 2^31` なし: i = 2^31 が負に符号拡張される)。合計: 受理 13 (全て `a64_lean.rs` で kernel 証明、
    o1_clamp_idx は `--certs` でも)、拒否 18。
  - 確認: `lake build` (397 ジョブ) 成功、`cargo test --release -p nocompiler-typed` 全 green、clippy 警告なし、
    `grep sorry|native_decide|axiom` は A64/Core でなし。
  - 既知の不一致 (健全側): Lean の `write32` は書き込み先が xzr (`cmp w…`) でも事実を足し、Rust は足さない。Rust の方が
    弱いだけなので辺検査は通る。

- 2026-12-01: **監査 A-3 (定数・ビットフィールド・マスク・定数乗算)**。Lean `valInfo` (Check.lean) と健全性 `valInfo_sound`
  (新ファイル `Sound/Val.lean`)、Rust `Ins::Val`/`ValOp` と `val_info`。
  - 規則は命令クラス単位で、上流の評価器 (`execMoveWide`, `evalBitfield`, `evalLogical`, `execDataProc3`) の式から証明した:
    - 定数: `movz`/`movn` (両幅)、`orr` のビットマスク即値を xzr から、`movk` は元の値が定数のとき (値は上流の式を
      BitVec で評価したリテラル。kernel の Nat 演算は GMP 加速なので `decide` で重くない)。
    - `UBFM`: `lsr #r` (`2^r·y ≤ u < 2^r·y + 2^r`、u は符号なし代表元)、`lsl` (64 ビットは正確、32 ビットは write32)、
      `ubfx` (lsb 0 なら `e mod 2^w`、それ以外は範囲だけ)、`ubfiz` (`2^k·(e mod 2^w)`)。`uxtb`/`uxth` は lsb 0 の ubfx。
    - `SBFM` は 64 ビットの `asr` だけ (符号付き代表元で同じ形)。`sxt*`/`sbfx` は未知語のまま (理由: 上流の一般経路の
      符号埋めの補題が重く、clang -O1/-O2 では拡張つきロードに畳まれることが多い)。
    - `and` 即値: 下位マスク `2^w − 1` は `e mod 2^w`、連続した 1 の並び `2^j − 2^k` は「`e mod 2^j` を 2^k の倍数に
      切り下げ」(`alignFacts`)。clang が `p[i >> 2]` を `lsl` + `and #~7` に、`(unsigned char)(i*4)` を `and #0xfc` に
      する形を受理するため。
    - `madd`/`msub`/`mul`/`mneg`: 片方の因数が定数のとき線形 (`c ± k·e`)、32 ビットは write32。
  - 新変数は x (と x+1)。Rust の番号付けと事実の順は Lean と同じ。Rust の `Movz` は `Val Const` に統合した。
  - コーパス追加 (clang 15 -O1、-O2 は o1_* と同じ出力; half_sum は -O2 版。-O1 版は `csinc` で回数が未知になり拒否。
    `csel` 系の精密化は A-4 の後に検討): 受理 o1_lut, o1_nib, o1_getb, o1_get3, o1_rowcol, o1_get70k, o1_mid, o1_geta,
    o1_get_half, o1_lutw, o2_half_sum。拒否 neg_lut_small, neg_nib_small, neg_getb_short, neg_rowcol_col,
    neg_get70k_short, neg_mid_hi, neg_geta_hi, neg_get_half_short, neg_lutw_small, neg_half_sum_short。
    (最初 neg_mid_wrap として「n の上限なし」を拒否例にしたが、8n バイトの借用が有効なら 4(lo+hi) は 2^64 未満で
    実際に安全だった。受理が正しいので hi ≤ n の誤りに差し替えた。)
  - -O0 は全関数がスタックフレームを使うため A-6〜8 (ストア・フレーム) まで拒否 (stack-shape)。

- 2026-12-01: **監査 A-4 (tbz/tbnz、adds/cmn 後の条件)**。
  - `tbz`/`tbnz rt, #b`: 新変数 x = `e mod 2^(b+1)` (`lowFacts`)、ビット b が 0 ⇔ `x < 2^b`。両辺に事実と条件を足す
    (`tbz_sound`, `Sound/Val.lean`。`Nat.testBit` と `Nat.mod_pow_succ` から)。b ≥ 64 は両方向そのまま。
  - `adds`/`cmn` 後: CS/CC/HI/LS は符号なし代表元の和 `ua+ub` と M (2^64 か 2^32) の比較、GE/LT/GT/LE は符号付き代表元の和
    `sa+sb` と 0 の比較 (`flag_core_add`: C ⇔ `M ≤ ua+ub`、Z ⇔ 和が 0 か M、N≠V ⇔ `sa+sb < 0`。AddWithCarry64/32 から)。
    MI/PL/VS/VC は sub と同じく未追跡。
  - cbz/cbnz の 32 ビット形は A-1 で済み。
  - コーパス (clang 15 -O1、-O2 同一): 受理 o1_get_int (`tbnz w2, #31` + 符号付き 32 ビット比較 + uxtw)、o1_sign_bit
    (`tbnz x1, #63`)、o1_gneg (`cmn x1, #8; b.le`)、o1_gk (`cmn x2, #3; b.lt`、借用が p の 24 バイト前から)、o1_bit3。
    拒否 neg_get_int_tbz, neg_sign_bit_62, neg_gneg_lt, neg_gk_before (C の gk は i = −3..−1 で p の前を読む実バグ),
    neg_bit3_small。
  - 気づいた未対応 (D 段で扱う): A64 パーサはコード中の `.p2align` を無視している。clang が関数内にループ整列の
    `.p2align` を出すと、Lean が見る画像には nop があり命令番号がずれる (RISC-V は nop を命令として入れている)。

- 2026-12-01: **監査 A-5 (adrp の静的データ)**。RISC-V の I30/I32 と同じ規則にした。
  - Lean: `adr`/`adrp` は命令のアドレス (`f.pcOf k`) が既知なので結果は定数 (`adrVal`、`valInfo` に入れた)。`:lo12:` は
    復号済みの即値なので既存の add/ldr 規則のまま。静的データの能力はシグネチャの borrow (`ℓ ↦ bytes[n] ro`) と
    `pre` の `ℓ = 番地` で表す (RISC-V の `TypedTests/Static.lean` と同じ形)。`nop` 規則も追加 (`isNop`)。
    `nop` を `succs` の独立した場合にすると `succs_sound` の `split` が既定の heartbeats を超えた (上限を上げても
    内部の whnf が 200000 で止まった) ので、既定規則の分岐の中に入れた。
  - Rust: A64 パーサがデータ節を読む (RISC-V の `asm.rs` のデータ処理を `DataCtx` のメソッドにして共用)。
    `adrp xd, sym` = `ℓ + off − lo`、`:lo12:sym` = `lo` (lo は `sym+off` ごとの変数で `0 ≤ lo < 4096`、
    `4096 ∣ ℓ + off − lo`。画像があれば定数)。読み出し専用の記号は暗黙の ro 能力 (シグネチャに追加して export も同じ)、
    書き込み可能な記号は `@sym` の能力がシグネチャに要る (無ければ static-data で拒否)。
  - 画像での番地: 記号表から。アセンブラ局所ラベル (`.LCPI0_0` など) は記号表に無いので、リンク済みの
    `adrp` と対になる `:lo12:` 命令を復号して求める (信頼しない。Lean が定数で検査する)。
  - 決定: AArch64 のリンクは `ld.lld --no-relax`。理由: 既定では ld.lld が `adrp` + `add :lo12:` を `nop` + `adr` に
    書き換え、ソースの命令列と画像が一致しなくなる (実測: o1_static_tab で発生)。`safe prove` (`ldflags_for`) と
    `a64_lean.rs` に入れ、docs に記載。
  - コード節の `.p2align` を nop 命令として入れるようにした (A-4 で気づいた件)。
  - コーパス: 受理 o1_static_tab (`.rodata.cst32` の int 表、uxtw)、o1_static_msg (`.rodata` の文字列)、
    o1_static_local (`.Ltab`、復号経路)、o1_static_rw (`.bss`、`borrow @counter`、`[x8, :lo12:counter]`)。
    拒否 neg_static_tab_bound, neg_static_msg_bound, neg_static_rw_nocap (static-data)。4 つとも
    `safe prove` で kernel 証明 (標準公理のみ)。o1_static_tab は `--certs` テストにも追加。
  - 合計: 受理 33、拒否 36。

- 2026-12-01: **`--certs` の点ごとの事実の削減** (Rust のレコード側だけ。Lean の検査は不変)。
  - 後ろ向き解析 `needs`: 各点で、以降が値を読むレジスタ (アドレス、分岐の比較、フラグを立てる演算の入力、値を
    必要とする書き込みの入力、戻りでの保存レジスタと式つきの out)、存在だけ要るレジスタ (戻りの out)、フラグの要否。
  - `forget`: 注釈のない点の型から、要らないレジスタとフラグを落とし、残るレジスタ・フラグ・能力・静的データの変数と
    (変数の共有で) つながらない事実を落とす。Rust はこの弱い型から先を計算し直すので、新変数の番号も Lean と一致する。
    弱めただけなので Lean の辺検査は通る (通らなければ Lean が拒否するだけで、健全性には関わらない)。
  - 全コーパスの判定は不変、`a64_lean.rs` (search と certs) も通過。
  - 計測 (同じ直線コード、`--certs`、MemoryMax=16G スワップなし):

  | N (点数) | 以前 | 削減後 |
  | --- | --- | --- |
  | 32 (65) | 44.5 s, 1.33 GB | 7.7 s, 0.85 GB |
  | 96 (195) | 11 m 53 s, 4.85 GB | 25.6 s, 1.68 GB |

    超線形だった原因 (各点が前の全ロードの事実と和の式を持つ) が消え、点あたり 0.13 s 前後でほぼ線形。
    search モードの大きい N は指示どおり走らせていない。

- 2026-12-01: **監査 A-6 (ストア)**。
  - Lean: `Holds.mem : s.mem = E.s0.mem` を `MemOk` に置き換えた: 入口で読める/書けるバイトは今も読める/書ける、
    能力は今のメモリで有効。上流の `write8` は権限を変えず lazyFree を落とすだけ (`MemMono`、`memMono_writeSized`)
    なので、ストアで `MemOk` の前半は保たれる。後半は能力がメモリを読まないとき (フィールドなし、トークンなし:
    `Fn.fieldless`) に保たれる (`valid_of_fieldless`)。`RuleCtx` に排他 (rw) 能力の書き込み許可 `permW`
    (`perm_caps_w`: シグネチャの `writeRegions`) と `mappedW` を足した。
  - ストア規則 `strSuccs`: アドレスはロードと同じ `ldrAddr`、`capForW` (排他能力の中)、`fieldless`、書き戻しの
    基底と rt が同じなら拒否。結果の型は書き戻しだけ (メモリの値は追わない)。`str_sound` (`Sound/Store.lean`)。
    `succs` の大きな `match` に腕を足すと `split` が重くなるので、既定規則の分岐の中に入れた (nop と同じ)。
  - Rust: `Ins::Str` (str/strb/strh/stur…、`wzr`/`xzr` も)、`cap_for_w`、`fieldless`。`needs` はアドレスのレジスタだけ読む。
  - 決定: フィールドつき能力がある関数のストアは当面 profile で拒否。理由: メモリの値を追わないので、フィールドの
    バイトへの書き込みで能力の有効性が崩れないことを示せない。RISC-V の Inv のようにケイパビリティごとの状態を
    持たせるのは A-7 (スタックのスロット) と合わせて行う。
  - コーパス (clang 15 -O1 -fno-builtin、-O2 同一): 受理 o1_fill (ストアのループ)、o1_set (uxtw ストア)、
    o1_copy (ro から rw へ)。拒否 neg_fill_ro (ro 借用へのストア)、neg_set_hi、neg_copy_short。3 つとも kernel 証明。
  - 合計: 受理 36、拒否 39。

- 2026-12-01: **(3) の一部を先に (D-19/D-22/E-24/E-25、B-14/B-15 の文書)**。理由: A-7 (フレーム) は Ty にスロット、
  辺検査の部分型、メモリの read/write 往復の補題 (read64 ∘ write64) が要り、この区切りでは終わらない大きさ。
  先に小さく独立した同等化を済ませ、A-7 の設計は 3.2 に書いた。
  - D-19: `--object` (関数ごとの命令数とオブジェクトの記号サイズを比べる。ld の書き換えや疑似命令の展開違いを検出。
    `object::symbol_sizes_any` を足し、AArch64 の ET_REL も読む)、`--export-json` (検査済みレコードを JSON に)、
    `--loops interval` (受理。natural は入れ子ループ A-9 なので理由つきで拒否)。`with` ヒントは未。
  - D-22: `tests/a64_lean.rs::a64_object_compare` (clang の出力で一致、命令を足すと不一致で失敗)。
  - E-24: `lean/TypedTests/A64Audit.lean`: o1_set のレコードを受理し、誤った 4 変種 (ro 借用、1 要素短い借用、
    b.hs→b.hi に変えたコード、成り立たない事実を足したレコード) を kernel が拒否することを `decide` で確かめる。
  - E-25: `examples/typed/a64/set.s` (clang の出力そのまま + set のシグネチャ) と `src/{store,static}.c`。
  - B-14/B-15: `docs/isa/environment.md` に AArch64 節 (意味論の出所、AAPCS64、x16/x17/x18 は preserved でない、
    整列の前提、`--no-relax`)。

- 2026-12-01: **監査補足の組み込み (3.5) と補足 3 の一部**。
  - 補足 3b: `cmp w…` の既知の差を解消 (Rust の `write32` も xzr で事実を足す)。全コーパスの判定と `a64_lean.rs` は不変。
  - 補足 3a: `tests/a64_lean.rs::a64_generated_agree`: 値の規則 (両幅の add/sub、lsl/lsr/asr、ubfx/ubfiz、マスク、
    定数、mul、cmp + b.hs、tbz、uxtb) から乱数 (固定種) で 24 本の直線コードを作り、マスクしたバイトロードで終える。
    Rust が受理したものは Lean がリンク済みコードで受理しなければならない (Rust の規則が Lean より強い、または新変数の
    番号がずれると Lean が拒否する)。わざと壊した規則 (Rust の lsr の事実を `u < 2^r·y + 1` に強める) で 2 本が
    Lean に拒否され赤になることを確かめて戻した。約 40 秒、ピーク 0.9 GB。
  - 残り: 拒否側の一致 (補足 3c、同じ命令で同じ Rule 名)、ストア・ロード・分岐を含む生成。

- 2026-12-01: **監査 A-7 (フレーム)**。
  - Lean: `Ty.slots : List (Int × IExpr)` (エントリ sp₀ + c の 8 バイト語の型)。`Holds.sp` (sp 不変) を `Holds.slots`
    (各スロットはスタック領域内で、`read64` が型に合う) に置き換えた。`write S .sp` を許し、`add`/`sub sp, sp, #imm`
    (フラグなし) とどのレジスタ経由でもスタック `[sp₀ − stack, sp₀)` へのアクセス (`stackFor`)、sp 経由なら 16 ∣ sp の
    entail (`spOk`、上流の `checkAddrSPAligned`)。ロードはスロット全体なら値 (`ldrSuccs`)、ストアは `slotsAfter`。
    `stp`/`ldp` (x レジスタ、スタックのみ、`ldp` は両スロット既知) は `pairSuccs`。辺の部分型 `sub` にスロット。
  - 信頼基盤の変更: `A64.InstrOk` に `ldp`/`stp` の許可 (読み/書きの 16 バイト、W32 と ldpsw は 8) を足した
    (以前は `False` で、ペア命令は一切ステップできなかった)。docs/isa/trust.md の記述 (アクセスが許可内) と同じ意味。
  - 証明: `Sound/Mem.lean` (read8/write8、8 バイトの往復 `read64_write64` はビットごとの `ext` で、bv_decide なし)、
    `Sound/Stack.lean` (`stackFor_sound`、`offOf_sound`、`slot_addr`、`ne_of_apart`)、`Sound/Pair.lean`。
    能力へのストアがスロットを壊さないのは `Sig.Pre` の「能力の足跡とスタックは交わらない」から (`RuleCtx.capsStack`)。
    `RuleCtx` に `spv`/`spBound`/`stackW`/`capsStack` を足した。依存する match の汎化を避けるため `WbOk`/`wbState` を導入。
  - Rust: `Ty.slots`、sp の書き込み、`stack_for`/`off_of`/`slots_after`、`Ins::Pair`。注釈点では、注釈が型を与えず
    ループが書かないレジスタを、入る辺が一致する値で引き継ぐ (RISC-V の「ループが書かないレジスタは値を保つ」と同じ)。
    スロットもループがスタックを書かなければ引き継ぐ。`needs` は引き継ぎうるレジスタを全部要るとみなす。
  - コーパス: o1_mix_frame (clang -O1、18 個の値で x19/x20 を使い、ループ前に stp、後に ldp)、o0_get2 (-O0、引数を
    スタックに退避して読み戻す)。拒否 neg_mix_swap (ldp でレジスタを入れ替え: ret-preserved)、neg_o0_get2_stack
    (stack 0 で退避: mem-bounds)。neg_sum_sp の期待を stack-shape から ret-preserved に (sp の書き込みが規則になったため)。
    o1_mix_frame (7.1 s, 1.6 GB) と o0_get2 は kernel 証明。
  - 残り (決定と理由): -O0 のループは局所変数がスタックにあるので、`inv` にスロットの型を書く構文と 4 バイトのスロット、
    `cset`/`csel` の値 (-O0 の比較は `cset w8, hs; tbnz w8, #0`) が要る。-O1/-O2 の非リーフ関数は A-8 (呼び出し) が要る
    ので、A-8 を先にする (実ファームウェアで多いのは -O1/-O2 のため)。

- 2026-12-01: **監査 A-8 (呼び出し: `bl` と末尾呼び出し `b sym`)**。08dd361, 6fc3cea。
  - 呼び出し先の保証は設計どおり `MeetsF` (Meets + `Frame`: 書き込み許可外のバイトは不変、権限は同じ、lazyFree は
    増えない)。検査器は `MemOk` に `mono`/`frame` を足して `Fn.check_soundF`/`check_soundIn` で `MeetsF` を示す
    (31967c2)。`Env.P0` (実行の許可) と `RuleCtx.hP0` を足した。
  - 信頼基盤の変更 (2 つ。意味は同じ): (1) `InstrOk` を `access : Instr → State → Access` (none/pure/rd/wr) を通す形に
    書き直した。理由: 呼び出し先の Step を呼び出し元の Step に移す単調性 `InstrOk.mono` が要るが、元の定義
    (100 以上の構成子への match と `_ => False`) では `split` も `cases` も heartbeats を超えた。`access` 経由なら
    4 つの場合分けで済む。各命令での値は前と同じ (定義どおり簡約で確かめられ、既存の証明は無変更で通った)。
    (2) `Holds.vregs` を「v8〜v15 の下位 64 ビットが入口と同じ」に弱めた (信頼基盤ではない。呼び出し先は他の
    ベクタレジスタを変えてよいため)。
  - Core: `Reach.lift` (小さい領域・小さい許可での Reach を大きい方へ。決定的な機械で、大きい許可の後続が小さい許可の
    後続であること `hdet` を仮定)。A64 では `Step.of_le` (同じ命令なので同じ後続)。
  - Lean の規則 (`Check.lean`): `Fn.callees : List (Word × Sig)`、`calleeOk` (take/give/partial なし、借用は
    フィールド・heap・guard なしのバイト範囲、x30 は引数でない、out は保存レジスタでない、スコープ)、`callInst`
    (`in` の素の変数のレジスタ、なければ pre の `y = c`)、`callStack` (sp = sp₀ + c、c ≤ 0、16 ∣ c、
    `stack_g ≤ stack_f + c`)、`afterCallAt` (保存レジスタ、out を新変数 x, x+1, … で、post、フラグなし、
    オフセット ≥ c のスロット)、`callOk`、末尾呼び出し `tailOk` (`retKept` で枠を返したことを確かめ、
    `retOut (afterCall …)`)。借用の照合は RISC-V の `Typed.Fn.lends`/`lendsApart` を `f.sty S` でそのまま使う。
    `retOk = retKept && retOut` に分けた。`ruleAt` に `.bl` と、呼び出し表にある先への `.b` を足した。
  - 証明 (`Sound/Call.lean`, 約 600 行): `callee_pre` (呼び出し先の Pre と、許可が呼び出し元に含まれること、
    書きうるバイトが能力の中か呼び出し先のスタック)、`Holds.afterCall`、`callee_reach` (共通部)、`call_sound`、
    `tail_sound`。`Sound/Prog.lean`: `Prog.check` (呼び出し先が先、`domIn`、`callsOk`、`apartFrom`) と
    `Prog.check_sound`、`Prog.meets_of_mem`。`Ret.lean` は `retOut_post` (任意の状態で Post) に分けた。
  - Rust: `Ins::Bl`、`Ins::TailCall` (`b` でラベルでない記号)、`call` (Lean の `callOk` と同じ順の検査と同じ
    新変数番号)、`pinned` (書き出した pre の連言を左から)、`callee_ok`。`needs`: 呼び出しは保存レジスタ以外を殺し、
    引数と sp を読む。`writes`: 保存レジスタ以外、スタックは書かない扱い (sp より上のスロットは残り、注釈の引き継ぎは
    辺で検査される)。安全な関数の静的データつきシグネチャを先に全部作り、呼び出し側はそれで具体化する。
    `fieldless` が u8 フィールドを見ていなかった (Rust が Lean より緩い) のを直した。
  - 書き出し: 呼び出しのある関数は `callees := [(addr, sig_g)]`、`def ext : Lib` (署名だけの呼び出し先、
    画像のアドレスと記号サイズ)、`def prog` (呼び出し先が先)、`prog_checked`、`meets_f : ∃ D, MeetsF …`
    (外部があれば `hE : Lib.Ok code T ext` を仮定)。`--certs` も同じ (`progc`)。
  - 対象判定: `, #imm` の行を AArch64 とした (x レジスタだけの関数が RISC-V と判定されていた)。
  - コーパス (clang 15 -O1/-O2): 受理 o1_call_pair (両方検査)、o1_call_ext (外部の sum を 2 回)、o1_call_loop
    (ループ内の呼び出し、値は x19/x20)、o2_tail (`b put`)。拒否 neg_call_pre、neg_call_stack、neg_call_rw、
    neg_call_x16 (x16 を呼び出しをまたいで使う: call-cap)、neg_call_loop_x9 (loop-inv)、neg_tail_out (ret-out)、
    neg_tail_frame (ret-preserved)。全受理例は kernel 証明 (search と --certs)。Lean の監査: A64AuditCall
    (呼び出し先のスタック・rw・保存レジスタの out・表のアドレス・誤ったレコード・領域の重なりを拒否)、A64AuditTail。
  - 合計: 受理 42、拒否 48。
  - 残り (決定): 呼び出し先が能力を take/give する、partial、トークン、フィールドつき能力を持つ呼び出し元は次の段 (3.2)。
    `blr` (レジスタ経由の呼び出し) は A-10 と一緒。

- 2026-12-01: **A-8 の partial と take/give** (bb121d1 と次のコミット)。
  - partial: Core に `ReachP` (段数つき)、`ExecP`、`ReachP.{mono,le,of_reach,of_done,bind,lift,cycle}`。`cycle` は
    測度なしの不変条件の規則 (G の状態が 1 歩進み、どの後続からもどの段数でも Q か G に届くなら、G から Q)。
    A64: `VerifiedImgFP`/`MeetsFP` (停止を約束しない)、`MeetsFA` (署名が partial なら FP、でなければ F)。
    `Fn.CalleesOk` と `Lib.Ok` は `MeetsFA`。検査器: `edgeOk` は partial なら後ろ向き辺の測度を見ない。
    `callOk`/`tailOk` は「partial な呼び出し先は partial な呼び出し元からだけ」(RISC-V と同じ)。証明: `pointP_sound`
    (各点が 1 歩進み、後続から ReachP で戻りか次の点へ)、`Fn.check_soundP`、`check_soundA`。呼び出しの証明は
    `call_parts`/`tail_parts` (呼び出し先の実行 `CalleeRun` を返す) に分け、全域版は `CalleeRun.reach`、partial 版は
    `CalleeRun.reachP`。Rust: partial ならループに decreases 不要、`call-partial`。コーパス o1_partial_spin
    (呼び出しを含む無限ループ)、拒否 neg_spin_total (loop-decreases)、neg_call_partial (call-partial)。
  - take/give (決定と理由): トークン (Heap など) は A64 にまだ無い (能力は署名の固定の並び `f.caps`)。トークンが無ければ
    give される範囲は take された範囲の中にしかありえない (Post の pool 条件) ので、呼び出し元はその範囲を元から
    持っている。そこで (1) 呼び出し先の take は借用と同じく呼び出し元の能力から貸し出しを検査し (`lends` は
    entryCaps 全体)、give は使わない (型に能力を足さない)。(2) 自分の take は入口の能力に含まれる (`f.caps` =
    entryCaps)。(3) 自分の give は戻りで検査する (`givesOk`: 各 give が take の 1 つの中、書けるなら rw の take、
    同じ take からの 2 つは片方が書けるなら離れている)。RISC-V の `callHeldOk` と同じく、呼び出し先が take するのは
    自分が take した rw の能力からだけ (借用したものは返さなければならない: `takesOk`)。トークンつきの
    take/give (malloc/free の Heap) は、`Ty` に能力の並びを持たせて `Holds` の能力とトークンの足跡 F を点ごとに
    変える必要があり、規模が大きいので後回しにした (4 章)。
    - 証明: `sigOk_spec` (take/give の形)、`entryCaps_params`、`Ret.lean` の `gives_sound` (give の有効性、
      take への包含、give どうしの分離) と `separated_append`/`separated_left`/`right`/`cross` (入口の分離から出口の
      分離)、`retOut_post` の書き直し (exitCaps = 借用 ++ give、fresh = give)。
    - コーパス o1_take_give (`rest` が先頭 16 バイトを除いて返す、`pass` が take したものを末尾呼び出しで `sink` へ)、
      拒否 neg_give_outside、neg_give_overlap (ret-out)、neg_take_borrowed (call-cap)。
  - 対象判定に `b` を足した (`b sym` と `ret` だけの関数が RISC-V と判定されていた)。
  - 合計: 受理 44、拒否 53。

- 2026-12-01: **監査 A-9 (入れ子ループ)**。
  - Core: `Core.Rank` を一般化した。点のランクはリスト (辞書式): ループを頭の順に並べ、各ループに対して点が「前」
    `[2, 0]`、「中」`[1, 測度 + 1]`、「後」`[0, 0]`、最後に `n − k`。前向き辺はどのループに対しても後戻りせず
    (前→中→後)、両端を含むループの測度は不変、最後の成分が減る。後ろ向き辺 (ループ K の頭へ) は K より前の頭の
    ループ (K と離れているか K を含む) の成分を変えず、K の測度を減らす (K の中のループの成分は後ろにあるので
    増えてよい)。`RankLt` は同じ長さのリストの辞書式順 (`List.Lex`)、整礎性 `rankLt_wf` は長さについての帰納法。
    条件は `Span.Before` (頭の順で、前のものと離れているか中にある)。測度不変の仮定を「両端を含み、
    戻り先の頭でないループ」に広げた (`edgeOk` の θ の条件がもともとこれを保証していた)。
  - A64: `structOk` のループの条件を `Before` に。`edgeOk_sound` の前向き条件を一般化。`Fn.rk` はリスト。
  - Rust: 入れ子の禁止をやめ、重なるが入れ子でないループを拒否。注釈の名前の範囲に、その点を含むループの頭の束縛
    変数を入れた (RISC-V の `scope_at` と同じ)。注釈より先にループの区間を後ろ向き分岐から求める。
  - コーパス (clang -O1 -fno-vectorize -fno-unroll-loops): o1_nested (16 列の 2 重ループ)、o1_nested_scope
    (内側の inv が外側の i を使う)。拒否 neg_nested_measure、neg_nested_outer (loop-decreases)。
  - `--loops natural` は AArch64 では引き続き拒否 (理由: AArch64 のループは後ろ向き分岐で閉じる区間。RISC-V の
    natural loop は戻り辺がコード上で前向きでもよいが、Lean の規則が後ろ向き辺を頭への辺に限っている)。
  - 合計: 受理 46、拒否 55。

- 2026-12-01: **監査 A-10 (間接分岐)** (946b680)。RISC-V と同じ範囲にした: レジスタ経由の呼び出しは、候補の
  呼び出し先が分かるものだけ受理 (RISC-V の `indirect.rs` と `callRegOk`)、計算されたジャンプ (`br`、ジャンプ表) は
  範囲外 (RISC-V の `neg_computed_jump`、musl 試行と同じく `-fno-jump-tables` を勧める)。
  - Lean: `Fn.blrs : List (Nat × List Word)` (各 `blr` の候補の入口)、`callAt k S t` (呼び出し規則を飛び先で
    パラメータ化、`callOk` はその特別な場合)、`blrOk` (レジスタの値が候補のどれかであることを RISC-V の
    `regCallCases` の選言で entail し、各候補で `callAt`)。証明: `callAt_parts` (飛んだ後の状態 `s1` について一般)、
    `call_parts`、`blr_parts` (`regCallCases_mem` でレジスタの値を候補に)。Main の全域・partial 両方に `.blr` の場合。
  - Rust: `Ins::Blr`。関数の記号を `adrp`/`add :lo12:` で取った値 (画像があればそのアドレス、なければ記号の変数) を
    `Statics.fn_addr` に。`blr` のレジスタの値がそのどれかと一致すれば、その関数の呼び出しとして検査し、レコードの
    `blrs` に書く。`br` は関数の先頭で profile として拒否 (理由を出す)。cli は画像の全記号を `sym_addr` に渡す。
  - コーパス: o0_blr (-O0: 関数ポインタをスタックに置いて読み戻し `blr`)、o2_switch (`-fno-jump-tables` の switch)。
    拒否 neg_computed_jump (ジャンプ表、profile)、neg_blr_param (引数の関数ポインタ: profile、末尾の `br x1`)。
    Lean の監査 A64AuditBlr (候補表のアドレス違いと空の表を拒否)。
  - 残り: 候補が複数 (csel で選ぶ関数ポインタなど) の Rust 側の推定 (Lean の規則は複数を受ける)。
  - 合計: 受理 48、拒否 57。

- 2026-12-01: **-O0 ループの項目 (一部)** (1ee03a5, ebf920b)。
  - 実行の決まり (指示): lake build / lean / それを呼ぶ cargo test は必ず
    `systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0` で別の scope に包む (別ワーカーで lean が
    13.9 GB になり OOM でセッションごと落ちたため)。1 ファイルが数 GB を超えるなら証明を分ける。
  - `csel`/`csinc` (と別名 `cset`/`cinc`): Lean `selSuccs` (フラグが分かり両オペランドが分かるとき、結果は新変数
    y = freshAt + 2 で「条件なら y ≡ a、でなければ y ≡ b (+1) (幅で mod)」と 0 ≤ y < M)。`condInfo_sound` に
    「freshAt + 1 より上の変数は変えない」を足して、結果の変数を先に置いてから条件の代表を置けるようにした。
    `Sound/Sel.lean`。Rust `Ins::Sel` (cset/cinc は符号化どおり反転した条件の csinc)。コーパス o1_csel
    (umx: csel hi、nz: cset ne、出口条件で値を述べる)、拒否 neg_cset_swap。
  - Rust の needs の誤り: `out x0: int(r)` の r を出口条件が述べるとき、x0 の値を要らないとみなして事実を落としていた
    (Lean より弱いだけなので健全性の問題ではないが、受理できるものを拒否していた)。出口条件に出る out 変数は値が要る。
  - inv のスロット型: 構文 `[sp]: τ` / `[sp + c]: τ` (共有の構文。`SInv.slots`。RISC-V 側では使わない)。点の sp
    (`sp₀ + d`、引き継ぎで決まる) からの位置で、型は `d + c` のスロットに入る。注釈の `u64`/`i64` の範囲の事実を
    A64 でも足すようにした (以前は落としていた)。引き継ぎ: ループがスタックへ sp + 定数でしか書かず sp を書かない
    なら、書かないスロットは値を引き継ぐ。辺の具体化: 目標のスロットが変数だけなら元のスロットの値 (Lean `edge` の
    `θs`、Rust `instantiate` 先頭。Lean の `edge` は信頼しない部分なので健全性に影響しない)。
    コーパス o0_sum (-O0、ループ変数がスタック、cset + tbnz)、拒否 neg_o0_sum_measure、neg_o0_sum_slot。
    o0_sum の kernel 証明は search で 24.6 秒 / 5.1 GB、--certs で 7.7 秒 / 0.86 GB。
  - 残り: 4 バイトのスロット (-O0 の int 局所変数、`str w`/`ldr w`/`ldrsw` のスタック)。
  - 合計: 受理 51、拒否 60。

- 2026-12-01: **4 バイトのスタックスロット** (Lean と Rust、383a8c1 まで)。
  - Lean: `Ty.slots4` (sp₀ + c の 4 バイト語は e を 2^32 で割った余り)、`Holds.slots4` (`read32` で述べる)。
    規則: `str w`/`stur w`/`str wzr` がスタックの既知の位置なら slots4 に (`slots4After`、重なるものは 8 バイトも
    4 バイトも落とす)、`ldr w` はそのスロットから `write32` (0 ≤ x < 2^32、x ≡ e)、`ldrsw` は `srepT 2^32`
    (符号つき代表)。stp、呼び出し (sp より上は残る)、注釈の引き継ぎ、辺の部分型 (2^32 を法とする entail)、
    辺の具体化に slots4 を足した。補題: `read32_congr`、`read32_write32`、`slot4_byte`、`read32_pair_apart`。
  - Rust: `Ty.slots4`、`slots4_after`、`ldr w`/`ldrsw` の当たり、注釈 `[sp + c, 4]: τ`。書き出しに `slots4`。
  - 書き出しの kernel 検査を点ごとの定理に分けた (`chk_f_s`、`chk_f_k`、`Fn.check_of_parts_n` でまとめる。
    `--certs` と同じ形)。理由: 関数全体の `decide +kernel` は 1 宣言でメモリを使い切る。o0_sum は 5.1 GB → 2.5 GB。
  - o0_isum (-O0 の int ループ) は点 14 (`ldr w9, [x8, x9, lsl #2]` の境界: ldrsw の代表、cset の選言、
    tbnz の事実) の探索だけで 10.5 GB / 50 秒。`--certs` なら全体で 1.0 GB / 13.5 秒。コーパス試験ではファイルに
    `#! prove certs` と書いたものを `--certs` で証明する (a64_lean.rs)。探索の重さの改善 (Rust の `forget` で
    選言の事実を落とす等) は 4 章に。
  - コーパス o0_isum、拒否 neg_o0_isum_short。合計: 受理 52、拒否 61。

- 2026-12-02: **musl の AArch64 試行 (補足 1、途中)** (825f3d0, 9cbcd24, 28f910b。push 済み)。
  - 指示 (2026-12-02): 機能ごとにコミットして `git push origin support-arm` する (それまでの「push しない」を変更)。
  - 素材: musl 1.2.5 を musl.libc.org から取得 (tarball sha256 a9a118bb…、RISC-V の木の pin 19c09ff0… と一致を確認)。
    `/mnt/scratch` はこのホストに無いので既定の置き場は `/tmp/musl/musl-1.2.5` (`MUSL_SRC` で変更可)。AArch64 の木の
    pin は `scripts/musl-trial-a64/musl-tree.sha256`。
  - フラグ: `--target=aarch64-linux-musl -mgeneral-regs-only -fno-pic -fno-jump-tables -O2 …` (残りは RISC-V と同じ)。
    `-mgeneral-regs-only` の理由: RISC-V の rv64im に F/D/V が無いのと同じ条件にする (A-11 SIMD は未)。関数表は
    RISC-V の functions.txt から `-mllvm` の変種 (RISC-V 固有) を除いた 31 件。musl の `src/string/aarch64/*.S` は使わず C を検査。
  - 道具: `build.sh` (pin を確かめて .o/.dis/.text)、`skeleton.py` (objdump から再アセンブル可能な .s、各行に
    `// off: 符号`、`bl`/`b` の再配置は記号に、静的データ節は中身ごと複写してラベルを付ける)、`verify.sh` (注釈つき .s =
    骨組み + .ann、バイト・再配置・データの一致)、`prove.sh` (受理関数を 12G の scope で 1 つずつ証明、時間とピーク。
    `extern` の呼び出し先の .s も一緒にリンクする)。注釈の差し込みは RISC-V の `annotate.py` をそのまま使う。
  - 予測は「コンパイル済みコードを読んだ後、検査器を走らせる前」に .ann に書いた (RISC-V は「コンパイル前」。
    今回はコンパイルを先にしてしまったので、その順序を明記)。
  - 結果 (expected.tsv): 受理 18 (labs, memcmp, bcmp, __memrchr, strnlen, swab, bzero, wmemcmp, wmemchr, strncpy,
    strncmp, ffsl, div, memchr, l64a, __towrite, wmemcpy, wmemset)、拒否 11、契約 2 (malloc/free)。
    コミット 28f910b のメッセージの「19」は誤りで 18 が正しい (push 済みなので書き換えない)。
  - 試行で見つけて直したもの:
    1. ldp/stp が frame の中だけだった → **規則を追加**: x/w レジスタの組を、保持する能力の中の 2 回のアクセスとして扱う
       (Lean `pairMemSuccs`、`Sound/PairMem.lean`、監査 `TypedTests/A64AuditPair.lean`、コーパス o1_pair、
       neg_pair_short)。これで __towrite、wmemcpy、wmemset が受理 (RISC-V でも受理)。命令クラス単位の規則で、clang の
       -O1/-O2 の例 (o1_pair は -O1/-O2 同一) で確かめた。
    2. AArch64 の注釈 (inv/join) が `@sym` を見られなかった → 署名と同じくデータ記号の変数をスコープに入れた (l64a)。
    3. 本体の無いファイル (malloc/free の契約だけ) は対象 ISA が決まらない → `#! target aarch64` 行。
    4. 画像に無い外部呼び出し先があると壊れた Lean を書き出していた → `--prove` の前に「画像に無い」と報告して止める。
  - RISC-V との違い: memchr と l64a は AArch64 で受理 (RISC-V は拒否)。memchr は clang が 8 回の整列ループを展開し
    (S2 の違反が無い)、`n &&` が cset/cbz になり (cset の規則が場合分けを保つ)、語のロードに整列が要らないため。
    l64a は `lsr w` の規則があるため (RISC-V は srliw の規則が無い)。strncmp は RISC-V では `-jump-is-expensive=false`
    の変種でだけ受理、AArch64 は既定で受理 (subs + cset hs + cbz)。_Exit は svc が範囲外で拒否 (RISC-V は ecall を受理)。
  - 不足規則 (拒否の理由): svc (A-12)、orr の互いに素なビット (memset 0x90)、eor による整列の比較 (memccpy、memmove、
    stpncpy)、S2 (後ろ向き分岐が戻りブロック等に入る: memcpy、memccpy、memmove、stpncpy、fwrite、bsearch)、
    レジスタ経由の呼び出し (__fwritex、bsearch)、strchr の契約 (a64l)、NUL 終端 (strlen)。
  - 計測 (`prove.sh`、12G scope、探索モード): 小さい関数は 0.5〜4 秒 / 0.6〜0.8 GB。strncmp 23 秒 / 3.5 GB、
    l64a 81 秒 / 12.1 GB (上限ぎりぎり)、memchr は探索で OOM。`--certs`: strncmp 5.5 秒 / 0.8 GB、l64a 9.6 秒 /
    1.7 GB。memchr は証明書の記録は終わるが、kernel 検査のファイル (117 定理) が 12G を超えて落ちる。点ごとに分けた
    計測: 点 0〜28 で 42 秒 / 2.0 GB、点 29〜57 で 101 秒 / 3.8 GB (続きを計測中)。
    続き: 点 72 (0x120 `cbz x9` → join 0x140) と点 79 (0x13c `b` → join 0x148) は 1 点だけで 12G を超える
    (他の点は 1.5〜3.7 GB)。記録の型に 8 段の展開ぶんの事実 (使い終わった変数の事実を含めて 58 個) が残り、join の
    選言を entail する証明書の検査が重い。原因は Rust の `forget` が共有変数 (c、s、n) を通して事実をつなぐため、
    死んだ変数の事実も残ること。対策は 4 章 (事実の削減を強める)。
    他の受理 17 関数は `--certs` で全部 Lean の証明が通った (各 1〜10 秒、0.6〜1.7 GB、表は docs/typed/musl-trial-a64.md)。

- 2026-12-02: **信頼基盤の独立レビュー (.kiro/review-a64-trusted-base.md) の型検査側の指摘を修正**。
  指示: 信頼基盤の変更は最小にして理由を書く。
  - M3 (外部呼び出し先の領域): export.rs が記号サイズ不明のとき `[(a, 4)]` にしていた。領域が実際より短いと
    `Lib.Ok` が偽 (戻る前に領域を出る) になり、`hE` を仮定する定理が空虚に真になる。サイズ不明 (または 0) の外部は
    `program_order` で使えないものとし、その呼び出し元の定理は書かない。`--prove` は「サイズ不明」と報告して止める。
    trust.md に「各エントリの領域は呼び出し先のコード範囲そのものでなければならない」と書いた。
  - M4 (コード像とメモリ): `Step` は像 `c` から命令を取り、メモリからは取らない。呼び出し元がテキストに重なる書き込み
    範囲を貸すと、結果は古い命令を述べる。RISC-V の `Protected` に当たる `A64.Protected c P` (P で書ける byte は
    像に無い) を `VerifiedImg`/`VerifiedImgF`/`VerifiedImgFP` の仮定に足した。理由: Entry にも Mapped にも `c` が無く、
    VerifiedImg* は `c` を持つので、そこが最小の変更。証明ではまだ使わない (呼び出し先の分は `P_g ≤ P_f` から
    導く: `CalleeRun.reach`/`reachP`、`call_sound`、`tail_sound`、`point_sound` に引数を通した)。`Code.Loaded` 相当は未。
  - m1: Machine.lean 冒頭のコメントが ldp/stp を範囲外としていた。直した。
  - m2/m3: Spec.lean 冒頭と trust.md に環境の前提 (単一スレッド、シグナルなし、他の書き手なし: エントリ sp 基準の
    スタックと frame の前提) と「Linux AAPCS64 (x18 は一時レジスタ。Android/Fuchsia/Windows/Darwin では対象外)」。
  - m4: trust.md の「partial に意味がない」を RISC-V に限定。
  - m5: SVC は step を持たないので Done に exit の分岐が無いことを trust.md に。`A64.exec` の SVC ハンドラを `id` から
    上流の fail-closed な `noSyscalls` に (理由: profile に SVC が入っても黙って続かない。今は到達しない)。
  - equiv 側の指摘 (M1, M2, m6, m7) は equiv ワーカーの担当なので触っていない。Machine.lean/Spec.lean は equiv-wt と
    共有なので、この変更はマージ時に向こうの証明 (VerifiedImg の引数) に影響する。

- 2026-12-02: **musl 試行の続き: 自然ループ、mvn、死んだ経路** (8758073, b169ac0 ほか)。
  - 自然ループ (RISC-V の I36 を AArch64 に): Lean は記録の順序 τ (`Fn.tau`) を持ち、ループは τ の区間、後ろ向き辺は
    τ で上がらない辺、ランクは τ の位置 (`Fn.pos`、`pos_lt`)。τ が空なら番地順で従来どおり。Rust は支配関係で後ろ向き辺、
    後ろ向き辺を除いたグラフの非巡回性、自然ループ、RISC-V の `tau_region` と同じ τ。既定を自然ループにした
    (RISC-V と同じ)。`--loops interval` で番地の区間。理由: musl の 6 関数が clang の配置 (戻りブロックへの後ろ向き分岐) で
    S2 に落ちていた。監査 A64AuditTau (番地順と重複した τ を拒否)、コーパス o2_bs (頭が本体の後ろ)、neg_bs_measure。
  - `mvn` (orn xd, xzr, xm): −1 − e (Lean `valInfo`、`hasInt_not`)。bsearch と bs で要った。
  - 矛盾した型の入る join: 8 段の展開で「全部整列していない」経路は矛盾 (s + i mod 8 が全剰余を覆う)。その経路のストアは
    スタックと区別できずスロットを落とし、join でスロット (保存レジスタ) が消えていた。Rust の join と継承は矛盾した入力を
    無視し、Lean の `edgeOk` は型が偽を entail する辺を通す (`edgeOk0 || ent S .ff`、健全性は Holds から False)。
    最初は辺そのものを落とした (行き先に型なし) が、ランダムな Rust/Lean 一致テストで、Lean の探索が反駁できない矛盾
    (定数同士の cmp を 2^64 の代表で表したもの) を Rust が見つけて食い違ったので、辺は残して join だけ無視にした。
  - ループ内のストアでスロットを継承する条件を緩めた: sp 以外のレジスタ経由のストアは能力へのものとみなす (スタックに
    当たれば後ろ向き辺の検査で落ちる)。`--states` にスロットを表示。
  - 結果: __stpncpy が受理 (RISC-V は拒否。AArch64 は整列不要なので eor の整列判定に規則が要らない)、Lean の証明は
    `--certs` で 400 秒 / 12.1 GB。bsearch と fwrite は間接呼び出し (call-sig) まで進んだ。memchr は死んだ経路の検査が
    重く 12G を超える (辺を落とす版では 239 秒 / 8.3 GB で通っていた)。受理 19。

- 2026-12-02: **exec ワーカーの「見つけた問題」(.kiro/ARM_EXEC_LOG.md) への対応**。
  1. musl-a64 strncpy の `extern fn __stpncpy` が `stack 0` で、本体 (stpncpy.s) は `stp x30, x19, [sp, #-16]!` の
     `stack 16`。strncpy の定理は宣言どおりの呼び出し先 (`Lib.Ok`) を仮定するので定理は正しいが、仮定が本体で偽だった
     (リンクして走らせると __stpncpy が strncpy の許可の外 sp₀ − 32 に書く)。宣言を `stack 16`、strncpy を `stack 32` に。
     同じ見落としがないか、musl-a64 の extern 宣言をすべて本体の署名と比べた: bzero/strnlen/strncpy の宣言が `int(n)` で
     本体は `u64(n)` だった (宣言の事前条件が本体より弱いと、やはり `Lib.Ok` が偽になりうる)。宣言を本体と同じにし、
     呼び出し元の n も u64 にした。memcmp、memcpy、__towrite の宣言は本体と一致。機械的な照合は複数ファイルの
     `safe link` (D-20 の残り) で入れる。
  2. 上流 `decode` が読まない有効な符号化 (論理即値の非正規形、CONSTRAINED UNPREDICTABLE の書き戻し、S=1 のバイト索引、
     smulh の Ra≠31、PAC/非特権ロード): 健全性に影響なし。読めない語は `A64.instrAt` が none で `A64.Step` が無いので、
     その語を含む関数の定理が出ない (不完全なだけ)。上流は無改変のベンダリングなので直さない。clang/LLVM は出さない。
  3. 上流 `decode` が未割り当ての AdvSIMD 符号化 2 語 (6f00fc90、6f10ed00) を `simdImmShift` と読む: 今は SIMD に
     歩が無いので影響なし。A-11 で SIMD に歩を与えると、これらの語を含むコードの定理は「上流がこう実行する」という
     意味になり、実機では未定義命令の例外になる (実機と違う)。方針: A-11 の規則は、Rust と Lean の両方で
     LLVM が逆アセンブルできる語だけを対象にし、Lean 側は上流 decode の結果のうち既知の誤読み (この 2 語の形:
     modified immediate の op=1, cmode=1111, o2=1、shift by immediate の opcode 11101) に歩を与えない
     (`access` を none のまま)。exec 側の差分検査 (a64_decode) で上流と LLVM の差を見張り続ける。
  4. nocompiler-arch の aarch64 デコーダの誤読み・綴り: 信頼基盤でも検査器の入力でもない (Rust 検査器は .s を読み、
     Lean は上流 decode を使う。arch は ir の lifter と表示のみ)。健全性に影響なし。直すのは nocompiler-arch の
     担当とし、ここでは記録だけ。

- 2026-12-02: **A-11 SIMD/FP の既定規則** (Lean と Rust)。指示: e2e 最適化の実験で手書きの NEON を許すので A-11 を優先。
  - 信頼基盤 (`Machine.lean` の `access`): SIMD/FP のデータ処理の構成子 (fmovGprVec、fpDataProc1/2/3、fpCompare、fpImm、
    fpCondCompare、fpCondSelect、fpFixedConv、simdInsDup、simdThreeSame、simdTwoRegMisc、simdAcrossLanes、simdPermute、
    simdExt、simdTbl、simdAddpScalar、simdDupScalar、simdPmull、simdThreeDiff、simdImmShift) を `pure` にした。根拠: 上流の
    `execInstWithSvc` を読んでメモリに書くものがないことを確かめ、Lean でも各構成子について `(exec i s).mem = s.mem` を
    証明した (`*_mem`、Adequacy の `exec_mem_pure` が使う)。暗号命令 (aes/sha/eor3 など) は入れていない (使い道がないので
    検査範囲を広げない)。exec ワーカーの所見 3 の方針どおり、上流が誤って読む未割り当ての 2 形 (modified immediate の
    o2 = 1、shift by immediate の opcode 11101) は `simdImmShift` でも歩を与えない。
  - Lean 規則 `Fn.simdSuccs`: `simdDst` (書きうる汎用レジスタ 1 つと書きうるベクタレジスタ 1 つ、構成子とフィールドで決まる)、
    `simdRuns` (空の状態で実行して例外にならない。上流は未実装の形を例外にするので)、v8〜v15 を書かない。後の型は汎用レジスタを
    未知の語に、フラグを忘れる。ベクタレジスタは型付けしない。
  - 健全性 (`Sound/SimdStep.lean`、`Sound/Simd.lean`): 意味論の `if` の構造をたどる戦術 (`eff_split`、`unif_split`) で、
    値を計算せずに 2 つの性質を各構成子で示した。`Eff`: 走り続けるなら、メモリ・sp・g 以外の汎用レジスタは不変、v 以外の
    ベクタレジスタは不変、pc は次。`Unif`: どの状態でも例外になるか、どの状態でもならない (未実装かどうかはフィールドだけで
    決まる。上流の `Except` を返す補助関数 4 つについても同じ形の補題)。後者により、`simdRuns` の 1 回の評価 (kernel の
    decide) で全状態の Running が出る。最初 `bv_decide` を使ったが、その証明は独自の公理 (`_native.bv_decide.ax`) を足す
    ので、exec ワーカーの A64Adequacy の `#guard_msgs` (公理の検査) が落とした。kernel の証明 (`bv2_cases`) に替えた。
    監査 A64AuditSimd (v8 を書く符号、書かれた汎用レジスタの値を残す記録、上流が誤読みする符号をそれぞれ拒否)。
  - Rust: `Ins::Simd { gpr, vd }` (オペランドにベクタレジスタがあり、ロード・ストア・暗号でない命令。宛先が汎用レジスタなら
    gpr、ベクタなら vd、fcmp/fccmp はなし)。v8〜v15 への書き込みは理由つきで拒否。
  - コーパス: o3_simd_scalar (clang -O3 -mcpu=cortex-a53: cnt/uaddlv の popcount、fcmp、scvtf/fdiv/fcvtzs、rev)、
    neg_simd_v8。既存の neg_sum_simd (movi を範囲外として拒否する例) は、今は受理されるので v8 を書く形に直した。
  - 次: SIMD のロード・ストア (ldr/str の q/d/s、ldp/stp q、ld1/st1) のメモリ安全性。clang -O3 のループはこれを使う。

- 2026-12-02: **A-11 SIMD/FP のロード・ストア** と、SIMD をまたぐフラグ。
  - 信頼基盤 (`access`): `ldrSimd`/`strSimd` は `[ea, ea + bytes)`、`ldpSimd`/`stpSimd` は `[ea, ea + 2·bytes)` (上流は
    `[ea, ea+n)` と `[ea+n, ea+2n)` を別々に調べる。同じバイト)。ld1/st1 (多重構造) はまだ入れていない (clang -O3
    -mcpu=cortex-a53 のループは ldr q / ldp q を使う)。
  - Lean 規則 `simdMemSuccs`: ロードは能力かスタックの中、v8〜v15 を書かない、書き戻しは基底だけ。ストアは書ける能力の
    中だけ (スタックへのベクタストアは未。スロットを持たないので)。健全性 `Sound/SimdMem.lean`: `writeSimdSized` を
    既存の `writeSized` に書き直す補題 (q は 8 バイト 2 回) と、ペアの規則から括り出した「能力へのストアは型を保つ」
    (`capStore_holds`)。Adequacy の `exec_mem_wr` に「アクセスの外は不変で MemMono」の場合を足した (stp q は 8 バイト
    4 回で既存の形に入らないため)。
  - フラグ: 最初の規則は SIMD 命令ですべてのフラグを忘れたので、`subs; add v…; b.ne` (clang がよく出す並び) でループの
    条件が消えた。比較 (fcmp/fccmp) 以外はフラグを変えないことを各構成子で証明し (`FlK`, `*_flk`)、規則を
    「比較のときだけ忘れる」にした。
  - コーパス: o3_neon_loops (sumv: ldr q の後置インデックスと add v.2d と addp/fmov、addv: 2 つのロードと str q、
    スカラーの残り)。Lean の証明 67 秒 / 2.4 GB。neg_neon_short、neg_neon_v9。`.p2align 4, 0x0, 8` (最大スキップつき) をパーサが読むようにした
    (コードでは nop で埋め、必要なバイト数が最大スキップ以下のときだけ。llvm-mc の出力で確かめた)。exec 試験 (a64_exec) も通る。

### 3.0 監査メモ (`.kiro/arm-audit-vs-riscv.md`) の事実確認 (2026-12-01)

サイズ (A64 2535 行, Core 223, Typed 14840, Rel 10203, Rust a64 2494, check.rs 1040 対 4134) は正しい。誤り・古い項目:
- E-24 は誤り: `lean/TypedTests` は A64Sum を含めて全部で 15 ファイル (RISC-V が 18 ではない)。
- B-16 は古い: `docs/typed/syntax.md` (Targets 節), `docs/typed/musl-trial.md`, toolkit の文書, `README.md` に aarch64 の
  記述がある。
- D-19: `--certs` は 9bed983 で対応済み。
- E-23: 受理 8 / 拒否 11 は cf2d8bd 以前の数。今は 13 / 18。
正しいと確かめた項目: B-12 (SVC は `A64.exec = execInstWithSvc id` で環境フックなし)、B-14 (上流の `execLdr`/`execStr`
は sp のアラインメントだけ検査し、`MemWidth.isAligned` は atomics/ldar/排他命令だけ)、A-6 (`InstrOk` は `.str` を許すが
`succs` に規則がない)、D-22 (AArch64 の例は `a64_lean.rs` と `corpus.rs` だけ)、E-26 (`examples/musl/a64l.s` は C の `a64l`)。

### 3.1 overfit 監査 (2026-12-01, コミット a94a9df 時点の A64/Check.lean)

example 名や sum 固有の定数は無い。ただし命令の形が狭く、sum で使う形だけ受理していた:
- `orr` は `mov` 別名 (xzr, LSL #0) だけ。他の論理演算・シフト付きは拒否。
- `movz` のみ (movn/movk なし)。add/sub は 64 ビットかつ LSL のみ。32 ビット (`w` レジスタ) 形は全部拒否。
- `b.cond` は EQ/NE だけ。`ldr` は 64 ビット符号なしだけ (ldrb/ldrh/ldr w/ldrs* なし)。`cbz` は 64 ビットだけ。
- ループは入れ子なし (区間が互いに素)。
対応: 健全性証明 (A64/Sound) を今の規則で通したあと、上の各クラスを「正確 / 既定」の二段で一般化し、
`tests/typed/corpus` の RISC-V 例の AArch64 版と clang -O0/-O2 出力で確かめる (進捗に記録)。

### 3.2 次の作業 (常に最新。再開したらここの先頭から)

指示 (2026-12-01): 監査メモの推奨順序 (1)〜(5) を最後まで。途中で確認を求めない。決めたことは理由つきでここに書く。
規則・機能ごとにテストを通してコミット。大きな検査はメモリ上限つきで 1 つずつ (`systemd-run --user --scope -p MemoryMax=16G`)。
最後に、監査メモの項目ごとに済/未を報告する。

- 順序は 3.5 (監査補足を組み込んだもの) に従う。
- (1) A-1 (済 cf2d8bd)、A-2 (済 cf2d8bd)、A-3 (済 e10e7e9)、A-4 (済 aca0ac3)、A-5 (済)。
  - `--certs` の事実の削減 (済)。
  - 候補 (A の範囲外だが -O1 で効く): `csel`/`csinc` の精密化 (条件の事実で選ぶ値を場合分け)。
- (2) A-6 ストア (済)、A-7 フレーム (済、残りは 3.0 の A-7 の項)、A-8 呼び出し (`bl` と末尾呼び出しは済、6fc3cea)。
  A-8 の partial と take/give (トークンなし) も済。A-9 入れ子ループ、A-10 間接分岐も済。-O0 のループ (inv のスロット構文、cset/csel、4 バイトスロット) は済。**次: 等価性 (設計 9)** — ただし別ワーカー (equiv) が担当している様子 (ユーザーの 2026-12-01 の連絡)。こちらは実規模の試行 (補足 1) と --certs のスケールへ進む。**musl の AArch64 試行は途中 (3 章 2026-12-02)。再開はここから: memchr の --certs の kernel 検査が 12G を超える原因の点を特定して分割 (ファイルを点ごとに分けて別プロセスで検査する等)、残りの受理関数の計測を RISC-V の表と並べる、docs に試行の記録、その後 fiat/TFLM。** 以後、機能ごとにコミットして push。
  注意: lake build / lean / cargo test は `systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0` で包む。
  - A-8 の設計 (2026-12-01 に決めた。理由つき):
    1. 呼び出し先の保証の形: RISC-V の `VerifiedImg.call` は `Reach.frame` (どの Step も書き込み許可外のメモリを
       変えない) を全命令について示して使う。A64 で同じことをすると上流の `Instr` (100 以上の構成子) 全部の場合分けが
       要り、試したところ `cases i <;> simp only [A64.InstrOk] at hok` が既定の heartbeats を超えた (上限を上げても
       内部の whnf が 200000 で止まる。succs_sound の split と同じ現象)。そこで **検査器が示す強い性質 `MeetsF`**
       (Meets に「書き込み許可外のバイトは不変、権限は MemMono」を足したもの) を呼び出し先の仮定にする。検査済みの
       関数は `Holds` に `memFrame : ∀ x, ¬ P₀.writable x → s.mem.read8 x = E.s0.mem.read8 x` と
       `MemMono E.s0.mem s.mem` を足せば各規則 (ストアは許可内にしか書かない) で保たれ、`check_sound` から `MeetsF` が出る。
       extern/unsafe の呼び出し先は `MeetsF` を仮定 (仕様) とする。代案 (Step 全体の frame 補題) は、heartbeats の問題を
       命令ごとの補題に分けて解けたら戻す。
    2. 領域: 呼び出し元の定理は自分の領域と呼び出し先の領域の和 D で述べ (RISC-V と同じ `Dg ⊆ D`)、`Reach.bind`
       (Dg での Exec を D の Reach に埋める) を `Core` に ISA 非依存で書く。戻り先 (pc+4) は呼び出し先の領域外であることを
       検査する (Entry の条件)。
    3. 規則 `bl off`: 呼び出し先を `f.callees` (入口と Sig) から引き、Sig の変数を RISC-V と同じヒューリスティックで
       具体化、pre・inRegs・借用 (呼び出し元の能力に含まれる、mode が合う)・スタック (`stack_g ≤ stack_f + (sp − sp₀)`、
       16 ∣ sp) を entail。戻った後: x19–x29 と sp は同じ、out レジスタは post の新変数、それ以外とフラグは未知、
       スロットは呼び出し先のスタック (sp より下) と交わらないもの (オフセット ≥ sp − sp₀) だけ残す。x16/x17/x18 は未知
       (B-15)。能力のフィールドなし (`fieldless`) を要求 (呼び出し先が書いても有効性が崩れない)。
    4. take/give/partial は 3 の後 (RISC-V の所有権移動の規則を A64 の Holds に載せる)。
  - その後: A-9 入れ子ループ (`Core.Rank` を区間の入れ子に)、A-10 間接分岐 (`br` とジャンプ表)、
    -O0 ループ (inv のスロット構文、4 バイトスロット、`cset`/`csel`)。
- (3) D-19〜22 と E (ツールと試験の同等化): 一部済 (3.4)。残り: `with` ヒント、D-21 実行試験器 (上流の Lean 評価器を
  実行器に使う方針)、E-23 のカテゴリ、E-24 の追加、E-26。
- (4) C 等価性 (設計 9: `Rel/` の AArch64 版、`Core.Run`/`Core.PartialEquiv`、ISA ごとの 1 命令記号実行と健全性、
  original/optimized の AArch64 バイナリで `nocompiler equiv` が通ること、nocompiler-rel の AArch64 テスト)。
- (5) A-9〜12、B の残り。


### 3.5 監査補足 (`.kiro/arm-audit-addendum.md`) の事実確認と組み込み (2026-12-01)

事実確認 (補足は 60e7036 時点。今の HEAD で確かめた):
- 補足 1「AArch64: 小さな関数 13 件だけ」: 古い。今は受理 36、拒否 39 (A-3〜A-6 で追加)。musl 規模の試行が無いのは正しい。
  RISC-V 側の数 (musl 40 ファイル + expected.tsv、musl-trial.md の 28 関数を kernel 検査、memcpy 653 s / 4.1 GB) は確認した。
- 補足 2「AArch64: 無し」: 一部古い。(c) 相当の `lean/TypedTests/A64Audit.lean` (誤った 4 変種の拒否) を f7b2447 で追加した
  (名前は A64SoundnessAudit ではない)。exec.rs 相当と命令ごとの差分検査が無いのは正しい。qemu-aarch64 が無いのは確認した。
  llvm-mc はある。補足の実行器の候補にある `nocompiler-ir` には AArch64 lifter (`src/lift/aarch64.rs`, 1331 行) と
  IR 解釈器 (`src/interp.rs`) が実在する。
- 補足 3 の既知の差 (`cmp w…` で Lean だけ事実を足す): 当時は正しい。今回 Rust の `write32` を Lean と同じにして解消した
  (xzr でも事実を足す)。コーパスの判定は不変。
- 補足 4「`certgen::generate_a64` に `minimizeHyps` 相当があるか未確認」: ある。`minimizeHyps` は共有の
  `Typed/CheckBase.lean` の log モードにあり、A64 の `ent` は `f.sty` 経由で同じ `STy.ent` を使うので、`generate_a64`
  (`logging_module`) が記録する証明書の `keep` も同じ処理で最小化されている。O(N²) の原因はレコードの各点の型の大きさで、
  98fc566 (`needs`/`forget`) で解消した (96 ロード: 11 分 53 秒 / 4.85 GB → 25.6 秒 / 1.68 GB)。musl 級での計測は未。
- 補足 5 (Core 223 行、RISC-V は載せ替えていない): 正しい。

実行器の決定 (補足 2a): (i) `exec.rs` の AArch64 版は上流の Lean 評価器 (`Arm64.execInstWithSvc`、`precompileModules`
でコンパイル済み) を `lake env lean --run` の小さなドライバから呼ぶ。理由: 定理が述べる意味論そのものなので信頼基盤が
増えず、仕様 (Pre/Post/Mapped) と注釈が空でないかを実行で確かめられる。(ii) 命令ごとの差分検査は llvm-mc の符号化と
上流 `decode`、および `nocompiler-ir` の AArch64 lifter + 解釈器との比較にする。理由: 上流とは独立のモデルなので、
ベンダリングした意味論そのものの誤りも見える。qemu は入っていないので使わない。

組み込んだ順序 (arm-audit-vs-riscv.md の推奨順序に、指示どおり):
1. (1) A-1〜A-5。補足 (2)(3) は A-3〜A-5 の途中から並行の予定だったが、A-3〜A-5 は補足より前に終わったので、
   **ここから先の規則追加 (A-6 の追補、A-7 以降) ごとに補足 (2)(3) を効かせる**: 規則を足したら A64Audit に誤り変種、
   Rust/Lean の差分テスト (補足 3a) に命令クラスを足す。
2. 補足 (4) (A-5 の後): 事実の削減は済 (98fc566)。musl 級での計測は補足 (1) の試行と一緒に行う。
3. (2) A-6 (済)、A-7、A-8。各規則に補足 (2)(3) を伴わせる。
4. (3) D/E と、補足 (2) の残り (exec 試験器、差分検査) と補足 (3) の残り (生成入力、拒否理由の一致)。
5. (4) C 等価性 (設計 9)。その後に補足 (1): musl の AArch64 試行 (`tests/typed/corpus/musl-a64/` + expected.tsv、
   受理不可の関数は不足規則の一覧に)、`--prove --certs` の時間とピークを RISC-V の表と並べる、-O0/-O2 の対での
   `nocompiler equiv`、fiat/TFLM の AArch64 版。
6. (5) A-9〜12、B の残り。最後に補足 (5): Core への載せ替え (重複の一覧 → Core に寄せて A64 を先にインスタンス化 →
   RISC-V は別ブランチで段階的に。共通化の範囲を行数と定理数で記録)。

### 3.4 監査メモの項目ごとの状態 (2026-12-01 時点)

| 項目 | 状態 | 内容 |
| --- | --- | --- |
| A-1 32 ビット形 | 済 | cf2d8bd |
| A-2 uxtw/sxtw 索引 | 済 | cf2d8bd |
| A-3 定数・ビットフィールド・定数乗算 | 済 | e10e7e9。`sxt*`/`sbfx` は未知語のまま (理由は A-3 の記録) |
| A-4 tbz/tbnz、cbz の 32 ビット、adds/cmn 後の条件 | 済 | aca0ac3 |
| A-5 adrp の静的データ | 済 | 175c661 |
| A-6 ストア | 済 (制限つき) | 4e8cc01。能力にフィールドがある関数のストアは拒否。`stp` は A-7 |
| A-7 フレーム | 済 | sp、スタック、スロット、stp/ldp、inv のスロット型、cset/csel |
| A-8 呼び出し | 済 (トークンつき take/give は未) | 08dd361, 6fc3cea, bb121d1 ほか。`bl`、末尾呼び出し、Prog の定理、外部呼び出し先 (`Lib.Ok`)、partial、トークンなしの take/give |
| A-9 入れ子ループ | 済 | Core.Rank をリストのランクに一般化 |
| A-10 間接分岐 | 済 (RISC-V と同じ範囲) | 946b680。`blr` は候補の分かるもの、`br`/ジャンプ表は範囲外 |
| A-11 SIMD/FP の既定規則 | ほぼ済 | データ処理、ldr/str/ldp/stp の b〜q (2026-12-02)。ld1/st1 多重構造、スタックへのベクタストア、v8〜v15 の保存は未 |
| A-12 システム呼び出し | 未 (確認済) | `A64.exec = execInstWithSvc id`、SVC に環境フックなし |
| B-13 適合性 | 未 | |
| B-14 整列 | 文書のみ | environment.md。要整列の検査は未 |
| B-15 x16/x17/x18 | 方針と文書 | 呼び出し規則 (A-8) で clobber 扱いにする |
| B-16 docs | 一部 | syntax.md (Targets 節)、environment.md。rust-checker/lean-checker/export/value-tracker/frontend は未 |
| C-17 Rel/ の AArch64 版 | 未 | |
| C-18 nocompiler-rel の AArch64 テスト | 未 | |
| D-19 フラグ | ほぼ済 | `--certs`/`--object`/`--export-json`/`--loops interval`。`with` と `--loops natural` は未 |
| D-20 link/ledger/.ann | 一部 | `--ledger` は動く。`.ann` は同じ形式の .s なので動く。1 ファイル内の Theorem D 相当 (`Prog.check_sound`) は済。複数ファイルの `safe link` は未 |
| D-21 実行による試験器 | 未 | |
| D-22 object/link の例 | 一部 | object は済 (a64_object_compare)、link は A-8 待ち |
| E-23 コーパス | 進行中 | 受理 42、拒否 48。store/static/ro/frame/call は追加済。recursion/computed_jump/uaf/syscall/align は未 |
| E-24 Lean の監査テスト | 一部 | A64Audit (4 変種)、A64AuditCall (6)、A64AuditTail (2) |
| E-25 例 | 一部 | examples/typed/a64/set.s と src |
| E-26 musl の AArch64 試行 | 進行中 | 31 関数、受理 18 (28f910b)。計測の残りあり |
| 補足 1 実規模試行 | 進行中 | musl-a64 (E-26)。fiat/TFLM は未 |
| 補足 2 実行の保険 | 一部 | A64Audit.lean。実行器は決定 (3.5)、exec 版と差分検査は未 |
| 補足 3 Rust/Lean 一致 | 一部 | `cmp w…` の差を解消、生成入力の一致テスト (値の規則)。拒否理由の一致と、メモリ・分岐を含む生成は未 |
| 補足 4 スケール | ほぼ済 | 事実の削減 98fc566。musl 級の計測は補足 1 と一緒 |
| 補足 5 Core への載せ替え | 未 | 最後 |

## 3.3 再開の手順 (セッションが切れたらここから)

- ブランチ `support-arm` (main から 35 コミット先行、未 push)。作業ツリーは clean (`.kiro/` は未追跡のまま)。
- 確認コマンド:
  - `(cd lean && lake build)` (既定ターゲット。AArch64 部分は `NoCompiler.A64.*`, `Core.*`, `TypedTests.A64Sum`)
  - `CARGO_BUILD_JOBS=4 cargo test --release -p nocompiler-typed` (`corpus.rs` が `tests/typed/corpus/a64/` も検査、
    `a64_lean.rs` が受理関数を Lean で証明)
  - `scripts/arm64/check-vendor.sh /tmp/code-verification` (上流と同一か。引数なしなら clone する)
  - `./target/release/nocompiler safe prove tests/typed/corpus/a64/o1_dot.s`
  - 手で画像を作るとき: `clang --target=aarch64-unknown-elf -c X.s -o X.o && ld.lld --entry=0 --no-relax
    --unresolved-symbols=ignore-all X.o -o X.elf` (`--no-relax` を忘れると adrp+add が nop+adr になり Lean が拒否する)
  - 大きな計測は `/tmp/a64/run1.sh N certs` (systemd-run MemoryMax=16G)。`big{32,96}.s` は直線のロード列
  - Lean の監査テスト: `(cd lean && lake build TypedTests.A64Audit)`
- 規則を足すときの決まり (overfit 防止と Rust/Lean の一致):
  1. Lean `A64/Check.lean` の `succs` に規則を足す (命令クラス単位、追えない形は既定へ)。
  2. `A64/Sound/` に健全性 (exec の等式は `Rules.lean`、着地は `Step.lean`/`Load.lean`/`Cond.lean`、振り分けは `Succs.lean`)。
  3. Rust `src/a64/check.rs` の `step` を同じ規則に。**Rust は Lean より精密になってはいけない** (記録の値が Lean の
     計算より強いと Lean の辺検査が落ちる)。新変数は Lean の `freshAt` と同じ番号付け。
  4. `tests/typed/corpus/a64/` に clang 出力の受理例と、規則ごとの否定例を足す。`a64_lean.rs` が Lean 側を確かめる。
- 証明の要: `Holds` (型が状態を記述) / `edgeOk_sound` (辺) / `succs_sound` (各規則) / `ret_sound` (戻り) /
  `Core.rank_lt` (停止性) / `A64.Fn.check_sound` (主定理)。

## 4. 未解決事項

- 上流 ISA 層の更新をどう追うか (定期的に `check-vendor.sh --upstream` で差分を見る運用を想定)。
- ハードウェア適合性 (`HwStep` 相当と adequacy) を AArch64 でどう述べるか。上流 `Step` (Semantics.lean) との関係を示すか。
- functional equivalence の比較対象: 決定済み (original と optimized の AArch64 バイナリ間、設計 9)。残りは実装。
- `sorry`/`axiom`/`native_decide`: AArch64 と Core の全ファイルでなし (2026-12-01 時点、grep で確認)。主定理と
  コーパスの証明は標準公理 (propext, Classical.choice, Quot.sound) のみ。
- 設計上の未決 (M2 の残り, 3.2 の 5〜7):
  - ストア: Holds の `mem = s0.mem` を外し、書き込みケイパビリティの範囲外は不変、という RISC-V の Inv と同じ形にする。
    フィールドなしの bytes ケイパビリティはメモリに依存しないので、まずフィールドなしから。上流の `write8` は権限を変えない
    (lazyFree だけ落とす) ことを補題にする必要がある。
  - フレーム: `sub sp, sp, #N` / `stp x29, x30, [sp, #-16]!` / `ldp ...` / `add sp`。RISC-V の Frame 系 (`Sound/Frame*.lean`) の
    AArch64 版。ペアロード/ストア (`ldp`/`stp`) は 2 レジスタ書き込みなので `write` の一般化が要る。
  - 呼び出し: 済 (A-8)。残りはトークン (Heap) つきの take/give: `Ty` に能力の並び、`Holds` に点ごとの足跡 F と
    トークンの不変条件、呼び出し後の能力の追加・削除 (RISC-V の CallCaps/CallTok/CallUnits/CallFresh に相当)。
  - RISC-V の `Reach`/`Exec`/`Spec` を `Core` に載せ替える (既存証明 13k 行に触るので別ブランチ/段階的に)。
  - 等価性 (`Rel/`): original/optimized の AArch64 バイナリ間 (設計 9)。記号実行 1 命令分を ISA ごとに分ける。
  - `--certs` (証明書の表) の AArch64 版: 済。探索モードの kernel 検査は -O0 の重い点 (o0_isum の点 14: 10.5 GB)
    があるので、大きい関数は --certs を勧める。探索の軽量化 (forget で選言を落とす) は未。
