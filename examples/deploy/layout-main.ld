/* replace_main_{l,r}.s (examples/rel) as RV64 ET_EXEC files for the L4 example: .text at 0x11120
   (the addresses of the L3 certificates, RelTests.ReplaceMain) padded to 0x50 bytes in both files, so
   the replacement is in place (same segments). */
PHDRS { text PT_LOAD FILEHDR PHDRS FLAGS(5); }
SECTIONS {
  . = 0x11000 + SIZEOF_HEADERS;
  . = 0x11120;
  .text : { *(.text) . = 0x11170; } :text
  /DISCARD/ : { *(.comment) *(.riscv.attributes) }
}
