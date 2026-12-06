PHDRS { text PT_LOAD FILEHDR PHDRS FLAGS(5); }
SECTIONS {
  . = 0x100000 + SIZEOF_HEADERS;
  .text : { *(.text) } :text
  .rodata : { *(.rodata) } :text
  /DISCARD/ : { *(.comment) *(.riscv.attributes) }
}
