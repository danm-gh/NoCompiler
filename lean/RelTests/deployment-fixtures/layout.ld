ENTRY(_start)
PHDRS { text PT_LOAD FILEHDR PHDRS FLAGS(5); }
SECTIONS {
  . = BASE + SIZEOF_HEADERS;
  .text : { *(.text) } :text
  /DISCARD/ : { *(.comment) *(.riscv.attributes) }
}
