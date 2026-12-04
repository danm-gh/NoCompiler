ENTRY(_start)
PHDRS {
  text PT_LOAD FILEHDR PHDRS FLAGS(5);
  data PT_LOAD FLAGS(6);
  pure PT_LOAD FLAGS(6);
}
SECTIONS {
  . = 0x100000 + SIZEOF_HEADERS;
  .text : { *(.text) } :text
  . = ALIGN(4096);
  .data : { *(.data) } :data
  .bss : { *(.bss) } :data
  . = 0x103128;
  .bss.pure : { *(.bss.pure) } :pure
  /DISCARD/ : { *(.comment) *(.riscv.attributes) }
}
