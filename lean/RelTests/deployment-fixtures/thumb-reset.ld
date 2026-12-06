ENTRY(reset)
PHDRS { flash PT_LOAD FLAGS(5); ram PT_LOAD FLAGS(6); }
SECTIONS {
  .vectors 0x08000000 : { KEEP(*(.vectors)) } :flash
  .text : { *(.text*) } :flash
  .data 0x20000000 : AT(LOADADDR(.text) + SIZEOF(.text)) { _data_start = .; *(.data*) } :ram
  _data_load = LOADADDR(.data);
  .bss (NOLOAD) : { *(.bss*) } :ram
  /DISCARD/ : { *(.comment) }
}
