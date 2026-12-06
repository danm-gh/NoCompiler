/* Keep the ELF headers and .text in one load mapping so the patched word
   has only one virtual address, including at page granularity. */
PHDRS {
  text PT_LOAD FILEHDR PHDRS FLAGS(5);
}
SECTIONS {
  . = 0x210120;
  .text : { *(.text) } :text
}
