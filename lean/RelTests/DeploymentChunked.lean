import NoCompiler.Deployment.L2

namespace RelTests.DeploymentChunked
open NoCompiler.Deployment

private def file : ChunkedBytes := elf_file_chunked "../../examples/deploy/rv64-main_l.elf"
private def literal : ByteArray := elf_file "../../examples/deploy/rv64-main_l.elf"

-- Check the encoding across chunk boundaries and in the final short chunk.
example :
    ([0, 255, 256, 511, 512, 831, 832] : List Nat).all
      (fun i => file.at? i == literal.data[i]?) = true := by decide +kernel

example : file.bytes.size = 832 := file.size_eq

private def result := parseElfHeaders linux4K 243 file.size file.readLE
private def headers : ElfHeaders := result.getD ⟨0, 0, 0, []⟩

theorem parsed : (headers.toElf file.bytes linux4K 243).ParsedFor linux4K 243 :=
  file.parsedFor (Image.eq_some_getD (by decide +kernel))

#print axioms parsed

end RelTests.DeploymentChunked
