import RelTests.DeploymentMemoryRV64Copy
import RelTests.DeploymentMemoryRV64Sum
import RelTests.DeploymentMemoryRV64Memcpy
import RelTests.DeploymentMemoryA64Copy
import RelTests.DeploymentMemoryA64Memcpy
import RelTests.DeploymentMemoryA64Sum

/-! Deployment memory regressions. Separate certificate checks and hardware
composition to bound peak kernel memory. -/

namespace NoCompiler.Deployment.Fixtures.Memory

#print axioms rvSumIndependentHardware
#print axioms armSumIndependentHardware
#print axioms rvCopyIndependent
#print axioms armCopyIndependent
#print axioms rvMemcpyIndependent
#print axioms armMemcpyIndependent

end NoCompiler.Deployment.Fixtures.Memory
