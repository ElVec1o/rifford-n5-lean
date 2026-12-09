import LRSpectrumFull.RiffordN5.Main
import LRSpectrumFull.RiffordN5.CertL000.All
import LRSpectrumFull.RiffordN5.CertL100.All
import LRSpectrumFull.RiffordN5.CertL110.All
import LRSpectrumFull.RiffordN5.CertL111.All
import LRSpectrumFull.RiffordN5.CertL112.All
import LRSpectrumFull.RiffordN5.CertL122.All
import LRSpectrumFull.RiffordN5.CertL010.All
import LRSpectrumFull.RiffordN5.CertL001.All
import LRSpectrumFull.RiffordN5.CertWA.All
import LRSpectrumFull.RiffordN5.CertWE.All
import LRSpectrumFull.RiffordN5.CertSlab0.All
import LRSpectrumFull.RiffordN5.CertSlab1.All
import LRSpectrumFull.RiffordN5.CertSlab2.All
import LRSpectrumFull.RiffordN5.CertSlab3.All
import LRSpectrumFull.RiffordN5.CertSlab4.All
import LRSpectrumFull.RiffordN5.CertSlab5.All
import LRSpectrumFull.RiffordN5.CertSlab6.All
import LRSpectrumFull.RiffordN5.CertSlab7.All
import LRSpectrumFull.RiffordN5.CertSlab8.All
import LRSpectrumFull.RiffordN5.CertSlab9.All
import LRSpectrumFull.RiffordN5.CertSlab10.All

/-!
# `N₅ = 2`, unconditional

The 21 search statements are the kernel-checked certificate trees `Cert*`.
-/

open CoveringAtInfinity

namespace RiffordN5

theorem searchStatements : SearchStatements where
  lists := by
    intro k hk
    simp only [kl, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CertL000.stmt
    · exact CertL100.stmt
    · exact CertL110.stmt
    · exact CertL111.stmt
    · exact CertL112.stmt
    · exact CertL122.stmt
    · exact CertL010.stmt
    · exact CertL001.stmt
  phaseA := CertWA.stmt
  phaseE := CertWE.stmt
  slabs := by
    intro sl hsl
    simp only [RiffordN5.slabs, List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CertSlab0.stmt
    · exact CertSlab1.stmt
    · exact CertSlab2.stmt
    · exact CertSlab3.stmt
    · exact CertSlab4.stmt
    · exact CertSlab5.stmt
    · exact CertSlab6.stmt
    · exact CertSlab7.stmt
    · exact CertSlab8.stmt
    · exact CertSlab9.stmt
    · exact CertSlab10.stmt

/-- Rifford's `N₅` equals `2`. -/
theorem riffordN_five : riffordN 5 = 2 := riffordN_five_of_search searchStatements

#print axioms RiffordN5.searchStatements
#print axioms RiffordN5.riffordN_five

end RiffordN5
