import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16359 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1143717269609269384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [12, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
